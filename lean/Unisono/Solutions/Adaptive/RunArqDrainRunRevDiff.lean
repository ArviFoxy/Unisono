/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunArqDrainRunPrePipe

/-!
# Exact I.I.D. Difference Decomposition for `EvRevDiff` & Centered `ChosenMessage` Peeling

Eliminates the `12.5 ms` `EvRevDiff` 4-way union-bound bottleneck at `tick = 50 ms, B = 9` on
both `T_pre` and `T_post`:

* **Section 1 — Redraw-Masked `(txR, ownR)` Decomposition (`revDiffRxHit`, `revDiffAB`):**
  decomposes `EvRevDiff (k - 1)` into `revDiffRxHit` (`rx0 > d_rx`) and the redraw-masked
  difference `revDiffAB k + pktR (fbNum (k - 1)) ≥ tickLo - t34 - d_rx`, where active `(txR, ownR)`
  indices are strictly increasing across `k`, hence mutually independent given the redraw counts.
* **Section 2 — Closed-Form 2- and 3-Exponential Convolution Tails & Exact MGF:**
  proves `expMeasure_lintegral_exp_max`, `expMeasure_lintegral_expTailConv1`, and
  `lintegral_exp_revDiffAB_sum_le` (exact i.i.d. MGF `(1 + (exp η - 1) * revDiffEffProb) ^ N` for
  the `MaskInvariant` `(txR, ownR)` sum `∑_k exp (-a_pkt * max 0 (t_diff - revDiffAB k))`).
* **Section 3 — Centered `MaskInvariant`-Threshold `ChosenMessage` Peeling:**
  proves `measure_chosen_binom_geom_centered_le`, canceling `∏_k (1 + p_{b k} (exp (θ a_z) - 1))`
  identically against the centered `(txR, ownR)` subtraction on every finite grid profile.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology Unisono.Spec.StreamingWorld.RunMeasurable
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-! ## Section 1 — Redraw-Masked `(txR, ownR)` Decomposition -/

section RevDiffDecomp

/-- Single-tick `rx0` component of `EvRevDiff pl la b (k - 1) d`. -/
def revDiffRxHit {H : Type} {R : ℕ} [DecidableEq H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L) (d_rx : ℝ) (b : ℕ)
    (k : ℤ) (d : Draw H R) : Prop :=
  ∃ t_rx, pl.gridTime b (k - 1) d ≤ t_rx ∧ t_rx ≤ pl.gridTime b (k - 1) d + pl.D_rev
    ∧ d_rx < d.rxJitter m.sender t_rx

/-- Measurable redraw-masked reverse `(txR, ownR)` contribution at tick `k` (from `k - 1` to `k`),
using `valueAfter` so it is measurable on all draws and coincides with raw counts on shaped draws.
-/
def revDiffAB {H : Type} {R : ℕ} [DecidableEq H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L) (b : ℕ) (k : ℤ)
    (d : Draw H R) : ℝ :=
  let c1a := ⌊valueAfter (d.txJitterCount j) (pl.gridTime b (k - 1) d)⌋
  let c1b := ⌊valueAfter (d.txJitterCount j) (pl.gridTime b k d)⌋
  let c2a := ⌊valueAfter (d.jitterCount j m.sender) (pl.gridTime b (k - 1) d)⌋
  let c2b := ⌊valueAfter (d.jitterCount j m.sender) (pl.gridTime b k d)⌋
  (if c1a < c1b then d.txJitterLevel j c1a else 0)
    + (if c2a < c2b then d.jitterLevel j m.sender c2a else 0)

theorem revDiffAB_eq_raw {H : Type} {R : ℕ} [DecidableEq H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L) {b : ℕ} {k : ℤ}
    {d : Draw H R} (hsh : d.Shaped f) :
    revDiffAB pl b k d
      = (if ⌊d.txJitterCount j (pl.gridTime b (k - 1) d)⌋
              < ⌊d.txJitterCount j (pl.gridTime b k d)⌋
          then d.txJitterLevel j ⌊d.txJitterCount j (pl.gridTime b (k - 1) d)⌋ else 0)
        + (if ⌊d.jitterCount j m.sender (pl.gridTime b (k - 1) d)⌋
                < ⌊d.jitterCount j m.sender (pl.gridTime b k d)⌋
            then d.jitterLevel j m.sender ⌊d.jitterCount j m.sender (pl.gridTime b (k - 1) d)⌋
            else 0) := by
  unfold revDiffAB
  rw [valueAfter_eq (hsh.txJitterCount_right j _), valueAfter_eq (hsh.txJitterCount_right j _),
    valueAfter_eq (hsh.jitterCount_right j m.sender _),
    valueAfter_eq (hsh.jitterCount_right j m.sender _)]

theorem revDiffAB_nonneg {H : Type} {R : ℕ} [DecidableEq H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L) {b : ℕ} {k : ℤ}
    {d : Draw H R} (hd : d.Regular f) : 0 ≤ revDiffAB pl b k d := by
  unfold revDiffAB
  have h1 := hd.txJitter_nonneg j ⌊valueAfter (d.txJitterCount j) (pl.gridTime b (k - 1) d)⌋
  have h2 := hd.jitter_nonneg j m.sender
    ⌊valueAfter (d.jitterCount j m.sender) (pl.gridTime b (k - 1) d)⌋
  dsimp only
  split_ifs <;> linarith

theorem revDiffAB_maskDraw {H : Type} {R : ℕ} [DecidableEq H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L) (b : ℕ) (k : ℤ) :
    MaskInvariantFun (revDiffAB pl b k) := fun c d => by
  unfold revDiffAB
  have hg : ∀ k' : ℤ, pl.gridTime b k' (maskDraw c d) = pl.gridTime b k' d := fun k' => by
    rw [← pl.gridTime_keepDraw_clockSplit b k' (maskDraw c d), keepDraw_clockSplit_maskDraw,
      pl.gridTime_keepDraw_clockSplit]
  dsimp only; rw [hg (k - 1), hg k]; rfl

theorem measurable_revDiffAB {H : Type} {R : ℕ} [DecidableEq H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L) (b : ℕ) (k : ℤ) :
    Measurable (revDiffAB pl b k) := by
  have hm_eval : Measurable fun q : (ℤ → ℝ) × ℤ => q.1 q.2 :=
    measurable_from_prod_countable_left fun z => measurable_pi_apply z
  have hm_tc : ∀ k' : ℤ, Measurable fun d : Draw H R =>
      ⌊valueAfter (d.txJitterCount j) (pl.gridTime b k' d)⌋ := fun k' =>
    Int.measurable_floor.comp (measurable_valueAfter.comp
      (((measurable_pi_apply j).comp measurable_draw_txJitterCount).prodMk
        (pl.measurable_gridTime b k')))
  have hm_jc : ∀ k' : ℤ, Measurable fun d : Draw H R =>
      ⌊valueAfter (d.jitterCount j m.sender) (pl.gridTime b k' d)⌋ := fun k' =>
    Int.measurable_floor.comp (measurable_valueAfter.comp
      (((measurable_pi_apply m.sender).comp
        ((measurable_pi_apply j).comp measurable_draw_jitterCount)).prodMk
        (pl.measurable_gridTime b k')))
  have hm_tx : Measurable fun d : Draw H R =>
      d.txJitterLevel j ⌊valueAfter (d.txJitterCount j) (pl.gridTime b (k - 1) d)⌋ :=
    hm_eval.comp (((measurable_pi_apply j).comp measurable_draw_txJitterLevel).prodMk
      (hm_tc (k - 1)))
  have hm_own : Measurable fun d : Draw H R =>
      d.jitterLevel j m.sender ⌊valueAfter (d.jitterCount j m.sender) (pl.gridTime b (k - 1) d)⌋ :=
    hm_eval.comp (((measurable_pi_apply m.sender).comp
      ((measurable_pi_apply j).comp measurable_draw_jitterLevel)).prodMk (hm_jc (k - 1)))
  unfold revDiffAB
  exact (Measurable.ite (measurableSet_lt (hm_tc (k - 1)) (hm_tc k)) hm_tx measurable_const).add
    (Measurable.ite (measurableSet_lt (hm_jc (k - 1)) (hm_jc k)) hm_own measurable_const)

/-- **Pointwise decomposition of `EvRevDiff` (`evRevDiff_imp_rx_or_abPkt`):**
whenever `EvRevDiff pl la b (k - 1) d` holds on a regular shaped draw, either `revDiffRxHit` holds
(`rx0 > d_rx`) or `pl.tickLo - t34 m p - d_rx ≤ revDiffAB pl b k d + pktR(fbNum (k - 1))`. -/
theorem evRevDiff_imp_rx_or_abPkt {H : Type} {R : ℕ} [DecidableEq H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L) (htick : 0 < p.tick)
    {la : ℕ+} {b : ℕ} {k : ℤ} {d : Draw H R} (hd : d.Regular f) (hsh : d.Shaped f) (d_rx : ℝ)
    (hdiff : EvRevDiff pl la b (k - 1) d) :
    revDiffRxHit pl d_rx b k d
      ∨ pl.tickLo - t34 m p - d_rx
          ≤ revDiffAB pl b k d + d.pktJitter j m.sender (fbNum pl la b (k - 1) d) := by
  obtain ⟨-, t_rx, hrx1, hrx2, hsum⟩ := hdiff
  have hk1 : k - 1 + 1 = k := by ring
  rw [hk1] at hsum
  by_cases hrx : d_rx < d.rxJitter m.sender t_rx
  · exact Or.inl ⟨t_rx, hrx1, hrx2, hrx⟩
  · right; push Not at hrx
    have hu_le : pl.gridTime b (k - 1) d ≤ pl.gridTime b k d := by
      have h1 := (pl.gridTime_diff_bounds htick hd b (k₁ := k - 1) (k₂ := k) (by omega)).1
      have hsub : ((k - (k - 1) : ℤ) : ℝ) = 1 := by push_cast; ring
      rw [hsub, one_mul] at h1
      have htk : 0 < pl.tickLo := mul_pos (Real.exp_pos (-m.clockTolerance)) htick
      linarith only [h1, htk]
    have htx_le : d.txJitter j (pl.gridTime b (k - 1) d) - d.txJitter j (pl.gridTime b k d)
        ≤ if ⌊d.txJitterCount j (pl.gridTime b (k - 1) d)⌋
              < ⌊d.txJitterCount j (pl.gridTime b k d)⌋
          then d.txJitterLevel j ⌊d.txJitterCount j (pl.gridTime b (k - 1) d)⌋ else 0 := by
      have hm_tx : ⌊d.txJitterCount j (pl.gridTime b (k - 1) d)⌋
          ≤ ⌊d.txJitterCount j (pl.gridTime b k d)⌋ :=
        Int.floor_mono (hsh.txJitterCount_monotone j hu_le)
      split_ifs with hlt
      · have hnn := hd.txJitter_nonneg j ⌊d.txJitterCount j (pl.gridTime b k d)⌋
        unfold Draw.txJitter redrawn; linarith
      · have heq : ⌊d.txJitterCount j (pl.gridTime b (k - 1) d)⌋
            = ⌊d.txJitterCount j (pl.gridTime b k d)⌋ := by omega
        unfold Draw.txJitter redrawn; rw [heq, sub_self]
    have hown_le : d.jitter j m.sender (pl.gridTime b (k - 1) d)
          - d.jitter j m.sender (pl.gridTime b k d)
        ≤ if ⌊d.jitterCount j m.sender (pl.gridTime b (k - 1) d)⌋
              < ⌊d.jitterCount j m.sender (pl.gridTime b k d)⌋
          then d.jitterLevel j m.sender ⌊d.jitterCount j m.sender (pl.gridTime b (k - 1) d)⌋
          else 0 := by
      have hm_own : ⌊d.jitterCount j m.sender (pl.gridTime b (k - 1) d)⌋
          ≤ ⌊d.jitterCount j m.sender (pl.gridTime b k d)⌋ :=
        Int.floor_mono (hsh.jitterCount_monotone j m.sender hu_le)
      split_ifs with hlt
      · have hnn := hd.jitter_nonneg j m.sender ⌊d.jitterCount j m.sender (pl.gridTime b k d)⌋
        unfold Draw.jitter redrawn; linarith
      · have heq : ⌊d.jitterCount j m.sender (pl.gridTime b (k - 1) d)⌋
            = ⌊d.jitterCount j m.sender (pl.gridTime b k d)⌋ := by omega
        unfold Draw.jitter redrawn; rw [heq, sub_self]
    rw [revDiffAB_eq_raw pl hsh]
    linarith only [hsum, hrx, htx_le, hown_le]

end RevDiffDecomp

/-! ## Section 2 — Closed-Form Exponential Convolution Tails & Exact I.I.D. MGF -/

section RevDiffMgf

/-- Exact closed-form tail `E_{X ~ Exp(r)}[exp (-b * max 0 (t - X))]` for `0 < b ≤ r`, `0 ≤ t`. -/
def expTailConv1 (r b t : ℝ) : ℝ :=
  if r = b then (1 + b * t) * Real.exp (-b * t)
  else (r / (r - b)) * Real.exp (-b * t) - (b / (r - b)) * Real.exp (-r * t)

/-- Exact closed-form tail `E_{X ~ Exp(r), Y ~ Exp(b)}[exp (-b * max 0 (t - X - Y))]` for
`0 < b ≤ r`, `0 ≤ t`. -/
def expTailConv2 (r b t : ℝ) : ℝ :=
  if r = b then (1 + b * t + (b * t) ^ 2 / 2) * Real.exp (-b * t)
  else
    let d := r - b
    (1 + r * (b - d) / d ^ 2) * Real.exp (-r * t)
      + (r * (d - b + d * b * t) / d ^ 2) * Real.exp (-b * t)

private theorem expMeasure_lintegral_Iic_eq {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t)
    {g : ℝ → ℝ} (hgm : Measurable g) (hg_cont : ContinuousOn g (Set.Icc 0 t))
    (hgnn : ∀ x ∈ Set.Icc 0 t, 0 ≤ g x)
    {F : ℝ → ℝ} (hF : ∀ x ∈ Set.Icc 0 t, HasDerivAt F (r * Real.exp (-(r * x)) * g x) x) :
    ∫⁻ x in Set.Iic t, ENNReal.ofReal (g x) ∂(expMeasure r) = ENNReal.ofReal (F t - F 0) := by
  have hm1 : Measurable (gammaPDF 1 r) := (measurable_gammaPDFReal 1 r).ennreal_ofReal
  rw [expMeasure, gammaMeasure,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hm1 hgm.ennreal_ofReal measurableSet_Iic]
  have hpt : ∀ x ∈ Set.Iic t,
      (gammaPDF 1 r * fun v => ENNReal.ofReal (g v)) x
        = Set.indicator (Set.Icc 0 t)
            (fun v => ENNReal.ofReal (r * Real.exp (-(r * v)) * g v)) x := by
    intro x hx; simp only [Pi.mul_apply]
    by_cases hx0 : 0 ≤ x
    · rw [Set.indicator_of_mem (show x ∈ Set.Icc 0 t from ⟨hx0, hx⟩), gammaPDF_of_nonneg hx0,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      simp only [Real.Gamma_one, div_one, sub_self, Real.rpow_zero, Real.rpow_one, mul_one]
    · rw [Set.indicator_of_notMem (fun (h : x ∈ Set.Icc 0 t) => hx0 h.1),
        gammaPDF_of_neg (lt_of_not_ge hx0), zero_mul]
  rw [setLIntegral_congr_fun measurableSet_Iic hpt]
  have hsub_eq : ∫⁻ x in Set.Iic t, Set.indicator (Set.Icc 0 t)
        (fun v => ENNReal.ofReal (r * Real.exp (-(r * v)) * g v)) x ∂volume
      = ∫⁻ x in Set.Icc 0 t, ENNReal.ofReal (r * Real.exp (-(r * x)) * g x) ∂volume := by
    rw [setLIntegral_indicator measurableSet_Icc]
    have hinter : Set.Icc 0 t ∩ Set.Iic t = Set.Icc 0 t := Set.inter_eq_left.2 fun _ hx => hx.2
    rw [hinter]
  rw [hsub_eq]
  have hc : ContinuousOn (fun x => r * Real.exp (-(r * x)) * g x) (Set.Icc 0 t) :=
    (continuousOn_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn).mul hg_cont
  have hi : IntegrableOn (fun x => r * Real.exp (-(r * x)) * g x) (Set.Icc 0 t) volume :=
    hc.integrableOn_Icc
  have hae : ∀ᵐ x ∂(volume.restrict (Set.Icc 0 t)), 0 ≤ r * Real.exp (-(r * x)) * g x :=
    ae_restrict_of_forall_mem measurableSet_Icc fun x hx => by have := hgnn x hx; positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hi hae, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => by
      rw [Set.uIcc_of_le ht] at hx; exact hF x hx) (hc.intervalIntegrable_of_Icc ht)]

theorem expMeasure_lintegral_exp_max {r b t : ℝ} (hr : 0 < r) (hb : 0 < b) (hbr : b ≤ r)
    (ht : 0 ≤ t) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-b * max 0 (t - x))) ∂(expMeasure r)
      = ENNReal.ofReal (expTailConv1 r b t) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  let fI : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-b * max 0 (t - x)))
  have hsplit : ∫⁻ x, fI x ∂(expMeasure r)
      = expMeasure r (Set.Ioi t)
        + ∫⁻ x in Set.Iic t, ENNReal.ofReal (Real.exp (-b * (t - x))) ∂(expMeasure r) := by
    rw [← lintegral_add_compl fI (measurableSet_Iic (a := t)), Set.compl_Iic, add_comm]
    congr 1
    · rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => (1 : ℝ≥0∞)) (fun x (hx : t < x) =>
        by dsimp only [fI]; rw [max_eq_left (by linarith), mul_zero, Real.exp_zero,
          ENNReal.ofReal_one]), setLIntegral_const, one_mul]
    · exact setLIntegral_congr_fun measurableSet_Iic
        (g := fun x => ENNReal.ofReal (Real.exp (-b * (t - x))))
        (fun x (hx : x ≤ t) => by dsimp only [fI]; rw [max_eq_right (by linarith)])
  change ∫⁻ x, fI x ∂(expMeasure r) = _
  rw [hsplit, expMeasure_Ioi_eq hr ht]
  have hgm : Measurable fun x : ℝ => Real.exp (-b * (t - x)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_const.sub measurable_id))
  have hgc : ContinuousOn (fun x : ℝ => Real.exp (-b * (t - x))) (Set.Icc 0 t) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
  have hgnn : ∀ x ∈ Set.Icc 0 t, 0 ≤ Real.exp (-b * (t - x)) := fun _ _ => (Real.exp_pos _).le
  by_cases heq : r = b
  · subst heq
    have hF : ∀ x ∈ Set.Icc 0 t, HasDerivAt (fun u => r * u * Real.exp (-r * t))
        (r * Real.exp (-(r * x)) * Real.exp (-r * (t - x))) x := fun x _ => by
      refine (((hasDerivAt_id x).const_mul r).mul_const (Real.exp (-r * t))).congr_deriv ?_
      rw [mul_one, mul_assoc r (Real.exp _), ← Real.exp_add]; congr 2; ring
    rw [expMeasure_lintegral_Iic_eq hr ht hgm hgc hgnn hF]
    have hnn : 0 ≤ r * t * Real.exp (-r * t) - r * 0 * Real.exp (-r * t) := by
      rw [mul_zero, zero_mul, sub_zero]; positivity
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le hnn]
    congr 1; unfold expTailConv1; rw [ite_eq_left rfl]; ring
  · have hlt : b < r := lt_of_le_of_ne hbr (Ne.symm heq)
    have hd_pos : 0 < r - b := by linarith
    let F : ℝ → ℝ := fun u => -(r / (r - b)) * Real.exp (-(r - b) * u - b * t)
    have hF : ∀ x ∈ Set.Icc 0 t, HasDerivAt F
        (r * Real.exp (-(r * x)) * Real.exp (-b * (t - x))) x := fun x _ => by
      have hlin : HasDerivAt (fun u => -(r - b) * u - b * t) (-(r - b)) x := by
        simpa using ((hasDerivAt_id x).const_mul (-(r - b))).sub_const (b * t)
      have hexp := (Real.hasDerivAt_exp _).comp x hlin
      refine (hexp.const_mul (-(r / (r - b)))).congr_deriv ?_
      rw [mul_assoc, ← Real.exp_add]
      have harg : -(r * x) + -b * (t - x) = -(r - b) * x - b * t := by ring
      rw [harg]; field_simp [hd_pos.ne']
    rw [expMeasure_lintegral_Iic_eq hr ht hgm hgc hgnn hF]
    have hdiff_nn : 0 ≤ F t - F 0 := by
      dsimp only [F]
      have hle : Real.exp (-(r - b) * t - b * t) ≤ Real.exp (-(r - b) * 0 - b * t) :=
        Real.exp_le_exp.2 (by nlinarith)
      have hpos : 0 ≤ r / (r - b) := div_nonneg hr.le hd_pos.le
      nlinarith
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le hdiff_nn]
    congr 1
    unfold expTailConv1; rw [ite_eq_right heq]
    dsimp only [F]
    have h1 : -(r - b) * t - b * t = -r * t := by ring
    have h2 : -(r - b) * 0 - b * t = -b * t := by ring
    rw [h1, h2]; field_simp [hd_pos.ne']; ring

theorem expTailConv1_nonneg {r b t : ℝ} (_hr : 0 < r) (hb : 0 < b) (hbr : b ≤ r) (ht : 0 ≤ t) :
    0 ≤ expTailConv1 r b t := by
  by_cases heq : r = b
  · unfold expTailConv1; rw [ite_eq_left heq]; positivity
  · have hd : 0 < r - b := sub_pos.2 (lt_of_le_of_ne hbr (Ne.symm heq))
    unfold expTailConv1; rw [ite_eq_right heq]
    have hexp : Real.exp (-r * t) ≤ Real.exp (-b * t) := Real.exp_le_exp.2 (by nlinarith)
    have h1 : b / (r - b) * Real.exp (-r * t) ≤ r / (r - b) * Real.exp (-b * t) := by
      have hbr_d : b / (r - b) ≤ r / (r - b) := div_le_div_of_nonneg_right hbr hd.le
      nlinarith [Real.exp_pos (-r * t), Real.exp_pos (-b * t), div_nonneg hb.le hd.le]
    linarith

theorem expMeasure_lintegral_expTailConv1 {r b t : ℝ} (hr : 0 < r) (hb : 0 < b) (hbr : b ≤ r)
    (ht : 0 ≤ t) :
    ∫⁻ x, ENNReal.ofReal (expTailConv1 b b (max 0 (t - x))) ∂(expMeasure r)
      = ENNReal.ofReal (expTailConv2 r b t) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hconv0 : expTailConv1 b b 0 = 1 := by unfold expTailConv1; simp
  have hconv_eq : ∀ s : ℝ, expTailConv1 b b s = (1 + b * s) * Real.exp (-b * s) := fun s => by
    unfold expTailConv1; rw [ite_eq_left rfl]
  let fI : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (expTailConv1 b b (max 0 (t - x)))
  have hsplit : ∫⁻ x, fI x ∂(expMeasure r)
      = expMeasure r (Set.Ioi t)
        + ∫⁻ x in Set.Iic t, ENNReal.ofReal ((1 + b * (t - x)) * Real.exp (-b * (t - x)))
            ∂(expMeasure r) := by
    rw [← lintegral_add_compl fI (measurableSet_Iic (a := t)), Set.compl_Iic, add_comm]
    congr 1
    · rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun _ => (1 : ℝ≥0∞)) (fun x (hx : t < x) =>
        by dsimp only [fI]; rw [max_eq_left (by linarith), hconv0, ENNReal.ofReal_one]),
        setLIntegral_const, one_mul]
    · exact setLIntegral_congr_fun measurableSet_Iic
        (g := fun x => ENNReal.ofReal ((1 + b * (t - x)) * Real.exp (-b * (t - x))))
        (fun x (hx : x ≤ t) => by dsimp only [fI]; rw [max_eq_right (by linarith), hconv_eq])
  change ∫⁻ x, fI x ∂(expMeasure r) = _
  rw [hsplit, expMeasure_Ioi_eq hr ht]
  let g : ℝ → ℝ := fun x => (1 + b * (t - x)) * Real.exp (-b * (t - x))
  have hgm : Measurable g :=
    (measurable_const.add (measurable_const.mul (measurable_const.sub measurable_id))).mul
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_const.sub measurable_id)))
  have hgc : ContinuousOn g (Set.Icc 0 t) :=
    ((continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id))).mul
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id)))).continuousOn
  have hgnn : ∀ x ∈ Set.Icc 0 t, 0 ≤ g x := fun x hx => by
    dsimp only [g]; have : 0 ≤ t - x := sub_nonneg.2 hx.2; positivity
  by_cases heq : r = b
  · subst heq
    let F : ℝ → ℝ := fun u => (r * u + r ^ 2 * (t * u - u ^ 2 / 2)) * Real.exp (-r * t)
    have hF : ∀ x ∈ Set.Icc 0 t, HasDerivAt F
        (r * Real.exp (-(r * x)) * g x) x := fun x _ => by
      have h1 : HasDerivAt (fun u => r * u + r ^ 2 * (t * u - u ^ 2 / 2))
          (r + r ^ 2 * (t - x)) x := by
        have ha : HasDerivAt (fun u => r * u) r x := by simpa using (hasDerivAt_id x).const_mul r
        have hb1 : HasDerivAt (fun u => t * u) t x := by simpa using (hasDerivAt_id x).const_mul t
        have hb2 : HasDerivAt (fun u => u ^ 2 / 2) x x := by
          have := (hasDerivAt_pow 2 x).div_const 2
          convert this using 1; ring
        exact ha.add ((hb1.sub hb2).const_mul (r ^ 2))
      have hd := h1.mul_const (Real.exp (-r * t))
      convert hd using 1
      dsimp only [g]
      have harg : -(r * x) + -r * (t - x) = -r * t := by ring
      calc r * Real.exp (-(r * x)) * ((1 + r * (t - x)) * Real.exp (-r * (t - x)))
          = r * (1 + r * (t - x)) * (Real.exp (-(r * x)) * Real.exp (-r * (t - x))) := by ring
        _ = r * (1 + r * (t - x)) * Real.exp (-r * t) := by rw [← Real.exp_add, harg]
        _ = (r + r ^ 2 * (t - x)) * Real.exp (-r * t) := by ring
    rw [expMeasure_lintegral_Iic_eq hr ht hgm hgc hgnn hF]
    have hF0 : F 0 = 0 := by dsimp only [F]; ring
    have hFt_nn : 0 ≤ F t - F 0 := by
      rw [hF0, sub_zero]; dsimp only [F]
      have : 0 ≤ r * t + r ^ 2 * (t * t - t ^ 2 / 2) := by nlinarith [sq_nonneg t]
      positivity
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le hFt_nn]
    congr 1; unfold expTailConv2; rw [ite_eq_left rfl, hF0, sub_zero]; dsimp only [F]; ring
  · have hlt : b < r := lt_of_le_of_ne hbr (Ne.symm heq)
    set d := r - b
    have hd_pos : 0 < d := by dsimp only [d]; linarith
    let F : ℝ → ℝ := fun u =>
      (r / d ^ 2) * (b - d * (1 + b * (t - u))) * Real.exp (-d * u - b * t)
    have hF : ∀ x ∈ Set.Icc 0 t, HasDerivAt F
        (r * Real.exp (-(r * x)) * g x) x := fun x _ => by
      have hp : HasDerivAt (fun u => (r / d ^ 2) * (b - d * (1 + b * (t - u))))
          ((r / d ^ 2) * (d * b)) x := by
        have h1 : HasDerivAt (fun u => t - u) (-1) x := by
          simpa using (hasDerivAt_id x).const_sub t
        have h2 : HasDerivAt (fun u => b - d * (1 + b * (t - u))) (d * b) x := by
          refine ((((h1.const_mul b).const_add 1).const_mul d).const_sub b).congr_deriv ?_
          ring
        exact h2.const_mul (r / d ^ 2)
      have hlin : HasDerivAt (fun u => -d * u - b * t) (-d) x := by
        simpa using ((hasDerivAt_id x).const_mul (-d)).sub_const (b * t)
      have he := (Real.hasDerivAt_exp _).comp x hlin
      refine (hp.mul he).congr_deriv ?_
      dsimp only [g]
      have harg : -(r * x) + -b * (t - x) = -d * x - b * t := by dsimp only [d]; ring
      symm
      calc r * Real.exp (-(r * x)) * ((1 + b * (t - x)) * Real.exp (-b * (t - x)))
          = r * (1 + b * (t - x)) * (Real.exp (-(r * x)) * Real.exp (-b * (t - x))) := by ring
        _ = r * (1 + b * (t - x)) * Real.exp (-d * x - b * t) := by rw [← Real.exp_add, harg]
        _ = (r / d ^ 2 * (d * b) * Real.exp (-d * x - b * t)
              + r / d ^ 2 * (b - d * (1 + b * (t - x))) * (Real.exp (-d * x - b * t) * -d)) := by
            field_simp [hd_pos.ne']; ring
    rw [expMeasure_lintegral_Iic_eq hr ht hgm hgc hgnn hF]
    have hdiff_nn : 0 ≤ F t - F 0 := by
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => by
        rw [Set.uIcc_of_le ht] at hx; exact hF x hx)
        (((continuousOn_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id).neg).continuousOn).mul hgc).intervalIntegrable_of_Icc
            ht)
      rw [← hint]
      exact intervalIntegral.integral_nonneg ht fun x hx =>
        mul_nonneg (mul_nonneg hr.le (Real.exp_pos _).le) (hgnn x hx)
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le hdiff_nn]
    congr 1; unfold expTailConv2; rw [ite_eq_right heq]
    dsimp only [F]
    have h1 : -d * t - b * t = -r * t := by dsimp only [d]; ring
    have h2 : -d * 0 - b * t = -b * t := by ring
    rw [h1, h2]; field_simp [hd_pos.ne']; ring

theorem expTailConv2_nonneg {r b t : ℝ} (hr : 0 < r) (hb : 0 < b) (hbr : b ≤ r) (ht : 0 ≤ t) :
    0 ≤ expTailConv2 r b t := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  by_contra hlt; push Not at hlt
  have h0 : ENNReal.ofReal (expTailConv2 r b t) = 0 := ENNReal.ofReal_of_nonpos hlt.le
  have hI := expMeasure_lintegral_expTailConv1 hr hb hbr ht
  rw [h0] at hI
  have hpos : 0 < expMeasure r (Set.Ioi t) := by
    rw [expMeasure_Ioi_eq hr ht]; exact ENNReal.ofReal_pos.2 (Real.exp_pos _)
  have hge : expMeasure r (Set.Ioi t)
      ≤ ∫⁻ x, ENNReal.ofReal (expTailConv1 b b (max 0 (t - x))) ∂(expMeasure r) := by
    calc expMeasure r (Set.Ioi t)
        = ∫⁻ x in Set.Ioi t, (1 : ℝ≥0∞) ∂(expMeasure r) := by rw [setLIntegral_const, one_mul]
      _ = ∫⁻ x in Set.Ioi t, ENNReal.ofReal (expTailConv1 b b (max 0 (t - x))) ∂(expMeasure r) :=
          setLIntegral_congr_fun measurableSet_Ioi fun x (hx : t < x) => by
            rw [max_eq_left (by linarith)]; unfold expTailConv1; simp
      _ ≤ _ := setLIntegral_le_lintegral _ _
  rw [hI] at hge; exact not_lt.2 hge hpos

theorem expTailConv1_mono_cases {r b t : ℝ} (hr : 0 < r) (hb : 0 < b) (hbr : b ≤ r) (ht : 0 ≤ t) :
    Real.exp (-b * t) ≤ expTailConv1 r b t
      ∧ Real.exp (-b * t) ≤ expTailConv1 b b t
      ∧ expTailConv1 r b t ≤ expTailConv2 r b t
      ∧ expTailConv1 b b t ≤ expTailConv2 r b t := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have _ : IsProbabilityMeasure (expMeasure b) := isProbabilityMeasure_expMeasure hb
  have h1 : ∀ {r' : ℝ} (hr' : 0 < r') (hbr' : b ≤ r'),
      Real.exp (-b * t) ≤ expTailConv1 r' b t := fun {r'} hr' hbr' => by
    have _ : IsProbabilityMeasure (expMeasure r') := isProbabilityMeasure_expMeasure hr'
    have hae : ∀ᵐ x ∂(expMeasure r'), 0 ≤ x := by
      have h0 := (expMeasure_subExp hr' (half_pos hr') (half_lt_self hr')).nonneg
      have hset : {a : ℝ | ¬ 0 ≤ a} = Set.Iio 0 := by ext a; simp [Set.mem_Iio]
      rw [ae_iff, hset]; exact h0
    have hle : ENNReal.ofReal (Real.exp (-b * t)) ≤ ENNReal.ofReal (expTailConv1 r' b t) := by
      rw [← expMeasure_lintegral_exp_max hr' hb hbr' ht]
      calc ENNReal.ofReal (Real.exp (-b * t))
          = ∫⁻ _, ENNReal.ofReal (Real.exp (-b * t)) ∂(expMeasure r') := by simp
        _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (-b * max 0 (t - x))) ∂(expMeasure r') :=
            lintegral_mono_ae (by
              filter_upwards [hae] with x hx
              exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by
                have : max 0 (t - x) ≤ t := max_le ht (by linarith)
                nlinarith)))
    exact (ENNReal.ofReal_le_ofReal_iff (expTailConv1_nonneg hr' hb hbr' ht)).1 hle
  have h2 : expTailConv1 r b t ≤ expTailConv2 r b t := by
    have hle : ENNReal.ofReal (expTailConv1 r b t) ≤ ENNReal.ofReal (expTailConv2 r b t) := by
      rw [← expMeasure_lintegral_exp_max hr hb hbr ht,
        ← expMeasure_lintegral_expTailConv1 hr hb hbr ht]
      refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
      have hs : 0 ≤ max 0 (t - x) := le_max_left _ _
      unfold expTailConv1; rw [ite_eq_left rfl]
      nlinarith [Real.exp_pos (-b * max 0 (t - x)), mul_nonneg hb.le hs]
    exact (ENNReal.ofReal_le_ofReal_iff (expTailConv2_nonneg hr hb hbr ht)).1 hle
  have h3 : expTailConv1 b b t ≤ expTailConv2 r b t := by
    have hae : ∀ᵐ x ∂(expMeasure r), 0 ≤ x := by
      have h0 := (expMeasure_subExp hr (half_pos hr) (half_lt_self hr)).nonneg
      have hset : {a : ℝ | ¬ 0 ≤ a} = Set.Iio 0 := by ext a; simp [Set.mem_Iio]
      rw [ae_iff, hset]; exact h0
    have hle : ENNReal.ofReal (expTailConv1 b b t) ≤ ENNReal.ofReal (expTailConv2 r b t) := by
      rw [← expMeasure_lintegral_expTailConv1 hr hb hbr ht]
      calc ENNReal.ofReal (expTailConv1 b b t)
          = ∫⁻ _, ENNReal.ofReal (expTailConv1 b b t) ∂(expMeasure r) := by simp
        _ ≤ ∫⁻ x, ENNReal.ofReal (expTailConv1 b b (max 0 (t - x))) ∂(expMeasure r) :=
            lintegral_mono_ae (by
              filter_upwards [hae] with x hx
              refine ENNReal.ofReal_le_ofReal ?_
              have hs_le : max 0 (t - x) ≤ t := max_le ht (by linarith)
              have hs_nn : 0 ≤ max 0 (t - x) := le_max_left _ _
              unfold expTailConv1; rw [ite_eq_left rfl, ite_eq_left rfl]
              have hdiff := Real.add_one_le_exp (b * (t - max 0 (t - x)))
              have hexp_eq : Real.exp (-b * max 0 (t - x))
                  = Real.exp (-b * t) * Real.exp (b * (t - max 0 (t - x))) := by
                rw [← Real.exp_add]; congr 1; ring
              rw [hexp_eq]
              have hnn1 : 0 ≤ b * max 0 (t - x) := by positivity
              have hnn2 : 0 ≤ b * (t - max 0 (t - x)) := by nlinarith
              have hstep : 1 + b * t
                  ≤ (1 + b * max 0 (t - x)) * Real.exp (b * (t - max 0 (t - x))) := by
                nlinarith [mul_nonneg hnn1 hnn2, hdiff]
              nlinarith [hstep, Real.exp_pos (-b * t)])
    exact (ENNReal.ofReal_le_ofReal_iff (expTailConv2_nonneg hr hb hbr ht)).1 hle
  exact ⟨h1 hr hbr, h1 hb le_rfl, h2, h3⟩

/-- Effective single-tick probability of `revDiffAB + pktR ≥ t_diff` accounting for redraw
cancellation `q_tx = exp (-r_tx * stepHi)` and `q_own = exp (-r_own * stepHi)`. -/
def revDiffEffProb (r_tx a_tx r_own a_pkt stepHi t_diff : ℝ) : ℝ :=
  let q1 := Real.exp (-r_tx * stepHi)
  let q2 := Real.exp (-r_own * stepHi)
  q1 * q2 * Real.exp (-a_pkt * t_diff)
    + (1 - q1) * q2 * expTailConv1 a_tx a_pkt t_diff
    + q1 * (1 - q2) * expTailConv1 a_pkt a_pkt t_diff
    + (1 - q1) * (1 - q2) * expTailConv2 a_tx a_pkt t_diff

theorem revDiffEffProb_nonneg {r_tx a_tx r_own a_pkt stepHi t_diff : ℝ}
    (hr1 : 0 ≤ r_tx) (hr2 : 0 ≤ r_own) (ha1 : 0 < a_tx) (hap : 0 < a_pkt) (hle : a_pkt ≤ a_tx)
    (hs : 0 ≤ stepHi) (ht : 0 ≤ t_diff) :
    0 ≤ revDiffEffProb r_tx a_tx r_own a_pkt stepHi t_diff := by
  unfold revDiffEffProb
  have hq1_le : Real.exp (-r_tx * stepHi) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hq2_le : Real.exp (-r_own * stepHi) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hq1_nn : 0 ≤ Real.exp (-r_tx * stepHi) := (Real.exp_pos _).le
  have hq2_nn : 0 ≤ Real.exp (-r_own * stepHi) := (Real.exp_pos _).le
  have h1 := expTailConv1_nonneg ha1 hap hle ht
  have h2 := expTailConv1_nonneg hap hap le_rfl ht
  have h3 := expTailConv2_nonneg ha1 hap hle ht
  have h0 : 0 ≤ Real.exp (-a_pkt * t_diff) := (Real.exp_pos _).le
  nlinarith [mul_nonneg hq1_nn hq2_nn, mul_nonneg (sub_nonneg.2 hq1_le) hq2_nn,
    mul_nonneg hq1_nn (sub_nonneg.2 hq2_le),
    mul_nonneg (sub_nonneg.2 hq1_le) (sub_nonneg.2 hq2_le)]

private theorem exp_mul_le_one_add_of_mem_Icc {η y : ℝ} (_hη : 0 ≤ η) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Real.exp (η * y) ≤ 1 + (Real.exp η - 1) * y := by
  have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ η) (sub_nonneg.2 hy1) hy0
    (by ring : (1 - y) + y = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hc
  rw [mul_comm η y]; linarith

private theorem episode_dirac_inc_zero_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r : ℝ} (hr : 0 ≤ r) {C : Ω → Time → ℝ}
    (hEp : EpisodeProcess r (Measure.dirac 1) C P) {s t : Time} (hst : s ≤ t) :
    P {ω | C ω t - C ω s = 0} = ENNReal.ofReal (Real.exp (-r * (t - s))) := by
  have hlaw := hEp.law s t hst
  have hpre : {ω | C ω t - C ω s = 0} = (fun ω => C ω t - C ω s) ⁻¹' {0} := rfl
  rw [hpre, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton 0),
    hlaw.map_eq]
  unfold GenerativeWorld.pauseLaw
  set cnt : ℝ≥0 := Real.toNNReal (r * (t - s))
  rw [Measure.sum_apply _ (measurableSet_singleton 0)]
  have hterm : ∀ n : ℕ, (poissonMeasure cnt {n}
      • GenerativeWorld.sumLaw (Measure.dirac (1 : ℝ)) n) ({0} : Set ℝ)
      = if n = 0 then poissonMeasure cnt {0} else 0 := fun n => by
    rw [smul_apply, smul_eq_mul]
    have hsum : GenerativeWorld.sumLaw (Measure.dirac (1 : ℝ)) n = Measure.dirac (n : ℝ) := by
      induction n with
      | zero => simp [GenerativeWorld.sumLaw]
      | succ k ih =>
        simp only [GenerativeWorld.sumLaw, ih, Measure.dirac_conv_dirac, Nat.cast_add, Nat.cast_one]
    rw [hsum, Measure.dirac_apply' _ (measurableSet_singleton 0)]
    by_cases hn : n = 0
    · subst hn; simp
    · have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
      simp [hn, hne]
  simp_rw [hterm]
  rw [tsum_ite_eq, poissonMeasure_singleton_eq]
  have hcnt : (cnt : ℝ) = r * (t - s) := Real.coe_toNNReal _ (mul_nonneg hr (sub_nonneg.2 hst))
  simp [hcnt, neg_mul]

private theorem lintegral_prod_fin_pair_iIndepFun {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    {A : Fin N → Ω → α} {B : Fin N → Ω → β} {φ : Fin N → α × β → ℝ≥0∞}
    (hmA : ∀ k, Measurable (A k)) (hmB : ∀ k, Measurable (B k)) (hmφ : ∀ k, Measurable (φ k))
    (hA : iIndepFun A P) (hB : iIndepFun B P)
    (hAB : IndepFun (fun ω k => A k ω) (fun ω k => B k ω) P) :
    ∫⁻ ω, ∏ k : Fin N, φ k (A k ω, B k ω) ∂P
      = ∏ k : Fin N, ∫⁻ ω, φ k (A k ω, B k ω) ∂P := by
  induction N with
  | zero => simp
  | succ n ih =>
    simp_rw [Fin.prod_univ_castSucc]
    have hdisj : Disjoint (Finset.univ.image (Fin.castSucc : Fin n → Fin (n + 1)))
        ({Fin.last n} : Finset (Fin (n + 1))) :=
      Finset.disjoint_singleton_right.2 fun h => by
        obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h
        have := congrArg Fin.val hk; simp only [Fin.val_castSucc, Fin.val_last] at this; omega
    have hX_ind : IndepFun (fun ω (k : Fin n) => A k.castSucc ω) (A (Fin.last n)) P :=
      (hA.indepFun_finset _ _ hdisj hmA).comp
        (φ := fun f (k : Fin n) => f ⟨k.castSucc, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)
        (ψ := fun f => f ⟨Fin.last n, Finset.mem_singleton_self _⟩)
        (measurable_pi_iff.2 fun _ => measurable_pi_apply _)
        (measurable_pi_apply _)
    have hY_ind : IndepFun (fun ω (k : Fin n) => B k.castSucc ω) (B (Fin.last n)) P :=
      (hB.indepFun_finset _ _ hdisj hmB).comp
        (φ := fun f (k : Fin n) => f ⟨k.castSucc, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩)
        (ψ := fun f => f ⟨Fin.last n, Finset.mem_singleton_self _⟩)
        (measurable_pi_iff.2 fun _ => measurable_pi_apply _)
        (measurable_pi_apply _)
    have hXY_ind : IndepFun
        (fun ω => (fun k : Fin n => A k.castSucc ω, A (Fin.last n) ω))
        (fun ω => (fun k : Fin n => B k.castSucc ω, B (Fin.last n) ω)) P :=
      hAB.comp
        ((measurable_pi_iff.2 fun (k : Fin n) => measurable_pi_apply k.castSucc).prodMk
          (measurable_pi_apply (Fin.last n)))
        ((measurable_pi_iff.2 fun (k : Fin n) => measurable_pi_apply k.castSucc).prodMk
          (measurable_pi_apply (Fin.last n)))
    have hpair := indepFun_prod_pair
      (measurable_pi_iff.2 fun (k : Fin n) => hmA k.castSucc).aemeasurable
      (hmA (Fin.last n)).aemeasurable
      (measurable_pi_iff.2 fun (k : Fin n) => hmB k.castSucc).aemeasurable
      (hmB (Fin.last n)).aemeasurable
      hXY_ind hX_ind hY_ind
    have hm_pref_map : Measurable fun p : (Fin n → α) × (Fin n → β) =>
        ∏ k : Fin n, φ k.castSucc (p.1 k, p.2 k) :=
      Finset.measurable_prod _ fun k _ => (hmφ k.castSucc).comp
        (((measurable_pi_apply k).comp measurable_fst).prodMk
          ((measurable_pi_apply k).comp measurable_snd))
    have hstep_ind : IndepFun (fun ω => ∏ k : Fin n, φ k.castSucc (A k.castSucc ω, B k.castSucc ω))
        (fun ω => φ (Fin.last n) (A (Fin.last n) ω, B (Fin.last n) ω)) P :=
      hpair.comp hm_pref_map (hmφ (Fin.last n))
    have hm_pref : Measurable fun ω => ∏ k : Fin n, φ k.castSucc (A k.castSucc ω, B k.castSucc ω) :=
      Finset.measurable_prod _ fun k _ =>
        (hmφ k.castSucc).comp ((hmA k.castSucc).prodMk (hmB k.castSucc))
    have hm_last : Measurable fun ω => φ (Fin.last n) (A (Fin.last n) ω, B (Fin.last n) ω) :=
      (hmφ (Fin.last n)).comp ((hmA (Fin.last n)).prodMk (hmB (Fin.last n)))
    have hmul := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hm_pref hm_last hstep_ind
    change ∫⁻ ω, ((fun ω => ∏ k : Fin n, φ k.castSucc (A k.castSucc ω, B k.castSucc ω))
        * (fun ω => φ (Fin.last n) (A (Fin.last n) ω, B (Fin.last n) ω))) ω ∂P = _
    rw [hmul]
    congr 1
    exact ih (fun k => hmA k.castSucc) (fun k => hmB k.castSucc) (fun k => hmφ k.castSucc)
      (hA.precomp (Fin.castSucc_injective n)) (hB.precomp (Fin.castSucc_injective n))
      (hAB.comp (measurable_pi_iff.2 fun (k : Fin n) => measurable_pi_apply k.castSucc)
        (measurable_pi_iff.2 fun (k : Fin n) => measurable_pi_apply k.castSucc))

private theorem episode_dirac_ae_int_rd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r : ℝ} {C : Ω → Time → ℝ}
    (hEp : EpisodeProcess r (Measure.dirac 1) C P) (t : Time) :
    ∀ᵐ ω ∂P, ∃ z : ℤ, C ω t = (z : ℝ) := by
  have hae_nat : ∀ {s u : Time}, s ≤ u → ∀ᵐ ω ∂P, ∃ n : ℕ, C ω u - C ω s = (n : ℝ) := by
    intro s u hsu
    have hlaw := hEp.law s u hsu
    let S : Set ℝ := Set.range (fun n : ℕ => (n : ℝ))
    have hmS : MeasurableSet S := Set.Countable.measurableSet (Set.countable_range _)
    let cnt : ℝ≥0 := Real.toNNReal (r * (u - s))
    have hS1 : GenerativeWorld.pauseLaw cnt (Measure.dirac 1) S = 1 := by
      unfold GenerativeWorld.pauseLaw
      rw [Measure.sum_apply _ hmS]
      have hterm : ∀ n : ℕ, (poissonMeasure cnt {n}
          • GenerativeWorld.sumLaw (Measure.dirac (1 : ℝ)) n) S = poissonMeasure cnt {n} := by
        intro n
        have hsum : GenerativeWorld.sumLaw (Measure.dirac (1 : ℝ)) n = Measure.dirac (n : ℝ) := by
          induction n with
          | zero => simp [GenerativeWorld.sumLaw]
          | succ k ih =>
            simp only [GenerativeWorld.sumLaw, ih, Measure.dirac_conv_dirac, Nat.cast_add,
              Nat.cast_one]
        rw [smul_apply, smul_eq_mul, hsum, Measure.dirac_apply' _ hmS,
          Set.indicator_of_mem (show (n : ℝ) ∈ S from ⟨n, rfl⟩), Pi.one_apply, mul_one]
      simp_rw [hterm]
      exact tsum_poissonMeasure_singleton cnt
    have hcomp : GenerativeWorld.pauseLaw cnt (Measure.dirac 1) Sᶜ = 0 := by
      rw [prob_compl_eq_zero_iff hmS]; exact hS1
    rw [ae_iff]
    have hpre : {ω | ¬ ∃ n : ℕ, C ω u - C ω s = (n : ℝ)}
        = (fun ω => C ω u - C ω s) ⁻¹' Sᶜ := by ext ω; simp [S, eq_comm]
    rw [hpre, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hmS.compl, hlaw.map_eq]
    exact hcomp
  rcases le_total 0 t with ht | ht
  · filter_upwards [hae_nat ht] with ω ⟨n, hn⟩
    rw [hEp.zero ω, sub_zero] at hn; exact ⟨(n : ℤ), by simpa using hn⟩
  · filter_upwards [hae_nat ht] with ω ⟨n, hn⟩
    rw [hEp.zero ω, zero_sub] at hn; exact ⟨-(n : ℤ), by push_cast; linarith⟩

/-- Helper: active redraw indices `g k.castSucc` (where `g k.castSucc < g k.succ`) map
independently into `L`, yielding `iIndepFun` of active redraw levels. -/
private theorem iIndepFun_active_redraw_levels {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {L : Ω → ℤ → ℝ} (hL_ind : iIndepFun (fun z ω => L ω z) P)
    {g : Fin (N + 1) → ℤ} (hgm : Monotone g) :
    iIndepFun (fun (k : Fin N) (ω : Ω) =>
      if g k.castSucc < g k.succ then L ω (g k.castSucc) else 0) P := by
  let A_k : Fin N → Ω → ℝ := fun k ω => if g k.castSucc < g k.succ then L ω (g k.castSucc) else 0
  let S1 : Finset (Fin N) := Finset.univ.filter fun k => g k.castSucc < g k.succ
  have hinj1 : ∀ k₁ ∈ S1, ∀ k₂ ∈ S1, g k₁.castSucc = g k₂.castSucc → k₁ = k₂ := by
    intro k₁ hk1 k₂ hk2 heq
    have hlt1 : g k₁.castSucc < g k₁.succ := (Finset.mem_filter.1 hk1).2
    have hlt2 : g k₂.castSucc < g k₂.succ := (Finset.mem_filter.1 hk2).2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle12 : k₁.succ ≤ k₂.castSucc := by show k₁.1 + 1 ≤ k₂.1; exact Fin.lt_def.1 hlt
      have := hgm hle12; omega
    · have hle21 : k₂.succ ≤ k₁.castSucc := by show k₂.1 + 1 ≤ k₁.1; exact Fin.lt_def.1 hgt
      have := hgm hle21; omega
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s sets hsets
  let sAct := s.filter fun k => g k.castSucc < g k.succ
  let sInact := s.filter fun k => ¬ g k.castSucc < g k.succ
  by_cases h0 : ∀ k ∈ sInact, (0 : ℝ) ∈ sets k
  · have hpre_eq : (⋂ k ∈ s, A_k k ⁻¹' sets k)
        = ⋂ k ∈ sAct, (fun ω => L ω (g k.castSucc)) ⁻¹' sets k := by
      ext ω; simp only [Set.mem_iInter, Set.mem_preimage, sAct, Finset.mem_filter, A_k]
      constructor
      · intro h k ⟨hks, hlt⟩; simpa [hlt] using h k hks
      · intro h k hks
        by_cases hlt : g k.castSucc < g k.succ
        · simpa [hlt] using h k ⟨hks, hlt⟩
        · simpa [hlt] using h0 k (Finset.mem_filter.2 ⟨hks, hlt⟩)
    have hprod_eq : (∏ k ∈ s, P (A_k k ⁻¹' sets k))
        = ∏ k ∈ sAct, P ((fun ω => L ω (g k.castSucc)) ⁻¹' sets k) := by
      have hpart := Finset.prod_filter_mul_prod_filter_not s
        (fun k => g k.castSucc < g k.succ) (fun k => P (A_k k ⁻¹' sets k))
      rw [← hpart]
      have h1 : ∏ k ∈ sInact, P (A_k k ⁻¹' sets k) = 1 :=
        Finset.prod_eq_one fun k hk => by
          have hnot := (Finset.mem_filter.1 hk).2
          have hmem := h0 k hk
          have : A_k k ⁻¹' sets k = Set.univ := by ext ω; simp [A_k, hnot, hmem]
          rw [this, measure_univ]
      rw [h1, mul_one]
      refine Finset.prod_congr rfl fun k hk => ?_
      have hlt := (Finset.mem_filter.1 hk).2
      congr 1; ext ω; simp [A_k, hlt]
    rw [hpre_eq, hprod_eq]
    have hinj_s : Set.InjOn (fun k : Fin N => g k.castSucc) (sAct : Set (Fin N)) :=
      fun k₁ hk1 k₂ hk2 heq =>
        hinj1 k₁ (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hk1).2⟩)
          k₂ (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hk2).2⟩) heq
    let zSet : Finset ℤ := sAct.image fun k => g k.castSucc
    let setsZ : ℤ → Set ℝ := fun z =>
      if h : ∃ k ∈ sAct, g k.castSucc = z then sets h.choose else Set.univ
    have hsetsZ : ∀ z ∈ zSet, MeasurableSet (setsZ z) := fun z hz => by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hz
      dsimp only [setsZ]; split_ifs with h
      · exact hsets h.choose (Finset.mem_filter.1 h.choose_spec.1).1
      · exact MeasurableSet.univ
    have hsetsZ_eq : ∀ k ∈ sAct, setsZ (g k.castSucc) = sets k := fun k hk => by
      dsimp only [setsZ]; split_ifs with h
      · rw [hinj_s h.choose_spec.1 hk h.choose_spec.2]
      · exact absurd ⟨k, hk, rfl⟩ h
    have hi := (iIndepFun_iff_measure_inter_preimage_eq_mul.1 hL_ind) zSet hsetsZ
    have hlhs : (⋂ z ∈ zSet, (fun ω => L ω z) ⁻¹' setsZ z)
        = ⋂ k ∈ sAct, (fun ω => L ω (g k.castSucc)) ⁻¹' sets k := by
      ext ω; simp only [Set.mem_iInter, Set.mem_preimage, zSet, Finset.mem_image]
      constructor
      · intro h k hk; rw [← hsetsZ_eq k hk]; exact h (g k.castSucc) ⟨k, hk, rfl⟩
      · rintro h z ⟨k, hk, rfl⟩; rw [hsetsZ_eq k hk]; exact h k hk
    rw [← hlhs, hi, Finset.prod_image (fun k₁ hk1 k₂ hk2 heq => hinj_s hk1 hk2 heq)]
    exact Finset.prod_congr rfl fun k hk => by rw [hsetsZ_eq k hk]
  · push Not at h0; obtain ⟨k₀, hk0, h0_not⟩ := h0
    have hnot := (Finset.mem_filter.1 hk0).2
    have hmem_s := (Finset.mem_filter.1 hk0).1
    have hemp : A_k k₀ ⁻¹' sets k₀ = ∅ := by ext ω; simp [A_k, hnot, h0_not]
    have hinter_emp : (⋂ k ∈ s, A_k k ⁻¹' sets k) = ∅ :=
      Set.eq_empty_of_subset_empty (fun ω hω => by
        have := Set.mem_iInter.1 (Set.mem_iInter.1 hω k₀) hmem_s
        rwa [hemp] at this)
    rw [hinter_emp, measure_empty, Finset.prod_eq_zero hmem_s (by rw [hemp, measure_empty])]

/-- **Exact MGF bound for the redraw-masked `(txR, ownR)` `EvRevDiff` sum
(`lintegral_exp_revDiffAB_sum_le`):**
for fixed monotone times `u : Fin (N + 1) → Time` with `u k.succ - u k.castSucc ≤ stepHi`,
independent redrawn exponentials `(C₁, L₁)` (`r₁, a₁`) and `(C₂, L₂)` (`r₂, a_pkt`) with
`0 < a_pkt ≤ a₁`, and any `η ≥ 0`, `t_diff ≥ 0`:
`∫⁻ ω, ofReal (exp (η * ∑ k : Fin N, exp (-a_pkt * max 0 (t_diff - A_k - B_k)))) ∂P
  ≤ ofReal ((1 + (exp η - 1) * revDiffEffProb r₁ a₁ r₂ a_pkt stepHi t_diff) ^ N)`. -/
theorem lintegral_exp_revDiffAB_sum_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {u : Fin (N + 1) → Time} {stepHi : ℝ}
    (hu_mono : ∀ k : Fin N, u k.castSucc ≤ u k.succ)
    (hu_step : ∀ k : Fin N, u k.succ - u k.castSucc ≤ stepHi)
    {C₁ C₂ : Ω → Time → ℝ} {L₁ L₂ : Ω → ℤ → ℝ} {r₁ a₁ r₂ a_pkt t_diff η : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (ha₁ : 0 < a₁) (hap : 0 < a_pkt) (hle : a_pkt ≤ a₁)
    (ht : 0 ≤ t_diff) (hη : 0 ≤ η)
    (hmC₁ : Measurable C₁) (hmC₂ : Measurable C₂)
    (hmL₁ : Measurable L₁) (hmL₂ : Measurable L₂)
    (hC₁ : EpisodeProcess r₁ (Measure.dirac 1) C₁ P)
    (hC₂ : EpisodeProcess r₂ (Measure.dirac 1) C₂ P)
    (hL₁_law : ∀ z, HasLaw (fun ω => L₁ ω z) (expMeasure a₁) P)
    (hL₂_law : ∀ z, HasLaw (fun ω => L₂ ω z) (expMeasure a_pkt) P)
    (hL₁_ind : iIndepFun (fun z ω => L₁ ω z) P)
    (hL₂_ind : iIndepFun (fun z ω => L₂ ω z) P)
    (hind_C_L : IndepFun (fun ω => (C₁ ω, C₂ ω)) (fun ω => (L₁ ω, L₂ ω)) P)
    (hind_C : IndepFun C₁ C₂ P) (hind_L : IndepFun L₁ L₂ P) :
    let Y : Fin N → Ω → ℝ := fun k ω =>
      let A := if ⌊C₁ ω (u k.castSucc)⌋ < ⌊C₁ ω (u k.succ)⌋
        then L₁ ω ⌊C₁ ω (u k.castSucc)⌋ else 0
      let B := if ⌊C₂ ω (u k.castSucc)⌋ < ⌊C₂ ω (u k.succ)⌋
        then L₂ ω ⌊C₂ ω (u k.castSucc)⌋ else 0
      Real.exp (-a_pkt * max 0 (t_diff - (A + B)))
    ∫⁻ ω, ENNReal.ofReal (Real.exp (η * ∑ k : Fin N, Y k ω)) ∂P
      ≤ ENNReal.ofReal ((1 + (Real.exp η - 1)
          * revDiffEffProb r₁ a₁ r₂ a_pkt stepHi t_diff) ^ N) := by
  intro Y
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simp
  have hs_nn : 0 ≤ stepHi := (sub_nonneg.2 (hu_mono ⟨0, hNpos⟩)).trans (hu_step ⟨0, hNpos⟩)
  let G₁ : Ω → Fin (N + 1) → ℤ := fun ω i => ⌊C₁ ω (u i)⌋
  let G₂ : Ω → Fin (N + 1) → ℤ := fun ω i => ⌊C₂ ω (u i)⌋
  let G : Ω → (Fin (N + 1) → ℤ) × (Fin (N + 1) → ℤ) := fun ω => (G₁ ω, G₂ ω)
  have hmG_map : Measurable fun p : (Time → ℝ) × (Time → ℝ) =>
      ((fun i : Fin (N + 1) => ⌊p.1 (u i)⌋), (fun i : Fin (N + 1) => ⌊p.2 (u i)⌋)) :=
    (measurable_pi_iff.2 fun i =>
      Int.measurable_floor.comp ((measurable_pi_apply (u i)).comp measurable_fst)).prodMk
      (measurable_pi_iff.2 fun i =>
        Int.measurable_floor.comp ((measurable_pi_apply (u i)).comp measurable_snd))
  have hmG : Measurable G := hmG_map.comp (hmC₁.prodMk hmC₂)
  have hind_GL : IndepFun G (fun ω => (L₁ ω, L₂ ω)) P := hind_C_L.comp hmG_map measurable_id
  have hu_le_all : Monotone u := Fin.monotone_iff_le_succ.2 hu_mono
  have hG_mono : ∀ ω, Monotone (G₁ ω) ∧ Monotone (G₂ ω) := fun ω =>
    ⟨fun i j hij => Int.floor_mono (hC₁.monotone ω (hu_le_all hij)),
     fun i j hij => Int.floor_mono (hC₂.monotone ω (hu_le_all hij))⟩
  let exprG : ((Fin (N + 1) → ℤ) × (Fin (N + 1) → ℤ)) → (ℤ → ℝ) × (ℤ → ℝ) → ℝ≥0∞ :=
    fun g ls => ENNReal.ofReal (Real.exp (η * ∑ k : Fin N,
      let A := if g.1 k.castSucc < g.1 k.succ then ls.1 (g.1 k.castSucc) else 0
      let B := if g.2 k.castSucc < g.2 k.succ then ls.2 (g.2 k.castSucc) else 0
      Real.exp (-a_pkt * max 0 (t_diff - (A + B)))))
  have hm_exprG : ∀ g, Measurable (exprG g) := fun g =>
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_const.mul
      (Finset.measurable_sum _ fun k _ =>
        Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_const.max
          (measurable_const.sub (Measurable.add
            (by split_ifs
                · exact (measurable_pi_apply _).comp measurable_fst
                · exact measurable_const)
            (by split_ifs
                · exact (measurable_pi_apply _).comp measurable_snd
                · exact measurable_const)
          )))))))
  let pTbl : Bool → Bool → ℝ := fun b1 b2 =>
    match b1, b2 with
    | false, false => Real.exp (-a_pkt * t_diff)
    | true, false => expTailConv1 a₁ a_pkt t_diff
    | false, true => expTailConv1 a_pkt a_pkt t_diff
    | true, true => expTailConv2 a₁ a_pkt t_diff
  have hpTbl_nn : ∀ b1 b2, 0 ≤ pTbl b1 b2 := fun b1 b2 => by
    cases b1 <;> cases b2
    · exact (Real.exp_pos _).le
    · exact expTailConv1_nonneg hap hap le_rfl ht
    · exact expTailConv1_nonneg ha₁ hap hle ht
    · exact expTailConv2_nonneg ha₁ hap hle ht
  have heη_nn : 0 ≤ Real.exp η - 1 := sub_nonneg.2 (Real.one_le_exp hη)
  -- Step 1: Evaluate `∫⁻ ω, exprG g (L₁ ω, L₂ ω) ∂P` for monotone `g`.
  have hinner : ∀ g : (Fin (N + 1) → ℤ) × (Fin (N + 1) → ℤ),
      Monotone g.1 → Monotone g.2 →
      ∫⁻ ω, exprG g (L₁ ω, L₂ ω) ∂P
        ≤ ∏ k : Fin N, ENNReal.ofReal (1 + (Real.exp η - 1)
            * pTbl (decide (g.1 k.castSucc < g.1 k.succ))
                (decide (g.2 k.castSucc < g.2 k.succ))) := by
    intro ⟨g1, g2⟩ hm1 hm2
    let A_k : Fin N → Ω → ℝ := fun k ω =>
      if g1 k.castSucc < g1 k.succ then L₁ ω (g1 k.castSucc) else 0
    let B_k : Fin N → Ω → ℝ := fun k ω =>
      if g2 k.castSucc < g2 k.succ then L₂ ω (g2 k.castSucc) else 0
    let φ_ab : Fin N → ℝ × ℝ → ℝ≥0∞ := fun _ p =>
      ENNReal.ofReal (Real.exp (η * Real.exp (-a_pkt * max 0 (t_diff - (p.1 + p.2)))))
    have hm_Ak : ∀ k, Measurable (A_k k) := fun k => by
      dsimp only [A_k]; split_ifs
      · exact (measurable_pi_apply _).comp hmL₁
      · exact measurable_const
    have hm_Bk : ∀ k, Measurable (B_k k) := fun k => by
      dsimp only [B_k]; split_ifs
      · exact (measurable_pi_apply _).comp hmL₂
      · exact measurable_const
    have hm_φab : ∀ k, Measurable (φ_ab k) := fun _ =>
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_const.mul
          (measurable_const.max (measurable_const.sub (measurable_fst.add measurable_snd)))))))
    have hind_A : iIndepFun A_k P := iIndepFun_active_redraw_levels hL₁_ind hm1
    have hind_B : iIndepFun B_k P := iIndepFun_active_redraw_levels hL₂_ind hm2
    have hm_f1 : Measurable fun (l : ℤ → ℝ) (k : Fin N) =>
        if g1 k.castSucc < g1 k.succ then l (g1 k.castSucc) else 0 :=
      measurable_pi_iff.2 fun k => by
        split_ifs
        · exact measurable_pi_apply _
        · exact measurable_const
    have hm_f2 : Measurable fun (l : ℤ → ℝ) (k : Fin N) =>
        if g2 k.castSucc < g2 k.succ then l (g2 k.castSucc) else 0 :=
      measurable_pi_iff.2 fun k => by
        split_ifs
        · exact measurable_pi_apply _
        · exact measurable_const
    have hind_AB_vec : IndepFun (fun ω k => A_k k ω) (fun ω k => B_k k ω) P :=
      hind_L.comp hm_f1 hm_f2
    have hpt_prod : ∀ ω, exprG (g1, g2) (L₁ ω, L₂ ω) = ∏ k : Fin N, φ_ab k (A_k k ω, B_k k ω) :=
      fun ω => by
        dsimp only [exprG, φ_ab, A_k, B_k]
        rw [Finset.mul_sum, Real.exp_sum,
          ENNReal.ofReal_prod_of_nonneg (fun k _ => (Real.exp_pos _).le)]
    simp_rw [hpt_prod]
    rw [lintegral_prod_fin_pair_iIndepFun hm_Ak hm_Bk hm_φab hind_A hind_B hind_AB_vec]
    refine Finset.prod_le_prod fun k _ => ?_
    have hpt_le : ∀ ω, φ_ab k (A_k k ω, B_k k ω)
        ≤ 1 + ENNReal.ofReal (Real.exp η - 1)
            * ENNReal.ofReal (Real.exp (-a_pkt * max 0 (t_diff - (A_k k ω + B_k k ω)))) :=
      fun ω => by
        dsimp only [φ_ab]
        set y := Real.exp (-a_pkt * max 0 (t_diff - (A_k k ω + B_k k ω)))
        have hy0 : 0 ≤ y := (Real.exp_pos _).le
        have hy1 : y ≤ 1 := Real.exp_le_one_iff.2 (by
          have : 0 ≤ max 0 (t_diff - (A_k k ω + B_k k ω)) := le_max_left _ _; nlinarith)
        calc ENNReal.ofReal (Real.exp (η * y))
            ≤ ENNReal.ofReal (1 + (Real.exp η - 1) * y) :=
              ENNReal.ofReal_le_ofReal (exp_mul_le_one_add_of_mem_Icc hη hy0 hy1)
          _ = 1 + ENNReal.ofReal (Real.exp η - 1) * ENNReal.ofReal y := by
              rw [ENNReal.ofReal_add zero_le_one (mul_nonneg heη_nn hy0), ENNReal.ofReal_one,
                ENNReal.ofReal_mul heη_nn]
    have hm_yk : Measurable fun ω =>
        ENNReal.ofReal (Real.exp (-a_pkt * max 0 (t_diff - (A_k k ω + B_k k ω)))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_const.mul
        (measurable_const.max (measurable_const.sub ((hm_Ak k).add (hm_Bk k))))))
    have hEY : ∫⁻ ω, ENNReal.ofReal (Real.exp (-a_pkt * max 0 (t_diff - (A_k k ω + B_k k ω)))) ∂P
        = ENNReal.ofReal (pTbl (decide (g1 k.castSucc < g1 k.succ))
            (decide (g2 k.castSucc < g2 k.succ))) := by
      by_cases h1 : g1 k.castSucc < g1 k.succ <;> by_cases h2 : g2 k.castSucc < g2 k.succ
      · simp only [A_k, B_k, h1, h2, ↓reduceIte, decide_true, pTbl]
        have hlaw1 := hL₁_law (g1 k.castSucc)
        have hlaw2 := hL₂_law (g2 k.castSucc)
        have hind12 : IndepFun (fun ω => L₁ ω (g1 k.castSucc)) (fun ω => L₂ ω (g2 k.castSucc)) P :=
          hind_L.comp (measurable_pi_apply _) (measurable_pi_apply _)
        have hmap : P.map (fun ω => (L₁ ω (g1 k.castSucc), L₂ ω (g2 k.castSucc)))
            = (expMeasure a₁).prod (expMeasure a_pkt) := by
          rw [(indepFun_iff_map_prod_eq_prod_map_map hlaw1.aemeasurable
                hlaw2.aemeasurable).1 hind12,
            hlaw1.map_eq, hlaw2.map_eq]
        have hm_f : Measurable fun p : ℝ × ℝ =>
            ENNReal.ofReal (Real.exp (-a_pkt * max 0 (t_diff - (p.1 + p.2)))) :=
          ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_const.mul
            (measurable_const.max (measurable_const.sub (measurable_fst.add measurable_snd)))))
        have _ : IsProbabilityMeasure (expMeasure a₁) := isProbabilityMeasure_expMeasure ha₁
        have _ : IsProbabilityMeasure (expMeasure a_pkt) := isProbabilityMeasure_expMeasure hap
        rw [← lintegral_map' hm_f.aemeasurable (hlaw1.aemeasurable.prodMk hlaw2.aemeasurable),
          hmap, lintegral_prod _ hm_f.aemeasurable]
        have hsec : ∀ x : ℝ,
            ∫⁻ y, ENNReal.ofReal (Real.exp (-a_pkt * max 0 (t_diff - (x + y)))) ∂(expMeasure a_pkt)
              = ENNReal.ofReal (expTailConv1 a_pkt a_pkt (max 0 (t_diff - x))) := fun x => by
          by_cases hx : x ≤ t_diff
          · have hsub : ∀ y : ℝ, max 0 (t_diff - (x + y)) = max 0 ((t_diff - x) - y) := fun y => by
              congr 1; ring
            simp_rw [hsub, max_eq_right (sub_nonneg.2 hx)]
            exact expMeasure_lintegral_exp_max hap hap le_rfl (sub_nonneg.2 hx)
          · push Not at hx
            rw [max_eq_left (by linarith)]
            have hae : ∀ᵐ y ∂(expMeasure a_pkt), 0 ≤ y := by
              have hset : {a : ℝ | ¬ 0 ≤ a} = Set.Iio 0 := by ext a; simp [Set.mem_Iio]
              rw [ae_iff, hset]
              exact (expMeasure_subExp hap (half_pos hap) (half_lt_self hap)).nonneg
            have h1_ae : ∀ᵐ y ∂(expMeasure a_pkt),
                ENNReal.ofReal (Real.exp (-a_pkt * max 0 (t_diff - (x + y)))) = 1 := by
              filter_upwards [hae] with y hy
              rw [max_eq_left (by linarith), mul_zero, Real.exp_zero, ENNReal.ofReal_one]
            rw [lintegral_congr_ae h1_ae, lintegral_const, measure_univ, mul_one]
            unfold expTailConv1; simp
        simp_rw [hsec]
        exact expMeasure_lintegral_expTailConv1 ha₁ hap hle ht
      · simp only [A_k, B_k, h1, h2, ↓reduceIte, decide_true, decide_false, add_zero, pTbl]
        have hlaw1 := hL₁_law (g1 k.castSucc)
        have hm_f : Measurable fun x : ℝ =>
            ENNReal.ofReal (Real.exp (-a_pkt * max 0 (t_diff - x))) :=
          ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_const.mul
            (measurable_const.max (measurable_const.sub measurable_id))))
        rw [← lintegral_map' hm_f.aemeasurable hlaw1.aemeasurable, hlaw1.map_eq]
        exact expMeasure_lintegral_exp_max ha₁ hap hle ht
      · simp only [A_k, B_k, h1, h2, ↓reduceIte, decide_true, decide_false, zero_add, pTbl]
        have hlaw2 := hL₂_law (g2 k.castSucc)
        have hm_f : Measurable fun x : ℝ =>
            ENNReal.ofReal (Real.exp (-a_pkt * max 0 (t_diff - x))) :=
          ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_const.mul
            (measurable_const.max (measurable_const.sub measurable_id))))
        rw [← lintegral_map' hm_f.aemeasurable hlaw2.aemeasurable, hlaw2.map_eq]
        exact expMeasure_lintegral_exp_max hap hap le_rfl ht
      · simp only [A_k, B_k, h1, h2, ↓reduceIte, decide_false, add_zero, sub_zero,
          max_eq_right ht, pTbl, lintegral_const, measure_univ, mul_one]
    calc ∫⁻ ω, φ_ab k (A_k k ω, B_k k ω) ∂P
        ≤ ∫⁻ ω, (1 + ENNReal.ofReal (Real.exp η - 1)
            * ENNReal.ofReal (Real.exp (-a_pkt * max 0 (t_diff - (A_k k ω + B_k k ω))))) ∂P :=
          lintegral_mono hpt_le
      _ = 1 + ENNReal.ofReal (Real.exp η - 1)
            * ∫⁻ ω, ENNReal.ofReal (Real.exp (-a_pkt * max 0 (t_diff - (A_k k ω + B_k k ω)))) ∂P :=
          by rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul _ hm_yk]
      _ = ENNReal.ofReal (1 + (Real.exp η - 1)
            * pTbl (decide (g1 k.castSucc < g1 k.succ))
                (decide (g2 k.castSucc < g2 k.succ))) := by
          rw [hEY, ← ENNReal.ofReal_mul heη_nn,
            ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add zero_le_one (mul_nonneg heη_nn (hpTbl_nn _ _))]
  -- Step 2: Disintegrate over `G`, apply `hinner`, and reassemble over independent increments!
  have hdisint : ∫⁻ ω, exprG (G ω) (L₁ ω, L₂ ω) ∂P
      = ∑' g : (Fin (N + 1) → ℤ) × (Fin (N + 1) → ℤ),
          P {ω | G ω = g} * ∫⁻ ω, exprG g (L₁ ω, L₂ ω) ∂P := by
    have hdisj : Pairwise fun g₁ g₂ => Disjoint (G ⁻¹' {g₁}) (G ⁻¹' {g₂}) :=
      fun _ _ hne => Set.disjoint_left.2 fun _ h1 h2 => hne (h1.symm.trans h2)
    have huniv : (⋃ g, G ⁻¹' {g}) = Set.univ := by ext ω; simp
    rw [← setLIntegral_univ, ← huniv,
      lintegral_iUnion (fun g => hmG (measurableSet_singleton g)) hdisj]
    refine tsum_congr fun g => ?_
    have hcongr : ∫⁻ ω in G ⁻¹' {g}, exprG (G ω) (L₁ ω, L₂ ω) ∂P
        = ∫⁻ ω in G ⁻¹' {g}, exprG g (L₁ ω, L₂ ω) ∂P :=
      setLIntegral_congr_fun (hmG (measurableSet_singleton g)) fun ω (hω : G ω = g) => by rw [hω]
    rw [hcongr]
    have h1 : ∫⁻ ω in G ⁻¹' {g}, exprG g (L₁ ω, L₂ ω) ∂P
        = ∫⁻ ω, (G ⁻¹' {g}).indicator (fun _ => (1 : ℝ≥0∞)) ω * exprG g (L₁ ω, L₂ ω) ∂P := by
      rw [← lintegral_indicator (hmG (measurableSet_singleton g))]
      refine lintegral_congr fun ω => ?_
      by_cases hω : ω ∈ G ⁻¹' {g} <;> simp [hω]
    rw [h1]
    have hm_ind : Measurable ((G ⁻¹' {g}).indicator (fun _ => (1 : ℝ≥0∞))) :=
      measurable_const.indicator (hmG (measurableSet_singleton g))
    have hind_ind : IndepFun ((G ⁻¹' {g}).indicator (fun _ => (1 : ℝ≥0∞)))
        (fun ω => exprG g (L₁ ω, L₂ ω)) P :=
      hind_GL.comp (measurable_const.indicator (measurableSet_singleton g)) (hm_exprG g)
    have hm_g : Measurable fun ω => exprG g (L₁ ω, L₂ ω) := (hm_exprG g).comp (hmL₁.prodMk hmL₂)
    have hmul := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hm_ind hm_g hind_ind
    change ∫⁻ ω, (((G ⁻¹' {g}).indicator (fun _ => (1 : ℝ≥0∞)))
        * (fun ω => exprG g (L₁ ω, L₂ ω))) ω ∂P = _
    rw [hmul, lintegral_indicator_const (hmG (measurableSet_singleton g)), one_mul]; rfl
  let wInc : Fin N → Ω → ℝ≥0∞ := fun k ω =>
    ENNReal.ofReal (1 + (Real.exp η - 1)
      * pTbl (decide (0 < C₁ ω (u k.succ) - C₁ ω (u k.castSucc)))
          (decide (0 < C₂ ω (u k.succ) - C₂ ω (u k.castSucc))))
  have hae_G : ∀ᵐ ω ∂P,
      (∏ k : Fin N, ENNReal.ofReal (1 + (Real.exp η - 1)
          * pTbl (decide (G₁ ω k.castSucc < G₁ ω k.succ))
              (decide (G₂ ω k.castSucc < G₂ ω k.succ))))
        = ∏ k : Fin N, wInc k ω := by
    have h1 : ∀ᵐ ω ∂P, ∀ i : Fin (N + 1), (∃ z : ℤ, C₁ ω (u i) = (z : ℝ))
        ∧ (∃ z : ℤ, C₂ ω (u i) = (z : ℝ)) :=
      ae_all_iff.2 fun i =>
        (episode_dirac_ae_int_rd hC₁ (u i)).and (episode_dirac_ae_int_rd hC₂ (u i))
    filter_upwards [h1] with ω hω
    refine Finset.prod_congr rfl fun k _ => ?_
    obtain ⟨⟨z1a, hz1a⟩, ⟨z2a, hz2a⟩⟩ := hω k.castSucc
    obtain ⟨⟨z1b, hz1b⟩, ⟨z2b, hz2b⟩⟩ := hω k.succ
    dsimp only [G₁, G₂, wInc]
    simp only [hz1a, hz1b, hz2a, hz2b, Int.floor_intCast]
    have hiff1 : (z1a < z1b) ↔ (0 < (z1b : ℝ) - (z1a : ℝ)) := by
      constructor <;> intro h
      · have : (z1a : ℝ) < (z1b : ℝ) := by exact_mod_cast h
        linarith
      · exact_mod_cast (show (z1a : ℝ) < (z1b : ℝ) by linarith)
    have hiff2 : (z2a < z2b) ↔ (0 < (z2b : ℝ) - (z2a : ℝ)) := by
      constructor <;> intro h
      · have : (z2a : ℝ) < (z2b : ℝ) := by exact_mod_cast h
        linarith
      · exact_mod_cast (show (z2a : ℝ) < (z2b : ℝ) by linarith)
    simp only [hiff1, hiff2]
  -- Step 3: `wInc k` factors across `k : Fin N` by independent increments.
  have hinc1_ind : iIndepFun (fun k : Fin N => fun ω => C₁ ω (u k.succ) - C₁ ω (u k.castSucc)) P :=
    hC₁.increments N u hu_le_all
  have hinc2_ind : iIndepFun (fun k : Fin N => fun ω => C₂ ω (u k.succ) - C₂ ω (u k.castSucc)) P :=
    hC₂.increments N u hu_le_all
  have hm_inc1 : ∀ k : Fin N, Measurable fun ω => C₁ ω (u k.succ) - C₁ ω (u k.castSucc) := fun k =>
    ((measurable_pi_apply _).comp hmC₁).sub ((measurable_pi_apply _).comp hmC₁)
  have hm_inc2 : ∀ k : Fin N, Measurable fun ω => C₂ ω (u k.succ) - C₂ ω (u k.castSucc) := fun k =>
    ((measurable_pi_apply _).comp hmC₂).sub ((measurable_pi_apply _).comp hmC₂)
  let φ_inc : Fin N → ℝ × ℝ → ℝ≥0∞ := fun _ p =>
    ENNReal.ofReal (1 + (Real.exp η - 1) * pTbl (decide (0 < p.1)) (decide (0 < p.2)))
  have hm_φinc : ∀ k : Fin N, Measurable (φ_inc k) := fun _ => by
    have hm1 : Measurable fun p : ℝ × ℝ => decide (0 < p.1) := by
      have hite : (fun p : ℝ × ℝ => decide (0 < p.1)) = fun p => if 0 < p.1 then true else false :=
        funext fun p => by by_cases h : 0 < p.1 <;> simp [h]
      rw [hite]
      exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
        measurable_const measurable_const
    have hm2 : Measurable fun p : ℝ × ℝ => decide (0 < p.2) := by
      have hite : (fun p : ℝ × ℝ => decide (0 < p.2)) = fun p => if 0 < p.2 then true else false :=
        funext fun p => by by_cases h : 0 < p.2 <;> simp [h]
      rw [hite]
      exact Measurable.ite (measurableSet_lt measurable_const measurable_snd)
        measurable_const measurable_const
    exact (Measurable.of_discrete (f := fun q : Bool × Bool =>
      ENNReal.ofReal (1 + (Real.exp η - 1) * pTbl q.1 q.2))).comp (hm1.prodMk hm2)
  have hind_inc_vec : IndepFun (fun ω (k : Fin N) => C₁ ω (u k.succ) - C₁ ω (u k.castSucc))
      (fun ω (k : Fin N) => C₂ ω (u k.succ) - C₂ ω (u k.castSucc)) P :=
    hind_C.comp
      (measurable_pi_iff.2 fun k => (measurable_pi_apply _).sub (measurable_pi_apply _))
      (measurable_pi_iff.2 fun k => (measurable_pi_apply _).sub (measurable_pi_apply _))
  have hprod_wInc : ∫⁻ ω, ∏ k : Fin N, wInc k ω ∂P = ∏ k : Fin N, ∫⁻ ω, wInc k ω ∂P :=
    lintegral_prod_fin_pair_iIndepFun hm_inc1 hm_inc2 hm_φinc hinc1_ind hinc2_ind hind_inc_vec
  have hbound_k : ∀ k : Fin N,
      ∫⁻ ω, wInc k ω ∂P
        ≤ ENNReal.ofReal (1 + (Real.exp η - 1)
            * revDiffEffProb r₁ a₁ r₂ a_pkt stepHi t_diff) := fun k => by
    let I1 : Ω → Bool := fun ω => decide (0 < C₁ ω (u k.succ) - C₁ ω (u k.castSucc))
    let I2 : Ω → Bool := fun ω => decide (0 < C₂ ω (u k.succ) - C₂ ω (u k.castSucc))
    have hI1_eq : I1 = fun ω => if 0 < C₁ ω (u k.succ) - C₁ ω (u k.castSucc) then true else false :=
      funext fun ω => by dsimp only [I1]; by_cases h : 0 < C₁ ω (u k.succ) - C₁ ω (u k.castSucc) <;>
        simp [h]
    have hI2_eq : I2 = fun ω => if 0 < C₂ ω (u k.succ) - C₂ ω (u k.castSucc) then true else false :=
      funext fun ω => by dsimp only [I2]; by_cases h : 0 < C₂ ω (u k.succ) - C₂ ω (u k.castSucc) <;>
        simp [h]
    have hmI1 : Measurable I1 := by
      rw [hI1_eq]
      exact Measurable.ite (measurableSet_lt measurable_const (hm_inc1 k))
        measurable_const measurable_const
    have hmI2 : Measurable I2 := by
      rw [hI2_eq]
      exact Measurable.ite (measurableSet_lt measurable_const (hm_inc2 k))
        measurable_const measurable_const
    have hind12 : IndepFun I1 I2 P := by
      rw [hI1_eq, hI2_eq]
      exact hind_C.comp
        (Measurable.ite (measurableSet_lt measurable_const
          ((measurable_pi_apply _).sub (measurable_pi_apply _))) measurable_const measurable_const)
        (Measurable.ite (measurableSet_lt measurable_const
          ((measurable_pi_apply _).sub (measurable_pi_apply _))) measurable_const measurable_const)
    have h4 : ∫⁻ ω, wInc k ω ∂P
        = ∑ b1 : Bool, ∑ b2 : Bool,
            P {ω | I1 ω = b1} * P {ω | I2 ω = b2}
              * ENNReal.ofReal (1 + (Real.exp η - 1) * pTbl b1 b2) := by
      have hdisj : Pairwise fun p₁ p₂ : Bool × Bool =>
          Disjoint ((fun ω => (I1 ω, I2 ω)) ⁻¹' {p₁}) ((fun ω => (I1 ω, I2 ω)) ⁻¹' {p₂}) :=
        fun _ _ hne => Set.disjoint_left.2 fun _ h1 h2 => hne (h1.symm.trans h2)
      have huniv : (⋃ p : Bool × Bool, (fun ω => (I1 ω, I2 ω)) ⁻¹' {p}) = Set.univ := by
        ext ω; simp
      rw [← setLIntegral_univ, ← huniv,
        lintegral_iUnion (fun p => (hmI1.prodMk hmI2) (measurableSet_singleton p)) hdisj,
        tsum_fintype, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => ?_
      rw [setLIntegral_congr_fun ((hmI1.prodMk hmI2) (measurableSet_singleton (b1, b2)))
          (g := fun _ => ENNReal.ofReal (1 + (Real.exp η - 1) * pTbl b1 b2))
          (fun ω (hω : (I1 ω, I2 ω) = (b1, b2)) => by
            dsimp only [wInc]; rw [show decide (0 < C₁ ω (u k.succ) - C₁ ω (u k.castSucc)) = b1
              from congrArg Prod.fst hω,
              show decide (0 < C₂ ω (u k.succ) - C₂ ω (u k.castSucc)) = b2
              from congrArg Prod.snd hω]),
        setLIntegral_const, mul_comm]
      congr 1
      have hpre : (fun ω => (I1 ω, I2 ω)) ⁻¹' {(b1, b2)} = I1 ⁻¹' {b1} ∩ I2 ⁻¹' {b2} := by
        ext ω; simp [Prod.ext_iff]
      rw [hpre, indepFun_iff_measure_inter_preimage_eq_mul.1 hind12 {b1} {b2}
        (measurableSet_singleton b1) (measurableSet_singleton b2)]; rfl
    rw [h4]
    have hq1_eq : P {ω | I1 ω = false}
        = ENNReal.ofReal (Real.exp (-r₁ * (u k.succ - u k.castSucc))) := by
      have hset : {ω | I1 ω = false} = {ω | C₁ ω (u k.succ) - C₁ ω (u k.castSucc) = 0} := by
        ext ω; simp only [Set.mem_ofPred_eq, I1, decide_eq_false_iff_not, not_lt]
        have hnn : 0 ≤ C₁ ω (u k.succ) - C₁ ω (u k.castSucc) :=
          sub_nonneg.2 (hC₁.monotone ω (hu_mono k))
        exact ⟨fun h => le_antisymm h hnn, fun h => h.le⟩
      rw [hset]; exact episode_dirac_inc_zero_eq hr₁ hC₁ (hu_mono k)
    have hq2_eq : P {ω | I2 ω = false}
        = ENNReal.ofReal (Real.exp (-r₂ * (u k.succ - u k.castSucc))) := by
      have hset : {ω | I2 ω = false} = {ω | C₂ ω (u k.succ) - C₂ ω (u k.castSucc) = 0} := by
        ext ω; simp only [Set.mem_ofPred_eq, I2, decide_eq_false_iff_not, not_lt]
        have hnn : 0 ≤ C₂ ω (u k.succ) - C₂ ω (u k.castSucc) :=
          sub_nonneg.2 (hC₂.monotone ω (hu_mono k))
        exact ⟨fun h => le_antisymm h hnn, fun h => h.le⟩
      rw [hset]; exact episode_dirac_inc_zero_eq hr₂ hC₂ (hu_mono k)
    set q1' := Real.exp (-r₁ * (u k.succ - u k.castSucc))
    set q2' := Real.exp (-r₂ * (u k.succ - u k.castSucc))
    have hq1'_le1 : q1' ≤ 1 := Real.exp_le_one_iff.2 (by
      have := sub_nonneg.2 (hu_mono k); nlinarith)
    have hq2'_le1 : q2' ≤ 1 := Real.exp_le_one_iff.2 (by
      have := sub_nonneg.2 (hu_mono k); nlinarith)
    have hq1_true : P {ω | I1 ω = true} = ENNReal.ofReal (1 - q1') := by
      have hc : {ω | I1 ω = true} = ({ω | I1 ω = false})ᶜ := by ext ω; cases I1 ω <;> simp
      have hm_f : MeasurableSet {ω | I1 ω = false} := hmI1 (measurableSet_singleton false)
      rw [hc, prob_compl_eq_one_sub hm_f, hq1_eq,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]
    have hq2_true : P {ω | I2 ω = true} = ENNReal.ofReal (1 - q2') := by
      have hc : {ω | I2 ω = true} = ({ω | I2 ω = false})ᶜ := by ext ω; cases I2 ω <;> simp
      have hm_f : MeasurableSet {ω | I2 ω = false} := hmI2 (measurableSet_singleton false)
      rw [hc, prob_compl_eq_one_sub hm_f, hq2_eq,
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]
    simp only [Fintype.sum_bool, hq1_eq, hq2_eq, hq1_true, hq2_true]
    have hnn1 : 0 ≤ q1' := (Real.exp_pos _).le
    have hnn2 : 0 ≤ q2' := (Real.exp_pos _).le
    have hnn1c : 0 ≤ 1 - q1' := sub_nonneg.2 hq1'_le1
    have hnn2c : 0 ≤ 1 - q2' := sub_nonneg.2 hq2'_le1
    have hwf : ∀ b1 b2, 0 ≤ 1 + (Real.exp η - 1) * pTbl b1 b2 := fun b1 b2 => by
      have := hpTbl_nn b1 b2; nlinarith
    rw [← ENNReal.ofReal_mul hnn1c, ← ENNReal.ofReal_mul (mul_nonneg hnn1c hnn2c),
      ← ENNReal.ofReal_mul hnn1c, ← ENNReal.ofReal_mul (mul_nonneg hnn1c hnn2),
      ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hnn1c hnn2c) (hwf true true))
        (mul_nonneg (mul_nonneg hnn1c hnn2) (hwf true false)),
      ← ENNReal.ofReal_mul hnn1, ← ENNReal.ofReal_mul (mul_nonneg hnn1 hnn2c),
      ← ENNReal.ofReal_mul hnn1, ← ENNReal.ofReal_mul (mul_nonneg hnn1 hnn2),
      ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hnn1 hnn2c) (hwf false true))
        (mul_nonneg (mul_nonneg hnn1 hnn2) (hwf false false)),
      ← ENNReal.ofReal_add
        (add_nonneg (mul_nonneg (mul_nonneg hnn1c hnn2c) (hwf true true))
          (mul_nonneg (mul_nonneg hnn1c hnn2) (hwf true false)))
        (add_nonneg (mul_nonneg (mul_nonneg hnn1 hnn2c) (hwf false true))
          (mul_nonneg (mul_nonneg hnn1 hnn2) (hwf false false)))]
    refine ENNReal.ofReal_le_ofReal ?_
    set q1 := Real.exp (-r₁ * stepHi)
    set q2 := Real.exp (-r₂ * stepHi)
    have hq1_ge : q1 ≤ q1' := Real.exp_le_exp.2 (by nlinarith [hu_step k])
    have hq2_ge : q2 ≤ q2' := Real.exp_le_exp.2 (by nlinarith [hu_step k])
    have hq1_nn : 0 ≤ q1 := (Real.exp_pos _).le
    have hq2_nn : 0 ≤ q2 := (Real.exp_pos _).le
    have hq1_le1 : q1 ≤ 1 := hq1_ge.trans hq1'_le1
    have hq2_le1 : q2 ≤ 1 := hq2_ge.trans hq2'_le1
    obtain ⟨hm01, hm10, hm12, hm21⟩ := expTailConv1_mono_cases ha₁ hap hle ht
    have hbilin :
        q1' * q2' * pTbl false false + (1 - q1') * q2' * pTbl true false
          + q1' * (1 - q2') * pTbl false true + (1 - q1') * (1 - q2') * pTbl true true
        ≤ revDiffEffProb r₁ a₁ r₂ a_pkt stepHi t_diff := by
      unfold revDiffEffProb; dsimp only [pTbl, q1, q2] at *
      have h1 : q1' * (q2' * Real.exp (-a_pkt * t_diff)
              + (1 - q2') * expTailConv1 a_pkt a_pkt t_diff)
          + (1 - q1') * (q2' * expTailConv1 a₁ a_pkt t_diff
              + (1 - q2') * expTailConv2 a₁ a_pkt t_diff)
          ≤ q1 * (q2' * Real.exp (-a_pkt * t_diff)
              + (1 - q2') * expTailConv1 a_pkt a_pkt t_diff)
            + (1 - q1) * (q2' * expTailConv1 a₁ a_pkt t_diff
              + (1 - q2') * expTailConv2 a₁ a_pkt t_diff) := by
        have hdiff : q2' * Real.exp (-a_pkt * t_diff)
              + (1 - q2') * expTailConv1 a_pkt a_pkt t_diff
            ≤ q2' * expTailConv1 a₁ a_pkt t_diff
              + (1 - q2') * expTailConv2 a₁ a_pkt t_diff := by nlinarith
        nlinarith
      have h2 : q1 * (q2' * Real.exp (-a_pkt * t_diff)
              + (1 - q2') * expTailConv1 a_pkt a_pkt t_diff)
          + (1 - q1) * (q2' * expTailConv1 a₁ a_pkt t_diff
              + (1 - q2') * expTailConv2 a₁ a_pkt t_diff)
          ≤ q1 * (q2 * Real.exp (-a_pkt * t_diff)
              + (1 - q2) * expTailConv1 a_pkt a_pkt t_diff)
            + (1 - q1) * (q2 * expTailConv1 a₁ a_pkt t_diff
              + (1 - q2) * expTailConv2 a₁ a_pkt t_diff) := by
        have ha : q2' * Real.exp (-a_pkt * t_diff) + (1 - q2') * expTailConv1 a_pkt a_pkt t_diff
            ≤ q2 * Real.exp (-a_pkt * t_diff) + (1 - q2) * expTailConv1 a_pkt a_pkt t_diff := by
          nlinarith
        have hb : q2' * expTailConv1 a₁ a_pkt t_diff + (1 - q2') * expTailConv2 a₁ a_pkt t_diff
            ≤ q2 * expTailConv1 a₁ a_pkt t_diff + (1 - q2) * expTailConv2 a₁ a_pkt t_diff := by
          nlinarith
        nlinarith [sub_nonneg.2 hq1_le1]
      linarith
    have hsum1 : q1' * q2' + (1 - q1') * q2' + q1' * (1 - q2') + (1 - q1') * (1 - q2') = 1 := by
      ring
    nlinarith [hbilin, hsum1]
  have hreass : ∑' g : (Fin (N + 1) → ℤ) × (Fin (N + 1) → ℤ),
      P {ω | G ω = g} * (∏ k : Fin N, ENNReal.ofReal (1 + (Real.exp η - 1)
          * pTbl (decide (g.1 k.castSucc < g.1 k.succ))
              (decide (g.2 k.castSucc < g.2 k.succ))))
      = ∫⁻ ω, ∏ k : Fin N, ENNReal.ofReal (1 + (Real.exp η - 1)
          * pTbl (decide (G₁ ω k.castSucc < G₁ ω k.succ))
              (decide (G₂ ω k.castSucc < G₂ ω k.succ))) ∂P := by
    have hdisj : Pairwise fun g₁ g₂ => Disjoint (G ⁻¹' {g₁}) (G ⁻¹' {g₂}) :=
      fun _ _ hne => Set.disjoint_left.2 fun _ h1 h2 => hne (h1.symm.trans h2)
    have huniv : (⋃ g, G ⁻¹' {g}) = Set.univ := by ext ω; simp
    symm
    rw [← setLIntegral_univ, ← huniv,
      lintegral_iUnion (fun g => hmG (measurableSet_singleton g)) hdisj]
    refine tsum_congr fun g => ?_
    rw [setLIntegral_congr_fun (hmG (measurableSet_singleton g))
        (g := fun _ => ∏ k : Fin N, ENNReal.ofReal (1 + (Real.exp η - 1)
          * pTbl (decide (g.1 k.castSucc < g.1 k.succ))
              (decide (g.2 k.castSucc < g.2 k.succ))))
        (fun ω (hω : G ω = g) => by
          have h1 : G₁ ω = g.1 := congrArg Prod.fst hω
          have h2 : G₂ ω = g.2 := congrArg Prod.snd hω
          rw [h1, h2]),
      setLIntegral_const, mul_comm]; rfl
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (η * ∑ k : Fin N, Y k ω)) ∂P
      = ∫⁻ ω, exprG (G ω) (L₁ ω, L₂ ω) ∂P := rfl
    _ = ∑' g, P {ω | G ω = g} * ∫⁻ ω, exprG g (L₁ ω, L₂ ω) ∂P := hdisint
    _ ≤ ∑' g, P {ω | G ω = g} * (∏ k : Fin N, ENNReal.ofReal (1 + (Real.exp η - 1)
          * pTbl (decide (g.1 k.castSucc < g.1 k.succ))
              (decide (g.2 k.castSucc < g.2 k.succ)))) := by
        refine tsum_le_tsum fun g => ?_
        by_cases hpos : P {ω | G ω = g} = 0
        · rw [hpos, zero_mul, zero_mul]
        · have hne : ({ω | G ω = g} : Set Ω).Nonempty := by
            by_contra hemp; rw [Set.not_nonempty_iff_eq_empty.1 hemp, measure_empty] at hpos
            exact hpos rfl
          obtain ⟨ω₀, hω₀⟩ := hne
          have hmg : Monotone g.1 ∧ Monotone g.2 := by rw [← hω₀]; exact hG_mono ω₀
          exact mul_le_mul_right (hinner g hmg.1 hmg.2) _
    _ = ∫⁻ ω, ∏ k : Fin N, ENNReal.ofReal (1 + (Real.exp η - 1)
          * pTbl (decide (G₁ ω k.castSucc < G₁ ω k.succ))
              (decide (G₂ ω k.castSucc < G₂ ω k.succ))) ∂P := hreass
    _ = ∫⁻ ω, ∏ k : Fin N, wInc k ω ∂P := lintegral_congr_ae hae_G
    _ = ∏ k : Fin N, ∫⁻ ω, wInc k ω ∂P := hprod_wInc
    _ ≤ ∏ _k : Fin N, ENNReal.ofReal (1 + (Real.exp η - 1)
          * revDiffEffProb r₁ a₁ r₂ a_pkt stepHi t_diff) :=
        Finset.prod_le_prod fun k _ => hbound_k k
    _ = ENNReal.ofReal ((1 + (Real.exp η - 1)
          * revDiffEffProb r₁ a₁ r₂ a_pkt stepHi t_diff) ^ N) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← ENNReal.ofReal_pow (by
            have := revDiffEffProb_nonneg hr₁ hr₂ ha₁ hap hle hs_nn ht; nlinarith)]

end RevDiffMgf

/-! ## Section 3 — Centered `MaskInvariant`-Threshold `ChosenMessage` Peeling -/

section CenteredChosenPeel

private theorem sum_measure_inter_partition₀ {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (E : Set Ω) (B : ι → Set Ω) (hBm : ∀ i, NullMeasurableSet (B i) P)
    (hBdisj : Pairwise fun i j => Disjoint (B i) (B j)) (hBuniv : (⋃ i, B i) = Set.univ) :
    ∑ i : ι, P (E ∩ B i) = P E := by
  classical
  have haux : ∀ s : Finset ι, ∑ i ∈ s, P (E ∩ B i) = P (E ∩ ⋃ i ∈ s, B i) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, ih]
      have hdisj : Disjoint (B a) (⋃ i ∈ s, B i) :=
        Set.disjoint_iUnion₂_right.2 fun i hi => hBdisj (fun h => ha (h ▸ hi))
      have hunion : E ∩ ⋃ i ∈ insert a s, B i = (E ∩ B a) ∪ (E ∩ ⋃ i ∈ s, B i) := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_insert, Set.mem_union]
        constructor
        · rintro ⟨hE, i, rfl | his, hBi⟩
          · exact Or.inl ⟨hE, hBi⟩
          · exact Or.inr ⟨hE, i, his, hBi⟩
        · rintro (⟨hE, hBa⟩ | ⟨hE, i, his, hBi⟩)
          · exact ⟨hE, a, Or.inl rfl, hBa⟩
          · exact ⟨hE, i, Or.inr his, hBi⟩
      rw [hunion]
      have hsplit := measure_inter_add_sdiff₀ ((E ∩ B a) ∪ (E ∩ ⋃ i ∈ s, B i)) (hBm a)
      have hL : ((E ∩ B a) ∪ (E ∩ ⋃ i ∈ s, B i)) ∩ B a = E ∩ B a := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion]
        constructor
        · rintro ⟨⟨hE, _⟩ | ⟨hE, _⟩, hBa⟩ <;> exact ⟨hE, hBa⟩
        · rintro ⟨hE, hBa⟩; exact ⟨Or.inl ⟨hE, hBa⟩, hBa⟩
      have hR : ((E ∩ B a) ∪ (E ∩ ⋃ i ∈ s, B i)) \ B a = E ∩ ⋃ i ∈ s, B i := by
        ext ω; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion]
        constructor
        · rintro ⟨⟨_, hBa⟩ | h2, hnBa⟩
          · exact absurd hBa hnBa
          · exact h2
        · rintro ⟨hE, i, hi, hBi⟩
          exact ⟨Or.inr ⟨hE, i, hi, hBi⟩, fun hBa =>
            Set.disjoint_left.1 hdisj hBa (Set.mem_iUnion₂.2 ⟨i, hi, hBi⟩)⟩
      rw [hL, hR] at hsplit; exact hsplit
  rw [haux Finset.univ]
  have : (⋃ i ∈ (Finset.univ : Finset ι), B i) = Set.univ := by simpa using hBuniv
  rw [this, Set.inter_univ]

open Classical in
/-- **Centered `MaskInvariant`-threshold `ChosenMessage` peeling
(`measure_chosen_binom_geom_centered_le`):**
extends `measure_chosen_binom_geom_maskInvariant_le` with a fourth disjoint `ChosenMessage` group
`z : Fin M_d → ChosenMessage q` whose per-message bad set depends on a `MaskInvariant` threshold
`thr k d` (`u.2 = true ∨ d_pkt_pos < u.1 ∨ max 0 (thr k d) ≤ u.1`). Partitioning by a finite
`L_bins` grid on `[0, t_max]` cancels `∏ k (1 + p_{b k} (exp (θ a_z) - 1))` against the centered
subtraction identically on every grid profile, yielding the exact same `chosenBinomGeomBound`! -/
theorem measure_chosen_binom_geom_centered_le {H : Type} {R : ℕ} [Finite H] [DecidableEq H]
    {m : Told H R} {f : Member m} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw H R} {T : Type} [LinearOrder T] [Countable T]
    {q : T → Draw H R → H × H → ℕ}
    (hD : Prior m f P D) (hq : ∀ t, KnownAt (q t) Set.univ) (hqm : ∀ t, Measurable (q t))
    (hmono : ∀ d, Monotone fun t => q t d)
    {n_f N M_d L_bins : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (hL_pos : 0 < L_bins)
    (xf : Fin n_f → ChosenMessage q) (Af : Fin n_f → Set (ℝ × Bool)) (pf : Fin n_f → ℝ)
    (hAf : ∀ r, MeasurableSet (Af r)) (hpf_nn : ∀ r, 0 ≤ pf r)
    (hpf : ∀ r, drawLaw f (xf r).link (Af r) ≤ ENNReal.ofReal (pf r))
    (x : ι → ChosenMessage q) (A : ι → Set (ℝ × Bool)) (p_x a_x : ι → ℝ)
    (hA : ∀ i, MeasurableSet (A i)) (hpx_nn : ∀ i, 0 ≤ p_x i) (hax_nn : ∀ i, 0 ≤ a_x i)
    (hpx : ∀ i, drawLaw f (x i).link (A i) ≤ ENNReal.ofReal (p_x i))
    (y : Fin N → ChosenMessage q) (B_y : Fin N → Set (ℝ × Bool)) (p_y a_y : ℝ)
    (hBy : ∀ k, MeasurableSet (B_y k)) (hpy_nn : 0 ≤ p_y) (hay_nn : 0 ≤ a_y)
    (hpy : ∀ k, drawLaw f (y k).link (B_y k) ≤ ENNReal.ofReal p_y)
    (z : Fin M_d → ChosenMessage q)
    (thr : Fin M_d → Draw H R → ℝ) (hthr_m : ∀ k, Measurable (thr k))
    (hthr_mask : ∀ k, MaskInvariantFun (thr k))
    {a_pkt d_pkt_pos p_base t_max a_z θ : ℝ}
    (ha_pkt : 0 < a_pkt) (hp_base : 0 ≤ p_base) (ht_max : 0 < t_max)
    (haz : 0 ≤ a_z) (hθ : 0 < θ)
    (hz_law : ∀ k (g : ℝ), 0 ≤ g →
      drawLaw f (z k).link {u : ℝ × Bool | u.2 = true ∨ d_pkt_pos < u.1 ∨ g ≤ u.1}
        ≤ ENNReal.ofReal (p_base + Real.exp (-a_pkt * g)))
    (hdis : ∀ u v : Fin n_f ⊕ (ι ⊕ Fin M_d) ⊕ Fin N, u ≠ v → ∀ t,
      Disjoint ((Sum.elim xf (Sum.elim (Sum.elim x z) y) u).isAt t)
        ((Sum.elim xf (Sum.elim (Sum.elim x z) y) v).isAt t))
    (C : Draw H R → ℕ) (hC_le : ∀ d, C d ≤ N)
    (hC_chain : ∀ d (k : Fin N), k.1 + 1 ≤ C d →
      ∀ j : Fin N, j.1 ≤ k.1 → d ∈ (y j).sentIn Set.univ (B_y j))
    {F : Set (Draw H R)} (hF : MaskInvariant F) (t_thr : ℝ) :
    let δ_g : ℝ := t_max / (L_bins : ℝ)
    let α_z : ℝ := (Real.exp (θ * a_z) - 1) / θ
    let badZ : Fin M_d → Draw H R → Prop := fun k d =>
      d ∈ (z k).sentIn Set.univ
        {u : ℝ × Bool | u.2 = true ∨ d_pkt_pos < u.1 ∨ max 0 (thr k d) ≤ u.1}
    P {ω | D ω ∈ F ∧ (∀ r : Fin n_f, D ω ∈ (xf r).sentIn Set.univ (Af r))
        ∧ t_thr + α_z * ∑ k : Fin M_d, (p_base + Real.exp (a_pkt * δ_g)
              * Real.exp (-a_pkt * min t_max (max 0 (thr k (D ω)))))
          ≤ (∑ i : ι, if D ω ∈ (x i).sentIn Set.univ (A i) then a_x i else 0)
            + (C (D ω) : ℝ) * a_y
            + ∑ k : Fin M_d, if badZ k (D ω) then a_z else 0}
      ≤ ENNReal.ofReal (chosenBinomGeomBound pf p_x a_x p_y a_y θ t_thr (N := N))
          * P {ω | D ω ∈ F} := by
  intro δ_g α_z badZ
  have hδ_pos : 0 < δ_g := div_pos ht_max (Nat.cast_pos.2 hL_pos)
  have hα_nn : 0 ≤ α_z := div_nonneg (sub_nonneg.2 (Real.one_le_exp (mul_nonneg hθ.le haz))) hθ.le
  let bin : Fin M_d → Draw H R → Fin (L_bins + 1) := fun k d =>
    ⟨min L_bins (Nat.floor (max 0 (thr k d) / δ_g)), Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
  have hbin_m : ∀ k, Measurable (bin k) := fun k => by
    have hfl : Measurable fun d : Draw H R => Nat.floor (max 0 (thr k d) / δ_g) :=
      Nat.measurable_floor.comp ((measurable_const.max (hthr_m k)).div_const δ_g)
    exact (measurable_from_top (f := fun n : ℕ =>
      (⟨min L_bins n, Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩ : Fin (L_bins + 1)))).comp hfl
  have hbin_mask : ∀ k, MaskInvariantFun (bin k) := fun k c d => by
    dsimp only [bin]; rw [hthr_mask k c d]
  have hbin_le_thr : ∀ k d, ((bin k d).1 : ℝ) * δ_g ≤ max 0 (thr k d) := fun k d => by
    dsimp only [bin]
    have h1 : ((min L_bins (Nat.floor (max 0 (thr k d) / δ_g)) : ℕ) : ℝ)
        ≤ (Nat.floor (max 0 (thr k d) / δ_g) : ℝ) := by
      exact_mod_cast Nat.min_le_right L_bins (Nat.floor (max 0 (thr k d) / δ_g))
    have h2 : (Nat.floor (max 0 (thr k d) / δ_g) : ℝ) ≤ max 0 (thr k d) / δ_g :=
      Nat.floor_le (div_nonneg (le_max_left _ _) hδ_pos.le)
    exact (le_div_iff₀ hδ_pos).1 (h1.trans h2)
  have hbin_ge_min : ∀ k d, min t_max (max 0 (thr k d)) - δ_g ≤ ((bin k d).1 : ℝ) * δ_g := by
    intro k d; dsimp only [bin]
    by_cases hcap : L_bins ≤ Nat.floor (max 0 (thr k d) / δ_g)
    · rw [min_eq_left hcap]
      have hmul : (L_bins : ℝ) * δ_g = t_max := by
        dsimp only [δ_g]; field_simp [(Nat.cast_pos (α := ℝ).2 hL_pos).ne']
      rw [hmul]; linarith [min_le_left t_max (max 0 (thr k d))]
    · push Not at hcap
      rw [min_eq_right hcap.le]
      have hfl := Nat.lt_floor_add_one (max 0 (thr k d) / δ_g)
      have h1 : max 0 (thr k d) < ((Nat.floor (max 0 (thr k d) / δ_g) : ℝ) + 1) * δ_g :=
        (div_lt_iff₀ hδ_pos).1 hfl
      linarith [min_le_right t_max (max 0 (thr k d))]
  let profOf : Draw H R → (Fin M_d → Fin (L_bins + 1)) := fun d k => bin k d
  have hm_prof : Measurable profOf := measurable_pi_iff.2 hbin_m
  let E_all : Set Ω := {ω | D ω ∈ F ∧ (∀ r : Fin n_f, D ω ∈ (xf r).sentIn Set.univ (Af r))
    ∧ t_thr + α_z * ∑ k : Fin M_d, (p_base + Real.exp (a_pkt * δ_g)
          * Real.exp (-a_pkt * min t_max (max 0 (thr k (D ω)))))
      ≤ (∑ i : ι, if D ω ∈ (x i).sentIn Set.univ (A i) then a_x i else 0)
        + (C (D ω) : ℝ) * a_y
        + ∑ k : Fin M_d, if badZ k (D ω) then a_z else 0}
  let B_prof : (Fin M_d → Fin (L_bins + 1)) → Set Ω := fun prof => {ω | profOf (D ω) = prof}
  have hBm : ∀ prof, NullMeasurableSet (B_prof prof) P := fun prof =>
    hD.aemeasurable.nullMeasurable (hm_prof (measurableSet_singleton prof))
  have hBdisj : Pairwise fun p₁ p₂ => Disjoint (B_prof p₁) (B_prof p₂) :=
    fun _ _ hne => Set.disjoint_left.2 fun _ h1 h2 => hne (h1.symm.trans h2)
  have hBuniv : (⋃ prof, B_prof prof) = Set.univ := by ext ω; simp [B_prof]
  have hslice : ∀ prof : Fin M_d → Fin (L_bins + 1),
      P (E_all ∩ B_prof prof)
        ≤ ENNReal.ofReal (chosenBinomGeomBound pf p_x a_x p_y a_y θ t_thr (N := N))
            * P ({ω | D ω ∈ F} ∩ B_prof prof) := by
    intro prof
    let F_p : Set (Draw H R) := F ∩ {d | profOf d = prof}
    have hFp_mask : MaskInvariant F_p :=
      ⟨hF.1.inter (hm_prof (measurableSet_singleton prof)), fun c d => by
        have hprof_c : profOf (maskDraw c d) = profOf d := funext fun k => hbin_mask k c d
        simp only [F_p, Set.mem_inter_iff, Set.mem_ofPred_eq, hprof_c, hF.2 c d]⟩
    let g_p : Fin M_d → ℝ := fun k => ((prof k).1 : ℝ) * δ_g
    let p_z : Fin M_d → ℝ := fun k => p_base + Real.exp (-a_pkt * g_p k)
    let A_z : Fin M_d → Set (ℝ × Bool) := fun k =>
      {u : ℝ × Bool | u.2 = true ∨ d_pkt_pos < u.1 ∨ g_p k ≤ u.1}
    have hAz_m : ∀ k, MeasurableSet (A_z k) := fun k => by
      have heq : A_z k = Prod.snd ⁻¹' {true} ∪ ({u : ℝ × Bool | d_pkt_pos < u.1}
          ∪ {u : ℝ × Bool | g_p k ≤ u.1}) := by ext u; simp [A_z]
      rw [heq]
      exact (measurable_snd (measurableSet_singleton true)).union
        ((measurableSet_lt measurable_const measurable_fst).union
          (measurableSet_le measurable_const measurable_fst))
    let x' : ι ⊕ Fin M_d → ChosenMessage q := Sum.elim x z
    let A' : ι ⊕ Fin M_d → Set (ℝ × Bool) := Sum.elim A A_z
    let p_x' : ι ⊕ Fin M_d → ℝ := Sum.elim p_x p_z
    let a_x' : ι ⊕ Fin M_d → ℝ := Sum.elim a_x (fun _ => a_z)
    let t_p : ℝ := t_thr + α_z * ∑ k : Fin M_d, p_z k
    have hsub : E_all ∩ B_prof prof
        ⊆ {ω | D ω ∈ F_p ∧ (∀ r : Fin n_f, D ω ∈ (xf r).sentIn Set.univ (Af r))
            ∧ t_p ≤ (∑ u : ι ⊕ Fin M_d, if D ω ∈ (x' u).sentIn Set.univ (A' u) then a_x' u else 0)
                + (C (D ω) : ℝ) * a_y} := by
      intro ω ⟨⟨hFω, hxf, hsum⟩, hprofω⟩
      refine ⟨⟨hFω, hprofω⟩, hxf, ?_⟩
      have hsum_split : (∑ u : ι ⊕ Fin M_d,
            if D ω ∈ (x' u).sentIn Set.univ (A' u) then a_x' u else 0)
          = (∑ i : ι, if D ω ∈ (x i).sentIn Set.univ (A i) then a_x i else 0)
            + ∑ k : Fin M_d, if D ω ∈ (z k).sentIn Set.univ (A_z k) then a_z else 0 :=
        Fintype.sum_sum_type _
      rw [hsum_split]
      have htp_le : t_p ≤ t_thr + α_z * ∑ k : Fin M_d, (p_base + Real.exp (a_pkt * δ_g)
          * Real.exp (-a_pkt * min t_max (max 0 (thr k (D ω))))) := by
        dsimp only [t_p]
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) hα_nn)
        have hpk : bin k (D ω) = prof k := congrFun hprofω k
        have hge := hbin_ge_min k (D ω)
        rw [hpk] at hge
        have hexp : Real.exp (-a_pkt * g_p k)
            ≤ Real.exp (a_pkt * δ_g) * Real.exp (-a_pkt * min t_max (max 0 (thr k (D ω)))) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 (by dsimp only [g_p]; nlinarith)
        linarith
      have hbad_le : ∑ k : Fin M_d, (if badZ k (D ω) then a_z else 0)
          ≤ ∑ k : Fin M_d, if D ω ∈ (z k).sentIn Set.univ (A_z k) then a_z else 0 := by
        refine Finset.sum_le_sum fun k _ => ?_
        by_cases hb : badZ k (D ω)
        · have hpk : bin k (D ω) = prof k := congrFun hprofω k
          have hle_t := hbin_le_thr k (D ω)
          rw [hpk] at hle_t
          have hmem : D ω ∈ (z k).sentIn Set.univ (A_z k) := by
            obtain ⟨t, ht, hsent, hu⟩ := hb
            refine ⟨t, ht, hsent, ?_⟩
            rcases hu with h1 | h2 | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (hle_t.trans h3))
          rw [ite_eq_left hb, ite_eq_left hmem]
        · rw [ite_eq_right hb]; split_ifs <;> linarith
      linarith
    have hpeel := measure_chosen_binom_geom_maskInvariant_le hD hq hqm hmono
      xf Af pf hAf hpf_nn hpf
      x' A' p_x' a_x' (fun u => by rcases u with i | k; exacts [hA i, hAz_m k])
      (fun u => by
        rcases u with i | k
        · exact hpx_nn i
        · dsimp only [p_x', p_z]; exact add_nonneg hp_base (Real.exp_pos _).le)
      (fun u => by rcases u with i | k; exacts [hax_nn i, haz])
      (fun u => by
        rcases u with i | k
        · exact hpx i
        · exact hz_law k (g_p k) (mul_nonneg (Nat.cast_nonneg _) hδ_pos.le))
      y B_y p_y a_y hBy hpy_nn hay_nn hpy hdis C hC_le hC_chain hFp_mask hθ.le t_p
    have hbound_le : chosenBinomGeomBound pf p_x' a_x' p_y a_y θ t_p (N := N)
        ≤ chosenBinomGeomBound pf p_x a_x p_y a_y θ t_thr (N := N) := by
      unfold chosenBinomGeomBound
      rw [Fintype.prod_sum_type]
      simp only [p_x', a_x', Sum.elim_inl, Sum.elim_inr, neg_mul]
      have hcancel : Real.exp (-(θ * t_p))
            * ∏ k : Fin M_d, (1 + p_z k * (Real.exp (θ * a_z) - 1))
          ≤ Real.exp (-(θ * t_thr)) := by
        have hprod_le : ∏ k : Fin M_d, (1 + p_z k * (Real.exp (θ * a_z) - 1))
            ≤ Real.exp (∑ k : Fin M_d, p_z k * (Real.exp (θ * a_z) - 1)) := by
          rw [Real.exp_sum]
          refine Finset.prod_le_prod₀ (fun k _ => by
            have he : 0 ≤ Real.exp (θ * a_z) - 1 :=
              sub_nonneg.2 (Real.one_le_exp (mul_nonneg hθ.le haz))
            have hpz : 0 ≤ p_z k := add_nonneg hp_base (Real.exp_pos _).le
            nlinarith) (fun k _ => by
              have := Real.add_one_le_exp (p_z k * (Real.exp (θ * a_z) - 1))
              linarith)
        have hexp_eq : Real.exp (-(θ * t_p))
              * Real.exp (∑ k : Fin M_d, p_z k * (Real.exp (θ * a_z) - 1))
            = Real.exp (-(θ * t_thr)) := by
          rw [← Real.exp_add]; congr 1
          rw [← Finset.sum_mul]
          dsimp only [t_p, α_z]
          field_simp [hθ.ne']; ring
        calc Real.exp (-(θ * t_p)) * ∏ k : Fin M_d, (1 + p_z k * (Real.exp (θ * a_z) - 1))
            ≤ Real.exp (-(θ * t_p))
                * Real.exp (∑ k : Fin M_d, p_z k * (Real.exp (θ * a_z) - 1)) :=
              mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le
          _ = Real.exp (-(θ * t_thr)) := hexp_eq
      have hfac_nn : 0 ≤ (∏ r : Fin n_f, pf r) * geomChainMgf p_y a_y θ N
          * ∏ i : ι, (1 + p_x i * (Real.exp (θ * a_x i) - 1)) := by
        have h1 : 0 ≤ ∏ r : Fin n_f, pf r := Finset.prod_nonneg fun r _ => hpf_nn r
        have h2 := geomChainMgf_nonneg hpy_nn hay_nn hθ.le N
        have h3 : 0 ≤ ∏ i : ι, (1 + p_x i * (Real.exp (θ * a_x i) - 1)) :=
          Finset.prod_nonneg fun i _ => by
            have := sub_nonneg.2 (Real.one_le_exp (mul_nonneg hθ.le (hax_nn i)))
            nlinarith [hpx_nn i]
        positivity
      calc Real.exp (-(θ * t_p)) * (∏ r : Fin n_f, pf r) * geomChainMgf p_y a_y θ N
            * ((∏ i : ι, (1 + p_x i * (Real.exp (θ * a_x i) - 1)))
                * ∏ k : Fin M_d, (1 + p_z k * (Real.exp (θ * a_z) - 1)))
          = ((∏ r : Fin n_f, pf r) * geomChainMgf p_y a_y θ N
              * ∏ i : ι, (1 + p_x i * (Real.exp (θ * a_x i) - 1)))
            * (Real.exp (-(θ * t_p))
                * ∏ k : Fin M_d, (1 + p_z k * (Real.exp (θ * a_z) - 1))) := by ring
        _ ≤ ((∏ r : Fin n_f, pf r) * geomChainMgf p_y a_y θ N
              * ∏ i : ι, (1 + p_x i * (Real.exp (θ * a_x i) - 1)))
            * Real.exp (-(θ * t_thr)) := mul_le_mul_of_nonneg_left hcancel hfac_nn
        _ = Real.exp (-(θ * t_thr)) * (∏ r : Fin n_f, pf r) * geomChainMgf p_y a_y θ N
            * ∏ i : ι, (1 + p_x i * (Real.exp (θ * a_x i) - 1)) := by ring
    have hFp_eq : {ω | D ω ∈ F_p} = {ω | D ω ∈ F} ∩ B_prof prof := rfl
    calc P (E_all ∩ B_prof prof)
        ≤ _ := measure_mono hsub
      _ ≤ ENNReal.ofReal (chosenBinomGeomBound pf p_x' a_x' p_y a_y θ t_p (N := N))
            * P {ω | D ω ∈ F_p} := hpeel
      _ ≤ ENNReal.ofReal (chosenBinomGeomBound pf p_x a_x p_y a_y θ t_thr (N := N))
            * P ({ω | D ω ∈ F} ∩ B_prof prof) := by
          rw [hFp_eq]; exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hbound_le) _
  calc P E_all = ∑ prof, P (E_all ∩ B_prof prof) :=
        (sum_measure_inter_partition₀ P E_all B_prof hBm hBdisj hBuniv).symm
    _ ≤ ∑ prof, ENNReal.ofReal (chosenBinomGeomBound pf p_x a_x p_y a_y θ t_thr (N := N))
          * P ({ω | D ω ∈ F} ∩ B_prof prof) := Finset.sum_le_sum fun prof _ => hslice prof
    _ = ENNReal.ofReal (chosenBinomGeomBound pf p_x a_x p_y a_y θ t_thr (N := N))
          * ∑ prof, P ({ω | D ω ∈ F} ∩ B_prof prof) := (Finset.mul_sum _ _ _).symm
    _ = ENNReal.ofReal (chosenBinomGeomBound pf p_x a_x p_y a_y θ t_thr (N := N))
          * P {ω | D ω ∈ F} := by
        rw [sum_measure_inter_partition₀ P {ω | D ω ∈ F} B_prof hBm hBdisj hBuniv]

end CenteredChosenPeel

end Unisono.Solutions.Adaptive
