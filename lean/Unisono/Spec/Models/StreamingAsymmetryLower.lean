/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.StreamingNull

/-!
# Peer-graph Bayes asymmetry lower bound in `StreamingWorld`

Every solution in `Compared m f lookahead c u` (star **or** arbitrary peer-to-peer
control/timing graph!) pays at least `interiorProb m f * bayesAsymRisk m f c`
in expected cost, in EVERY member `f : Member m` of `StreamingWorld` with all
fourteen disturbance processes active simultaneously (wandering multi-scale
clocks, report errors, device callback jitter, redrawn link jitter, link pauses,
burst outages, independent packet drops, and host scheduling pauses).

Proof outline:
1. Extract a single measurable null set `N_bad ⊆ Draw H R` (`exists_measurableNull_of_compared`)
   outside which `τ.cost = F`, `τ.WithinStep`, and `τ.WithinBudget`, and transport it
   onto the gauge fiber via `lintegral_gaugeFiber_le`.
2. On each good interior draw `d`, partition `shiftBox m f` measurably into the
   high-cost / stalled region `H_hi := {δ | B_stall ≤ F (d.gaugeShiftM ...)}`
   and its complement `Q`. Every `δ ∈ Q` outside `N_bad` is non-Zeno, so by
   `Solution.plays_shiftHosts` + `World.shiftHosts_shiftHosts` every `δ ∈ Q`
   produces the exact same playback `p`.
3. Cap per-frame `frameCost` at `10 * maxAsymFrameCost` (exact when
   `frameCost c a t ≤ 4 * C_max` and at least `C_max` otherwise), sum over
   captured frames (exact telescoping `capture(F(T)) - capture 0 ≥ T - capture 0`,
   losing **zero** `exp(±clockTolerance)` factor on `bayesAsymRiskAt`), pay for
   unplayed frames using `exists_time_paid_rates` along a `δ`-independent
   subsequence `T_k → ∞`, and apply reverse Fatou (`limsup_lintegral_le_of_bounded`).
4. Integrate over `P` using `lintegral_gaugeFiber_le` and independence of
   `offset` and `edgeSplits`.
-/

@[expose] public noncomputable section

namespace Unisono.Spec.StreamingWorld

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open GenerativeWorld (Orientation refOrientation pairOf refOrientation_pairOf)

variable {H : Type} {R : ℕ}

/-! ## Composition of `World.shiftHosts` -/

/-- Shifting hosts by `Δ₀` and then by `Δ - Δ₀` equals shifting directly by `Δ`. -/
theorem World.shiftHosts_shiftHosts (w : World H R) (Δ₀ Δ : H → ℝ)
    (hnet₀ : ∀ i j s q a, w.network.deliver i j s q = some a →
      s + Δ₀ i < w.network.reach i j s q + Δ₀ j)
    (hnet : ∀ i j s q a, w.network.deliver i j s q = some a →
      s + Δ i < w.network.reach i j s q + Δ j) :
    let hnet₁ : ∀ i j s q a, (w.shiftHosts Δ₀ hnet₀).network.deliver i j s q = some a →
        s + (Δ i - Δ₀ i) < (w.shiftHosts Δ₀ hnet₀).network.reach i j s q + (Δ j - Δ₀ j) := by
      intro i j s q a ha
      simp only [World.shiftHosts, Option.map_eq_some_iff] at ha ⊢
      obtain ⟨a₀, ha₀, rfl⟩ := ha
      have h1 := hnet i j (s - Δ₀ i) q a₀ ha₀
      linarith
    (w.shiftHosts Δ₀ hnet₀).shiftHosts (fun h => Δ h - Δ₀ h) hnet₁
      = w.shiftHosts Δ hnet := by
  intro hnet₁
  cases w
  dsimp only [World.shiftHosts]
  congr 1
  · funext h
    congr 1
    funext t
    congr 1
    ring
  · funext r
    congr 1
    · funext k; ring
    · funext b; ring
  · congr 1
    · funext i j t q
      rw [Option.map_map]
      have harg : t - (Δ i - Δ₀ i) - Δ₀ i = t - Δ i := by ring
      rw [harg]
      congr 1
      funext x
      simp only [Function.comp_apply]
      ring
    · funext i j t q
      have harg : t - (Δ i - Δ₀ i) - Δ₀ i = t - Δ i := by ring
      rw [harg]
      ring

/-! ## Deterministic bounds on `frameCost`, `shiftCost`, and `bayesAsymRiskAt` -/

section FrameBounds

variable [Fintype H] [DecidableEq H]

/-- Maximum round-trip time from the sender to any host. -/
def maxHostRtt (m : Told H R) (f : Member m) : ℝ :=
  Finset.univ.sup' ⟨m.sender, Finset.mem_univ _⟩ (fun h => f.roundTrip m.sender h)

omit [DecidableEq H] in
theorem le_maxHostRtt (m : Told H R) (f : Member m) (h : H) :
    f.roundTrip m.sender h ≤ maxHostRtt m f :=
  Finset.le_sup' (f := fun h => f.roundTrip m.sender h) (Finset.mem_univ h)

omit [DecidableEq H] in
theorem maxHostRtt_pos (m : Told H R) (f : Member m) : 0 < maxHostRtt m f :=
  lt_of_lt_of_le (f.roundTrip_pos m.sender m.sender) (le_maxHostRtt m f m.sender)

/-- Deterministic upper bound on `shiftCost c (η δ)` and `bayesAsymRiskAt m f c s`. -/
def maxAsymFrameCost (m : Told H R) (f : Member m) (c : Weights) : ℝ :=
  4 * ((c.sync : ℝ) + (c.tracking : ℝ)) * (maxHostRtt m f) ^ 2

omit [DecidableEq H] in
theorem maxAsymFrameCost_nonneg (m : Told H R) (f : Member m) (c : Weights) :
    0 ≤ maxAsymFrameCost m f c := by
  unfold maxAsymFrameCost
  have hs : (0 : ℝ) ≤ c.sync := c.sync.coe_nonneg
  have ht : (0 : ℝ) ≤ c.tracking := c.tracking.coe_nonneg
  positivity

omit [Fintype H] [DecidableEq H] in
/-- Quadratic triangle inequality for `frameCost`:
`frameCost c (a + η) t ≤ 2 * frameCost c a t + 2 * shiftCost c η`. -/
theorem frameCost_add_le (c : Weights) (hR : 0 < R) (a η : Fin R → ℝ) (t : ℝ) :
    frameCost c (fun r => a r + η r) t ≤ 2 * frameCost c a t + 2 * shiftCost c η := by
  have hs : (0 : ℝ) ≤ c.sync := c.sync.coe_nonneg
  have ht : (0 : ℝ) ≤ c.tracking := c.tracking.coe_nonneg
  have hvar_sub : 0 ≤ varFin (fun r => a r - η r) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg R)
  have hvar := varFin_add_add_varFin_sub a η
  have hvar_le : varFin (fun r => a r + η r) ≤ 2 * varFin a + 2 * varFin η := by linarith
  have hsq : (meanFin (fun r => a r + η r) - t) ^ 2
      ≤ 2 * (meanFin a - t) ^ 2 + 2 * meanFin η ^ 2 := by
    rw [meanFin_add]
    nlinarith [sq_nonneg ((meanFin a - t) - meanFin η)]
  unfold frameCost shiftCost
  rw [modal_sq_split hR η]
  nlinarith

omit [Fintype H] [DecidableEq H] in
theorem shiftCost_neg (c : Weights) (η : Fin R → ℝ) :
    shiftCost c (fun r => -η r) = shiftCost c η := by
  have hm : meanFin (fun r => -η r) = -meanFin η := by
    unfold meanFin
    rw [Finset.sum_neg_distrib, neg_div]
  have hv : varFin (fun r => -η r) = varFin η := by
    unfold varFin
    rw [hm]
    congr 1
    exact Finset.sum_congr rfl fun r _ => by ring
  unfold shiftCost
  rw [hv]
  congr 2
  congr 1
  exact Finset.sum_congr rfl fun r _ => by ring

theorem abs_extendDelta_le_maxHostRtt {m : Told H R} {f : Member m} {δ : NonSender m → ℝ}
    (hδ : δ ∈ shiftBox m f) (h : H) :
    |extendDelta m δ h| ≤ maxHostRtt m f := by
  by_cases hh : h = m.sender
  · rw [hh, extendDelta_sender, abs_zero]
    exact (maxHostRtt_pos m f).le
  · rw [extendDelta_of_ne m δ hh]
    have hlt := abs_lt.mpr (hδ ⟨h, hh⟩ trivial)
    exact hlt.le.trans (le_maxHostRtt m f h)

theorem abs_bayesShift_le_maxHostRtt {m : Told H R} {f : Member m} {s : Edge H → ℝ}
    (hs : ∀ z, s z ∈ Set.Ioo (0 : ℝ) 1) (hpos : 0 < fiberZ m f s) (hfin : fiberZ m f s < ⊤)
    (h : H) :
    |bayesShift m f s h| ≤ maxHostRtt m f := by
  have _ := isProbabilityMeasure_fiberMeasure hpos hfin
  have hint := integrable_extendDelta_fiber hs hpos hfin h
  have hae : ∀ᵐ δ ∂(fiberMeasure m f s), |extendDelta m δ h| ≤ maxHostRtt m f := by
    have hbox : ∀ᵐ δ ∂(fiberMeasure m f s), δ ∈ shiftBox m f := by
      rw [ae_iff]; exact fiberMeasure_compl_shiftBox hs
    filter_upwards [hbox] with δ hδ using abs_extendDelta_le_maxHostRtt hδ h
  calc |bayesShift m f s h|
      = |∫ δ, extendDelta m δ h ∂(fiberMeasure m f s)| := rfl
    _ ≤ ∫ δ, |extendDelta m δ h| ∂(fiberMeasure m f s) := abs_integral_le_integral_abs
    _ ≤ ∫ _, maxHostRtt m f ∂(fiberMeasure m f s) :=
        integral_mono_ae hint.abs (integrable_const _) hae
    _ = maxHostRtt m f := by rw [integral_const, probReal_univ, one_smul]

theorem shiftCost_le_maxAsymFrameCost {m : Told H R} {f : Member m} {s : Edge H → ℝ}
    (hs : ∀ z, s z ∈ Set.Ioo (0 : ℝ) 1) (hpos : 0 < fiberZ m f s) (hfin : fiberZ m f s < ⊤)
    (c : Weights) (hR : 0 < R) {δ : NonSender m → ℝ} (hδ : δ ∈ shiftBox m f) :
    shiftCost c (fun r => extendDelta m δ (m.host r) - bayesShift m f s (m.host r))
      ≤ maxAsymFrameCost m f c := by
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  let η : Fin R → ℝ := fun r => extendDelta m δ (m.host r) - bayesShift m f s (m.host r)
  have hη : ∀ r, |η r| ≤ 2 * maxHostRtt m f := fun r => by
    have h1 := abs_extendDelta_le_maxHostRtt hδ (m.host r)
    have h2 := abs_bayesShift_le_maxHostRtt hs hpos hfin (m.host r)
    calc |η r| ≤ |extendDelta m δ (m.host r)| + |bayesShift m f s (m.host r)| := abs_sub _ _
      _ ≤ maxHostRtt m f + maxHostRtt m f := add_le_add h1 h2
      _ = 2 * maxHostRtt m f := by ring
  have hsq : ∀ r, η r ^ 2 ≤ 4 * (maxHostRtt m f) ^ 2 := fun r => by
    have h1 := hη r
    have h2 : |η r| ^ 2 ≤ (2 * maxHostRtt m f) ^ 2 := by
      nlinarith [abs_nonneg (η r), (maxHostRtt_pos m f).le]
    rw [sq_abs] at h2
    linarith
  have hmsq : (∑ r : Fin R, η r ^ 2) / (R : ℝ) ≤ 4 * (maxHostRtt m f) ^ 2 := by
    rw [div_le_iff₀ hRpos]
    calc ∑ r : Fin R, η r ^ 2
        ≤ ∑ _ : Fin R, 4 * (maxHostRtt m f) ^ 2 := Finset.sum_le_sum fun r _ => hsq r
      _ = (R : ℝ) * (4 * (maxHostRtt m f) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = 4 * (maxHostRtt m f) ^ 2 * (R : ℝ) := mul_comm _ _
  have hvar : varFin η ≤ 4 * (maxHostRtt m f) ^ 2 := by
    have hsp := modal_sq_split hR η
    nlinarith [sq_nonneg (meanFin η)]
  unfold shiftCost maxAsymFrameCost
  have hcs : (0 : ℝ) ≤ c.sync := c.sync.coe_nonneg
  have hct : (0 : ℝ) ≤ c.tracking := c.tracking.coe_nonneg
  nlinarith

theorem bayesAsymRiskAt_nonneg (m : Told H R) (f : Member m) (c : Weights) (s : Edge H → ℝ) :
    0 ≤ bayesAsymRiskAt m f c s :=
  integral_nonneg fun _ => shiftCost_nonneg c _

omit [Fintype H] in
private theorem measurable_shiftCost_fiber (m : Told H R) (c : Weights) (b : Fin R → ℝ) :
    Measurable fun δ : NonSender m → ℝ =>
      shiftCost c fun r => extendDelta m δ (m.host r) - b r := by
  unfold shiftCost varFin meanFin
  refine (measurable_const.mul ((Finset.measurable_sum _ fun r _ =>
    ((((measurable_extendDelta m _).sub measurable_const).sub
      ((Finset.measurable_sum _ fun r' _ =>
        (measurable_extendDelta m _).sub measurable_const).div_const _)).pow_const 2)).div_const _)).add
    (measurable_const.mul ((Finset.measurable_sum _ fun r _ =>
      ((measurable_extendDelta m _).sub measurable_const).pow_const 2).div_const _))

omit [Fintype H] in
private theorem measurable_frameCost_fiber (m : Told H R) (c : Weights) (ℓ : Fin R → ℝ) (t : ℝ) :
    Measurable fun δ : NonSender m → ℝ =>
      frameCost c (fun r => ℓ r + extendDelta m δ (m.host r)) t := by
  unfold frameCost varFin meanFin
  refine (measurable_const.mul ((Finset.measurable_sum _ fun r _ =>
    (((measurable_const.add (measurable_extendDelta m _)).sub
      ((Finset.measurable_sum _ fun r' _ =>
        measurable_const.add (measurable_extendDelta m _)).div_const _)).pow_const 2)).div_const _)).add
    (measurable_const.mul ((((Finset.measurable_sum _ fun r _ =>
      measurable_const.add (measurable_extendDelta m _)).div_const _).sub measurable_const).pow_const 2))

theorem bayesAsymRiskAt_le_maxAsymFrameCost {m : Told H R} {f : Member m} {s : Edge H → ℝ}
    (hs : ∀ z, s z ∈ Set.Ioo (0 : ℝ) 1) (hpos : 0 < fiberZ m f s) (hfin : fiberZ m f s < ⊤)
    (c : Weights) (hR : 0 < R) :
    bayesAsymRiskAt m f c s ≤ maxAsymFrameCost m f c := by
  have _ := isProbabilityMeasure_fiberMeasure hpos hfin
  have hae : ∀ᵐ δ ∂(fiberMeasure m f s),
      shiftCost c (fun r => extendDelta m δ (m.host r) - bayesShift m f s (m.host r))
        ≤ maxAsymFrameCost m f c := by
    have hbox : ∀ᵐ δ ∂(fiberMeasure m f s), δ ∈ shiftBox m f := by
      rw [ae_iff]; exact fiberMeasure_compl_shiftBox hs
    filter_upwards [hbox] with δ hδ using shiftCost_le_maxAsymFrameCost hs hpos hfin c hR hδ
  have hint : Integrable (fun δ =>
      shiftCost c (fun r => extendDelta m δ (m.host r) - bayesShift m f s (m.host r)))
      (fiberMeasure m f s) := by
    refine Integrable.of_bound
      (measurable_shiftCost_fiber m c (fun r => bayesShift m f s (m.host r))).aestronglyMeasurable
      (maxAsymFrameCost m f c) ?_
    filter_upwards [hae] with δ hδ
    rw [Real.norm_of_nonneg (shiftCost_nonneg c _)]
    exact hδ
  calc bayesAsymRiskAt m f c s
      ≤ ∫ _, maxAsymFrameCost m f c ∂(fiberMeasure m f s) :=
        integral_mono_ae hint (integrable_const _) hae
    _ = maxAsymFrameCost m f c := by rw [integral_const, probReal_univ, one_smul]

/-! ## Measurability of `bayesAsymRiskAt` on `splitPrior` -/

private def bayesShiftM (m : Told H R) (f : Member m) (s : Edge H → ℝ) (h : H) : ℝ :=
  ((fiberZ m f s)⁻¹ * ∫⁻ δ, fiberWeight m f s δ
      * ENNReal.ofReal (max (extendDelta m δ h) 0) ∂volume).toReal
    - ((fiberZ m f s)⁻¹ * ∫⁻ δ, fiberWeight m f s δ
        * ENNReal.ofReal (max (-extendDelta m δ h) 0) ∂volume).toReal

private theorem measurable_bayesShiftM (m : Told H R) (f : Member m) (h : H) :
    Measurable fun s : Edge H → ℝ => bayesShiftM m f s h := by
  have hpos : Measurable fun p : (Edge H → ℝ) × (NonSender m → ℝ) =>
      fiberWeight m f p.1 p.2 * ENNReal.ofReal (max (extendDelta m p.2 h) 0) :=
    (measurable_fiberWeight m f).mul
      ((((measurable_extendDelta m h).comp measurable_snd).max measurable_const).ennreal_ofReal)
  have hneg : Measurable fun p : (Edge H → ℝ) × (NonSender m → ℝ) =>
      fiberWeight m f p.1 p.2 * ENNReal.ofReal (max (-extendDelta m p.2 h) 0) :=
    (measurable_fiberWeight m f).mul
      (((measurable_neg.comp ((measurable_extendDelta m h).comp measurable_snd)).max
        measurable_const).ennreal_ofReal)
  have h1 : Measurable fun s =>
      ((fiberZ m f s)⁻¹ * ∫⁻ δ, fiberWeight m f s δ
        * ENNReal.ofReal (max (extendDelta m δ h) 0) ∂volume).toReal :=
    ((measurable_fiberZ m f).inv.mul hpos.lintegral_prod_right').ennreal_toReal
  have h2 : Measurable fun s =>
      ((fiberZ m f s)⁻¹ * ∫⁻ δ, fiberWeight m f s δ
        * ENNReal.ofReal (max (-extendDelta m δ h) 0) ∂volume).toReal :=
    ((measurable_fiberZ m f).inv.mul hneg.lintegral_prod_right').ennreal_toReal
  exact h1.sub h2

private theorem bayesShiftM_eq {m : Told H R} {f : Member m} {s : Edge H → ℝ}
    (hs : ∀ z, s z ∈ Set.Ioo (0 : ℝ) 1) (hpos : 0 < fiberZ m f s) (hfin : fiberZ m f s < ⊤)
    (h : H) :
    bayesShiftM m f s h = bayesShift m f s h := by
  have _ := isProbabilityMeasure_fiberMeasure hpos hfin
  let μ := fiberMeasure m f s
  have hint := integrable_extendDelta_fiber hs hpos hfin h
  have hp_int : Integrable (fun δ => max (extendDelta m δ h) 0) μ :=
    hint.sup (integrable_const 0)
  have hn_int : Integrable (fun δ => max (-extendDelta m δ h) 0) μ :=
    hint.neg.sup (integrable_const 0)
  have hfw_m : Measurable (fiberWeight m f s) :=
    (measurable_fiberWeight m f).comp ((measurable_const (a := s)).prodMk measurable_id)
  have hsplit : (fun δ => extendDelta m δ h)
      = fun δ => max (extendDelta m δ h) 0 - max (-extendDelta m δ h) 0 := by
    funext δ
    rcases le_total (extendDelta m δ h) 0 with hle | hge
    · rw [max_eq_right hle, max_eq_left (by linarith)]; ring
    · rw [max_eq_left hge, max_eq_right (by linarith)]; ring
  have hlint_eq : ∀ (g : (NonSender m → ℝ) → ℝ), Measurable g → (∀ δ, 0 ≤ g δ) →
      Integrable g μ →
      ∫ δ, g δ ∂μ = ((fiberZ m f s)⁻¹ * ∫⁻ δ, fiberWeight m f s δ * ENNReal.ofReal (g δ) ∂volume).toReal := by
    intro g hg hgnn hgint
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hgnn) hg.aestronglyMeasurable]
    congr 1
    simp only [μ, fiberMeasure, lintegral_smul_measure, smul_eq_mul]
    congr 1
    exact lintegral_withDensity_eq_lintegral_mul volume hfw_m hg.ennreal_ofReal
  have hp_eq := hlint_eq (fun δ => max (extendDelta m δ h) 0)
    ((measurable_extendDelta m h).max measurable_const) (fun _ => le_max_right _ _) hp_int
  have hn_eq := hlint_eq (fun δ => max (-extendDelta m δ h) 0)
    ((measurable_neg.comp (measurable_extendDelta m h)).max measurable_const)
    (fun _ => le_max_right _ _) hn_int
  unfold bayesShift bayesShiftM
  change _ = ∫ δ, extendDelta m δ h ∂μ
  rw [hsplit, integral_sub hp_int hn_int, hp_eq, hn_eq]

private def bayesAsymRiskM (m : Told H R) (f : Member m) (c : Weights) (s : Edge H → ℝ) : ℝ≥0∞ :=
  (fiberZ m f s)⁻¹ * ∫⁻ δ, fiberWeight m f s δ
    * ENNReal.ofReal (shiftCost c fun r => extendDelta m δ (m.host r) - bayesShiftM m f s (m.host r))
    ∂volume

private theorem measurable_bayesAsymRiskM (m : Told H R) (f : Member m) (c : Weights) :
    Measurable (bayesAsymRiskM m f c) := by
  have hη : ∀ r : Fin R, Measurable fun p : (Edge H → ℝ) × (NonSender m → ℝ) =>
      extendDelta m p.2 (m.host r) - bayesShiftM m f p.1 (m.host r) := fun r =>
    ((measurable_extendDelta m (m.host r)).comp measurable_snd).sub
      ((measurable_bayesShiftM m f (m.host r)).comp measurable_fst)
  have hsc : Measurable fun p : (Edge H → ℝ) × (NonSender m → ℝ) =>
      shiftCost c fun r => extendDelta m p.2 (m.host r) - bayesShiftM m f p.1 (m.host r) := by
    unfold shiftCost varFin meanFin
    refine (measurable_const.mul ((Finset.measurable_sum _ fun r _ =>
      (((hη r).sub ((Finset.measurable_sum _ fun r' _ => hη r').div_const _)).pow_const 2)).div_const _)).add
      (measurable_const.mul ((Finset.measurable_sum _ fun r _ => (hη r).pow_const 2).div_const _))
  have hbody : Measurable fun p : (Edge H → ℝ) × (NonSender m → ℝ) =>
      fiberWeight m f p.1 p.2
        * ENNReal.ofReal (shiftCost c fun r => extendDelta m p.2 (m.host r) - bayesShiftM m f p.1 (m.host r)) :=
    (measurable_fiberWeight m f).mul hsc.ennreal_ofReal
  exact (measurable_fiberZ m f).inv.mul hbody.lintegral_prod_right'

theorem aemeasurable_bayesAsymRiskAt (m : Told H R) (f : Member m) (c : Weights) (hR : 0 < R) :
    AEMeasurable (fun s => ENNReal.ofReal (bayesAsymRiskAt m f c s)) (splitPrior m) := by
  refine (measurable_bayesAsymRiskM m f c).aemeasurable.congr ?_
  filter_upwards [ae_fiberZ_pos_lt_top m f] with s ⟨hs, hpos, hfin⟩
  have _ := isProbabilityMeasure_fiberMeasure hpos hfin
  have hfw_m : Measurable (fiberWeight m f s) :=
    (measurable_fiberWeight m f).comp ((measurable_const (a := s)).prodMk measurable_id)
  have hshift_eq : (fun δ => shiftCost c fun r => extendDelta m δ (m.host r) - bayesShiftM m f s (m.host r))
      = fun δ => shiftCost c fun r => extendDelta m δ (m.host r) - bayesShift m f s (m.host r) := by
    funext δ; congr 1; funext r; rw [bayesShiftM_eq hs hpos hfin]
  have hmeas_sc := measurable_shiftCost_fiber m c (fun r => bayesShift m f s (m.host r))
  have hint_sc : Integrable (fun δ =>
      shiftCost c fun r => extendDelta m δ (m.host r) - bayesShift m f s (m.host r))
      (fiberMeasure m f s) := by
    refine Integrable.of_bound hmeas_sc.aestronglyMeasurable (maxAsymFrameCost m f c) ?_
    have hbox : ∀ᵐ δ ∂(fiberMeasure m f s), δ ∈ shiftBox m f := by
      rw [ae_iff]; exact fiberMeasure_compl_shiftBox hs
    filter_upwards [hbox] with δ hδ
    rw [Real.norm_of_nonneg (shiftCost_nonneg c _)]
    exact shiftCost_le_maxAsymFrameCost hs hpos hfin c hR hδ
  unfold bayesAsymRiskM bayesAsymRiskAt
  simp_rw [bayesShiftM_eq hs hpos hfin]
  rw [ofReal_integral_eq_lintegral_ofReal hint_sc (Eventually.of_forall fun _ => shiftCost_nonneg c _)]
  simp only [fiberMeasure, lintegral_smul_measure, smul_eq_mul]
  congr 1
  exact (lintegral_withDensity_eq_lintegral_mul volume hfw_m hmeas_sc.ennreal_ofReal).symm

/-! ## Capped per-frame fiber integral inequality -/

/-- **Capped frame-cost lower bound on a large subset `Q ⊆ shiftBox m f`:**
capping `frameCost` at `10 * maxAsymFrameCost m f c` preserves the exact
Pythagorean Bayes asymmetry floor `bayesAsymRiskAt m f c s - 2α * C_max`
whenever `α = μ(shiftBox \ Q) < 1 / 2`. -/
theorem fiber_frame_capped_integral_ge {m : Told H R} {f : Member m} {s : Edge H → ℝ}
    (hs : ∀ z, s z ∈ Set.Ioo (0 : ℝ) 1) (hpos : 0 < fiberZ m f s) (hfin : fiberZ m f s < ⊤)
    (c : Weights) (hR : 0 < R) {Q : Set (NonSender m → ℝ)} (hQm : MeasurableSet Q)
    (hQsub : Q ⊆ shiftBox m f)
    (hα_lt : (fiberMeasure m f s (shiftBox m f \ Q)).toReal < 1 / 2)
    (ℓ : Fin R → ℝ) (t : ℝ) :
    ENNReal.ofReal (bayesAsymRiskAt m f c s
        - 2 * (fiberMeasure m f s (shiftBox m f \ Q)).toReal * maxAsymFrameCost m f c)
      ≤ ∫⁻ δ in Q, min (ENNReal.ofReal (10 * maxAsymFrameCost m f c))
          (ENNReal.ofReal (frameCost c (fun r => ℓ r + extendDelta m δ (m.host r)) t))
          ∂(fiberMeasure m f s) := by
  have _ := isProbabilityMeasure_fiberMeasure hpos hfin
  let μ := fiberMeasure m f s
  set C_max := maxAsymFrameCost m f c
  have hC0 : 0 ≤ C_max := maxAsymFrameCost_nonneg m f c
  let H_hi : Set (NonSender m → ℝ) := shiftBox m f \ Q
  have hHm : MeasurableSet H_hi := (measurableSet_shiftBox m f).diff hQm
  set α := (μ H_hi).toReal
  have hα0 : 0 ≤ α := ENNReal.toReal_nonneg
  have hbox_meas : μ (shiftBox m f) = 1 := by
    have h1 := measure_add_measure_compl (μ := μ) (measurableSet_shiftBox m f)
    rw [fiberMeasure_compl_shiftBox hs, add_zero, measure_univ] at h1
    exact h1
  have hQH_union : Q ∪ H_hi = shiftBox m f := Set.union_sdiff_cancel hQsub
  have hQH_disj : Disjoint Q H_hi := disjoint_sdiff_self_right
  have hμQ_add : μ Q + μ H_hi = 1 := by
    rw [← measure_union hQH_disj hHm, hQH_union, hbox_meas]
  have hμQ_real : (μ Q).toReal = 1 - α := by
    have h1 := congrArg ENNReal.toReal hμQ_add
    rw [ENNReal.toReal_add (measure_ne_top μ Q) (measure_ne_top μ H_hi),
      ENNReal.toReal_one] at h1
    linarith
  let a : Fin R → ℝ := fun r => ℓ r + bayesShift m f s (m.host r)
  let η : (NonSender m → ℝ) → Fin R → ℝ :=
    fun δ r => extendDelta m δ (m.host r) - bayesShift m f s (m.host r)
  have hsplit_a : ∀ δ, (fun r => ℓ r + extendDelta m δ (m.host r)) = fun r => a r + η δ r :=
    fun δ => funext fun r => by simp only [a, η]; ring
  by_cases hbig : frameCost c a t ≤ 4 * C_max
  · have hfc_le : ∀ δ ∈ shiftBox m f,
        frameCost c (fun r => ℓ r + extendDelta m δ (m.host r)) t
          ≤ 2 * frameCost c a t + 2 * C_max := fun δ hδ => by
      rw [hsplit_a δ]
      exact (frameCost_add_le c hR a (η δ) t).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (shiftCost_le_maxAsymFrameCost hs hpos hfin c hR hδ) zero_le_two))
    have hfc_cap : ∀ δ ∈ Q,
        min (ENNReal.ofReal (10 * C_max))
            (ENNReal.ofReal (frameCost c (fun r => ℓ r + extendDelta m δ (m.host r)) t))
          = ENNReal.ofReal (frameCost c (fun r => ℓ r + extendDelta m δ (m.host r)) t) := fun δ hδ => by
      refine min_eq_right (ENNReal.ofReal_le_ofReal ?_)
      have h1 := hfc_le δ (hQsub hδ)
      linarith
    have hfc_int : Integrable (fun δ => frameCost c (fun r => ℓ r + extendDelta m δ (m.host r)) t) μ := by
      refine Integrable.of_bound
        (measurable_frameCost_fiber m c ℓ t).aestronglyMeasurable (2 * frameCost c a t + 2 * C_max) ?_
      have hbox : ∀ᵐ δ ∂μ, δ ∈ shiftBox m f := by
        rw [ae_iff]; exact fiberMeasure_compl_shiftBox hs
      filter_upwards [hbox] with δ hδ
      rw [Real.norm_of_nonneg (frameCost_nonneg c _ t)]
      exact hfc_le δ hδ
    have hfull := integral_frameCost_gaugeShift hs hpos hfin c hR ℓ t
    have hpart : ∫ δ in Q, frameCost c (fun r => ℓ r + extendDelta m δ (m.host r)) t ∂μ
        + ∫ δ in H_hi, frameCost c (fun r => ℓ r + extendDelta m δ (m.host r)) t ∂μ
        = ∫ δ, frameCost c (fun r => ℓ r + extendDelta m δ (m.host r)) t ∂μ := by
      rw [← setIntegral_union hQH_disj hHm hfc_int.integrableOn hfc_int.integrableOn, hQH_union]
      exact (setIntegral_congr_set (ae_eq_univ.mpr (fiberMeasure_compl_shiftBox hs))).trans
        setIntegral_univ
    have hH_ub : ∫ δ in H_hi, frameCost c (fun r => ℓ r + extendDelta m δ (m.host r)) t ∂μ
        ≤ α * (2 * frameCost c a t + 2 * C_max) := by
      have h1 : ∫ δ in H_hi, frameCost c (fun r => ℓ r + extendDelta m δ (m.host r)) t ∂μ
          ≤ ∫ _ in H_hi, (2 * frameCost c a t + 2 * C_max) ∂μ := by
        refine setIntegral_mono_on hfc_int.integrableOn (integrable_const _).integrableOn hHm
          fun δ hδ => hfc_le δ hδ.1
      rw [setIntegral_const, smul_eq_mul, Measure.real] at h1
      exact h1
    have hQ_ge : bayesAsymRiskAt m f c s - 2 * α * C_max
        ≤ ∫ δ in Q, frameCost c (fun r => ℓ r + extendDelta m δ (m.host r)) t ∂μ := by
      have hfc_nn : 0 ≤ frameCost c a t := frameCost_nonneg c a t
      have h12 : 0 ≤ (1 - 2 * α) * frameCost c a t := mul_nonneg (by linarith) hfc_nn
      have : ∫ δ, frameCost c (fun r => ℓ r + extendDelta m δ (m.host r)) t ∂μ
          = bayesAsymRiskAt m f c s + frameCost c a t := hfull
      linarith
    rw [setLIntegral_congr_fun hQm hfc_cap]
    rw [← ofReal_integral_eq_lintegral_ofReal hfc_int.integrableOn
      (Eventually.of_forall fun _ => frameCost_nonneg c _ t)]
    exact ENNReal.ofReal_le_ofReal hQ_ge
  · have hgt : 4 * C_max < frameCost c a t := not_le.mp hbig
    have hpt : ∀ δ ∈ Q, ENNReal.ofReal C_max
        ≤ min (ENNReal.ofReal (10 * C_max))
            (ENNReal.ofReal (frameCost c (fun r => ℓ r + extendDelta m δ (m.host r)) t)) := by
      intro δ hδ
      refine le_min (ENNReal.ofReal_le_ofReal (by linarith)) (ENNReal.ofReal_le_ofReal ?_)
      have hrev : a = fun r => (a r + η δ r) + (-η δ r) := funext fun r => by ring
      have htri : frameCost c a t
          ≤ 2 * frameCost c (fun r => a r + η δ r) t + 2 * shiftCost c (fun r => -η δ r) := by
        conv_lhs => rw [hrev]
        exact frameCost_add_le c hR (fun r => a r + η δ r) (fun r => -η δ r) t
      rw [shiftCost_neg, ← hsplit_a δ] at htri
      have hsc := shiftCost_le_maxAsymFrameCost hs hpos hfin c hR (hQsub hδ)
      linarith
    have hle_Q : ENNReal.ofReal C_max * μ Q
        ≤ ∫⁻ δ in Q, min (ENNReal.ofReal (10 * C_max))
            (ENNReal.ofReal (frameCost c (fun r => ℓ r + extendDelta m δ (m.host r)) t)) ∂μ := by
      calc ENNReal.ofReal C_max * μ Q
          = ∫⁻ _ in Q, ENNReal.ofReal C_max ∂μ := by rw [setLIntegral_const]
        _ ≤ _ := setLIntegral_mono_ae' hQm (Eventually.of_forall hpt)
    have hbar := bayesAsymRiskAt_le_maxAsymFrameCost hs hpos hfin c hR
    have hmul_eq : ENNReal.ofReal C_max * μ Q = ENNReal.ofReal ((1 - α) * C_max) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ Q), hμQ_real,
        ← ENNReal.ofReal_mul hC0, mul_comm]
    rw [hmul_eq] at hle_Q
    refine (ENNReal.ofReal_le_ofReal ?_).trans hle_Q
    nlinarith

/-! ## Reverse-Fatou helper for the bounded-missed-rate branch -/

private def frameCapDef (m : Told H R) (f : Member m) (c : Weights)
    (w : World H R) (d : Draw H R) (p : Fin R → ℕ → Option ℝ)
    (δ : NonSender m → ℝ) (n : ℕ) : ℝ≥0∞ := by
  classical
  exact if ∀ r, PlaysFrame (p r) n then
    min (ENNReal.ofReal (10 * maxAsymFrameCost m f c))
      (ENNReal.ofReal (frameCost c
        (fun r => ((w.playTime p r n).getD 0 - d.captureAt f n) + extendDelta m δ (m.host r))
        m.targetLatency))
  else 0

private theorem measurable_frameCapDef (m : Told H R) (f : Member m) (c : Weights)
    (w : World H R) (d : Draw H R) (p : Fin R → ℕ → Option ℝ) (n : ℕ) :
    Measurable fun δ : NonSender m → ℝ => frameCapDef m f c w d p δ n := by
  classical
  unfold frameCapDef
  by_cases hall : ∀ r, PlaysFrame (p r) n
  · simp only [ite_eq_left hall]
    exact measurable_const.min
      ((measurable_frameCost_fiber m c
        (fun r => (w.playTime p r n).getD 0 - d.captureAt f n) m.targetLatency).ennreal_ofReal)
  · simp only [ite_eq_right hall]
    exact measurable_const

private theorem fiber_asym_case2b {m : Told H R} {f : Member m}
    {c : Weights} {d : Draw H R} (hr : d.Regular f)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    (hR : 0 < R)
    (hZpos : 0 < fiberZ m f d.edgeSplits) (hZfin : fiberZ m f d.edgeSplits < ⊤)
    {Q : Set (NonSender m → ℝ)} (hQm : MeasurableSet Q) (hQsub : Q ⊆ shiftBox m f)
    {p : Fin R → ℕ → Option ℝ}
    {F_cost : (NonSender m → ℝ) → ℝ≥0∞}
    (hα_lt : (fiberMeasure m f d.edgeSplits (shiftBox m f \ Q)).toReal < 1 / 2)
    (hbar_gt : 2 * (fiberMeasure m f d.edgeSplits (shiftBox m f \ Q)).toReal * maxAsymFrameCost m f c
        < bayesAsymRiskAt m f c d.edgeSplits)
    {T : ℕ → ℝ} (hT_pos : ∀ k, 0 < T k) (hT_tendsto : Tendsto T atTop atTop)
    (hT_cap : ∀ k, 2 * |d.captureAt f 0| + 2 / (m.rate * Real.exp (-m.clockTolerance)) ≤ T k)
    (hT_paid : ∀ k,
      (maxAsymFrameCost m f c / (m.rate * Real.exp (-m.clockTolerance)))
          * ∑ r : Fin R, (neverPlayed (p r) (Nat.find (hr.capture_unbounded (T k))) : ℝ)
        - ((1 / 2) * ((c.missed : ℝ) / (R : ℝ)))
          * ∑ r : Fin R, (missedBefore (p r) (Nat.find (hr.out_unbounded r (T k - maxHostRtt m f))) : ℝ)
        ≤ (1 / ((k : ℝ) + 1)) * T k)
    {k₀ : ℕ}
    (hM_ev : ∀ k, k₀ ≤ k →
      ((c.missed : ℝ≥0∞) * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          (missedBefore (p r) (Nat.find (hr.out_unbounded r (T k - maxHostRtt m f))) : ℝ≥0∞)))
        / ENNReal.ofReal (T k) ≤ ENNReal.ofReal (2 * maxAsymFrameCost m f c))
    (hcost_ae : ∀ᵐ δ ∂((fiberMeasure m f d.edgeSplits).restrict Q),
      limsup (fun j : ℕ =>
        let k := j + k₀
        ((∑ n ∈ Finset.range (Nat.find (hr.capture_unbounded (T k))),
            frameCapDef m f c (drawWorld m f hex d hr) d p δ n
              * ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n))
          / ENNReal.ofReal (T k))
        + ((c.missed : ℝ≥0∞) * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            (missedBefore (p r) (Nat.find (hr.out_unbounded r (T k - maxHostRtt m f))) : ℝ≥0∞)))
          / ENNReal.ofReal (T k)) atTop
        ≤ F_cost δ) :
    ENNReal.ofReal (bayesAsymRiskAt m f c d.edgeSplits
        - 2 * (fiberMeasure m f d.edgeSplits (shiftBox m f \ Q)).toReal * maxAsymFrameCost m f c)
      ≤ ∫⁻ δ in Q, F_cost δ ∂(fiberMeasure m f d.edgeSplits) := by
  classical
  have _ := isProbabilityMeasure_fiberMeasure hZpos hZfin
  let s := d.edgeSplits
  let μ := fiberMeasure m f s
  have hs_ioo : ∀ z : Edge H, s z ∈ Set.Ioo (0 : ℝ) 1 := fun z => hr.split_mem _ _
  set C_max := maxAsymFrameCost m f c
  have hC0 : 0 ≤ C_max := maxAsymFrameCost_nonneg m f c
  set ρ_lo : ℝ := m.rate * Real.exp (-m.clockTolerance)
  have hρlo : 0 < ρ_lo := mul_pos m.rate_pos (Real.exp_pos _)
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  set α := (μ (shiftBox m f \ Q)).toReal
  set w := drawWorld m f hex d hr
  have hbox_meas : μ (shiftBox m f) = 1 := by
    have h1 := measure_add_measure_compl (μ := μ) (measurableSet_shiftBox m f)
    rw [fiberMeasure_compl_shiftBox hs_ioo, add_zero, measure_univ] at h1
    exact h1
  have hμQ_real : (μ Q).toReal = 1 - α := by
    have hQH : μ Q + μ (shiftBox m f \ Q) = 1 := by
      rw [← measure_union disjoint_sdiff_self_right ((measurableSet_shiftBox m f).diff hQm),
        Set.union_sdiff_cancel hQsub, hbox_meas]
    have h1 := congrArg ENNReal.toReal hQH
    rw [ENNReal.toReal_add (measure_ne_top μ Q) (measure_ne_top μ _), ENNReal.toReal_one] at h1
    linarith
  let M_seq (k : ℕ) : ℝ≥0∞ :=
    ((c.missed : ℝ≥0∞) * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
      (missedBefore (p r) (Nat.find (hr.out_unbounded r (T k - maxHostRtt m f))) : ℝ≥0∞)))
      / ENNReal.ofReal (T k)
  let h_fun (j : ℕ) (δ : NonSender m → ℝ) : ℝ≥0∞ :=
    let k := j + k₀
    ((∑ n ∈ Finset.range (Nat.find (hr.capture_unbounded (T k))),
        frameCapDef m f c w d p δ n * ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n))
      / ENNReal.ofReal (T k)) + M_seq k
  have hΔt_nn : ∀ n, 0 ≤ d.captureAt f (n + 1) - d.captureAt f n := fun n =>
    le_trans (div_nonneg (Real.exp_pos _).le m.rate_pos.le) (hr.captureAt_succ_sub_bounds n).1
  have hΔt_ub : ∀ n, d.captureAt f (n + 1) - d.captureAt f n ≤ 1 / ρ_lo := fun n => by
    have h1 := (hr.captureAt_succ_sub_bounds n).2
    have h2 : Real.exp m.clockTolerance / m.rate = 1 / ρ_lo := by
      simp only [ρ_lo]; rw [Real.exp_neg]; field_simp
    linarith
  -- Uniform finite bound `h_fun j δ ≤ 22 * C_max`.
  have hh_bound : ∀ j δ, h_fun j δ ≤ ENNReal.ofReal (22 * C_max) := by
    intro j δ
    set k := j + k₀
    have hMle : M_seq k ≤ ENNReal.ofReal (2 * C_max) := hM_ev k (Nat.le_add_left k₀ j)
    have hsum_dt : ∑ n ∈ Finset.range (Nat.find (hr.capture_unbounded (T k))),
          (d.captureAt f (n + 1) - d.captureAt f n)
        = d.captureAt f (Nat.find (hr.capture_unbounded (T k))) - d.captureAt f 0 :=
      Finset.sum_range_sub (d.captureAt f) _
    have hcap_ub : d.captureAt f (Nat.find (hr.capture_unbounded (T k))) - d.captureAt f 0 ≤ 2 * T k := by
      have hTcap : 2 * |d.captureAt f 0| + 2 / ρ_lo ≤ T k := hT_cap k
      by_cases hF0 : Nat.find (hr.capture_unbounded (T k)) = 0
      · rw [hF0, sub_self]; linarith [hT_pos k]
      · have hprev : d.captureAt f (Nat.find (hr.capture_unbounded (T k)) - 1) < T k :=
          not_le.mp (Nat.find_min (hr.capture_unbounded (T k)) (by omega))
        have hstep := hΔt_ub (Nat.find (hr.capture_unbounded (T k)) - 1)
        rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hF0)] at hstep
        have habs : -d.captureAt f 0 ≤ |d.captureAt f 0| := neg_le_abs _
        have h2div : 2 / ρ_lo = 2 * (1 / ρ_lo) := by ring
        linarith [abs_nonneg (d.captureAt f 0), div_pos zero_lt_one hρlo]
    have hfc_le10 : ∀ n, frameCapDef m f c w d p δ n ≤ ENNReal.ofReal (10 * C_max) := fun n => by
      unfold frameCapDef
      split_ifs
      · exact min_le_left _ _
      · exact zero_le
    have hframe_ub : (∑ n ∈ Finset.range (Nat.find (hr.capture_unbounded (T k))),
          frameCapDef m f c w d p δ n * ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n))
          / ENNReal.ofReal (T k)
        ≤ ENNReal.ofReal (20 * C_max) := by
      have h1 : ∑ n ∈ Finset.range (Nat.find (hr.capture_unbounded (T k))),
            frameCapDef m f c w d p δ n * ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n)
          ≤ ENNReal.ofReal (10 * C_max) * ENNReal.ofReal (2 * T k) := by
        calc _ ≤ ∑ n ∈ Finset.range (Nat.find (hr.capture_unbounded (T k))),
                ENNReal.ofReal (10 * C_max) * ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n) :=
              Finset.sum_le_sum fun n _ => mul_le_mul_left (hfc_le10 n) _
          _ = ENNReal.ofReal (10 * C_max) * ∑ n ∈ Finset.range (Nat.find (hr.capture_unbounded (T k))),
                ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n) := by rw [Finset.mul_sum]
          _ = ENNReal.ofReal (10 * C_max)
                * ENNReal.ofReal (d.captureAt f (Nat.find (hr.capture_unbounded (T k))) - d.captureAt f 0) := by
              rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => hΔt_nn n), hsum_dt]
          _ ≤ ENNReal.ofReal (10 * C_max) * ENNReal.ofReal (2 * T k) :=
              mul_le_mul_right (ENNReal.ofReal_le_ofReal hcap_ub) _
      rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (hT_pos k)).ne' ENNReal.ofReal_ne_top]
      refine h1.trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    have h22 : ENNReal.ofReal (20 * C_max) + ENNReal.ofReal (2 * C_max)
        = ENNReal.ofReal (22 * C_max) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    exact (add_le_add hframe_ub hMle).trans_eq h22
  -- Per-`j` lower bound on `∫⁻ δ in Q, h_fun j δ ∂μ`.
  have hh_mean : ∀ j : ℕ,
      ENNReal.ofReal ((bayesAsymRiskAt m f c s - 2 * α * C_max)
          * (1 - d.captureAt f 0 / T (j + k₀)) - 1 / (((j + k₀ : ℕ) : ℝ) + 1))
        ≤ ∫⁻ δ in Q, h_fun j δ ∂μ := by
    intro j
    set k := j + k₀
    have hTk : 0 < T k := hT_pos k
    have hframe_n : ∀ n : ℕ,
        ENNReal.ofReal (((bayesAsymRiskAt m f c s - 2 * α * C_max)
            - C_max * ∑ r : Fin R, (unplayedAt (p r) n : ℝ))
            * (d.captureAt f (n + 1) - d.captureAt f n))
          ≤ ∫⁻ δ in Q, frameCapDef m f c w d p δ n
              * ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n) ∂μ := by
      intro n
      rw [ENNReal.ofReal_mul' (hΔt_nn n), lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      refine mul_le_mul_left ?_ _
      by_cases hall : ∀ r, PlaysFrame (p r) n
      · have hu0 : ∑ r : Fin R, (unplayedAt (p r) n : ℝ) = 0 :=
          Finset.sum_eq_zero fun r _ => by rw [unplayedAt_of (hall r), Nat.cast_zero]
        rw [hu0, mul_zero, sub_zero]
        have hcap_eq : ∀ δ, frameCapDef m f c w d p δ n
            = min (ENNReal.ofReal (10 * C_max))
                (ENNReal.ofReal (frameCost c
                  (fun r => ((w.playTime p r n).getD 0 - d.captureAt f n) + extendDelta m δ (m.host r))
                  m.targetLatency)) := fun δ => by
          unfold frameCapDef
          exact ite_eq_left hall
        simp_rw [hcap_eq]
        exact fiber_frame_capped_integral_ge hs_ioo hZpos hZfin c hR hQm hQsub hα_lt
          (fun r => (w.playTime p r n).getD 0 - d.captureAt f n) m.targetLatency
      · push Not at hall
        obtain ⟨r₀, hr₀⟩ := hall
        have hge1 : (1 : ℝ) ≤ ∑ r : Fin R, (unplayedAt (p r) n : ℝ) := by
          have h1 : (1 : ℝ) = (unplayedAt (p r₀) n : ℝ) := by rw [unplayedAt_of_not hr₀, Nat.cast_one]
          rw [h1]
          exact Finset.single_le_sum (f := fun r => (unplayedAt (p r) n : ℝ))
            (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ r₀)
        have hbar_le := bayesAsymRiskAt_le_maxAsymFrameCost hs_ioo hZpos hZfin c hR
        have hle0 : bayesAsymRiskAt m f c s - 2 * α * C_max
            - C_max * ∑ r : Fin R, (unplayedAt (p r) n : ℝ) ≤ 0 := by nlinarith [ENNReal.toReal_nonneg (a := μ (shiftBox m f \ Q))]
        rw [ENNReal.ofReal_of_nonpos hle0]
        exact zero_le
    have hsum_meas : ∀ n : ℕ, Measurable fun δ : NonSender m → ℝ =>
        frameCapDef m f c w d p δ n * ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n) :=
      fun n => (measurable_frameCapDef m f c w d p n).mul measurable_const
    have hsum_frames : ENNReal.ofReal ((bayesAsymRiskAt m f c s - 2 * α * C_max) * (T k - d.captureAt f 0)
            - (C_max / ρ_lo) * ∑ r : Fin R, (neverPlayed (p r) (Nat.find (hr.capture_unbounded (T k))) : ℝ))
          ≤ ∫⁻ δ in Q, ∑ n ∈ Finset.range (Nat.find (hr.capture_unbounded (T k))),
              frameCapDef m f c w d p δ n * ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n) ∂μ := by
      rw [lintegral_finsetSum _ fun n _ => hsum_meas n]
      have htele : ∑ n ∈ Finset.range (Nat.find (hr.capture_unbounded (T k))),
            (d.captureAt f (n + 1) - d.captureAt f n)
          = d.captureAt f (Nat.find (hr.capture_unbounded (T k))) - d.captureAt f 0 :=
        Finset.sum_range_sub (d.captureAt f) _
      have hcap_ge : T k - d.captureAt f 0
          ≤ d.captureAt f (Nat.find (hr.capture_unbounded (T k))) - d.captureAt f 0 := by
        linarith [Nat.find_spec (hr.capture_unbounded (T k))]
      have hpen_le : ∑ n ∈ Finset.range (Nat.find (hr.capture_unbounded (T k))),
            (C_max * ∑ r : Fin R, (unplayedAt (p r) n : ℝ))
              * (d.captureAt f (n + 1) - d.captureAt f n)
          ≤ (C_max / ρ_lo) * ∑ r : Fin R, (neverPlayed (p r) (Nat.find (hr.capture_unbounded (T k))) : ℝ) := by
        calc _ ≤ ∑ n ∈ Finset.range (Nat.find (hr.capture_unbounded (T k))),
                (C_max * ∑ r : Fin R, (unplayedAt (p r) n : ℝ)) * (1 / ρ_lo) :=
              Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hΔt_ub n)
                (mul_nonneg hC0 (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))
          _ = (C_max / ρ_lo) * ∑ n ∈ Finset.range (Nat.find (hr.capture_unbounded (T k))),
                ∑ r : Fin R, (unplayedAt (p r) n : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          _ = (C_max / ρ_lo) * ∑ r : Fin R,
                (neverPlayed (p r) (Nat.find (hr.capture_unbounded (T k))) : ℝ) := by
              congr 1; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun r _ => by rw [neverPlayed_eq_sum, Nat.cast_sum]
      have hreal_le : (bayesAsymRiskAt m f c s - 2 * α * C_max) * (T k - d.captureAt f 0)
            - (C_max / ρ_lo) * ∑ r : Fin R, (neverPlayed (p r) (Nat.find (hr.capture_unbounded (T k))) : ℝ)
          ≤ ∑ n ∈ Finset.range (Nat.find (hr.capture_unbounded (T k))),
              ((bayesAsymRiskAt m f c s - 2 * α * C_max)
                - C_max * ∑ r : Fin R, (unplayedAt (p r) n : ℝ))
                * (d.captureAt f (n + 1) - d.captureAt f n) := by
        have h1 : ∀ n, ((bayesAsymRiskAt m f c s - 2 * α * C_max)
              - C_max * ∑ r : Fin R, (unplayedAt (p r) n : ℝ))
              * (d.captureAt f (n + 1) - d.captureAt f n)
            = (bayesAsymRiskAt m f c s - 2 * α * C_max) * (d.captureAt f (n + 1) - d.captureAt f n)
              - (C_max * ∑ r : Fin R, (unplayedAt (p r) n : ℝ))
                  * (d.captureAt f (n + 1) - d.captureAt f n) := fun _ => by ring
        simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, htele]
        have := mul_le_mul_of_nonneg_left hcap_ge (sub_nonneg.mpr hbar_gt.le)
        linarith
      exact (ENNReal.ofReal_le_ofReal hreal_le).trans
        ((ofReal_sum_le _ _).trans (Finset.sum_le_sum fun n _ => hframe_n n))
    have hM_int : ENNReal.ofReal (((1 / 2) * ((c.missed : ℝ) / (R : ℝ)))
          * ∑ r : Fin R, (missedBefore (p r) (Nat.find (hr.out_unbounded r (T k - maxHostRtt m f))) : ℝ))
        ≤ (∫⁻ _ in Q, M_seq k ∂μ) * ENNReal.ofReal (T k) := by
      rw [setLIntegral_const]
      have hM_mul : M_seq k * μ Q * ENNReal.ofReal (T k)
          = (c.missed : ℝ≥0∞) * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              (missedBefore (p r) (Nat.find (hr.out_unbounded r (T k - maxHostRtt m f))) : ℝ≥0∞)) * μ Q := by
        simp only [M_seq]
        rw [mul_right_comm, ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hTk).ne' ENNReal.ofReal_ne_top]
      rw [hM_mul]
      have hμQ_ge : ENNReal.ofReal (1 / 2) ≤ μ Q := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ Q), hμQ_real]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      have hcm_eq : (c.missed : ℝ≥0∞) = ENNReal.ofReal (c.missed : ℝ) := ENNReal.ofReal_coe_nnreal.symm
      have hR_eq : (R : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((R : ℝ)⁻¹) := by
        rw [ENNReal.ofReal_inv_of_pos hRpos, ENNReal.ofReal_natCast]
      have hsum_eq : ∑ r : Fin R,
            (missedBefore (p r) (Nat.find (hr.out_unbounded r (T k - maxHostRtt m f))) : ℝ≥0∞)
          = ENNReal.ofReal (∑ r : Fin R,
              (missedBefore (p r) (Nat.find (hr.out_unbounded r (T k - maxHostRtt m f))) : ℝ)) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Nat.cast_nonneg _]
        exact Finset.sum_congr rfl fun r _ => (ENNReal.ofReal_natCast _).symm
      rw [hcm_eq, hR_eq, hsum_eq]
      refine le_trans ?_ (mul_le_mul_right hμQ_ge _)
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hRpos.le), ← ENNReal.ofReal_mul c.missed.coe_nonneg,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_eq_mul_inv]
      exact le_of_eq (by ring)
    have htot_sum : ENNReal.ofReal ((bayesAsymRiskAt m f c s - 2 * α * C_max) * (T k - d.captureAt f 0)
          - (1 / ((k : ℝ) + 1)) * T k)
        ≤ (∫⁻ δ in Q, h_fun j δ ∂μ) * ENNReal.ofReal (T k) := by
      have hpaid := hT_paid k
      have hadd_real : (bayesAsymRiskAt m f c s - 2 * α * C_max) * (T k - d.captureAt f 0)
            - (1 / ((k : ℝ) + 1)) * T k
          ≤ ((bayesAsymRiskAt m f c s - 2 * α * C_max) * (T k - d.captureAt f 0)
              - (C_max / ρ_lo) * ∑ r : Fin R, (neverPlayed (p r) (Nat.find (hr.capture_unbounded (T k))) : ℝ))
            + ((1 / 2) * ((c.missed : ℝ) / (R : ℝ)))
                * ∑ r : Fin R, (missedBefore (p r) (Nat.find (hr.out_unbounded r (T k - maxHostRtt m f))) : ℝ) := by
        linarith
      have hmeas_sum : Measurable fun δ : NonSender m → ℝ =>
          (∑ n ∈ Finset.range (Nat.find (hr.capture_unbounded (T k))),
            frameCapDef m f c w d p δ n * ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n))
          / ENNReal.ofReal (T k) :=
        (Finset.measurable_sum _ fun n _ => hsum_meas n).div_const _
      have hsum_div : (∫⁻ δ in Q, h_fun j δ ∂μ) * ENNReal.ofReal (T k)
          = (∫⁻ δ in Q, ∑ n ∈ Finset.range (Nat.find (hr.capture_unbounded (T k))),
                frameCapDef m f c w d p δ n * ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n) ∂μ)
            + (∫⁻ _ in Q, M_seq k ∂μ) * ENNReal.ofReal (T k) := by
        change (∫⁻ δ in Q,
            ((∑ n ∈ Finset.range (Nat.find (hr.capture_unbounded (T k))),
                frameCapDef m f c w d p δ n * ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n))
              / ENNReal.ofReal (T k) + M_seq k) ∂μ) * ENNReal.ofReal (T k) = _
        rw [lintegral_add_left hmeas_sum, add_mul]
        congr 1
        simp_rw [div_eq_mul_inv]
        rw [lintegral_mul_const _ (Finset.measurable_sum _ fun n _ => hsum_meas n),
          mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hTk).ne' ENNReal.ofReal_ne_top,
          mul_one]
      rw [hsum_div]
      exact (ENNReal.ofReal_le_ofReal hadd_real).trans
        (ENNReal.ofReal_add_le.trans (add_le_add hsum_frames hM_int))
    rw [← ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hTk).ne' ENNReal.ofReal_ne_top] at htot_sum
    refine le_trans ?_ htot_sum
    rw [← ENNReal.ofReal_div_of_pos hTk]
    refine ENNReal.ofReal_le_ofReal ?_
    have hEq : ((bayesAsymRiskAt m f c s - 2 * α * C_max) * (T k - d.captureAt f 0)
          - 1 / ((k : ℝ) + 1) * T k) / T k
        = (bayesAsymRiskAt m f c s - 2 * α * C_max) * (1 - d.captureAt f 0 / T k)
          - 1 / ((k : ℝ) + 1) := by field_simp [hTk.ne']
    exact hEq.ge
  have hQ_lim : Tendsto (fun j : ℕ =>
        ENNReal.ofReal ((bayesAsymRiskAt m f c s - 2 * α * C_max)
          * (1 - d.captureAt f 0 / T (j + k₀)) - 1 / (((j + k₀ : ℕ) : ℝ) + 1)))
      atTop (𝓝 (ENNReal.ofReal (bayesAsymRiskAt m f c s - 2 * α * C_max))) := by
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have h1 : Tendsto (fun j : ℕ => d.captureAt f 0 / T (j + k₀)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hT_tendsto.comp (tendsto_add_atTop_nat k₀))
    have h2 : Tendsto (fun j : ℕ => 1 / (((j + k₀ : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat k₀)).atTop_add tendsto_const_nhds)
    have h3 : Tendsto (fun j : ℕ =>
          (bayesAsymRiskAt m f c s - 2 * α * C_max) * (1 - d.captureAt f 0 / T (j + k₀))
            - 1 / (((j + k₀ : ℕ) : ℝ) + 1))
        atTop (𝓝 ((bayesAsymRiskAt m f c s - 2 * α * C_max) * (1 - 0) - 0)) :=
      ((tendsto_const_nhds (x := bayesAsymRiskAt m f c s - 2 * α * C_max)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub h1)).sub h2
    simpa only [sub_zero, mul_one] using h3
  have hfatou := limsup_lintegral_le_of_bounded (μ := μ.restrict Q)
    (M := ENNReal.ofReal (22 * C_max)) ENNReal.ofReal_ne_top hh_bound hcost_ae
  refine le_trans ?_ hfatou
  rw [← hQ_lim.limsup_eq]
  exact Filter.limsup_le_limsup (Eventually.of_forall hh_mean)
    (isCoboundedUnder_le_of_le atTop (x := 0) (fun _ => zero_le))
    (isBoundedUnder_of ⟨⊤, fun _ => le_top⟩)

/-! ## Measurability helpers for `gaugeShiftM` with `extendDelta` -/

omit [Fintype H] in
private theorem measurable_gaugeShiftM_extendDelta (m : Told H R) (f : Member m) :
    Measurable fun p : Draw H R × (NonSender m → ℝ) =>
      p.1.gaugeShiftM m f (extendDelta m p.2) := by
  have hext : Measurable fun p : Draw H R × (NonSender m → ℝ) => extendDelta m p.2 :=
    measurable_pi_iff.mpr fun h => (measurable_extendDelta m h).comp measurable_snd
  have harg : Measurable fun p : Draw H R × (NonSender m → ℝ) => (p.1, extendDelta m p.2) :=
    measurable_fst.prodMk hext
  exact (measurable_gaugeShiftM m f).comp harg

omit [Fintype H] in
private theorem measurable_gaugeShiftM_extendDelta_at (m : Told H R) (f : Member m) (d : Draw H R) :
    Measurable fun δ : NonSender m → ℝ => d.gaugeShiftM m f (extendDelta m δ) := by
  have harg : Measurable fun δ : NonSender m → ℝ => (d, δ) :=
    (measurable_const (a := d)).prodMk measurable_id
  exact (measurable_gaugeShiftM_extendDelta m f).comp harg

private theorem aemeasurable_fiber_indicator {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) {N : Set (Draw H R)} (hNm : MeasurableSet N) :
    AEMeasurable
      (fun ω => (interiorOffsets m f).indicator
        (fun d => ∫⁻ δ, N.indicator (fun _ => (1 : ℝ≥0∞)) (d.gaugeShift m f (extendDelta m δ))
          ∂(fiberMeasure m f d.edgeSplits))
        (D ω)) P := by
  let indN : Draw H R → ℝ≥0∞ := N.indicator (fun _ => (1 : ℝ≥0∞))
  have hindN_m : Measurable indN := measurable_const.indicator hNm
  let ΦN (d : Draw H R) : ℝ≥0∞ :=
    (interiorOffsets m f).indicator
      (fun d => (fiberZ m f d.edgeSplits)⁻¹ * ∫⁻ δ,
        fiberWeight m f d.edgeSplits δ * indN (d.gaugeShiftM m f (extendDelta m δ)) ∂volume)
      d
  have hΦN_meas : Measurable ΦN := by
    have harg_w : Measurable fun p : Draw H R × (NonSender m → ℝ) => (p.1.edgeSplits, p.2) :=
      (measurable_edgeSplits.comp measurable_fst).prodMk measurable_snd
    have hw_m := (measurable_fiberWeight m f).comp harg_w
    have hind_m := hindN_m.comp (measurable_gaugeShiftM_extendDelta m f)
    have hbody_m := hw_m.mul hind_m
    have hZinv_m : Measurable fun d : Draw H R => (fiberZ m f d.edgeSplits)⁻¹ :=
      ((measurable_fiberZ m f).comp measurable_edgeSplits).inv
    exact (hZinv_m.mul hbody_m.lintegral_prod_right').indicator (measurableSet_interiorOffsets m f)
  have hΦN_eq : ∀ ω, ΦN (D ω)
      = (interiorOffsets m f).indicator
          (fun d => ∫⁻ δ, indN (d.gaugeShift m f (extendDelta m δ))
            ∂(fiberMeasure m f d.edgeSplits)) (D ω) := fun ω => by
    by_cases hmem : D ω ∈ interiorOffsets m f
    · simp only [ΦN, Set.indicator_of_mem hmem, fiberMeasure, lintegral_smul_measure, smul_eq_mul]
      congr 1
      have harg_w : Measurable fun δ : NonSender m → ℝ => ((D ω).edgeSplits, δ) :=
        (measurable_const (a := (D ω).edgeSplits)).prodMk measurable_id
      have hfw_m := (measurable_fiberWeight m f).comp harg_w
      have hsh_m := hindN_m.comp (measurable_gaugeShiftM_extendDelta_at m f (D ω))
      have hrew : (fun δ => indN ((D ω).gaugeShift m f (extendDelta m δ)))
          = fun δ => indN ((D ω).gaugeShiftM m f (extendDelta m δ)) :=
        funext fun δ => by rw [Draw.gaugeShiftM_eq_gaugeShift (hD.shaped ω)]
      rw [hrew]
      exact (lintegral_withDensity_eq_lintegral_mul volume hfw_m hsh_m).symm
    · simp only [ΦN, Set.indicator_of_notMem hmem]
  have hfun : (fun ω => (interiorOffsets m f).indicator
        (fun d => ∫⁻ δ, indN (d.gaugeShift m f (extendDelta m δ))
          ∂(fiberMeasure m f d.edgeSplits)) (D ω))
      = fun ω => ΦN (D ω) := funext fun ω => (hΦN_eq ω).symm
  change AEMeasurable (fun ω => (interiorOffsets m f).indicator
    (fun d => ∫⁻ δ, indN (d.gaugeShift m f (extendDelta m δ))
      ∂(fiberMeasure m f d.edgeSplits)) (D ω)) P
  rw [hfun]
  exact hΦN_meas.comp_aemeasurable hD.aemeasurable

private theorem fiber_pointwise_cost_le {m : Told H R} {f : Member m} {c : Weights}
    {d : Draw H R} (hr : d.Regular f)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    {p : Fin R → ℕ → Option ℝ} {δ : NonSender m → ℝ}
    {wδ : World H R}
    (hnet : ∀ i j s q a, (drawWorld m f hex d hr).network.deliver i j s q = some a →
      s + extendDelta m δ i < (drawWorld m f hex d hr).network.reach i j s q + extendDelta m δ j)
    (hwδ : wδ = (drawWorld m f hex d hr).shiftHosts (extendDelta m δ) hnet)
    {T : ℕ → ℝ} (hT_tendsto : Tendsto T atTop atTop) {k₀ : ℕ}
    {M_seq : ℕ → ℝ≥0∞}
    (hM_le : ∀ k, M_seq k ≤ ((c.missed : ℝ≥0∞)
      * wδ.accruedOutputs (fun r i => (missedAt (p r) i : ℝ≥0∞)) (T k)) / ENNReal.ofReal (T k)) :
    limsup (fun j : ℕ =>
      let k := j + k₀
      ((∑ n ∈ Finset.range (Nat.find (hr.capture_unbounded (T k))),
          frameCapDef m f c (drawWorld m f hex d hr) d p δ n
            * ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n))
        / ENNReal.ofReal (T k)) + M_seq k) atTop
      ≤ wδ.cost p c := by
  set w := drawWorld m f hex d hr
  have hsrc_eq : wδ.source.capture = d.captureAt f := by rw [hwδ]; rfl
  have htgt_eq : ∀ n, wδ.target n = m.targetLatency := fun n => by rw [hwδ]; rfl
  have hpt_j : ∀ j,
      ((∑ n ∈ Finset.range (Nat.find (hr.capture_unbounded (T (j + k₀)))),
          frameCapDef m f c w d p δ n * ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n))
        / ENNReal.ofReal (T (j + k₀))) + M_seq (j + k₀)
      ≤ ((c.sync : ℝ≥0∞) * wδ.accruedFrames (wδ.syncCost p) (T (j + k₀))
          + (c.tracking : ℝ≥0∞) * wδ.accruedFrames (wδ.trackingCost p) (T (j + k₀))
          + (c.missed : ℝ≥0∞) * wδ.accruedOutputs (fun r i => (missedAt (p r) i : ℝ≥0∞)) (T (j + k₀)))
          / ENNReal.ofReal (T (j + k₀)) := by
    intro j
    set k := j + k₀
    have hframe_le : ∑ n ∈ Finset.range (Nat.find (hr.capture_unbounded (T k))),
          frameCapDef m f c w d p δ n * ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n)
        ≤ (c.sync : ℝ≥0∞) * wδ.accruedFrames (wδ.syncCost p) (T k)
          + (c.tracking : ℝ≥0∞) * wδ.accruedFrames (wδ.trackingCost p) (T k) := by
      rw [wδ.accruedFrames_weighted]
      unfold World.accruedFrames
      rw [hsrc_eq]
      calc _ ≤ ∑ n ∈ Finset.range (Nat.find (hr.capture_unbounded (T k))),
              if d.captureAt f n < T k then
                ((c.sync : ℝ≥0∞) * wδ.syncCost p n + (c.tracking : ℝ≥0∞) * wδ.trackingCost p n)
                  * ENNReal.ofReal (d.captureAt f (n + 1) - d.captureAt f n)
              else 0 := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hlt : d.captureAt f n < T k :=
              not_le.mp (Nat.find_min (hr.capture_unbounded (T k)) (Finset.mem_range.mp hn))
            rw [ite_eq_left hlt]
            refine mul_le_mul_left ?_ _
            unfold frameCapDef
            split_ifs with hall
            · refine (min_le_right _ _).trans ?_
              have hTδ : ∀ r, wδ.playTime p r n
                  = some ((w.playTime p r n).getD 0 + extendDelta m δ (m.host r)) := by
                intro r
                have his : (w.playTime p r n).isSome :=
                  (playTime_isSome_iff (w.speaker r).out (p r) n).mpr (hall r)
                obtain ⟨t₀, ht₀⟩ := Option.isSome_iff_exists.mp his
                rw [hwδ, World.playTime_shiftHosts, ht₀]; rfl
              rw [wδ.weighted_frame_modal_split p c hR n hTδ, hsrc_eq, htgt_eq n]
              have hfun : (fun r => (w.playTime p r n).getD 0 + extendDelta m δ (m.host r) - d.captureAt f n)
                  = fun r => ((w.playTime p r n).getD 0 - d.captureAt f n) + extendDelta m δ (m.host r) :=
                funext fun r => by ring
              rw [hfun]; rfl
            · exact zero_le
        _ ≤ _ := sum_le_tsum (Finset.range (Nat.find (hr.capture_unbounded (T k))))
    rw [ENNReal.add_div]
    exact add_le_add (ENNReal.div_le_div_right hframe_le _) (hM_le k)
  refine (Filter.limsup_le_limsup (Eventually.of_forall hpt_j)).trans ?_
  have hTshift : Tendsto (fun j => T (j + k₀)) atTop atTop :=
    hT_tendsto.comp (tendsto_add_atTop_nat k₀)
  refine (limsup_le_longRun (fun t =>
    (c.sync : ℝ≥0∞) * wδ.accruedFrames (wδ.syncCost p) t
      + (c.tracking : ℝ≥0∞) * wδ.accruedFrames (wδ.trackingCost p) t
      + (c.missed : ℝ≥0∞) * wδ.accruedOutputs (fun r i => (missedAt (p r) i : ℝ≥0∞)) t)
    hTshift).trans ?_
  unfold World.cost longRun
  refine Filter.limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
    (isCoboundedUnder_le_of_le atTop (x := 0) (fun _ => zero_le))
    (isBoundedUnder_of ⟨⊤, fun _ => le_top⟩)
  have h1 : (c.sync : ℝ≥0∞) * wδ.accruedFrames (wδ.syncCost p) t
      + (c.tracking : ℝ≥0∞) * wδ.accruedFrames (wδ.trackingCost p) t
      ≤ (c.sync : ℝ≥0∞) * wδ.accruedFrames (wδ.syncCost p) t
        + (c.latency : ℝ≥0∞) * wδ.accruedFrames (wδ.latencyCost p) t
        + (c.tracking : ℝ≥0∞) * wδ.accruedFrames (wδ.trackingCost p) t
        + (c.roughness : ℝ≥0∞) * wδ.accruedOutputs (wδ.roughnessCost p) t := by
    calc _ ≤ (c.sync : ℝ≥0∞) * wδ.accruedFrames (wδ.syncCost p) t
            + (c.latency : ℝ≥0∞) * wδ.accruedFrames (wδ.latencyCost p) t
            + (c.tracking : ℝ≥0∞) * wδ.accruedFrames (wδ.trackingCost p) t := by
          rw [add_right_comm]; exact le_self_add
      _ ≤ _ := le_self_add
  exact (add_le_add h1 le_rfl).trans le_self_add

/-! ## Per-fiber lower bound on a single good draw -/

omit [DecidableEq H] in
private theorem exists_fiber_time_seq {m : Told H R} {f : Member m} {c : Weights}
    {u : ℝ} {d : Draw H R} (hr : d.Regular f)
    (hR : 0 < R) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hmissed : 12 * (R : ℝ) * maxAsymFrameCost m f c
        ≤ (c.missed : ℝ) * (1 - u) * m.rate * Real.exp (-3 * m.clockTolerance))
    {p : Fin R → ℕ → Option ℝ}
    (hp_nn : ∀ r k x, p r k = some x → 0 ≤ x)
    (hp_step : ∀ r k x y, p r k = some x → p r (k + 1) = some y →
      x < y → y < x + 2 → 1 - u ≤ y - x) :
    ∃ T : ℕ → ℝ,
      (∀ k, 0 < T k) ∧
      Tendsto T atTop atTop ∧
      (∀ k, 2 * |d.captureAt f 0| + 2 / (m.rate * Real.exp (-m.clockTolerance)) ≤ T k) ∧
      (∀ k,
        (maxAsymFrameCost m f c / (m.rate * Real.exp (-m.clockTolerance)))
            * ∑ r : Fin R, (neverPlayed (p r) (Nat.find (hr.capture_unbounded (T k))) : ℝ)
          - ((1 / 2) * ((c.missed : ℝ) / (R : ℝ)))
            * ∑ r : Fin R, (missedBefore (p r) (Nat.find (hr.out_unbounded r (T k - maxHostRtt m f))) : ℝ)
          ≤ (1 / ((k : ℝ) + 1)) * T k) := by
  classical
  set C_max := maxAsymFrameCost m f c
  have hC0 : 0 ≤ C_max := maxAsymFrameCost_nonneg m f c
  set ρ_lo : ℝ := m.rate * Real.exp (-m.clockTolerance)
  set ρ_hi : ℝ := m.rate * Real.exp m.clockTolerance
  have hρlo : 0 < ρ_lo := mul_pos m.rate_pos (Real.exp_pos _)
  have hρhi : 0 < ρ_hi := mul_pos m.rate_pos (Real.exp_pos _)
  have hρle : ρ_lo ≤ ρ_hi :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [m.clockTolerance_nonneg])) m.rate_pos.le
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  set τ_max := maxHostRtt m f
  have hτpos : 0 < τ_max := maxHostRtt_pos m f
  let F_cap : ℝ → ℕ := fun T => Nat.find (hr.capture_unbounded T)
  let K_out : Fin R → ℝ → ℕ := fun r T => Nat.find (hr.out_unbounded r (T - τ_max))
  let a_off : ℝ := ρ_hi * |d.captureAt f 0| + 1
    + Finset.univ.sup' ⟨⟨0, hR⟩, Finset.mem_univ _⟩
        (fun r : Fin R => ρ_lo * (|d.outAt f r 0| + τ_max))
  have ha0 : 0 ≤ a_off := by
    have h0 : 0 ≤ ρ_lo * (|d.outAt f ⟨0, hR⟩ 0| + τ_max) := by positivity
    have h1 := h0.trans (Finset.le_sup'
      (f := fun r : Fin R => ρ_lo * (|d.outAt f r 0| + τ_max)) (Finset.mem_univ ⟨0, hR⟩))
    positivity
  have hF_ub : ∀ T, 0 ≤ T → (F_cap T : ℝ) ≤ ρ_hi * T + a_off := by
    intro T _
    by_cases h0 : F_cap T = 0
    · rw [h0, Nat.cast_zero]; positivity
    · have hlt : d.captureAt f (F_cap T - 1) < T :=
        not_le.mp (Nat.find_min (hr.capture_unbounded T) (by
          change F_cap T - 1 < F_cap T; omega))
      have hlb := (hr.captureAt_bounds (F_cap T - 1)).1
      have h1 : ((F_cap T - 1 : ℕ) : ℝ) < ρ_hi * (T - d.captureAt f 0) := by
        have : ((F_cap T - 1 : ℕ) : ℝ) / ρ_hi < T - d.captureAt f 0 := by linarith
        rwa [div_lt_iff₀ hρhi, mul_comm] at this
      have hcast : ((F_cap T - 1 : ℕ) : ℝ) = (F_cap T : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h0), Nat.cast_one]
      have habs : -d.captureAt f 0 ≤ |d.captureAt f 0| := neg_le_abs _
      have hsup0 : 0 ≤ Finset.univ.sup' ⟨⟨0, hR⟩, Finset.mem_univ _⟩
          (fun r : Fin R => ρ_lo * (|d.outAt f r 0| + τ_max)) :=
        le_trans (by positivity) (Finset.le_sup'
          (f := fun r : Fin R => ρ_lo * (|d.outAt f r 0| + τ_max)) (Finset.mem_univ ⟨0, hR⟩))
      have hmul : ρ_hi * (-d.captureAt f 0) ≤ ρ_hi * |d.captureAt f 0| :=
        mul_le_mul_of_nonneg_left habs hρhi.le
      simp only [a_off]
      linarith
  have hK_lb : ∀ r T, 0 ≤ T → ρ_lo * T - a_off ≤ (K_out r T : ℝ) := by
    intro r T _
    have hspec : T - τ_max ≤ d.outAt f r (K_out r T) := Nat.find_spec (hr.out_unbounded r (T - τ_max))
    have hub := (hr.outAt_bounds r (K_out r T)).2
    have h1 : ρ_lo * (T - τ_max - d.outAt f r 0) ≤ (K_out r T : ℝ) := by
      have : T - τ_max - d.outAt f r 0 ≤ (K_out r T : ℝ) / ρ_lo := by linarith
      rwa [le_div_iff₀ hρlo, mul_comm] at this
    have habs : d.outAt f r 0 ≤ |d.outAt f r 0| := le_abs_self _
    have hsup : ρ_lo * (|d.outAt f r 0| + τ_max)
        ≤ Finset.univ.sup' ⟨⟨0, hR⟩, Finset.mem_univ _⟩
            (fun r' : Fin R => ρ_lo * (|d.outAt f r' 0| + τ_max)) :=
      Finset.le_sup' (f := fun r' : Fin R => ρ_lo * (|d.outAt f r' 0| + τ_max)) (Finset.mem_univ r)
    have hmul : ρ_lo * (d.outAt f r 0 + τ_max) ≤ ρ_lo * (|d.outAt f r 0| + τ_max) :=
      mul_le_mul_of_nonneg_left (by linarith) hρlo.le
    simp only [a_off]
    nlinarith [mul_nonneg hρhi.le (abs_nonneg (d.captureAt f 0))]
  have hbudget_paid : 6 * (C_max / ρ_lo) * ρ_hi
      ≤ ((1 / 2) * ((c.missed : ℝ) / (R : ℝ))) * (1 - u) * ρ_lo := by
    have hexp3 : ρ_lo ^ 2 / ρ_hi = m.rate * Real.exp (-3 * m.clockTolerance) := by
      simp only [ρ_lo, ρ_hi]
      rw [mul_pow, ← Real.exp_natCast_mul, Nat.cast_ofNat]
      have hsub : Real.exp (2 * -m.clockTolerance) / Real.exp m.clockTolerance
          = Real.exp (-3 * m.clockTolerance) := by
        rw [← Real.exp_sub]; congr 1; ring
      calc m.rate ^ 2 * Real.exp (2 * -m.clockTolerance) / (m.rate * Real.exp m.clockTolerance)
          = m.rate * (Real.exp (2 * -m.clockTolerance) / Real.exp m.clockTolerance) := by
            field_simp [m.rate_pos.ne', (Real.exp_pos _).ne']
        _ = m.rate * Real.exp (-3 * m.clockTolerance) := by rw [hsub]
    have hmissed' : 12 * (R : ℝ) * C_max ≤ (c.missed : ℝ) * (1 - u) * (ρ_lo ^ 2 / ρ_hi) := by
      rw [hexp3]; linarith [hmissed]
    have h1 : 12 * (R : ℝ) * C_max * ρ_hi ≤ (c.missed : ℝ) * (1 - u) * ρ_lo ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hmissed' hρhi.le
      have hsimp : (c.missed : ℝ) * (1 - u) * (ρ_lo ^ 2 / ρ_hi) * ρ_hi
          = (c.missed : ℝ) * (1 - u) * ρ_lo ^ 2 := by field_simp [hρhi.ne']
      linarith
    have h2 : 6 * (C_max / ρ_lo) * ρ_hi * (2 * (R : ℝ) * ρ_lo)
        = 12 * (R : ℝ) * C_max * ρ_hi := by field_simp [hρlo.ne']; ring
    have h3 : ((1 / 2) * ((c.missed : ℝ) / (R : ℝ))) * (1 - u) * ρ_lo * (2 * (R : ℝ) * ρ_lo)
        = (c.missed : ℝ) * (1 - u) * ρ_lo ^ 2 := by field_simp [hRpos.ne']
    have hpos2 : 0 < 2 * (R : ℝ) * ρ_lo := by positivity
    exact le_of_mul_le_mul_right (by linarith) hpos2
  have hpay_all : ∀ r (K N : ℕ),
      (N : ℝ) ≤ (1 - u) * K - 3 * (missedBefore (p r) (K + 1) : ℝ) →
        neverPlayed (p r) N ≤ firstFrames (p r) + 3 * missedBefore (p r) (K + 1) := fun r K N hN =>
    neverPlayed_le_of_missed (by linarith) (by linarith) (hp_nn r)
      (fun k x y hx hy h1 h2 => by
        have := hp_step r k x y hx hy h1 h2; linarith) hN
  have hex_T : ∀ k : ℕ, ∃ T : ℝ,
      max (max ((k : ℝ) + 1) (2 * |d.captureAt f 0| + 2 / ρ_lo)) 1 ≤ T ∧
        (C_max / ρ_lo) * ∑ r, (neverPlayed (p r) (F_cap T) : ℝ)
          - ((1 / 2) * ((c.missed : ℝ) / (R : ℝ))) * ∑ r, (missedBefore (p r) (K_out r T) : ℝ)
          ≤ (1 / ((k : ℝ) + 1)) * T := fun k =>
    exists_time_paid_rates hρlo hρle (by linarith) (by linarith) ha0 (by positivity)
      (div_nonneg hC0 hρlo.le) (fun r N => neverPlayed (p r) N)
      (fun r K => missedBefore (p r) K) (fun r => firstFrames (p r))
      (fun r N => by
        unfold neverPlayed
        exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range N))
      hpay_all hbudget_paid F_cap K_out hF_ub hK_lb (by positivity) _
  choose T hT_ge hT_paid using hex_T
  refine ⟨T, ?_, ?_, ?_, hT_paid⟩
  · exact fun k => lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (hT_ge k))
  · exact tendsto_atTop_mono (fun k => ((le_max_left _ _).trans (le_max_left _ _)).trans (hT_ge k))
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  · exact fun k => ((le_max_right _ _).trans (le_max_left _ _)).trans (hT_ge k)

/-- **Per-fiber asymmetry lower bound:** on any regular shaped draw `d` with
simultaneous integer `jitterCount`, `0 < fiberZ < ⊤`, and `fiberMeasure`-a.e.
`d.gaugeShift ∉ N_bad`, the posterior fiber average of `F` is at least
`ENNReal.ofReal (bayesAsymRiskAt m f c d.edgeSplits)`. -/
theorem fiber_asym_lower_bound {m : Told H R} {f : Member m}
    {lookahead : ℕ+} {c : Weights} {u : ℝ} {Msg : Type} {τ : Solution H R Msg}
    {F : Draw H R → ℝ≥0∞} {N : Set (Draw H R)}
    (hFm : Measurable F)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    (hNok : ∀ (d : Draw H R) (hr : d.Regular f), d.Shaped f → d ∉ N →
      τ.cost (drawWorld m f hex d hr) lookahead c = F d
        ∧ τ.WithinStep (drawWorld m f hex d hr) lookahead u)
    (hR : 0 < R) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hmissed : 12 * (R : ℝ) * maxAsymFrameCost m f c
        ≤ (c.missed : ℝ) * (1 - u) * m.rate * Real.exp (-3 * m.clockTolerance))
    {d : Draw H R} (hr : d.Regular f) (hs : d.Shaped f)
    (hint : ∀ i j (t : Time), ∃ k : ℤ, d.jitterCount i j t = (k : ℝ))
    (htxint : ∀ h (t : Time), ∃ k : ℤ, d.txJitterCount h t = (k : ℝ))
    (hrxint : ∀ h (t : Time), ∃ k : ℤ, d.rxJitterCount h t = (k : ℝ))
    (hZpos : 0 < fiberZ m f d.edgeSplits) (hZfin : fiberZ m f d.edgeSplits < ⊤)
    (hae_good : ∀ᵐ δ ∂(fiberMeasure m f d.edgeSplits),
      d.gaugeShift m f (extendDelta m δ) ∉ N) :
    ENNReal.ofReal (bayesAsymRiskAt m f c d.edgeSplits)
      ≤ ∫⁻ δ, F (d.gaugeShift m f (extendDelta m δ)) ∂(fiberMeasure m f d.edgeSplits) := by
  classical
  have _ := isProbabilityMeasure_fiberMeasure hZpos hZfin
  let s := d.edgeSplits
  let μ := fiberMeasure m f s
  have hs_ioo : ∀ z : Edge H, s z ∈ Set.Ioo (0 : ℝ) 1 := fun z => hr.split_mem _ _
  set C_max := maxAsymFrameCost m f c
  have hC0 : 0 ≤ C_max := maxAsymFrameCost_nonneg m f c
  set ρ_lo : ℝ := m.rate * Real.exp (-m.clockTolerance)
  have hρlo : 0 < ρ_lo := mul_pos m.rate_pos (Real.exp_pos _)
  set B_stall : ℝ := (c.missed : ℝ) * ρ_lo
  have hRge1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hB_ge_12 : 12 * C_max ≤ B_stall := by
    have hcm : (0 : ℝ) ≤ c.missed := c.missed.coe_nonneg
    have h1 : 12 * C_max ≤ 12 * (R : ℝ) * C_max := by nlinarith
    have h2 : (1 - u) * Real.exp (-3 * m.clockTolerance) ≤ Real.exp (-m.clockTolerance) := by
      have he : Real.exp (-3 * m.clockTolerance) ≤ Real.exp (-m.clockTolerance) :=
        Real.exp_le_exp.mpr (by linarith [m.clockTolerance_nonneg])
      have h1u : 1 - u ≤ 1 := by linarith
      calc (1 - u) * Real.exp (-3 * m.clockTolerance)
          ≤ 1 * Real.exp (-m.clockTolerance) :=
            mul_le_mul h1u he (Real.exp_pos _).le zero_le_one
        _ = Real.exp (-m.clockTolerance) := one_mul _
    have h3 : (c.missed : ℝ) * (1 - u) * m.rate * Real.exp (-3 * m.clockTolerance) ≤ B_stall := by
      have : (c.missed : ℝ) * (1 - u) * m.rate * Real.exp (-3 * m.clockTolerance)
          = (c.missed : ℝ) * m.rate * ((1 - u) * Real.exp (-3 * m.clockTolerance)) := by ring
      rw [this]
      calc _ ≤ (c.missed : ℝ) * m.rate * Real.exp (-m.clockTolerance) :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg hcm m.rate_pos.le)
        _ = B_stall := by ring
    exact h1.trans (hmissed.trans h3)
  have hB0 : 0 ≤ B_stall := by linarith
  have hshift_eq : ∀ δ : NonSender m → ℝ,
      d.gaugeShift m f (extendDelta m δ) = d.gaugeShiftM m f (extendDelta m δ) :=
    fun δ => (Draw.gaugeShiftM_eq_gaugeShift hs (extendDelta m δ)).symm
  have hshift_meas : Measurable fun δ : NonSender m → ℝ =>
      d.gaugeShiftM m f (extendDelta m δ) :=
    measurable_gaugeShiftM_extendDelta_at m f d
  have hF_meas : Measurable fun δ : NonSender m → ℝ =>
      F (d.gaugeShift m f (extendDelta m δ)) := by
    have heq : (fun δ => F (d.gaugeShift m f (extendDelta m δ)))
        = fun δ => F (d.gaugeShiftM m f (extendDelta m δ)) :=
      funext fun δ => congrArg F (hshift_eq δ)
    rw [heq]
    exact hFm.comp hshift_meas
  let H_raw : Set (NonSender m → ℝ) :=
    {δ | ENNReal.ofReal B_stall ≤ F (d.gaugeShift m f (extendDelta m δ))}
  have hHraw_m : MeasurableSet H_raw := measurableSet_le measurable_const hF_meas
  let Q : Set (NonSender m → ℝ) := shiftBox m f \ H_raw
  have hQm : MeasurableSet Q := (measurableSet_shiftBox m f).diff hHraw_m
  let H_hi : Set (NonSender m → ℝ) := shiftBox m f \ Q
  have hH_eq : H_hi = shiftBox m f ∩ H_raw := by
    ext δ; simp only [H_hi, Q, Set.mem_sdiff, Set.mem_inter_iff]; tauto
  have hHm : MeasurableSet H_hi := (measurableSet_shiftBox m f).diff hQm
  set α := (μ H_hi).toReal
  have hα0 : 0 ≤ α := ENNReal.toReal_nonneg
  have hH_int : ENNReal.ofReal (α * B_stall)
      ≤ ∫⁻ δ in H_hi, F (d.gaugeShift m f (extendDelta m δ)) ∂μ := by
    have hle : ∀ δ ∈ H_hi, ENNReal.ofReal B_stall ≤ F (d.gaugeShift m f (extendDelta m δ)) := by
      intro δ hδ; rw [hH_eq] at hδ; exact hδ.2
    calc ENNReal.ofReal (α * B_stall)
        = ENNReal.ofReal B_stall * μ H_hi := by
          rw [mul_comm, ENNReal.ofReal_mul hB0, ENNReal.ofReal_toReal (measure_ne_top μ H_hi)]
      _ = ∫⁻ _ in H_hi, ENNReal.ofReal B_stall ∂μ := (setLIntegral_const _ _).symm
      _ ≤ _ := setLIntegral_mono_ae' hHm (Eventually.of_forall hle)
  let U_feas : Set (NonSender m → ℝ) :=
    {δ | ∀ z : Edge H, shiftEdgeSplits m f s δ z ∈ Set.Ioo (0 : ℝ) 1}
  have hU_meas : MeasurableSet U_feas := by
    have heq : U_feas = ⋂ z : Edge H, {δ | shiftEdgeSplits m f s δ z ∈ Set.Ioo (0 : ℝ) 1} := by
      ext δ; simp [U_feas]
    rw [heq]
    exact MeasurableSet.iInter fun z =>
      measurableSet_Ioo.preimage
        ((measurable_pi_apply z).comp ((measurable_shiftEdgeSplits m f).comp
          ((measurable_const (a := s)).prodMk measurable_id)))
  have hU_ae : ∀ᵐ δ ∂μ, δ ∈ U_feas := by
    rw [ae_iff]
    change (fiberZ m f s)⁻¹ * (volume.withDensity (fiberWeight m f s)) U_feasᶜ = 0
    rw [withDensity_apply _ hU_meas.compl]
    have h0 : ∫⁻ δ in U_feasᶜ, fiberWeight m f s δ ∂volume = 0 :=
      setLIntegral_eq_zero hU_meas.compl fun δ hδ => by
        simp only [Set.mem_compl_iff, U_feas, Set.mem_ofPred_eq, not_forall] at hδ
        obtain ⟨z, hz⟩ := hδ
        exact fiberWeight_eq_zero_of_notMem_Ioo hz
    rw [h0, mul_zero]
  have hbox_meas : μ (shiftBox m f) = 1 := by
    have h1 := measure_add_measure_compl (μ := μ) (measurableSet_shiftBox m f)
    rw [fiberMeasure_compl_shiftBox hs_ioo, add_zero, measure_univ] at h1
    exact h1
  have hQH_disj : Disjoint Q H_hi := disjoint_sdiff_self_right
  have hQH_union : Q ∪ H_hi = shiftBox m f := Set.union_sdiff_cancel Set.sdiff_subset
  have hμQ_add : μ Q + μ H_hi = 1 := by
    rw [← measure_union hQH_disj hHm, hQH_union, hbox_meas]
  have hμQ_real : (μ Q).toReal = 1 - α := by
    have h1 := congrArg ENNReal.toReal hμQ_add
    rw [ENNReal.toReal_add (measure_ne_top μ Q) (measure_ne_top μ H_hi),
      ENNReal.toReal_one] at h1
    linarith
  have hsplit_all : ∀ δ ∈ U_feas,
      ∀ i j, d.split i j + (extendDelta m δ j - extendDelta m δ i) / f.roundTrip i j
        ∈ Set.Ioo (0 : ℝ) 1 := fun δ hδ =>
    (shiftEdgeSplits_mem_Ioo_iff hs.split_swap (fun i => hr.split_mem i i) δ).mp hδ
  have hbar_le := bayesAsymRiskAt_le_maxAsymFrameCost hs_ioo hZpos hZfin c hR
  by_cases hH_suff : 1 / 2 ≤ α ∨ bayesAsymRiskAt m f c s ≤ 2 * α * C_max
  · have h1 : bayesAsymRiskAt m f c s ≤ α * B_stall := by
      rcases hH_suff with hα_big | hbar_small
      · nlinarith
      · nlinarith
    exact (ENNReal.ofReal_le_ofReal h1).trans (hH_int.trans (setLIntegral_le_lintegral H_hi _))
  · push Not at hH_suff
    obtain ⟨hα_lt, hbar_gt⟩ := hH_suff
    have hμQ_pos : 0 < μ Q := by
      by_contra h0
      have hQ0 : μ Q = 0 := le_antisymm (not_lt.mp h0) zero_le
      rw [hQ0, ENNReal.toReal_zero] at hμQ_real
      linarith
    have hQ_good_ae : ∀ᵐ δ ∂(μ.restrict Q),
        δ ∈ U_feas ∧ d.gaugeShift m f (extendDelta m δ) ∉ N :=
      ae_restrict_of_ae (hU_ae.and hae_good)
    have hne_Q : ∃ δ₀ ∈ Q, δ₀ ∈ U_feas ∧ d.gaugeShift m f (extendDelta m δ₀) ∉ N := by
      have hsub : ∀ᵐ δ ∂(μ.restrict Q),
          δ ∈ Q ∧ δ ∈ U_feas ∧ d.gaugeShift m f (extendDelta m δ) ∉ N :=
        (ae_restrict_mem hQm).and hQ_good_ae
      by_contra hno
      push Not at hno
      rw [ae_iff] at hsub
      have huniv : {δ | ¬ (δ ∈ Q ∧ δ ∈ U_feas ∧ d.gaugeShift m f (extendDelta m δ) ∉ N)} = Set.univ := by
        ext δ; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        rintro ⟨h1, h2, h3⟩; exact h3 (hno δ h1 h2)
      rw [huniv, Measure.restrict_apply_univ] at hsub
      exact hμQ_pos.ne' hsub
    obtain ⟨δ₀, hδ₀Q, hδ₀U, hδ₀N⟩ := hne_Q
    set w := drawWorld m f hex d hr
    have hhr_δ : ∀ δ ∈ U_feas, (d.gaugeShift m f (extendDelta m δ)).Regular f :=
      fun δ hδ => hr.gaugeShift (extendDelta m δ) (hsplit_all δ hδ)
    have hhs_δ : ∀ δ ∈ U_feas, (d.gaugeShift m f (extendDelta m δ)).Shaped f :=
      fun δ hδ => hs.gaugeShift (extendDelta m δ) (hsplit_all δ hδ)
    have hworld_eq : ∀ δ (hδ : δ ∈ U_feas),
        drawWorld m f hex (d.gaugeShift m f (extendDelta m δ)) (hhr_δ δ hδ)
          = w.shiftHosts (extendDelta m δ)
              (hnet_of_gaugeShift hex hr (extendDelta m δ) fun i j => (hsplit_all δ hδ i j).1) :=
      fun δ hδ => drawWorld_gaugeShift hex hr (extendDelta m δ) (extendDelta_sender m δ)
        (hsplit_all δ hδ) (fun i j => hint i j _) (fun h => htxint h _) (fun h => hrxint h _)
    have hprog_of_Q : ∀ δ (hδQ : δ ∈ Q) (hδU : δ ∈ U_feas)
        (hδN : d.gaugeShift m f (extendDelta m δ) ∉ N),
        ∀ T : Time, ∃ n,
          T < τ.eventTime (drawWorld m f hex (d.gaugeShift m f (extendDelta m δ)) (hhr_δ δ hδU))
                lookahead n := by
      intro δ hδQ hδU hδN
      by_contra hno
      have hcost_ge : ENNReal.ofReal B_stall
          ≤ τ.cost (drawWorld m f hex (d.gaugeShift m f (extendDelta m δ)) (hhr_δ δ hδU))
              lookahead c :=
        Solution.cost_ge_of_stalled_rates τ
          (drawWorld m f hex (d.gaugeShift m f (extendDelta m δ)) (hhr_δ δ hδU))
          lookahead c hR hρlo
          (fun r => (d.gaugeShift m f (extendDelta m δ)).outAt f r 0)
          (fun r k => ((hhr_δ δ hδU).outAt_bounds r k).2)
          (fun r T => (hhr_δ δ hδU).out_unbounded r T)
          (fun r T => (hhr_δ δ hδU).asked_unbounded hex r T)
          hno
      have hFeq := (hNok _ (hhr_δ δ hδU) (hhs_δ δ hδU) hδN).1
      rw [hFeq] at hcost_ge
      exact hδQ.2 hcost_ge
    set w₀ := drawWorld m f hex (d.gaugeShift m f (extendDelta m δ₀)) (hhr_δ δ₀ hδ₀U)
    set p := τ.plays w₀ lookahead
    have hprog₀ := hprog_of_Q δ₀ hδ₀Q hδ₀U hδ₀N
    have hstep₀ : τ.WithinStep w₀ lookahead u := (hNok _ (hhr_δ δ₀ hδ₀U) (hhs_δ δ₀ hδ₀U) hδ₀N).2
    have hplays_eq : ∀ δ (hδQ : δ ∈ Q) (hδU : δ ∈ U_feas)
        (hδN : d.gaugeShift m f (extendDelta m δ) ∉ N),
        τ.plays (drawWorld m f hex (d.gaugeShift m f (extendDelta m δ)) (hhr_δ δ hδU)) lookahead
          = p := by
      intro δ hδQ hδU hδN
      have hprog_δ := hprog_of_Q δ hδQ hδU hδN
      have hw0_eq := hworld_eq δ₀ hδ₀U
      have hwδ_eq := hworld_eq δ hδU
      have hcomp := World.shiftHosts_shiftHosts w (extendDelta m δ₀) (extendDelta m δ)
        (hnet_of_gaugeShift hex hr (extendDelta m δ₀) fun i j => (hsplit_all δ₀ hδ₀U i j).1)
        (hnet_of_gaugeShift hex hr (extendDelta m δ) fun i j => (hsplit_all δ hδU i j).1)
      set wδ := drawWorld m f hex (d.gaugeShift m f (extendDelta m δ)) (hhr_δ δ hδU)
      have hnet_rel : ∀ i j t q a, w₀.network.deliver i j t q = some a →
          t + (extendDelta m δ i - extendDelta m δ₀ i)
            < w₀.network.reach i j t q + (extendDelta m δ j - extendDelta m δ₀ j) := by
        intro i j t q a ha
        dsimp only [w₀] at ha ⊢
        rw [hw0_eq] at ha ⊢
        simp only [World.shiftHosts, Option.map_eq_some_iff] at ha ⊢
        obtain ⟨a₀, ha₀, rfl⟩ := ha
        have h1 := hnet_of_gaugeShift hex hr (extendDelta m δ) (fun i j => (hsplit_all δ hδU i j).1)
          i j (t - extendDelta m δ₀ i) q a₀ ha₀
        linarith
      have hrel : wδ = w₀.shiftHosts (fun h => extendDelta m δ h - extendDelta m δ₀ h) hnet_rel := by
        have hsh_congr : ∀ {w₁ w₂ : World H R} (hw : w₁ = w₂) (Δ' : H → ℝ) h1 h2,
            w₁.shiftHosts Δ' h1 = w₂.shiftHosts Δ' h2 := by
          rintro _ _ rfl _ _ _; rfl
        exact (hwδ_eq.trans hcomp.symm).trans (hsh_congr hw0_eq.symm _ _ _)
      have hΔs : extendDelta m δ w₀.sender - extendDelta m δ₀ w₀.sender = 0 := by
        have hsnd : w₀.sender = m.sender := rfl
        rw [hsnd, extendDelta_sender, extendDelta_sender, sub_self]
      have hprog' : ∀ T : Time, ∃ n,
          T < τ.eventTime (w₀.shiftHosts (fun h => extendDelta m δ h - extendDelta m δ₀ h) hnet_rel)
                lookahead n := by
        rw [← hrel]; exact hprog_δ
      have hsh := τ.plays_shiftHosts w₀ lookahead
        (fun h => extendDelta m δ h - extendDelta m δ₀ h) hΔs hnet_rel hprog₀ hprog'
      rw [← hrel] at hsh
      exact hsh
    set τ_max := maxHostRtt m f
    obtain ⟨T, hT_pos, hT_tendsto, hT_cap, hT_paid⟩ := exists_fiber_time_seq hr hR hu0 hu1 hmissed
      (fun r k x hx => τ.nonneg_of_plays w₀ lookahead hx)
      (fun r k x y hx hy h1 h2 => by
        have := (abs_le.mp (hstep₀ r k x y hx hy h1 h2)).1
        linarith)
    let M_seq : ℕ → ℝ≥0∞ := fun k =>
      ((c.missed : ℝ≥0∞) * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        (missedBefore (p r) (Nat.find (hr.out_unbounded r (T k - maxHostRtt m f))) : ℝ≥0∞)))
        / ENNReal.ofReal (T k)
    have hM_le_cost : ∀ δ (hδQ : δ ∈ Q) (hδU : δ ∈ U_feas) (k : ℕ),
        M_seq k ≤ ((c.missed : ℝ≥0∞)
          * (drawWorld m f hex (d.gaugeShift m f (extendDelta m δ)) (hhr_δ δ hδU)).accruedOutputs
              (fun r j => (missedAt (p r) j : ℝ≥0∞)) (T k))
          / ENNReal.ofReal (T k) := by
      intro δ hδQ hδU k
      refine ENNReal.div_le_div_right (mul_le_mul_right ?_ _) _
      set wδ := drawWorld m f hex (d.gaugeShift m f (extendDelta m δ)) (hhr_δ δ hδU)
      have hout_lt : ∀ r, ∀ j ∈ Finset.range (Nat.find (hr.out_unbounded r (T k - maxHostRtt m f))),
          (wδ.speaker r).out j < T k := by
        intro r j hj
        have hj' : d.outAt f r j < T k - τ_max :=
          not_le.mp (Nat.find_min (hr.out_unbounded r (T k - maxHostRtt m f)) (Finset.mem_range.mp hj))
        have hsh : (wδ.speaker r).out j = d.outAt f r j + extendDelta m δ (m.host r) := by
          rw [show wδ = _ from hworld_eq δ hδU]; rfl
        have hdel : extendDelta m δ (m.host r) ≤ τ_max :=
          (le_abs_self _).trans (abs_extendDelta_le_maxHostRtt hδQ.1 (m.host r))
        linarith
      have hacc := wδ.sum_le_accruedOutputs (fun r j => (missedAt (p r) j : ℝ≥0∞))
        (fun r => Finset.range (Nat.find (hr.out_unbounded r (T k - maxHostRtt m f)))) hout_lt
      simpa only [missedBefore, Nat.cast_sum] using hacc
    by_cases hM_big : ENNReal.ofReal (2 * C_max) ≤ limsup M_seq atTop
    · have hQ_big : ENNReal.ofReal ((1 - α) * (2 * C_max))
          ≤ ∫⁻ δ in Q, F (d.gaugeShift m f (extendDelta m δ)) ∂μ := by
        have hpt : ∀ᵐ δ ∂(μ.restrict Q),
            ENNReal.ofReal (2 * C_max) ≤ F (d.gaugeShift m f (extendDelta m δ)) := by
          refine ((ae_restrict_mem hQm).and hQ_good_ae).mono fun δ ⟨hδQ, hδU, hδN⟩ => ?_
          set wδ := drawWorld m f hex (d.gaugeShift m f (extendDelta m δ)) (hhr_δ δ hδU)
          have hFeq := (hNok _ (hhr_δ δ hδU) (hhs_δ δ hδU) hδN).1
          have hp_eq := hplays_eq δ hδQ hδU hδN
          rw [← hFeq, Solution.cost, hp_eq]
          refine hM_big.trans ((Filter.limsup_le_limsup (Eventually.of_forall fun k =>
            hM_le_cost δ hδQ hδU k)).trans ?_)
          refine (limsup_le_longRun (fun t => (c.missed : ℝ≥0∞)
            * wδ.accruedOutputs (fun r j => (missedAt (p r) j : ℝ≥0∞)) t) hT_tendsto).trans ?_
          unfold World.cost longRun
          refine Filter.limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right
            (le_add_right le_add_self) _)
            (isCoboundedUnder_le_of_le atTop (x := 0) (fun _ => zero_le))
            (isBoundedUnder_of ⟨⊤, fun _ => le_top⟩)
        calc ENNReal.ofReal ((1 - α) * (2 * C_max))
            = ENNReal.ofReal (2 * C_max) * μ Q := by
              rw [mul_comm, ENNReal.ofReal_mul (by positivity),
                ← hμQ_real, ENNReal.ofReal_toReal (measure_ne_top μ Q)]
          _ = ∫⁻ _ in Q, ENNReal.ofReal (2 * C_max) ∂μ := (setLIntegral_const _ _).symm
          _ ≤ _ := lintegral_mono_ae hpt
      have h1 : bayesAsymRiskAt m f c s ≤ (1 - α) * (2 * C_max) := by nlinarith
      exact (ENNReal.ofReal_le_ofReal h1).trans (hQ_big.trans (setLIntegral_le_lintegral Q _))
    · have hM_ev : ∀ᶠ k in atTop, M_seq k ≤ ENNReal.ofReal (2 * C_max) :=
        (eventually_lt_of_limsup_lt (not_le.mp hM_big)
          (isBoundedUnder_of ⟨⊤, fun _ => le_top⟩)).mono fun _ hk => hk.le
      rw [Filter.eventually_atTop] at hM_ev
      obtain ⟨k₀, hk₀⟩ := hM_ev
      have hQ_int : ENNReal.ofReal (bayesAsymRiskAt m f c s - 2 * α * C_max)
          ≤ ∫⁻ δ in Q, F (d.gaugeShift m f (extendDelta m δ)) ∂μ := by
        refine fiber_asym_case2b (F_cost := fun δ => F (d.gaugeShift m f (extendDelta m δ)))
          hr hex hR hZpos hZfin hQm Set.sdiff_subset
          hα_lt hbar_gt hT_pos hT_tendsto hT_cap hT_paid hk₀ ?_
        refine ((ae_restrict_mem hQm).and hQ_good_ae).mono fun δ ⟨hδQ, hδU, hδN⟩ => ?_
        have hFeq := (hNok _ (hhr_δ δ hδU) (hhs_δ δ hδU) hδN).1
        have hp_eq := hplays_eq δ hδQ hδU hδN
        have hle_pt := fiber_pointwise_cost_le (c := c) (p := p) (δ := δ)
          (wδ := drawWorld m f hex (d.gaugeShift m f (extendDelta m δ)) (hhr_δ δ hδU))
          (T := T) (k₀ := k₀) (M_seq := M_seq)
          hr hex hR
          (hnet_of_gaugeShift hex hr (extendDelta m δ) fun i j => (hsplit_all δ hδU i j).1)
          (hworld_eq δ hδU) hT_tendsto (hM_le_cost δ hδQ hδU)
        refine hle_pt.trans_eq ?_
        rw [← hp_eq, ← Solution.cost, hFeq]
      have h2α : ENNReal.ofReal (2 * α * C_max)
          ≤ ∫⁻ δ in H_hi, F (d.gaugeShift m f (extendDelta m δ)) ∂μ :=
        (ENNReal.ofReal_le_ofReal (by nlinarith)).trans hH_int
      have hunion_int : ∫⁻ δ in Q, F (d.gaugeShift m f (extendDelta m δ)) ∂μ
            + ∫⁻ δ in H_hi, F (d.gaugeShift m f (extendDelta m δ)) ∂μ
          ≤ ∫⁻ δ, F (d.gaugeShift m f (extendDelta m δ)) ∂μ := by
        rw [← lintegral_union hHm hQH_disj]
        exact setLIntegral_le_lintegral (Q ∪ H_hi) _
      calc ENNReal.ofReal (bayesAsymRiskAt m f c s)
          = ENNReal.ofReal ((bayesAsymRiskAt m f c s - 2 * α * C_max) + 2 * α * C_max) := by
            congr 1; ring
        _ ≤ ENNReal.ofReal (bayesAsymRiskAt m f c s - 2 * α * C_max)
              + ENNReal.ofReal (2 * α * C_max) := ENNReal.ofReal_add_le
        _ ≤ ∫⁻ δ in Q, F (d.gaugeShift m f (extendDelta m δ)) ∂μ
              + ∫⁻ δ in H_hi, F (d.gaugeShift m f (extendDelta m δ)) ∂μ :=
            add_le_add hQ_int h2α
        _ ≤ ∫⁻ δ, F (d.gaugeShift m f (extendDelta m δ)) ∂μ := hunion_int

/-! ## Global peer-graph asymmetry lower bound for all `Compared` solutions -/

/-- **Peer-graph Bayes asymmetry lower bound in `StreamingWorld`:**
for every member `f` of `StreamingWorld` (with all fourteen disturbance processes
active simultaneously), every compared solution `τ` (star OR arbitrary peer-to-peer
control/timing graph!) pays at least `interiorProb m f * bayesAsymRisk m f c`
in expected cost. -/
theorem Compared.asymmetry_lower_bound
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {world : Ω → World H R} {lookahead : ℕ+} {c : Weights} {u : ℝ} {Msg : Type}
    {τ : Solution H R Msg}
    (hτ : Compared m f lookahead c u Msg τ)
    (hW : Holds m f P world)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    (hR : 0 < R) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hmissed : 12 * (R : ℝ) * maxAsymFrameCost m f c
        ≤ (c.missed : ℝ) * (1 - u) * m.rate * Real.exp (-3 * m.clockTolerance)) :
    interiorProb m f * bayesAsymRisk m f c ≤ τ.expectedCost P world lookahead c := by
  obtain ⟨D, hD, hB⟩ := hW
  have hprob := hD.prob
  have hm := hD.aemeasurable
  obtain ⟨F, N, hFm, hNm, hN0, hFeq, hNok⟩ := exists_measurableNull_of_compared hτ hex
  have hN_fiber_zero :
      ∫⁻ ω, (interiorOffsets m f).indicator
          (fun d => ∫⁻ δ, N.indicator (fun _ => (1 : ℝ≥0∞)) (d.gaugeShift m f (extendDelta m δ))
            ∂(fiberMeasure m f d.edgeSplits))
          (D ω) ∂P = 0 := by
    refine le_antisymm ?_ zero_le
    calc _ ≤ ∫⁻ ω, N.indicator (fun _ => (1 : ℝ≥0∞)) (D ω) ∂P :=
          lintegral_gaugeFiber_le hD (measurable_const.indicator hNm)
      _ = P (D ⁻¹' N) := by
          have hind_m : Measurable (N.indicator (fun _ : Draw H R => (1 : ℝ≥0∞))) :=
            measurable_const.indicator hNm
          rw [← lintegral_map' hind_m.aemeasurable hm]
          change ∫⁻ d, N.indicator (1 : Draw H R → ℝ≥0∞) d ∂(P.map D) = _
          rw [lintegral_indicator_one hNm, Measure.map_apply_of_aemeasurable hm hNm]
      _ = 0 := hN0 Ω P D hD
  have hae_N_fiber : ∀ᵐ ω ∂P, D ω ∈ interiorOffsets m f →
      ∀ᵐ δ ∂(fiberMeasure m f (D ω).edgeSplits),
        (D ω).gaugeShift m f (extendDelta m δ) ∉ N := by
    have hzero := (lintegral_eq_zero_iff' (aemeasurable_fiber_indicator hD hNm)).mp hN_fiber_zero
    filter_upwards [hzero] with ω hω hmem
    rw [Set.indicator_of_mem hmem] at hω
    have hmeas_ind : Measurable fun δ : NonSender m → ℝ =>
        N.indicator (fun _ => (1 : ℝ≥0∞)) ((D ω).gaugeShift m f (extendDelta m δ)) := by
      have heq : (fun δ => N.indicator (fun _ => (1 : ℝ≥0∞)) ((D ω).gaugeShift m f (extendDelta m δ)))
          = fun δ => N.indicator (fun _ => (1 : ℝ≥0∞)) ((D ω).gaugeShiftM m f (extendDelta m δ)) :=
        funext fun δ => by rw [Draw.gaugeShiftM_eq_gaugeShift (hD.shaped ω)]
      rw [heq]
      exact (measurable_const.indicator hNm).comp (measurable_gaugeShiftM_extendDelta_at m f (D ω))
    have h0 := (lintegral_eq_zero_iff hmeas_ind).mp hω
    filter_upwards [h0] with δ hδ
    intro hmemN
    rw [Set.indicator_of_mem hmemN] at hδ
    exact one_ne_zero hδ
  let o := refOrientation H
  have hlaw_s : P.map (fun ω => (D ω).edgeSplits) = splitPrior m := by
    have hXsm : AEMeasurable (fun ω => (D ω).edgeSplits) P :=
      measurable_edgeSplits.comp_aemeasurable hm
    have hind_s : iIndepFun (fun (z : Edge H) ω => (D ω).part o (.split z)) P :=
      (hD.independent o).precomp fun _ _ h => by injection h
    have hmap := hind_s.map_fun_eq_infinitePi_map₀ hXsm
    have _ : ∀ z : Edge H, IsProbabilityMeasure (P.map fun ω => (D ω).edgeSplits z) :=
      fun z => (Measure.isProbabilityMeasure_map_iff (hXsm.eval z)).mpr hprob
    rw [hmap, Measure.infinitePi_eq_pi]
    congr 1; funext z
    have hne : (o z).1.1 ≠ (o z).1.2 := fun he =>
      z.2 (by rw [← (o z).2, he]; exact Sym2.mk_isDiag_iff.mpr rfl)
    rw [m.edgeShape_orient o z]
    exact (hD.split_law _ _ hne).map_eq
  have hae_Z : ∀ᵐ ω ∂P,
      0 < fiberZ m f (D ω).edgeSplits ∧ fiberZ m f (D ω).edgeSplits < ⊤ := by
    have hXsm : AEMeasurable (fun ω => (D ω).edgeSplits) P :=
      measurable_edgeSplits.comp_aemeasurable hm
    have hqmp : QuasiMeasurePreserving (fun ω => (D ω).edgeSplits) P (splitPrior m) :=
      ⟨hXsm, by rw [hlaw_s]⟩
    exact (hqmp.ae (ae_fiberZ_pos_lt_top m f)).mono fun _ h => h.2
  have hpoint : ∀ᵐ ω ∂P,
      (interiorOffsets m f).indicator
        (fun d => ENNReal.ofReal (bayesAsymRiskAt m f c d.edgeSplits)) (D ω)
      ≤ (interiorOffsets m f).indicator
          (fun d => ∫⁻ δ, F (d.gaugeShift m f (extendDelta m δ))
            ∂(fiberMeasure m f d.edgeSplits)) (D ω) := by
    filter_upwards [hD.ae_regular, hD.ae_jitterCount_int_all, hD.ae_txJitterCount_int_all,
      hD.ae_rxJitterCount_int_all, hae_Z, hae_N_fiber]
      with ω hr hint htxint hrxint ⟨hZpos, hZfin⟩ hNfib
    by_cases hmem : D ω ∈ interiorOffsets m f
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
      exact fiber_asym_lower_bound hFm hex (fun d hr hs hd =>
        ⟨(hNok d hr hs hd).1, (hNok d hr hs hd).2.1⟩)
        hR hu0 hu1 hmissed hr (hD.shaped ω) hint htxint hrxint hZpos hZfin (hNfib hmem)
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]
  have hlhs : ∫⁻ ω, (interiorOffsets m f).indicator
        (fun d => ENNReal.ofReal (bayesAsymRiskAt m f c d.edgeSplits)) (D ω) ∂P
      = interiorProb m f * bayesAsymRisk m f c := by
    let S₀ : Set (Part H R) := {p | match p with | .split _ => true | _ => false}
    let S₁ : Set (Part H R) := {p | match p with | .offset _ => true | _ => false}
    have hdisj : Disjoint S₀ S₁ := Set.disjoint_left.mpr fun p h0 h1 => by
      cases p <;> simp_all [S₀, S₁]
    have hind : IndepFun (fun ω => (D ω).edgeSplits) (fun ω => (D ω).offset) P := by
      have h1 := iIndepFun.indepFun_set₀ hdisj (hD.independent o)
        fun p => (measurable_part o p).comp_aemeasurable hm
      have hφ : Measurable fun (v : (p : S₀) → p.1.Val) (z : Edge H) =>
          (v ⟨.split z, rfl⟩ : ℝ) :=
        measurable_pi_iff.mpr fun z => measurable_pi_apply (⟨.split z, rfl⟩ : S₀)
      have hψ : Measurable fun (v : (p : S₁) → p.1.Val) (h : H) =>
          (v ⟨.offset h, rfl⟩ : ℝ) :=
        measurable_pi_iff.mpr fun h => measurable_pi_apply (⟨.offset h, rfl⟩ : S₁)
      exact h1.comp hφ hψ
    let Iθ : Set (H → ℝ) := {θ | ∀ h : NonSender m,
      |θ h.1| ≤ f.offsetRange - Real.exp m.clockTolerance * f.roundTrip m.sender h.1}
    have hIθ : MeasurableSet Iθ := by
      have : Iθ = ⋂ h : NonSender m, {θ : H → ℝ | |θ h.1|
          ≤ f.offsetRange - Real.exp m.clockTolerance * f.roundTrip m.sender h.1} := by
        ext θ; simp [Iθ]
      rw [this]
      exact MeasurableSet.iInter fun h => measurableSet_le (measurable_pi_apply h.1).abs measurable_const
    have hXsm : AEMeasurable (fun ω => (D ω).edgeSplits) P :=
      measurable_edgeSplits.comp_aemeasurable hm
    have hXθm : AEMeasurable (fun ω => (D ω).offset) P :=
      measurable_draw_offset.comp_aemeasurable hm
    have hprod : P.map (fun ω => ((D ω).edgeSplits, (D ω).offset))
        = (splitPrior m).prod (P.map fun ω => (D ω).offset) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map hXsm hXθm).mp hind, hlaw_s]
    have hrew : ∀ ω, (interiorOffsets m f).indicator
          (fun d => ENNReal.ofReal (bayesAsymRiskAt m f c d.edgeSplits)) (D ω)
        = (fun q : (Edge H → ℝ) × (H → ℝ) =>
            ENNReal.ofReal (bayesAsymRiskAt m f c q.1) * Iθ.indicator (1 : (H → ℝ) → ℝ≥0∞) q.2)
          ((D ω).edgeSplits, (D ω).offset) := fun ω => by
      by_cases hmem : D ω ∈ interiorOffsets m f
      · have hmem' : (D ω).offset ∈ Iθ := hmem
        simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
      · have hmem' : (D ω).offset ∉ Iθ := hmem
        simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']
    have haem1 : AEMeasurable (fun s => ENNReal.ofReal (bayesAsymRiskAt m f c s)) (splitPrior m) :=
      aemeasurable_bayesAsymRiskAt m f c hR
    have haem2 : AEMeasurable (Iθ.indicator (1 : (H → ℝ) → ℝ≥0∞))
        (P.map fun ω => (D ω).offset) :=
      (measurable_const.indicator hIθ).aemeasurable
    have _ : IsProbabilityMeasure (P.map fun ω => (D ω).offset) :=
      (Measure.isProbabilityMeasure_map_iff hXθm).mpr hprob
    have hpair_aem : AEMeasurable
        (fun q : (Edge H → ℝ) × (H → ℝ) =>
          ENNReal.ofReal (bayesAsymRiskAt m f c q.1) * Iθ.indicator (1 : (H → ℝ) → ℝ≥0∞) q.2)
        (P.map fun ω => ((D ω).edgeSplits, (D ω).offset)) := by
      rw [hprod]
      exact (haem1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
        (haem2.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    simp_rw [hrew]
    rw [← lintegral_map' hpair_aem (hXsm.prodMk hXθm), hprod,
      lintegral_prod_mul haem1 haem2, lintegral_indicator_one hIθ,
      Measure.map_apply_of_aemeasurable hXθm hIθ]
    have hpre_eq : (fun ω => (D ω).offset) ⁻¹' Iθ = D ⁻¹' interiorOffsets m f := rfl
    rw [hpre_eq, hD.measure_interiorOffsets, mul_comm]
    rfl
  calc interiorProb m f * bayesAsymRisk m f c
      = ∫⁻ ω, (interiorOffsets m f).indicator
          (fun d => ENNReal.ofReal (bayesAsymRiskAt m f c d.edgeSplits)) (D ω) ∂P := hlhs.symm
    _ ≤ ∫⁻ ω, (interiorOffsets m f).indicator
          (fun d => ∫⁻ δ, F (d.gaugeShift m f (extendDelta m δ))
            ∂(fiberMeasure m f d.edgeSplits)) (D ω) ∂P := lintegral_mono_ae hpoint
    _ ≤ ∫⁻ ω, F (D ω) ∂P := lintegral_gaugeFiber_le hD hFm
    _ = τ.expectedCost P world lookahead c :=
        (lintegral_congr_ae (hFeq Ω P D world hD hB)).symm

end FrameBounds

end Unisono.Spec.StreamingWorld
