/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunArqDrainRunChosen
public import Unisono.Solutions.Adaptive.RunArqDrainWifiPost
public import Unisono.Solutions.Adaptive.RunArqDrainWiredBudget

/-!
# Weighted `backlogM` Splitting, Episode Scaling & Capped Renewal Chains

Provides the core episode-splitting and capped renewal-chain primitives shared by
`RunArqDrainRunP0Engine`, `RunArqDrainRunPiece0`, and `RunArqDrainRun`:

* **Section 1 — Weighted `backlogM` Splitting & Episode Scaling:**
  - `backlogM_scale_le_of_le_one`, `backlogM_sum3_le_scaled`: splits
    `H < backlogM (c₁*X₁ + c₂*X₂ + c₃*X₃) t` using `α₁ + α₂ + α₃ = 1` into independent
    single-process events, keeping `c_i ≤ α_i` unscaled.
  - `scaleTwoPhaseEpisodes`, `episodeProcess_scale`: exact scaling of any two-phase
    `EpisodeProcess` by `s > 0` via `expMeasure_map_mul`.
* **Section 2 — Capped/Point-Inserted Renewal Chain (`epSubsetCapTable_sound`):**
  extends `epSubsetTable_sound` (`RunArqDrainRunChosen`) with `PastEvent` and `EpCapMode`
  (`none`, `point`, `cap`) plus `allowed`/`always` checkpoint masks, keeping all post-`t_f`
  checkpoints 100% unscaled.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology Unisono.Spec.StreamingWorld.RunMeasurable
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Spec.GenerativeWorld (sumLaw pauseLaw)
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-! ## Section 1 — Weighted `backlogM` Splitting & Episode Scaling -/

section BacklogSplitAndScale

/-- If `0 ≤ c ≤ 1` and `0 ≤ H`, then `H < backlogM (fun u => c * X u) t` implies
`0 < c` and `H / c < backlogM X t` (zero scaling needed on `X`). -/
theorem backlogM_scale_le_of_le_one {X : Time → ℝ}
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t)
    {c H : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hH : 0 ≤ H) {t : Time}
    (hbddX : BddAbove (Set.range fun r : {r : ℚ // 0 ≤ r} =>
      X t - X (t - (r.1 : ℝ)) - (r.1 : ℝ)))
    (hgt : H < backlogM (fun u => c * X u) t) :
    0 < c ∧ H / c < backlogM X t := by
  have hrc : ∀ u, ContinuousWithinAt (fun v => c * X v) (Set.Ici u) u := fun u =>
    continuousWithinAt_const.mul (hright u)
  rw [backlogM_eq_iSup hrc] at hgt
  by_cases hbdd : BddAbove (Set.range fun q : {q : ℚ // 0 ≤ q} =>
      c * X t - c * X (t - (q.1 : ℝ)) - (q.1 : ℝ))
  · obtain ⟨⟨q, hq0⟩, hqgt⟩ := (lt_ciSup_iff hbdd).1 hgt
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq0
    have hcpos : 0 < c := by
      rcases hc0.eq_or_lt with rfl | hpos
      · simp only [zero_mul, sub_self, zero_sub] at hqgt; linarith
      · exact hpos
    refine ⟨hcpos, ?_⟩
    rw [backlogM_eq_iSup hright]
    have hq_un : H / c < X t - X (t - (q : ℝ)) - (q : ℝ) := by
      have h1 : H < c * (X t - X (t - (q : ℝ)) - (q : ℝ)) := by
        have hcq : c * (q : ℝ) ≤ (q : ℝ) := by nlinarith
        linarith
      exact (div_lt_iff₀ hcpos).2 (by linarith)
    exact lt_of_lt_of_le hq_un (le_ciSup hbddX ⟨q, hq0⟩)
  · exfalso
    rw [Real.iSup_of_not_bddAbove hbdd] at hgt
    linarith

/-- Weighted 3-term `backlogM` split: for any `α₁, α₂, α₃ > 0` with `α₁ + α₂ + α₃ = 1` and
`c₁, c₂, c₃ ≥ 0`, `H < backlogM (c₁*X₁ + c₂*X₂ + c₃*X₃) t` (`0 ≤ H`) implies at least one `i`
satisfies `0 < c_i` and `H < backlogM ((c_i / α_i) * X_i) t`. -/
theorem backlogM_sum3_le_scaled {X₁ X₂ X₃ : Time → ℝ}
    (hr₁ : ∀ t, ContinuousWithinAt X₁ (Set.Ici t) t)
    (hr₂ : ∀ t, ContinuousWithinAt X₂ (Set.Ici t) t)
    (hr₃ : ∀ t, ContinuousWithinAt X₃ (Set.Ici t) t)
    (hbdd₁ : ∀ s > 0, ∀ t, BddAbove (Set.range fun q : {q : ℚ // 0 ≤ q} =>
      s * X₁ t - s * X₁ (t - (q.1 : ℝ)) - (q.1 : ℝ)))
    (hbdd₂ : ∀ s > 0, ∀ t, BddAbove (Set.range fun q : {q : ℚ // 0 ≤ q} =>
      s * X₂ t - s * X₂ (t - (q.1 : ℝ)) - (q.1 : ℝ)))
    (hbdd₃ : ∀ s > 0, ∀ t, BddAbove (Set.range fun q : {q : ℚ // 0 ≤ q} =>
      s * X₃ t - s * X₃ (t - (q.1 : ℝ)) - (q.1 : ℝ)))
    {c₁ c₂ c₃ α₁ α₂ α₃ H : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃) (hα_sum : α₁ + α₂ + α₃ = 1) (hH : 0 ≤ H)
    {t : Time}
    (hgt : H < backlogM (fun u => c₁ * X₁ u + c₂ * X₂ u + c₃ * X₃ u) t) :
    (0 < c₁ ∧ H < backlogM (fun u => (c₁ / α₁) * X₁ u) t)
      ∨ (0 < c₂ ∧ H < backlogM (fun u => (c₂ / α₂) * X₂ u) t)
      ∨ (0 < c₃ ∧ H < backlogM (fun u => (c₃ / α₃) * X₃ u) t) := by
  let Y : Time → ℝ := fun u => c₁ * X₁ u + c₂ * X₂ u + c₃ * X₃ u
  have hrY : ∀ u, ContinuousWithinAt Y (Set.Ici u) u := fun u =>
    ((continuousWithinAt_const.mul (hr₁ u)).add (continuousWithinAt_const.mul (hr₂ u))).add
      (continuousWithinAt_const.mul (hr₃ u))
  change H < backlogM Y t at hgt
  rw [backlogM_eq_iSup hrY] at hgt
  have hbddY : BddAbove (Set.range fun q : {q : ℚ // 0 ≤ q} =>
      Y t - Y (t - (q.1 : ℝ)) - (q.1 : ℝ)) := by
    by_contra hnb
    rw [Real.iSup_of_not_bddAbove hnb] at hgt
    linarith
  obtain ⟨⟨q, hq0⟩, hqgt⟩ := (lt_ciSup_iff hbddY).1 hgt
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq0
  set d₁ := (c₁ / α₁) * X₁ t - (c₁ / α₁) * X₁ (t - (q : ℝ)) - (q : ℝ)
  set d₂ := (c₂ / α₂) * X₂ t - (c₂ / α₂) * X₂ (t - (q : ℝ)) - (q : ℝ)
  set d₃ := (c₃ / α₃) * X₃ t - (c₃ / α₃) * X₃ (t - (q : ℝ)) - (q : ℝ)
  have hcomb : Y t - Y (t - (q : ℝ)) - (q : ℝ) = α₁ * d₁ + α₂ * d₂ + α₃ * d₃ := by
    have h1 : α₁ * (c₁ / α₁) = c₁ := mul_div_cancel₀ c₁ hα₁.ne'
    have h2 : α₂ * (c₂ / α₂) = c₂ := mul_div_cancel₀ c₂ hα₂.ne'
    have h3 : α₃ * (c₃ / α₃) = c₃ := mul_div_cancel₀ c₃ hα₃.ne'
    dsimp only [Y, d₁, d₂, d₃]
    calc (c₁ * X₁ t + c₂ * X₂ t + c₃ * X₃ t)
            - (c₁ * X₁ (t - (q : ℝ)) + c₂ * X₂ (t - (q : ℝ)) + c₃ * X₃ (t - (q : ℝ))) - (q : ℝ)
        = (α₁ * (c₁ / α₁) * X₁ t - α₁ * (c₁ / α₁) * X₁ (t - (q : ℝ)))
          + (α₂ * (c₂ / α₂) * X₂ t - α₂ * (c₂ / α₂) * X₂ (t - (q : ℝ)))
          + (α₃ * (c₃ / α₃) * X₃ t - α₃ * (c₃ / α₃) * X₃ (t - (q : ℝ)))
          - (α₁ + α₂ + α₃) * (q : ℝ) := by rw [h1, h2, h3, hα_sum, one_mul]; ring
      _ = α₁ * ((c₁ / α₁) * X₁ t - (c₁ / α₁) * X₁ (t - (q : ℝ)) - (q : ℝ))
          + α₂ * ((c₂ / α₂) * X₂ t - (c₂ / α₂) * X₂ (t - (q : ℝ)) - (q : ℝ))
          + α₃ * ((c₃ / α₃) * X₃ t - (c₃ / α₃) * X₃ (t - (q : ℝ)) - (q : ℝ)) := by ring
  rw [hcomb] at hqgt
  have hle_or : H < d₁ ∨ H < d₂ ∨ H < d₃ := by
    by_contra hall; push Not at hall
    nlinarith [mul_le_mul_of_nonneg_left hall.1 hα₁.le,
      mul_le_mul_of_nonneg_left hall.2.1 hα₂.le,
      mul_le_mul_of_nonneg_left hall.2.2 hα₃.le]
  rcases hle_or with h1 | h2 | h3
  · have hc1p : 0 < c₁ := by
      rcases hc₁.eq_or_lt with rfl | hp
      · dsimp only [d₁] at h1; simp only [zero_div, zero_mul, sub_self, zero_sub] at h1; linarith
      · exact hp
    left; refine ⟨hc1p, ?_⟩
    rw [backlogM_eq_iSup (X := fun u => (c₁ / α₁) * X₁ u)
      (fun u => continuousWithinAt_const.mul (hr₁ u))]
    exact lt_of_lt_of_le h1 (le_ciSup (hbdd₁ (c₁ / α₁) (div_pos hc1p hα₁) t) ⟨q, hq0⟩)
  · have hc2p : 0 < c₂ := by
      rcases hc₂.eq_or_lt with rfl | hp
      · dsimp only [d₂] at h2; simp only [zero_div, zero_mul, sub_self, zero_sub] at h2; linarith
      · exact hp
    right; left; refine ⟨hc2p, ?_⟩
    rw [backlogM_eq_iSup (X := fun u => (c₂ / α₂) * X₂ u)
      (fun u => continuousWithinAt_const.mul (hr₂ u))]
    exact lt_of_lt_of_le h2 (le_ciSup (hbdd₂ (c₂ / α₂) (div_pos hc2p hα₂) t) ⟨q, hq0⟩)
  · have hc3p : 0 < c₃ := by
      rcases hc₃.eq_or_lt with rfl | hp
      · dsimp only [d₃] at h3; simp only [zero_div, zero_mul, sub_self, zero_sub] at h3; linarith
      · exact hp
    right; right; refine ⟨hc3p, ?_⟩
    rw [backlogM_eq_iSup (X := fun u => (c₃ / α₃) * X₃ u)
      (fun u => continuousWithinAt_const.mul (hr₃ u))]
    exact lt_of_lt_of_le h3 (le_ciSup (hbdd₃ (c₃ / α₃) (div_pos hc3p hα₃) t) ⟨q, hq0⟩)

/-- Scaling an exponential measure by `s > 0` divides its rate by `s`. -/
theorem expMeasure_map_mul {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (expMeasure r).map (fun x => s * x) = expMeasure (r / s) := by
  have hrs : 0 < r / s := div_pos hr hs
  have _ := isProbabilityMeasure_expMeasure hr
  have _ := isProbabilityMeasure_expMeasure hrs
  have hm : Measurable (fun x : ℝ => s * x) := measurable_const.mul measurable_id
  have _ : IsProbabilityMeasure ((expMeasure r).map (fun x => s * x)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hIic0 : ∀ {q : ℝ}, 0 < q → expMeasure q (Set.Iic 0) = 0 := fun {q} hq => by
    rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iic]
    change ∫⁻ y in Set.Iic 0, exponentialPDF q y = 0
    rw [lintegral_exponentialPDF_eq_antiDeriv hq 0]; simp
  have hIoi : ∀ x : ℝ, (expMeasure r).map (fun x => s * x) (Set.Ioi x)
      = expMeasure (r / s) (Set.Ioi x) := fun x => by
    rw [Measure.map_apply hm measurableSet_Ioi]
    have hpre : (fun y : ℝ => s * y) ⁻¹' Set.Ioi x = Set.Ioi (x / s) := by
      ext y; simp only [Set.mem_preimage, Set.mem_Ioi, div_lt_iff₀ hs, mul_comm y s]
    rw [hpre]
    rcases le_or_gt 0 x with hx | hx
    · rw [expMeasure_Ioi hr (div_nonneg hx hs.le), expMeasure_Ioi hrs hx]
      congr 2; ring
    · have hsub1 : Set.Ioi (0 : ℝ) ⊆ Set.Ioi (x / s) :=
        Set.Ioi_subset_Ioi (div_neg_of_neg_of_pos hx hs).le
      have hsub2 : Set.Ioi (0 : ℝ) ⊆ Set.Ioi x := Set.Ioi_subset_Ioi hx.le
      have h1 : expMeasure r (Set.Ioi (0 : ℝ)) = 1 := by
        have : Set.Ioi (0 : ℝ) = (Set.Iic 0)ᶜ := by ext y; simp
        rw [this, prob_compl_eq_one_sub measurableSet_Iic, hIic0 hr, tsub_zero]
      have h2 : expMeasure (r / s) (Set.Ioi (0 : ℝ)) = 1 := by
        have : Set.Ioi (0 : ℝ) = (Set.Iic 0)ᶜ := by ext y; simp
        rw [this, prob_compl_eq_one_sub measurableSet_Iic, hIic0 hrs, tsub_zero]
      rw [le_antisymm prob_le_one (h1 ▸ measure_mono hsub1),
        le_antisymm prob_le_one (h2 ▸ measure_mono hsub2)]
  refine Measure.ext_of_Iic _ _ fun x => ?_
  have hcompl : Set.Iic x = (Set.Ioi x)ᶜ := by ext y; simp
  rw [hcompl, prob_compl_eq_one_sub measurableSet_Ioi, prob_compl_eq_one_sub measurableSet_Ioi,
    hIoi x]

private theorem sumLaw_map_mul (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) :
    ∀ n : ℕ, (sumLaw μ n).map (fun x => s * x) = sumLaw (μ.map (fun x => s * x)) n
  | 0 => by
    have hm : Measurable (fun x : ℝ => s * x) := measurable_const.mul measurable_id
    simp [sumLaw, Measure.map_dirac' hm]
  | n + 1 => by
    have hm : Measurable (fun x : ℝ => s * x) := measurable_const.mul measurable_id
    have _ := isProb_sumLaw (F := μ) n
    have _ : IsProbabilityMeasure (μ.map (fun x => s * x)) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
    have _ := isProb_sumLaw (F := μ.map (fun x => s * x)) n
    simp only [sumLaw, Measure.conv]
    have hadd : Measurable (fun x : ℝ × ℝ => x.1 + x.2) := measurable_fst.add measurable_snd
    have hprod := Measure.map_prod_map (sumLaw μ n) μ hm hm
    rw [Measure.map_map hm hadd, ← sumLaw_map_mul μ s n, hprod,
      Measure.map_map hadd (hm.prodMap hm)]
    congr 1; funext ⟨a, b⟩; dsimp only [Function.comp_apply, Prod.map_apply]; ring

private theorem pauseLaw_map_mul (c : ℝ≥0) (μ : Measure ℝ) [IsProbabilityMeasure μ] (s : ℝ) :
    (pauseLaw c μ).map (fun x => s * x) = pauseLaw c (μ.map (fun x => s * x)) := by
  have hm : Measurable (fun x : ℝ => s * x) := measurable_const.mul measurable_id
  ext E hE
  rw [Measure.map_apply hm hE]
  unfold pauseLaw
  rw [Measure.sum_apply _ (hm hE), Measure.sum_apply _ hE]
  refine tsum_congr fun n => ?_
  simp only [smul_apply, smul_eq_mul]
  rw [← sumLaw_map_mul μ s n, Measure.map_apply hm hE]

/-- Scaling a `TwoPhaseEpisodes` jump law by `s > 0` with an explicit new tilt `tilt'`. -/
def scaleTwoPhaseEpisodes (e : TwoPhaseEpisodes) (s tilt' : ℝ) : TwoPhaseEpisodes where
  rate := e.rate
  weight := e.weight
  rate₁ := e.rate₁ / s
  rate₂ := e.rate₂ / s
  tilt := tilt'
  span := e.span * s

theorem scaleTwoPhaseEpisodes_law {e : TwoPhaseEpisodes} (hv : e.Valid) {s : ℝ} (hs : 0 < s)
    (tilt' : ℝ) :
    (scaleTwoPhaseEpisodes e s tilt').law = e.law.map (fun x => s * x) := by
  have hm : Measurable (fun x : ℝ => s * x) := measurable_const.mul measurable_id
  unfold TwoPhaseEpisodes.law scaleTwoPhaseEpisodes
  dsimp only
  rw [Measure.map_add _ _ hm, Measure.map_smul, Measure.map_smul,
    expMeasure_map_mul hv.rate₁_pos hs, expMeasure_map_mul hv.rate₂_pos hs]
  all_goals exact hm.aemeasurable

/-- Scaling an `EpisodeProcess` by `s > 0` yields an `EpisodeProcess` with scaled jump law. -/
theorem episodeProcess_scale {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {e : TwoPhaseEpisodes} (hv : e.Valid) {X : Ω → Time → ℝ}
    (hX : EpisodeProcess e.rate e.law X P) {s : ℝ} (hs : 0 < s) (tilt' : ℝ) :
    EpisodeProcess (scaleTwoPhaseEpisodes e s tilt').rate (scaleTwoPhaseEpisodes e s tilt').law
      (fun ω t => s * X ω t) P := by
  have _ := hX.prob
  have _ := hv.subExp.prob
  have hm : Measurable (fun x : ℝ => s * x) := measurable_const.mul measurable_id
  refine ⟨hX.prob, hX.rate_nonneg, fun ω => by rw [hX.zero ω, mul_zero],
    fun ω a b hab => mul_le_mul_of_nonneg_left (hX.monotone ω hab) hs.le,
    fun ω t => continuousWithinAt_const.mul (hX.rightContinuous ω t), ?_, ?_⟩
  · intro n t ht
    have hind := hX.increments n t ht
    have hcomp := hind.comp (fun _ : Fin n => fun x : ℝ => s * x) (fun _ => hm)
    convert hcomp using 2 with i
    funext ω; dsimp only [Function.comp_apply]; ring
  · intro a b hab
    have hlaw := hX.law a b hab
    have hfun : (fun ω => s * X ω b - s * X ω a)
        = (fun x => s * x) ∘ (fun ω => X ω b - X ω a) := by
      funext ω; dsimp only [Function.comp_apply]; ring
    rw [hfun, scaleTwoPhaseEpisodes_law hv hs tilt', ← pauseLaw_map_mul _ _ s]
    exact ⟨hm.comp_aemeasurable hlaw.aemeasurable, by
      rw [← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hlaw.aemeasurable,
        hlaw.map_eq]; rfl⟩

end BacklogSplitAndScale

/-! ## Section 2 — Capped & Point-Inserted Renewal Chain (`epSubsetCapTable`) -/

section EpSubsetCap

/-- A measurable event determined by a countable family of increments of `X` on `(-∞, t₀]`. -/
structure PastEvent {Ω : Type*} (X : Ω → Time → ℝ) (t₀ : Time) (E : Set Ω) : Prop where
  exists_repr : ∃ (ι : Type) (_ : Countable ι) (a b : ι → Time) (U : Set (ι → ℝ)),
    MeasurableSet U ∧ (∀ p, a p ≤ b p ∧ b p ≤ t₀)
    ∧ E = (fun ω p => X ω (b p) - X ω (a p)) ⁻¹' U

theorem PastEvent.univ {Ω : Type*} (X : Ω → Time → ℝ) (t₀ : Time) :
    PastEvent X t₀ Set.univ :=
  ⟨⟨PEmpty, inferInstance, PEmpty.elim, PEmpty.elim, Set.univ, MeasurableSet.univ,
    fun p => p.elim, rfl⟩⟩

theorem PastEvent.mono {Ω : Type*} {X : Ω → Time → ℝ} {t₀ t₁ : Time} {E : Set Ω}
    (h : PastEvent X t₀ E) (hle : t₀ ≤ t₁) : PastEvent X t₁ E := by
  obtain ⟨ι, hι, a, b, U, hU, hab, rfl⟩ := h.exists_repr
  exact ⟨⟨ι, hι, a, b, U, hU, fun p => ⟨(hab p).1, (hab p).2.trans hle⟩, rfl⟩⟩

theorem PastEvent.inter {Ω : Type*} {X : Ω → Time → ℝ} {t₀ : Time} {E₁ E₂ : Set Ω}
    (h₁ : PastEvent X t₀ E₁) (h₂ : PastEvent X t₀ E₂) : PastEvent X t₀ (E₁ ∩ E₂) := by
  obtain ⟨ι₁, hι₁, a₁, b₁, U₁, hU₁, hab₁, rfl⟩ := h₁.exists_repr
  obtain ⟨ι₂, hι₂, a₂, b₂, U₂, hU₂, hab₂, rfl⟩ := h₂.exists_repr
  refine ⟨⟨ι₁ ⊕ ι₂, inferInstance, Sum.elim a₁ a₂, Sum.elim b₁ b₂,
    {f | (fun p => f (Sum.inl p)) ∈ U₁ ∧ (fun p => f (Sum.inr p)) ∈ U₂}, ?_, ?_, ?_⟩⟩
  · exact ((measurable_pi_iff.2 fun p => measurable_pi_apply (Sum.inl p)) hU₁).inter
      ((measurable_pi_iff.2 fun p => measurable_pi_apply (Sum.inr p)) hU₂)
  · rintro (p | p); exact hab₁ p; exact hab₂ p
  · ext ω; simp

theorem PastEvent.measurableSet {Ω : Type*} [MeasurableSpace Ω] {X : Ω → Time → ℝ}
    (hXm : Measurable X) {t₀ : Time} {E : Set Ω} (h : PastEvent X t₀ E) : MeasurableSet E := by
  obtain ⟨ι, _, a, b, U, hU, _, rfl⟩ := h.exists_repr
  exact (measurable_pi_iff.2 fun p =>
    ((measurable_pi_apply (b p)).comp hXm).sub ((measurable_pi_apply (a p)).comp hXm)) hU

theorem PastEvent.backlogM_scale_gt {Ω : Type*} {X : Ω → Time → ℝ}
    (hrc : ∀ ω t, ContinuousWithinAt (X ω) (Set.Ici t) t) (s : ℝ) (t₀ H : Time) :
    PastEvent X t₀ {ω | H < backlogM (fun u => s * X ω u) t₀} := by
  let ι := {q : ℚ // 0 ≤ q}
  refine ⟨⟨ι, inferInstance, fun q => t₀ - (q.1 : ℝ), fun _ => t₀,
    {f : ι → ℝ | H < ⨆ q : ι, s * f q - (q.1 : ℝ)}, ?_, ?_, ?_⟩⟩
  · exact measurableSet_Ioi.preimage (Measurable.iSup fun q =>
      (measurable_const.mul (measurable_pi_apply q)).sub measurable_const)
  · intro q; have hq0 : (0 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast q.2
    exact ⟨by linarith, le_rfl⟩
  · ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [backlogM_eq_iSup (X := fun u => s * X ω u)
      (fun u => continuousWithinAt_const.mul (hrc ω u))]
    have hfn : (fun q : ι => s * X ω t₀ - s * X ω (t₀ - (q.1 : ℝ)) - (q.1 : ℝ))
        = fun q : ι => s * (X ω t₀ - X ω (t₀ - (q.1 : ℝ))) - (q.1 : ℝ) := by
      funext q; ring
    rw [hfn]

theorem PastEvent.epSum {Ω : Type*} {X : Ω → Time → ℝ}
    (hrc : ∀ ω t, ContinuousWithinAt (X ω) (Set.Ici t) t)
    {k : ℕ} (S : Finset (Fin k)) (a b h : Fin k → ℝ) {t₀ : Time}
    (hab : ∀ i ∈ S, a i ≤ b i) (hb : ∀ i ∈ S, b i ≤ t₀) :
    PastEvent X t₀ {ω | ∀ i ∈ S, h i < backlogM (X ω) (a i) + (X ω (b i) - X ω (a i))} := by
  let ι := (Fin k × {q : ℚ // 0 ≤ q}) ⊕ Fin k
  let a₁ : ι → Time
    | Sum.inl (i, q) => if i ∈ S then a i - (q.1 : ℝ) else t₀
    | Sum.inr i => if i ∈ S then a i else t₀
  let b₁ : ι → Time
    | Sum.inl (i, _) => if i ∈ S then a i else t₀
    | Sum.inr i => if i ∈ S then b i else t₀
  let U : Set (ι → ℝ) := ⋂ i ∈ S,
    {f | h i < (⨆ q : {q : ℚ // 0 ≤ q}, f (Sum.inl (i, q)) - (q.1 : ℝ)) + f (Sum.inr i)}
  refine ⟨⟨ι, inferInstance, a₁, b₁, U, ?_, ?_, ?_⟩⟩
  · refine Finset.measurableSet_biInter S fun i _ => ?_
    change MeasurableSet ((fun f : ι → ℝ =>
      (⨆ q : {q : ℚ // 0 ≤ q}, f (Sum.inl (i, q)) - (q.1 : ℝ)) + f (Sum.inr i)) ⁻¹' Set.Ioi (h i))
    exact measurableSet_Ioi.preimage ((Measurable.iSup fun q =>
      (measurable_pi_apply (Sum.inl (i, q))).sub measurable_const).add
      (measurable_pi_apply (Sum.inr i)))
  · rintro (⟨i, q⟩ | i)
    · dsimp only [a₁, b₁]; split_ifs with hi
      · have hq0 : (0 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast q.2
        exact ⟨by linarith, (hab i hi).trans (hb i hi)⟩
      · exact ⟨le_rfl, le_rfl⟩
    · dsimp only [a₁, b₁]; split_ifs with hi
      · exact ⟨hab i hi, hb i hi⟩
      · exact ⟨le_rfl, le_rfl⟩
  · ext ω
    simp only [Set.mem_preimage, U, Set.mem_iInter, Set.mem_ofPred_eq]
    refine forall₂_congr fun i hi => ?_
    simp only [a₁, b₁, hi, ↓reduceIte]
    rw [backlogM_eq_iSup (hrc ω)]

private theorem PastEvent.indep_gap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {rate : ℝ} {μ : Measure ℝ} {X : Ω → Time → ℝ} (hX : EpisodeProcess rate μ X P)
    {cut g : Time} (hg : 0 ≤ g) {E : Set Ω} (hE : PastEvent X cut E)
    {S₁ : Set ℝ} {S₂ : Set (ℝ × ℝ)} (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂) :
    P ((E ∩ (fun ω => backlogM (X ω) cut) ⁻¹' S₁)
        ∩ (fun ω => (X ω (cut + g) - X ω cut, backlogOn (X ω) cut g)) ⁻¹' S₂)
      = P (E ∩ (fun ω => backlogM (X ω) cut) ⁻¹' S₁)
        * P ((fun ω => (X ω (cut + g) - X ω cut, backlogOn (X ω) cut g)) ⁻¹' S₂) := by
  obtain ⟨ι₀, hι₀, a₀, b₀, U₀, hU₀, hab₀, rfl⟩ := hE.exists_repr
  let ι₁ := ι₀ ⊕ {q : ℚ // 0 ≤ q}
  let a₁ : ι₁ → Time
    | Sum.inl p => a₀ p
    | Sum.inr q => cut - (q.1 : ℝ)
  let b₁ : ι₁ → Time
    | Sum.inl p => b₀ p
    | Sum.inr _ => cut
  let ι₂ := Unit ⊕ {q : ℚ // 0 ≤ q ∧ ((q : ℚ) : ℝ) ≤ g}
  let a₂ : ι₂ → Time
    | Sum.inl () => cut
    | Sum.inr q => cut + g - (q.1 : ℝ)
  let b₂ : ι₂ → Time
    | Sum.inl () => cut + g
    | Sum.inr _ => cut + g
  have h₁ : ∀ p : ι₁, a₁ p ≤ b₁ p ∧ b₁ p ≤ cut := by
    rintro (p | q)
    · exact hab₀ p
    · have hq0 : (0 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast q.2
      exact ⟨by dsimp only [a₁, b₁]; linarith, le_rfl⟩
  have h₂ : ∀ p : ι₂, cut ≤ a₂ p ∧ a₂ p ≤ b₂ p := by
    rintro (⟨⟩ | q)
    · exact ⟨le_rfl, by dsimp only [a₂, b₂]; linarith⟩
    · have hq0 : (0 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast q.2.1
      exact ⟨by dsimp only [a₂]; linarith [q.2.2], by dsimp only [a₂, b₂]; linarith⟩
  have hind := indepFun_past_future_increments hX cut a₁ b₁ a₂ b₂ h₁ h₂
  let T₁ : Set (ι₁ → ℝ) := {f | (fun p => f (Sum.inl p)) ∈ U₀
    ∧ (⨆ q : {q : ℚ // 0 ≤ q}, f (Sum.inr q) - (q.1 : ℝ)) ∈ S₁}
  have hT₁ : MeasurableSet T₁ :=
    ((measurable_pi_iff.2 fun p => measurable_pi_apply (Sum.inl p)) hU₀).inter
      ((Measurable.iSup fun q => (measurable_pi_apply (Sum.inr q)).sub measurable_const) hS₁)
  let φ₂ : (ι₂ → ℝ) → ℝ × ℝ := fun f =>
    (f (Sum.inl ()), ⨆ q : {q : ℚ // 0 ≤ q ∧ ((q : ℚ) : ℝ) ≤ g}, f (Sum.inr q) - (q.1 : ℝ))
  have hφ₂ : Measurable φ₂ := (measurable_pi_apply (Sum.inl ())).prodMk
    (Measurable.iSup fun q => (measurable_pi_apply (Sum.inr q)).sub measurable_const)
  have hpre₁ : (fun ω p => X ω (b₁ p) - X ω (a₁ p)) ⁻¹' T₁
      = ((fun ω p => X ω (b₀ p) - X ω (a₀ p)) ⁻¹' U₀) ∩ (fun ω => backlogM (X ω) cut) ⁻¹' S₁ := by
    ext ω; simp only [Set.mem_preimage, Set.mem_inter_iff, T₁, Set.mem_ofPred_eq, a₁, b₁]
    rw [backlogM_eq_iSup (hX.rightContinuous ω)]
  have hpre₂ : (fun ω p => X ω (b₂ p) - X ω (a₂ p)) ⁻¹' (φ₂ ⁻¹' S₂)
      = (fun ω => (X ω (cut + g) - X ω cut, backlogOn (X ω) cut g)) ⁻¹' S₂ := by
    ext ω; simp only [Set.mem_preimage, φ₂, a₂, b₂]
    rw [backlogOn_eq_iSup (hX.rightContinuous ω)]
  rw [← hpre₁, ← hpre₂]
  exact hind.measure_inter_preimage_eq_mul T₁ (φ₂ ⁻¹' S₂) hT₁ (hφ₂ hS₂)

private theorem PastEvent.indep_inc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {rate : ℝ} {μ : Measure ℝ} {X : Ω → Time → ℝ} (hX : EpisodeProcess rate μ X P)
    {a b : Time} (hab : a ≤ b) {E : Set Ω} (hE : PastEvent X a E)
    {S₁ S₂ : Set ℝ} (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂) :
    P ((E ∩ (fun ω => backlogM (X ω) a) ⁻¹' S₁) ∩ (fun ω => X ω b - X ω a) ⁻¹' S₂)
      = P (E ∩ (fun ω => backlogM (X ω) a) ⁻¹' S₁) * P ((fun ω => X ω b - X ω a) ⁻¹' S₂) := by
  have hg : 0 ≤ b - a := sub_nonneg.2 hab
  have h := hE.indep_gap hX hg hS₁ (measurable_fst hS₂)
  have hab_eq : a + (b - a) = b := add_sub_cancel a b
  simpa only [hab_eq, Set.preimage_preimage] using h

private theorem pauseLaw_twoPhase_Ioi_mono_w {e : TwoPhaseEpisodes} (hv : e.Valid)
    {w₁ w₂ : ℝ} (hw1 : 0 ≤ w₁) (hw : w₁ ≤ w₂) (u : ℝ) :
    pauseLaw (Real.toNNReal (e.rate * w₁)) e.law (Set.Ioi u)
      ≤ pauseLaw (Real.toNNReal (e.rate * w₂)) e.law (Set.Ioi u) := by
  have _ := hv.subExp.prob
  have hc_add : Real.toNNReal (e.rate * w₂)
      = Real.toNNReal (e.rate * (w₂ - w₁)) + Real.toNNReal (e.rate * w₁) := by
    ext; simp only [NNReal.coe_add,
      Real.coe_toNNReal _ (mul_nonneg hv.rate_nonneg (hw1.trans hw)),
      Real.coe_toNNReal _ (mul_nonneg hv.rate_nonneg hw1),
      Real.coe_toNNReal _ (mul_nonneg hv.rate_nonneg (sub_nonneg.2 hw))]
    ring
  have _ : IsProbabilityMeasure (pauseLaw (Real.toNNReal (e.rate * w₁)) e.law) :=
    ⟨Unisono.Spec.GenerativeWorld.pauseLaw_univ _ e.law⟩
  have _ : IsProbabilityMeasure (pauseLaw (Real.toNNReal (e.rate * (w₂ - w₁))) e.law) :=
    ⟨Unisono.Spec.GenerativeWorld.pauseLaw_univ _ e.law⟩
  rw [hc_add, pauseLaw_add_eq_conv, conv_Ioi_eq_lintegral]
  have hIio : e.law (Set.Iio 0) = 0 := by
    have h1 := (expMeasure_subExp hv.rate₁_pos hv.tilt_pos hv.tilt_lt₁).nonneg
    have h2 := (expMeasure_subExp hv.rate₂_pos hv.tilt_pos hv.tilt_lt₂).nonneg
    simp [TwoPhaseEpisodes.law, h1, h2]
  have hnn : ∀ᵐ y ∂(pauseLaw (Real.toNNReal (e.rate * (w₂ - w₁))) e.law), 0 ≤ y := by
    rw [ae_iff]
    have hset : {a : ℝ | ¬ 0 ≤ a} = Set.Iio 0 := by ext x; simp
    rw [hset]; unfold pauseLaw; rw [Measure.sum_apply _ measurableSet_Iio]
    exact tsum_eq_zero_iff.2 fun n => by simp [smul_apply, smul_eq_mul, sumLaw_Iio_zero hIio n]
  calc pauseLaw (Real.toNNReal (e.rate * w₁)) e.law (Set.Ioi u)
      = ∫⁻ _y, pauseLaw (Real.toNNReal (e.rate * w₁)) e.law (Set.Ioi u)
          ∂(pauseLaw (Real.toNNReal (e.rate * (w₂ - w₁))) e.law) := by
        rw [lintegral_const, measure_univ, mul_one]
    _ ≤ ∫⁻ y, pauseLaw (Real.toNNReal (e.rate * w₁)) e.law (Set.Ioi (u - y))
          ∂(pauseLaw (Real.toNNReal (e.rate * (w₂ - w₁))) e.law) :=
        lintegral_mono_ae (hnn.mono fun y hy => measure_mono (Set.Ioi_subset_Ioi (by linarith)))

/-- Optional extra constraint at a single time `t_f` on one episode coordinate:
* `none`: ordinary `epSubsetTable`.
* `point t_f h_f`: exact unscaled point threshold `h_f < backlogM X t_f` inserted at `t_f`.
* `cap t_f p_cap`: clamps `(pE, q)` at `t_f` by `p_cap` for any `PastEvent X t_f Extra`. -/
inductive EpCapMode where
  | none
  | point (t_f h_f : ℝ)
  | cap (t_f p_cap : ℝ)

/-- Fold `epChainStep` starting from an arbitrary initial `(p₀, f₀)` state. -/
def epChainStateFrom (e : TwoPhaseEpisodes) (M N_ab kmax : ℕ) (vs : ℕ → ℝ)
    (init : ℝ × (ℕ → ℝ)) : List (ℝ × ℝ × ℝ × ℝ) → ℝ × (ℕ → ℝ)
  | [] => init
  | (w_max, g_min, g_max, h) :: rest =>
    epChainStep e M N_ab kmax vs (epChainStateFrom e M N_ab kmax vs init rest)
      w_max g_min g_max h

theorem epChainStateFrom_nonneg {e : TwoPhaseEpisodes} (hv : e.Valid) (M N_ab kmax : ℕ)
    {vs : ℕ → ℝ} {init : ℝ × (ℕ → ℝ)} (hi1 : 0 ≤ init.1) (hi2 : ∀ r ≤ M, 0 ≤ init.2 r)
    (cps : List (ℝ × ℝ × ℝ × ℝ)) :
    0 ≤ (epChainStateFrom e M N_ab kmax vs init cps).1
      ∧ ∀ r ≤ M, 0 ≤ (epChainStateFrom e M N_ab kmax vs init cps).2 r := by
  have hlonger_nn : ∀ u : ℝ, 0 ≤ e.longer (fun z => Real.exp (-z)) u := fun u => by
    unfold TwoPhaseEpisodes.longer TwoPhaseEpisodes.load TwoPhaseEpisodes.mean
    have h1 := hv.rate_nonneg; have h2 := hv.weight_nonneg
    have h3 := hv.one_sub_weight_nonneg; have h4 := hv.rate₁_pos
    have h5 := hv.rate₂_pos; have h6 := hv.ratio_nonneg; have h7 := hv.ratio_lt_one
    positivity
  induction cps with
  | nil => exact ⟨hi1, hi2⟩
  | cons cp rest ih =>
    rcases cp with ⟨wm, gmin, gmax, hm⟩
    unfold epChainStateFrom epChainStep
    have hfg : ∀ r ≤ M, 0 ≤ epStepGapGen M vs (fun u => twoPhasePoisTail e gmax u N_ab kmax)
        (fun u => min (twoPhasePoisTail e gmax u N_ab kmax) (e.longer (fun z => Real.exp (-z)) u))
        gmin (epChainStateFrom e M N_ab kmax vs init rest).1
        (epChainStateFrom e M N_ab kmax vs init rest).2 r :=
      fun r _ => epStepGapGen_nn ih.1 (ih.2 M le_rfl)
        (fun u => le_min (twoPhasePoisTail_nonneg hv N_ab kmax) (hlonger_nn u))
        (fun u => (min_le_left _ _).trans (twoPhasePoisTail_le_one e gmax u N_ab kmax)) r
    have h1 := epStepSumGen_nn (vs := vs) ih.1 (hfg M le_rfl)
      (fun u => twoPhasePoisTail_nonneg hv N_ab kmax)
      (fun u => twoPhasePoisTail_le_one e wm u N_ab kmax) hm
    refine ⟨h1, fun r _ => le_min h1 (le_min
      (epStepGapGen_nn ih.1 (hfg M le_rfl)
        (fun u => le_min (twoPhasePoisTail_nonneg hv N_ab kmax) (hlonger_nn u))
        (fun u => (min_le_left _ _).trans (twoPhasePoisTail_le_one e wm u N_ab kmax)) r)
      (epStepSumGen_nn (vs := vs) ih.1 (hfg M le_rfl)
        (fun u => twoPhasePoisTail_nonneg hv N_ab kmax)
        (fun u => twoPhasePoisTail_le_one e wm u N_ab kmax) (max hm (vs r))))⟩

/-- Soundness of `epChainStateFrom` on the `PastEvent` sum event starting from `(E₀, init)` at
`t₀`. -/
theorem epChainStateFrom_sum_sound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {e : TwoPhaseEpisodes} (hv : e.Valid) {X : Ω → Time → ℝ}
    (hX : EpisodeProcess e.rate e.law X P) (hXm : Measurable X)
    {M N_ab kmax : ℕ} (hN : 1 ≤ N_ab) {vs : ℕ → ℝ} (hvs0 : vs 0 = 0)
    (hvs_mono : ∀ i j, i ≤ j → j ≤ M → vs i ≤ vs j)
    {t₀ : Time} {E₀ : Set Ω} (hE₀_past : PastEvent X t₀ E₀)
    {init : ℝ × (ℕ → ℝ)} (hi1 : 0 ≤ init.1) (hi2 : ∀ r ≤ M, 0 ≤ init.2 r)
    (hPE₀ : P E₀ ≤ ENNReal.ofReal init.1)
    (hB₀ : ∀ r ≤ M, P (E₀ ∩ {ω | vs r < backlogM (X ω) t₀}) ≤ ENNReal.ofReal (init.2 r))
    {k : ℕ} (a b h w_max g_min g_max : Fin k → ℝ)
    (hab : ∀ i, a i ≤ b i) (hw_eq : ∀ i, b i - a i = w_max i)
    (hg0_lo : ∀ h0 : 0 < k, g_min ⟨0, h0⟩ ≤ a ⟨0, h0⟩ - t₀)
    (hg0_hi : ∀ h0 : 0 < k, a ⟨0, h0⟩ - t₀ ≤ g_max ⟨0, h0⟩)
    (hg_lo : ∀ (i : ℕ) (hi : i + 1 < k), g_min ⟨i + 1, hi⟩ ≤ a ⟨i + 1, hi⟩ - b ⟨i, by omega⟩)
    (hg_hi : ∀ (i : ℕ) (hi : i + 1 < k), a ⟨i + 1, hi⟩ - b ⟨i, by omega⟩ ≤ g_max ⟨i + 1, hi⟩)
    (hg_nn : ∀ i, 0 ≤ g_min i) (hh0 : ∀ i, 0 ≤ h i) :
    let cps := (List.ofFn fun i : Fin k => (w_max i, g_min i, g_max i, h i)).reverse
    let st := epChainStateFrom e M N_ab kmax vs init cps
    let E_k := E₀ ∩ {ω | ∀ i : Fin k, h i < backlogM (X ω) (a i) + (X ω (b i) - X ω (a i))}
    P E_k ≤ ENNReal.ofReal st.1
      ∧ (∀ hk : 0 < k, ∀ r ≤ M,
          P (E_k ∩ {ω | vs r < backlogM (X ω) (b ⟨k - 1, by omega⟩)})
            ≤ ENNReal.ofReal (st.2 r)) := by
  have _ := hX.prob
  have _ := hv.subExp.prob
  have hEexp : ∀ x, 0 ≤ x → Real.exp (-x) ≤ Real.exp (-x) := fun _ _ => le_rfl
  have hlonger_nn : ∀ u : ℝ, 0 ≤ e.longer (fun z => Real.exp (-z)) u := fun u => by
    unfold TwoPhaseEpisodes.longer TwoPhaseEpisodes.load TwoPhaseEpisodes.mean
    have h1 := hv.rate_nonneg; have h2 := hv.weight_nonneg
    have h3 := hv.one_sub_weight_nonneg; have h4 := hv.rate₁_pos
    have h5 := hv.rate₂_pos; have h6 := hv.ratio_nonneg; have h7 := hv.ratio_lt_one
    positivity
  have hX_path : ∀ᵐ ω ∂P, Monotone (X ω)
      ∧ (∀ t, ContinuousWithinAt (X ω) (Set.Ici t) t) ∧ GenerativeWorld.Tame (X ω) :=
    (ae_tame_of_subExp hX hv.subExp ((div_lt_one hv.tilt_pos).1 hv.ratio_lt_one)).mono fun ω ht =>
      ⟨hX.monotone ω, hX.rightContinuous ω, ht⟩
  have hpref : ∀ m (hm_le : m ≤ k),
      let cps_m := (List.ofFn fun i : Fin m =>
        (w_max ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩, g_min ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩,
         g_max ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩, h ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩)).reverse
      let st := epChainStateFrom e M N_ab kmax vs init cps_m
      let E_m := E₀ ∩ {ω | ∀ i : Fin m,
        h ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩
          < backlogM (X ω) (a ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩)
            + (X ω (b ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩) - X ω (a ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩))}
      0 ≤ st.1 ∧ (∀ r ≤ M, 0 ≤ st.2 r)
      ∧ P E_m ≤ ENNReal.ofReal st.1
      ∧ (∀ (hm0 : 0 < m), ∀ r ≤ M,
          P (E_m ∩ {ω | vs r < backlogM (X ω) (b ⟨m - 1, lt_of_lt_of_le (by omega) hm_le⟩)})
            ≤ ENNReal.ofReal (st.2 r)) := by
    intro m hm_le
    induction m with
    | zero =>
      dsimp only
      have hE0 : (E₀ ∩ {ω | ∀ i : Fin 0, h ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩
          < backlogM (X ω) (a ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩)
            + (X ω (b ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩)
              - X ω (a ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩))}) = E₀ := by ext ω; simp
      rw [hE0]
      exact ⟨hi1, hi2, hPE₀, fun h0 => absurd h0 (lt_irrefl 0)⟩
    | succ m ih =>
      have hlt_m : m < k := hm_le
      obtain ⟨hp_nn, hf_nn, hPE_prev, hB_prev⟩ := ih (Nat.le_of_lt hlt_m)
      dsimp only
      set cps_prev := (List.ofFn fun i : Fin m =>
        (w_max ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt hlt_m)⟩,
         g_min ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt hlt_m)⟩,
         g_max ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt hlt_m)⟩,
         h ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt hlt_m)⟩)).reverse
      set prev := epChainStateFrom e M N_ab kmax vs init cps_prev
      set E_prev := E₀ ∩ {ω | ∀ i : Fin m,
        h ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt hlt_m)⟩
          < backlogM (X ω) (a ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt hlt_m)⟩)
            + (X ω (b ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt hlt_m)⟩)
              - X ω (a ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt hlt_m)⟩))}
      set t_prev : Time := if hm0 : 0 < m then b ⟨m - 1, by omega⟩ else t₀
      have hst_eq : epChainStateFrom e M N_ab kmax vs init
            ((List.ofFn fun i : Fin (m + 1) =>
              (w_max ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩, g_min ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩,
               g_max ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩, h ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩)).reverse)
          = epChainStep e M N_ab kmax vs prev (w_max ⟨m, hlt_m⟩) (g_min ⟨m, hlt_m⟩)
              (g_max ⟨m, hlt_m⟩) (h ⟨m, hlt_m⟩) := by
        have hcons : (List.ofFn fun i : Fin (m + 1) =>
              (w_max ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩, g_min ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩,
               g_max ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩, h ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩)).reverse
            = (w_max ⟨m, hlt_m⟩, g_min ⟨m, hlt_m⟩, g_max ⟨m, hlt_m⟩, h ⟨m, hlt_m⟩) :: cps_prev := by
          dsimp only [cps_prev]
          rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
            List.singleton_append]; rfl
        rw [hcons]; rfl
      set wm := w_max ⟨m, hlt_m⟩
      set gmin := g_min ⟨m, hlt_m⟩
      set gmax := g_max ⟨m, hlt_m⟩
      set hm_thr := h ⟨m, hlt_m⟩
      set am := a ⟨m, hlt_m⟩
      set bm := b ⟨m, hlt_m⟩
      have hgap_lo : gmin ≤ am - t_prev := by
        dsimp only [t_prev]; split_ifs with hm0
        · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0.ne'; exact hg_lo m' hlt_m
        · have hm_eq : m = 0 := by omega
          subst hm_eq; exact hg0_lo hlt_m
      have hgap_hi : am - t_prev ≤ gmax := by
        dsimp only [t_prev]; split_ifs with hm0
        · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0.ne'; exact hg_hi m' hlt_m
        · have hm_eq : m = 0 := by omega
          subst hm_eq; exact hg0_hi hlt_m
      have hg_act : 0 ≤ am - t_prev := (hg_nn ⟨m, hlt_m⟩).trans hgap_lo
      have ht_le_am : t_prev ≤ am := by linarith
      have hw_act : 0 ≤ bm - am := sub_nonneg.2 (hab ⟨m, hlt_m⟩)
      have hstep_b : ∀ p q : ℕ, (hp : p ≤ q) → (hq : q < k) → b ⟨p, by omega⟩ ≤ b ⟨q, hq⟩ := by
        intro p q hp hq; induction q with
        | zero => have : p = 0 := by omega
                  subst this; exact le_rfl
        | succ q' ihq =>
          rcases eq_or_lt_of_le hp with rfl | hlt'
          · exact le_rfl
          · have h1 := ihq (by omega) (by omega)
            have h2 := (hg_nn ⟨q' + 1, hq⟩).trans (hg_lo q' hq)
            linarith [hab ⟨q' + 1, hq⟩]
      have ht0_le : t₀ ≤ t_prev := by
        dsimp only [t_prev]; split_ifs with hm0
        · have h0 := (hg_nn ⟨0, by omega⟩).trans (hg0_lo (by omega))
          linarith [hab ⟨0, by omega⟩, hstep_b 0 (m - 1) (Nat.zero_le _) (by omega)]
        · exact le_rfl
      have hE_prev_past : PastEvent X t_prev E_prev := by
        have hsum_past := PastEvent.epSum hX.rightContinuous (Finset.univ : Finset (Fin m))
          (fun i => a ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt hlt_m)⟩)
          (fun i => b ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt hlt_m)⟩)
          (fun i => h ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt hlt_m)⟩)
          (t₀ := t_prev)
          (fun i _ => hab _)
          (fun i _ => by
            have hm0 : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
            have ht : t_prev = b ⟨m - 1, by omega⟩ := by dsimp only [t_prev]; exact dite_eq_left hm0
            rw [ht]; exact hstep_b i.1 (m - 1) (by omega) (by omega))
        have hsum_eq : {ω | ∀ i ∈ (Finset.univ : Finset (Fin m)),
              h ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt hlt_m)⟩
                < backlogM (X ω) (a ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt hlt_m)⟩)
                  + (X ω (b ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt hlt_m)⟩)
                    - X ω (a ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt hlt_m)⟩))}
            = {ω | ∀ i : Fin m, h ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt hlt_m)⟩
                < backlogM (X ω) (a ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt hlt_m)⟩)
                  + (X ω (b ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt hlt_m)⟩)
                    - X ω (a ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt hlt_m)⟩))} := by ext ω; simp
        rw [hsum_eq] at hsum_past
        exact (hE₀_past.mono ht0_le).inter hsum_past
      have hE_prev_m : MeasurableSet E_prev := hE_prev_past.measurableSet hXm
      have hB_prev_tp : ∀ r ≤ M, P (E_prev ∩ {ω | vs r < backlogM (X ω) t_prev})
          ≤ ENNReal.ofReal (prev.2 r) := fun r hr => by
        dsimp only [t_prev]; split_ifs with hm0
        · exact hB_prev hm0 r hr
        · have hm_eq : m = 0 := by omega
          subst hm_eq
          have hEeq : E_prev = E₀ := by ext ω; simp [E_prev]
          rw [hEeq]; exact hB₀ r hr
      let F_gap := fun u => twoPhasePoisTail e gmax u N_ab kmax
      let F_on := fun u => min (F_gap u) (e.longer (fun z => Real.exp (-z)) u)
      let f_g := fun r => epStepGapGen M vs F_gap F_on gmin prev.1 prev.2 r
      let F_win := fun u => twoPhasePoisTail e wm u N_ab kmax
      have hFgap_nn : ∀ u, 0 ≤ F_gap u := fun _ => twoPhasePoisTail_nonneg hv N_ab kmax
      have hFgap_le1 : ∀ u, F_gap u ≤ 1 := fun _ => twoPhasePoisTail_le_one e gmax _ N_ab kmax
      have hFgap_anti : Antitone F_gap := twoPhasePoisTail_antitone hv N_ab kmax hN
      have hFon_nn : ∀ u, 0 ≤ F_on u := fun u => le_min (hFgap_nn u) (hlonger_nn u)
      have hFon_le : ∀ u, F_on u ≤ F_gap u := fun u => min_le_left _ _
      have hFwin_nn : ∀ u, 0 ≤ F_win u := fun _ => twoPhasePoisTail_nonneg hv N_ab kmax
      have hFwin_le1 : ∀ u, F_win u ≤ 1 := fun _ => twoPhasePoisTail_le_one e wm _ N_ab kmax
      have hFwin_anti : Antitone F_win := twoPhasePoisTail_antitone hv N_ab kmax hN
      have hfg_nn : ∀ r ≤ M, 0 ≤ f_g r := fun r _ =>
        epStepGapGen_nn hp_nn (hf_nn M le_rfl) hFon_nn
          (fun u => (hFon_le u).trans (hFgap_le1 u)) r
      have hB_at_am : ∀ r ≤ M, P (E_prev ∩ {ω | vs r < backlogM (X ω) am})
          ≤ ENNReal.ofReal (f_g r) := by
        intro r hr
        have hY_tail : ∀ u, 0 ≤ u → P {ω | u < X ω am - X ω t_prev} ≤ ENNReal.ofReal (F_gap u) := by
          intro u _
          have hlaw := hX.law t_prev am ht_le_am
          have hYeq : P {ω | u < X ω am - X ω t_prev}
              = pauseLaw (Real.toNNReal (e.rate * (am - t_prev))) e.law (Set.Ioi u) := by
            rw [← hlaw.map_eq,
              Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Ioi]
            rfl
          rw [hYeq]
          exact (pauseLaw_twoPhase_Ioi_mono_w hv hg_act hgap_hi u).trans
            (pauseLaw_twoPhase_Ioi_le hv (hg_act.trans hgap_hi) u hN kmax)
        have hZ_tail : ∀ u, 0 ≤ u → P {ω | u < backlogOn (X ω) t_prev (am - t_prev)}
            ≤ ENNReal.ofReal (F_on u) := by
          intro u hu; dsimp only [F_on]
          rcases le_total (F_gap u) (e.longer (fun z => Real.exp (-z)) u) with hmin | hmin
          · rw [min_eq_left hmin]
            refine (measure_mono fun ω hω => show u < X ω am - X ω t_prev from
              lt_of_lt_of_le hω ?_).trans (hY_tail u hu)
            have hle := backlogOn_le_sub (hX.monotone ω) (hX.rightContinuous ω) t_prev hg_act
            simpa only [add_sub_cancel] using hle
          · rw [min_eq_right hmin]
            refine (measure_mono_ae (hX_path.mono fun ω ⟨hm, hrc, htm⟩ hω =>
              show u < backlogM (X ω) am from lt_of_lt_of_le hω ?_)).trans
              (hv.measure_gt_le hEexp hX am hu)
            have hle := backlogOn_le_backlogM hm hrc htm t_prev hg_act
            simpa only [add_sub_cancel] using hle
        have ham_eq : t_prev + (am - t_prev) = am := add_sub_cancel t_prev am
        have hY_tail' : ∀ u, 0 ≤ u →
            P {ω | u < X ω (t_prev + (am - t_prev)) - X ω t_prev} ≤ ENNReal.ofReal (F_gap u) := by
          simpa only [ham_eq] using hY_tail
        rw [← ham_eq]
        exact epStepGapGen_sound hE_prev_m (hg_nn ⟨m, hlt_m⟩) hgap_lo hX_path
          (measurable_backlogM_comp hXm measurable_const)
          (fun _ _ hS₁ hS₂ => hE_prev_past.indep_gap hX hg_act hS₁ hS₂)
          hFgap_nn hFgap_le1 hFgap_anti hFon_nn hFon_le hY_tail'
          hvs0 hvs_mono hp_nn hPE_prev hf_nn hB_prev_tp
          (fun r' hr' => hZ_tail (vs r') (hvs0 ▸ hvs_mono 0 r' (Nat.zero_le r') hr')) hr
      have hY_tail_win : ∀ u, 0 ≤ u → P {ω | u < X ω bm - X ω am} ≤ ENNReal.ofReal (F_win u) := by
        intro u _
        have hlaw := hX.law am bm (hab ⟨m, hlt_m⟩)
        have hYeq : P {ω | u < X ω bm - X ω am}
            = pauseLaw (Real.toNNReal (e.rate * (bm - am))) e.law (Set.Ioi u) := by
          rw [← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Ioi]
          rfl
        rw [hYeq, hw_eq ⟨m, hlt_m⟩]
        exact pauseLaw_twoPhase_Ioi_le hv (hw_act.trans (hw_eq ⟨m, hlt_m⟩).le) u hN kmax
      set E_m := E₀ ∩ {ω | ∀ i : Fin (m + 1),
        h ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩
          < backlogM (X ω) (a ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩)
            + (X ω (b ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩)
              - X ω (a ⟨i.1, lt_of_lt_of_le i.2 hm_le⟩))}
      have hE_split : E_m = E_prev ∩ {ω | hm_thr < backlogM (X ω) am + (X ω bm - X ω am)} := by
        ext ω; simp only [E_m, E_prev, Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨h0, hall⟩
          exact ⟨⟨h0, fun i => hall ⟨i.1, Nat.lt_succ_of_lt i.2⟩⟩, hall ⟨m, Nat.lt_succ_self m⟩⟩
        · rintro ⟨⟨h0, hall⟩, hm'⟩
          refine ⟨h0, fun i => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 i.2 with hlt | heq
          · exact hall ⟨i.1, hlt⟩
          · have hfin : (⟨i.1, lt_of_lt_of_le i.2 hm_le⟩ : Fin k) = ⟨m, hlt_m⟩ := Fin.ext heq
            simpa only [hfin] using hm'
      have hPE_m : P E_m ≤ ENNReal.ofReal (epStepSumGen M vs F_win prev.1 f_g hm_thr) := by
        rw [hE_split]
        exact epStepSumGen_sound hE_prev_m (measurable_backlogM_comp hXm measurable_const)
          (((measurable_pi_apply bm).comp hXm).sub ((measurable_pi_apply am).comp hXm))
          (fun _ _ hS₁ hS₂ => (hE_prev_past.mono ht_le_am).indep_inc hX (hab ⟨m, hlt_m⟩) hS₁ hS₂)
          hFwin_nn hFwin_le1 hFwin_anti hY_tail_win hvs0 hvs_mono
          hp_nn hPE_prev hfg_nn hB_at_am (hh0 ⟨m, hlt_m⟩)
      rw [hst_eq]; unfold epChainStep
      let F_won := fun u => min (F_win u) (e.longer (fun z => Real.exp (-z)) u)
      have hFwon_nn : ∀ u, 0 ≤ F_won u := fun u => le_min (hFwin_nn u) (hlonger_nn u)
      have hFwon_le : ∀ u, F_won u ≤ F_win u := fun u => min_le_left _ _
      have hgp_nn : ∀ r, 0 ≤ epStepGapGen M vs F_win F_won wm prev.1 f_g r := fun r =>
        epStepGapGen_nn hp_nn (hfg_nn M le_rfl) hFwon_nn
          (fun u => (hFwon_le u).trans (hFwin_le1 u)) r
      refine ⟨epStepSumGen_nn hp_nn (hfg_nn M le_rfl) hFwin_nn hFwin_le1 hm_thr,
        fun r _ => le_min (epStepSumGen_nn hp_nn (hfg_nn M le_rfl) hFwin_nn hFwin_le1 hm_thr)
          (le_min (hgp_nn r) (epStepSumGen_nn hp_nn (hfg_nn M le_rfl) hFwin_nn hFwin_le1 _)),
        hPE_m, fun _ r hr => ?_⟩
      change P (E_m ∩ {ω | vs r < backlogM (X ω) bm}) ≤ _
      dsimp only
      rw [ENNReal.ofReal_min, ENNReal.ofReal_min]
      refine le_min ((measure_mono Set.inter_subset_left).trans hPE_m) (le_min ?_ ?_)
      · have hOn_tail_win : ∀ j ≤ M, P {ω | vs j < backlogOn (X ω) am (bm - am)}
            ≤ ENNReal.ofReal (F_won (vs j)) := fun j hj => by
          have hvj0 : 0 ≤ vs j := hvs0 ▸ hvs_mono 0 j (Nat.zero_le j) hj
          dsimp only [F_won]
          rcases le_total (F_win (vs j)) (e.longer (fun z => Real.exp (-z)) (vs j)) with h1 | h1
          · rw [min_eq_left h1]
            have hsub : {ω | vs j < backlogOn (X ω) am (bm - am)}
                ⊆ {ω | vs j < X ω bm - X ω am} := by
              intro ω hω
              have hle := backlogOn_le_sub (hX.monotone ω) (hX.rightContinuous ω) am hw_act
              rw [show am + (bm - am) = bm by ring] at hle; exact lt_of_lt_of_le hω hle
            exact (measure_mono hsub).trans (hY_tail_win (vs j) hvj0)
          · rw [min_eq_right h1]
            have hsub_ae : ∀ᵐ ω ∂P, ω ∈ {ω | vs j < backlogOn (X ω) am (bm - am)} →
                ω ∈ {ω | vs j < backlogM (X ω) (am + (bm - am))} :=
              hX_path.mono fun ω ⟨hm', hrc', htame⟩ hω => lt_of_lt_of_le hω
                (backlogOn_le_backlogM hm' hrc' htame am hw_act)
            exact (measure_mono_ae hsub_ae).trans (hv.measure_gt_le hEexp hX (am + (bm - am)) hvj0)
        have hY_tail_win' : ∀ u, 0 ≤ u → P {ω | u < X ω (am + (bm - am)) - X ω am}
            ≤ ENNReal.ofReal (F_win u) := by simpa only [add_sub_cancel] using hY_tail_win
        have hsub_em : E_m ∩ {ω | vs r < backlogM (X ω) bm}
            ⊆ E_prev ∩ {ω | vs r < backlogM (X ω) (am + (bm - am))} := by
          rw [add_sub_cancel, hE_split]
          exact fun ω ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩
        exact (measure_mono hsub_em).trans (epStepGapGen_sound hE_prev_m
          (hw_act.trans (hw_eq ⟨m, hlt_m⟩).le) (hw_eq ⟨m, hlt_m⟩).ge hX_path
          (measurable_backlogM_comp hXm measurable_const)
          (fun _ _ hS₁ hS₂ => (hE_prev_past.mono ht_le_am).indep_gap hX hw_act hS₁ hS₂)
          hFwin_nn hFwin_le1 hFwin_anti hFwon_nn hFwon_le hY_tail_win'
          hvs0 hvs_mono hp_nn hPE_prev hfg_nn hB_at_am hOn_tail_win hr)
      · have hsub : E_m ∩ {ω | vs r < backlogM (X ω) bm}
            ⊆ E_prev ∩ {ω | max hm_thr (vs r) < backlogM (X ω) am + (X ω bm - X ω am)} := by
          intro ω ⟨hEm', hvr⟩
          rw [hE_split] at hEm'
          refine ⟨hEm'.1, show max hm_thr (vs r) < backlogM (X ω) am + (X ω bm - X ω am)
            from max_lt hEm'.2 ?_⟩
          have hbl := backlog_le_add_sub (hX.monotone ω) (hab ⟨m, hlt_m⟩)
          rw [backlog_eq_backlogM (hX.monotone ω) (hX.rightContinuous ω),
            backlog_eq_backlogM (hX.monotone ω) (hX.rightContinuous ω)] at hbl
          change vs r < backlogM (X ω) bm at hvr
          change backlogM (X ω) bm ≤ backlogM (X ω) am + (X ω bm - X ω am) at hbl
          linarith
        exact (measure_mono hsub).trans (epStepSumGen_sound hE_prev_m
          (measurable_backlogM_comp hXm measurable_const)
          (((measurable_pi_apply bm).comp hXm).sub ((measurable_pi_apply am).comp hXm))
          (fun _ _ hS₁ hS₂ => (hE_prev_past.mono ht_le_am).indep_inc hX (hab ⟨m, hlt_m⟩) hS₁ hS₂)
          hFwin_nn hFwin_le1 hFwin_anti hY_tail_win hvs0 hvs_mono
          hp_nn hPE_prev hfg_nn hB_at_am (le_max_of_le_left (hh0 ⟨m, hlt_m⟩)))
  obtain ⟨-, -, h1, h2⟩ := hpref k le_rfl
  exact ⟨h1, h2⟩

/-- Corollary of `epChainStateFrom_sum_sound` for the window-sup event `∃ t ∈ [a i, b i]`. -/
theorem epChainStateFrom_sound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {e : TwoPhaseEpisodes} (hv : e.Valid) {X : Ω → Time → ℝ}
    (hX : EpisodeProcess e.rate e.law X P) (hXm : Measurable X)
    {M N_ab kmax : ℕ} (hN : 1 ≤ N_ab) {vs : ℕ → ℝ} (hvs0 : vs 0 = 0)
    (hvs_mono : ∀ i j, i ≤ j → j ≤ M → vs i ≤ vs j)
    {t₀ : Time} {E₀ : Set Ω} (hE₀_past : PastEvent X t₀ E₀)
    {init : ℝ × (ℕ → ℝ)} (hi1 : 0 ≤ init.1) (hi2 : ∀ r ≤ M, 0 ≤ init.2 r)
    (hPE₀ : P E₀ ≤ ENNReal.ofReal init.1)
    (hB₀ : ∀ r ≤ M, P (E₀ ∩ {ω | vs r < backlogM (X ω) t₀}) ≤ ENNReal.ofReal (init.2 r))
    {k : ℕ} (a b h w_max g_min g_max : Fin k → ℝ)
    (hab : ∀ i, a i ≤ b i) (hw_eq : ∀ i, b i - a i = w_max i)
    (hg0_lo : ∀ h0 : 0 < k, g_min ⟨0, h0⟩ ≤ a ⟨0, h0⟩ - t₀)
    (hg0_hi : ∀ h0 : 0 < k, a ⟨0, h0⟩ - t₀ ≤ g_max ⟨0, h0⟩)
    (hg_lo : ∀ (i : ℕ) (hi : i + 1 < k), g_min ⟨i + 1, hi⟩ ≤ a ⟨i + 1, hi⟩ - b ⟨i, by omega⟩)
    (hg_hi : ∀ (i : ℕ) (hi : i + 1 < k), a ⟨i + 1, hi⟩ - b ⟨i, by omega⟩ ≤ g_max ⟨i + 1, hi⟩)
    (hg_nn : ∀ i, 0 ≤ g_min i) (hh0 : ∀ i, 0 ≤ h i) :
    let cps := (List.ofFn fun i : Fin k => (w_max i, g_min i, g_max i, h i)).reverse
    let st := epChainStateFrom e M N_ab kmax vs init cps
    P (E₀ ∩ {ω | ∀ i : Fin k, ∃ t ∈ Set.Icc (a i) (b i), h i < backlogM (X ω) t})
      ≤ ENNReal.ofReal st.1 := by
  have hcov : E₀ ∩ {ω | ∀ i : Fin k, ∃ t ∈ Set.Icc (a i) (b i), h i < backlogM (X ω) t}
      ⊆ E₀ ∩ {ω | ∀ i : Fin k, h i < backlogM (X ω) (a i) + (X ω (b i) - X ω (a i))} := by
    intro ω ⟨h0, hω⟩
    refine ⟨h0, fun i => ?_⟩
    obtain ⟨t, ⟨ht1, ht2⟩, hgt⟩ := hω i
    have hbl := backlog_le_add_sub (hX.monotone ω) ht1
    rw [backlog_eq_backlogM (hX.monotone ω) (hX.rightContinuous ω),
      backlog_eq_backlogM (hX.monotone ω) (hX.rightContinuous ω)] at hbl
    linarith [hX.monotone ω ht2]
  exact (measure_mono hcov).trans (epChainStateFrom_sum_sound hv hX hXm hN hvs0 hvs_mono hE₀_past
    hi1 hi2 hPE₀ hB₀ a b h w_max g_min g_max hab hw_eq hg0_lo hg0_hi hg_lo hg_hi hg_nn hh0).1

/-- Helper: propagate `(pE, f)` across a gap `[g_min, g_max]` using `epStepGapGen`. -/
def epGapAdvance (e : TwoPhaseEpisodes) (M N_ab kmax : ℕ) (vs : ℕ → ℝ)
    (st : ℝ × (ℕ → ℝ)) (g_min g_max : ℝ) : ℝ × (ℕ → ℝ) :=
  let F_gap := fun u => twoPhasePoisTail e g_max u N_ab kmax
  let F_on := fun u => min (F_gap u) (e.longer (fun z => Real.exp (-z)) u)
  (st.1, fun r => epStepGapGen M vs F_gap F_on g_min st.1 st.2 r)

/-- Build the post-`t_f` checkpoint list starting from `t_f` with gaps `(g_lo_tf, g_hi_tf)`. -/
def epPostCps {k : ℕ} (w_max h : Fin k → ℝ) (g_lo g_hi : Fin k → Fin k → ℝ)
    (g_lo_tf g_hi_tf : Fin k → ℝ) (S_post : Finset (Fin k)) : List (ℝ × ℝ × ℝ × ℝ) :=
  match S_post.sort (· ≤ ·) with
  | [] => []
  | i₀ :: rest =>
    (w_max i₀, g_lo_tf i₀, g_hi_tf i₀, h i₀) :: epSubsetCpsGo w_max h g_lo g_hi i₀ rest

/-- Subset-indexed renewal DP table with optional `EpCapMode` (`none`, `point`, `cap`) and
`allowed` / `always` checkpoint masks. -/
def epSubsetCapTable (e : TwoPhaseEpisodes) (M N_ab kmax : ℕ) (vs : ℕ → ℝ)
    {k : ℕ} (allowed always preIdx postIdx : Finset (Fin k))
    (w_max h : Fin k → ℝ) (g_lo g_hi : Fin k → Fin k → ℝ)
    (g_lo_to_tf g_hi_to_tf g_lo_from_tf g_hi_from_tf : Fin k → ℝ)
    (mode : EpCapMode) (S : Finset (Fin k)) : ℝ :=
  if ¬ S ⊆ allowed then 0
  else
    let S' := S \ always
    match mode with
    | .none => epSubsetTable e M N_ab kmax vs w_max h g_lo g_hi S'
    | .point _ h_f =>
      let S_pre := S' ∩ preIdx
      let S_post := S' ∩ postIdx
      let ls_pre := S_pre.sort (· ≤ ·)
      let st_pre := epChainState e M N_ab kmax vs (epSubsetCps w_max h g_lo g_hi S_pre).reverse
      let (g_lo_p, g_hi_p) := match ls_pre.getLast? with
        | none => (0, 0)
        | some il => (g_lo_to_tf il, g_hi_to_tf il)
      let st_mid := epChainStep e M N_ab kmax vs st_pre 0 g_lo_p g_hi_p h_f
      (epChainStateFrom e M N_ab kmax vs st_mid
        (epPostCps w_max h g_lo g_hi g_lo_from_tf g_hi_from_tf S_post).reverse).1
    | .cap _ p_cap =>
      let S_pre := S' ∩ preIdx
      let S_post := S' ∩ postIdx
      let ls_pre := S_pre.sort (· ≤ ·)
      let st_pre := epChainState e M N_ab kmax vs (epSubsetCps w_max h g_lo g_hi S_pre).reverse
      let st_at_tf := match ls_pre.getLast? with
        | none => st_pre
        | some il => epGapAdvance e M N_ab kmax vs st_pre (g_lo_to_tf il) (g_hi_to_tf il)
      let p_mid := min st_at_tf.1 p_cap
      let st_mid := (p_mid, fun r => min p_mid (st_at_tf.2 r))
      (epChainStateFrom e M N_ab kmax vs st_mid
        (epPostCps w_max h g_lo g_hi g_lo_from_tf g_hi_from_tf S_post).reverse).1

theorem epSubsetCapTable_nonneg {e : TwoPhaseEpisodes} (hv : e.Valid) (M N_ab kmax : ℕ)
    {vs : ℕ → ℝ} {k : ℕ} (allowed always preIdx postIdx : Finset (Fin k))
    (w_max h : Fin k → ℝ) (g_lo g_hi : Fin k → Fin k → ℝ)
    (g_lo_to_tf g_hi_to_tf g_lo_from_tf g_hi_from_tf : Fin k → ℝ)
    {mode : EpCapMode} (hmode : match mode with | .cap _ pc => 0 ≤ pc | _ => True)
    (S : Finset (Fin k)) :
    0 ≤ epSubsetCapTable e M N_ab kmax vs allowed always preIdx postIdx w_max h g_lo g_hi
          g_lo_to_tf g_hi_to_tf g_lo_from_tf g_hi_from_tf mode S := by
  have hlonger_nn : ∀ u : ℝ, 0 ≤ e.longer (fun z => Real.exp (-z)) u := fun u => by
    unfold TwoPhaseEpisodes.longer TwoPhaseEpisodes.load TwoPhaseEpisodes.mean
    have h1 := hv.rate_nonneg; have h2 := hv.weight_nonneg
    have h3 := hv.one_sub_weight_nonneg; have h4 := hv.rate₁_pos
    have h5 := hv.rate₂_pos; have h6 := hv.ratio_nonneg; have h7 := hv.ratio_lt_one
    positivity
  unfold epSubsetCapTable
  by_cases hsub_al : S ⊆ allowed
  · rw [ite_eq_right (not_not.2 hsub_al)]
    cases mode with
    | none => exact epSubsetTable_nonneg hv M N_ab kmax w_max h g_lo g_hi _
    | point t_f h_f =>
      dsimp only
      have hpre := epChainState_nonneg (vs := vs) hv M N_ab kmax
        (epSubsetCps w_max h g_lo g_hi ((S \ always) ∩ preIdx)).reverse
      set gpair := match ((S \ always) ∩ preIdx).sort (· ≤ ·) |>.getLast? with
        | none => (0, 0) | some il => (g_lo_to_tf il, g_hi_to_tf il)
      have hfg : ∀ r ≤ M, 0 ≤ epStepGapGen M vs
          (fun u => twoPhasePoisTail e gpair.2 u N_ab kmax)
          (fun u => min (twoPhasePoisTail e gpair.2 u N_ab kmax)
            (e.longer (fun z => Real.exp (-z)) u))
          gpair.1 _ _ r := fun r _ =>
        epStepGapGen_nn hpre.1 (hpre.2 M le_rfl)
          (fun u => le_min (twoPhasePoisTail_nonneg hv N_ab kmax) (hlonger_nn u))
          (fun u => (min_le_left _ _).trans (twoPhasePoisTail_le_one e gpair.2 u N_ab kmax)) r
      have h1 := epStepSumGen_nn (vs := vs) hpre.1 (hfg M le_rfl)
        (fun u => twoPhasePoisTail_nonneg hv N_ab kmax)
        (fun u => twoPhasePoisTail_le_one e 0 u N_ab kmax) h_f
      have hg0 : ∀ r, 0 ≤ epStepGapGen M vs
          (fun u => twoPhasePoisTail e 0 u N_ab kmax)
          (fun u => min (twoPhasePoisTail e 0 u N_ab kmax)
            (e.longer (fun z => Real.exp (-z)) u)) 0 _ _ r := fun r =>
        epStepGapGen_nn hpre.1 (hfg M le_rfl)
          (fun u => le_min (twoPhasePoisTail_nonneg hv N_ab kmax) (hlonger_nn u))
          (fun u => (min_le_left _ _).trans (twoPhasePoisTail_le_one e 0 u N_ab kmax)) r
      refine (epChainStateFrom_nonneg hv M N_ab kmax h1 (fun r _ => le_min h1 (le_min (hg0 r)
        (epStepSumGen_nn (vs := vs) hpre.1 (hfg M le_rfl)
          (fun u => twoPhasePoisTail_nonneg hv N_ab kmax)
          (fun u => twoPhasePoisTail_le_one e 0 u N_ab kmax) (max h_f (vs r))))) _).1
    | cap t_f p_cap =>
      dsimp only at hmode ⊢
      have hpre := epChainState_nonneg (vs := vs) hv M N_ab kmax
        (epSubsetCps w_max h g_lo g_hi ((S \ always) ∩ preIdx)).reverse
      have hat_nn : 0 ≤ (match ((S \ always) ∩ preIdx).sort (· ≤ ·) |>.getLast? with
          | none => epChainState e M N_ab kmax vs
              (epSubsetCps w_max h g_lo g_hi ((S \ always) ∩ preIdx)).reverse
          | some il => epGapAdvance e M N_ab kmax vs
              (epChainState e M N_ab kmax vs
                (epSubsetCps w_max h g_lo g_hi ((S \ always) ∩ preIdx)).reverse)
              (g_lo_to_tf il) (g_hi_to_tf il)).1
        ∧ ∀ r ≤ M, 0 ≤ (match ((S \ always) ∩ preIdx).sort (· ≤ ·) |>.getLast? with
          | none => epChainState e M N_ab kmax vs
              (epSubsetCps w_max h g_lo g_hi ((S \ always) ∩ preIdx)).reverse
          | some il => epGapAdvance e M N_ab kmax vs
              (epChainState e M N_ab kmax vs
                (epSubsetCps w_max h g_lo g_hi ((S \ always) ∩ preIdx)).reverse)
              (g_lo_to_tf il) (g_hi_to_tf il)).2 r := by
        cases ((S \ always) ∩ preIdx).sort (· ≤ ·) |>.getLast? with
        | none => exact hpre
        | some il =>
          exact ⟨hpre.1, fun r _ => epStepGapGen_nn hpre.1 (hpre.2 M le_rfl)
            (fun u => le_min (twoPhasePoisTail_nonneg hv N_ab kmax) (hlonger_nn u))
            (fun u => (min_le_left _ _).trans
              (twoPhasePoisTail_le_one e (g_hi_to_tf il) u N_ab kmax)) r⟩
      have hpm : 0 ≤ min _ p_cap := le_min hat_nn.1 hmode
      exact (epChainStateFrom_nonneg hv M N_ab kmax hpm
        (fun r hr => le_min hpm (hat_nn.2 r hr)) _).1
  · rw [ite_eq_left hsub_al]

private theorem list_ofFn_eq_epSubsetCps' {k : ℕ} (w_max h : Fin k → ℝ)
    (g_lo g_hi : Fin k → Fin k → ℝ) (ls : List (Fin k)) :
    List.ofFn (fun r : Fin ls.length =>
      (w_max ls[r.1],
       if hr : 0 < r.1 then g_lo ls[r.1 - 1] ls[r.1] else 0,
       if hr : 0 < r.1 then g_hi ls[r.1 - 1] ls[r.1] else 0,
       h ls[r.1]))
    = match ls with
      | [] => []
      | i₀ :: rest => (w_max i₀, 0, 0, h i₀) :: epSubsetCpsGo w_max h g_lo g_hi i₀ rest := by
  have hgo : ∀ (prev : Fin k) (l : List (Fin k)),
      List.ofFn (fun r : Fin l.length =>
        (w_max l[r.1],
         g_lo (if hr : 0 < r.1 then l[r.1 - 1] else prev) l[r.1],
         g_hi (if hr : 0 < r.1 then l[r.1 - 1] else prev) l[r.1],
         h l[r.1]))
      = epSubsetCpsGo w_max h g_lo g_hi prev l := by
    intro prev l; induction l generalizing prev with
    | nil => rfl
    | cons x xs ih =>
      rw [List.ofFn_succ]
      simp only [Fin.val_zero, lt_irrefl, ↓reduceDIte, List.getElem_cons_zero, epSubsetCpsGo]
      congr 1; rw [← ih x]; congr 1; funext ⟨v, hv⟩; cases v <;> simp
  cases ls with
  | nil => rfl
  | cons i₀ rest =>
    rw [List.ofFn_succ]
    simp only [Fin.val_zero, lt_irrefl, ↓reduceDIte, List.getElem_cons_zero]
    congr 1; rw [← hgo i₀ rest]; congr 1; funext ⟨v, hv⟩; cases v <;> simp

private theorem list_ofFn_eq_epPostCps {k : ℕ} (w_max h : Fin k → ℝ)
    (g_lo g_hi : Fin k → Fin k → ℝ) (g_lo_tf g_hi_tf : Fin k → ℝ) (ls : List (Fin k)) :
    List.ofFn (fun r : Fin ls.length =>
      (w_max ls[r.1],
       if hr : 0 < r.1 then g_lo ls[r.1 - 1] ls[r.1] else g_lo_tf ls[r.1],
       if hr : 0 < r.1 then g_hi ls[r.1 - 1] ls[r.1] else g_hi_tf ls[r.1],
       h ls[r.1]))
    = match ls with
      | [] => []
      | i₀ :: rest =>
        (w_max i₀, g_lo_tf i₀, g_hi_tf i₀, h i₀) :: epSubsetCpsGo w_max h g_lo g_hi i₀ rest := by
  have hgo : ∀ (prev : Fin k) (l : List (Fin k)),
      List.ofFn (fun r : Fin l.length =>
        (w_max l[r.1],
         g_lo (if hr : 0 < r.1 then l[r.1 - 1] else prev) l[r.1],
         g_hi (if hr : 0 < r.1 then l[r.1 - 1] else prev) l[r.1],
         h l[r.1]))
      = epSubsetCpsGo w_max h g_lo g_hi prev l := by
    intro prev l; induction l generalizing prev with
    | nil => rfl
    | cons x xs ih =>
      rw [List.ofFn_succ]
      simp only [Fin.val_zero, lt_irrefl, ↓reduceDIte, List.getElem_cons_zero, epSubsetCpsGo]
      congr 1; rw [← ih x]; congr 1; funext ⟨v, hv⟩; cases v <;> simp
  cases ls with
  | nil => rfl
  | cons i₀ rest =>
    rw [List.ofFn_succ]
    simp only [Fin.val_zero, lt_irrefl, ↓reduceDIte, List.getElem_cons_zero]
    congr 1; rw [← hgo i₀ rest]; congr 1; funext ⟨v, hv⟩; cases v <;> simp

/-- **Soundness of `epSubsetCapTable` (`epSubsetCapTable_sound`):**
bounds `P (Extra ∩ ⋂ i ∈ S, Ev i)` for any `EpCapMode` (`none`, `point`, `cap`), keeping all
post-`t_f` checkpoints 100% unscaled. -/
theorem epSubsetCapTable_sound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {e : TwoPhaseEpisodes} (hv : e.Valid) {X : Ω → Time → ℝ}
    (hX : EpisodeProcess e.rate e.law X P) (hXm : Measurable X)
    {M N_ab kmax : ℕ} (hN : 1 ≤ N_ab) {vs : ℕ → ℝ} (hvs0 : vs 0 = 0)
    (hvs_mono : ∀ i j, i ≤ j → j ≤ M → vs i ≤ vs j)
    {k : ℕ} (allowed always preIdx postIdx : Finset (Fin k))
    (a b h w_max : Fin k → ℝ) (g_lo g_hi : Fin k → Fin k → ℝ)
    (g_lo_to_tf g_hi_to_tf g_lo_from_tf g_hi_from_tf : Fin k → ℝ)
    (hab : ∀ i, a i ≤ b i) (hw_eq : ∀ i, b i - a i = w_max i)
    (hg_lo : ∀ i j : Fin k, i < j → g_lo i j ≤ a j - b i)
    (hg_hi : ∀ i j : Fin k, i < j → a j - b i ≤ g_hi i j)
    (hg0 : ∀ i j : Fin k, i < j → 0 ≤ g_lo i j)
    (hh0 : ∀ i, 0 ≤ h i)
    {mode : EpCapMode} {Extra : Set Ω}
    (hmode_ok : match mode with
      | .none => True
      | .point t_f h_f =>
        0 ≤ h_f ∧ Extra ⊆ {ω | h_f < backlogM (X ω) t_f}
          ∧ (∀ i ∈ preIdx, b i ≤ t_f ∧ 0 ≤ g_lo_to_tf i
              ∧ g_lo_to_tf i ≤ t_f - b i ∧ t_f - b i ≤ g_hi_to_tf i)
          ∧ (∀ i ∈ postIdx, t_f ≤ a i ∧ 0 ≤ g_lo_from_tf i
              ∧ g_lo_from_tf i ≤ a i - t_f ∧ a i - t_f ≤ g_hi_from_tf i)
      | .cap t_f p_cap =>
        0 ≤ p_cap ∧ P Extra ≤ ENNReal.ofReal p_cap
          ∧ PastEvent X t_f Extra
          ∧ (∀ i ∈ preIdx, b i ≤ t_f ∧ 0 ≤ g_lo_to_tf i
              ∧ g_lo_to_tf i ≤ t_f - b i ∧ t_f - b i ≤ g_hi_to_tf i)
          ∧ (∀ i ∈ postIdx, t_f ≤ a i ∧ 0 ≤ g_lo_from_tf i
              ∧ g_lo_from_tf i ≤ a i - t_f ∧ a i - t_f ≤ g_hi_from_tf i))
    (S : Finset (Fin k)) :
    P (Extra ∩ {ω | ∀ i ∈ S, i ∈ allowed ∧
        (i ∈ always ∨ ∃ t ∈ Set.Icc (a i) (b i), h i < backlogM (X ω) t)})
      ≤ ENNReal.ofReal (epSubsetCapTable e M N_ab kmax vs allowed always preIdx postIdx
          w_max h g_lo g_hi g_lo_to_tf g_hi_to_tf g_lo_from_tf g_hi_from_tf mode S) := by
  have _ := hX.prob
  have _ := hv.subExp.prob
  have hEexp : ∀ x, 0 ≤ x → Real.exp (-x) ≤ Real.exp (-x) := fun _ _ => le_rfl
  unfold epSubsetCapTable
  by_cases hsub_al : S ⊆ allowed
  · rw [ite_eq_right (not_not.2 hsub_al)]
    set S' : Finset (Fin k) := S \ always
    have hsub_S' : Extra ∩ {ω | ∀ i ∈ S, i ∈ allowed ∧
          (i ∈ always ∨ ∃ t ∈ Set.Icc (a i) (b i), h i < backlogM (X ω) t)}
        ⊆ Extra ∩ {ω | ∀ i ∈ S', ∃ t ∈ Set.Icc (a i) (b i), h i < backlogM (X ω) t} := by
      rintro ω ⟨hE, hS⟩
      refine ⟨hE, fun i hi => ?_⟩
      obtain ⟨hiS, hinal⟩ := Finset.mem_sdiff.1 hi
      exact (hS i hiS).2.resolve_left hinal
    refine (measure_mono hsub_S').trans ?_
    cases mode with
    | none =>
      refine (measure_mono Set.inter_subset_right).trans ?_
      exact epSubsetTable_sound hv hX hXm hN hvs0 hvs_mono a b h w_max g_lo g_hi
        hab hw_eq hg_lo hg_hi hg0 hh0 S'
    | point t_f h_f =>
      obtain ⟨hhf_nn, hEx_sub, hpre_ok, hpost_ok⟩ :
          0 ≤ h_f ∧ Extra ⊆ {ω | h_f < backlogM (X ω) t_f}
            ∧ (∀ i ∈ preIdx, b i ≤ t_f ∧ 0 ≤ g_lo_to_tf i
                ∧ g_lo_to_tf i ≤ t_f - b i ∧ t_f - b i ≤ g_hi_to_tf i)
            ∧ (∀ i ∈ postIdx, t_f ≤ a i ∧ 0 ≤ g_lo_from_tf i
                ∧ g_lo_from_tf i ≤ a i - t_f ∧ a i - t_f ≤ g_hi_from_tf i) := hmode_ok
      set S_pre := S' ∩ preIdx
      set S_post := S' ∩ postIdx
      let ls_pre := S_pre.sort (· ≤ ·)
      let ls_post := S_post.sort (· ≤ ·)
      have hnd_pre : ls_pre.Nodup := S_pre.sort_nodup (· ≤ ·)
      have hpw_pre : ls_pre.Pairwise (· ≤ ·) := S_pre.pairwise_sort (· ≤ ·)
      have hnd_post : ls_post.Nodup := S_post.sort_nodup (· ≤ ·)
      have hpw_post : ls_post.Pairwise (· ≤ ·) := S_post.pairwise_sort (· ≤ ·)
      have hstr_pre : ∀ (i j : ℕ) (hi : i < ls_pre.length) (hj : j < ls_pre.length),
          i < j → ls_pre[i] < ls_pre[j] := fun i j hi hj hij =>
        lt_of_le_of_ne (List.pairwise_iff_getElem.1 hpw_pre i j hi hj hij) fun heq => by
          have hfin : (⟨i, hi⟩ : Fin ls_pre.length) = ⟨j, hj⟩ :=
            List.nodup_iff_injective_getElem.1 hnd_pre heq
          exact hij.ne (congrArg Fin.val hfin)
      have hstr_post : ∀ (i j : ℕ) (hi : i < ls_post.length) (hj : j < ls_post.length),
          i < j → ls_post[i] < ls_post[j] := fun i j hi hj hij =>
        lt_of_le_of_ne (List.pairwise_iff_getElem.1 hpw_post i j hi hj hij) fun heq => by
          have hfin : (⟨i, hi⟩ : Fin ls_post.length) = ⟨j, hj⟩ :=
            List.nodup_iff_injective_getElem.1 hnd_post heq
          exact hij.ne (congrArg Fin.val hfin)
      let m1 := ls_pre.length
      let m2 := ls_post.length
      let aC : Fin (m1 + 1 + m2) → ℝ := fun r =>
        if h1 : r.1 < m1 then a ls_pre[r.1]
        else if h2 : r.1 = m1 then t_f
        else a ls_post[r.1 - (m1 + 1)]
      let bC : Fin (m1 + 1 + m2) → ℝ := fun r =>
        if h1 : r.1 < m1 then b ls_pre[r.1]
        else if h2 : r.1 = m1 then t_f
        else b ls_post[r.1 - (m1 + 1)]
      let hC : Fin (m1 + 1 + m2) → ℝ := fun r =>
        if h1 : r.1 < m1 then h ls_pre[r.1]
        else if h2 : r.1 = m1 then h_f
        else h ls_post[r.1 - (m1 + 1)]
      let wC : Fin (m1 + 1 + m2) → ℝ := fun r =>
        if h1 : r.1 < m1 then w_max ls_pre[r.1]
        else if h2 : r.1 = m1 then 0
        else w_max ls_post[r.1 - (m1 + 1)]
      let glC : Fin (m1 + 1 + m2) → ℝ := fun r =>
        if h1 : r.1 < m1 then
          if h0 : 0 < r.1 then g_lo ls_pre[r.1 - 1] ls_pre[r.1] else 0
        else if h2 : r.1 = m1 then
          if hm1 : 0 < m1 then g_lo_to_tf ls_pre[m1 - 1] else 0
        else if h3 : r.1 = m1 + 1 then g_lo_from_tf ls_post[0]
        else g_lo ls_post[r.1 - (m1 + 1) - 1] ls_post[r.1 - (m1 + 1)]
      let ghC : Fin (m1 + 1 + m2) → ℝ := fun r =>
        if h1 : r.1 < m1 then
          if h0 : 0 < r.1 then g_hi ls_pre[r.1 - 1] ls_pre[r.1] else 0
        else if h2 : r.1 = m1 then
          if hm1 : 0 < m1 then g_hi_to_tf ls_pre[m1 - 1] else 0
        else if h3 : r.1 = m1 + 1 then g_hi_from_tf ls_post[0]
        else g_hi ls_post[r.1 - (m1 + 1) - 1] ls_post[r.1 - (m1 + 1)]
      have hcovC : Extra ∩ {ω | ∀ i ∈ S', ∃ t ∈ Set.Icc (a i) (b i), h i < backlogM (X ω) t}
          ⊆ {ω | ∀ r : Fin (m1 + 1 + m2),
              ∃ t ∈ Set.Icc (aC r) (bC r), hC r < backlogM (X ω) t} := by
        intro ω ⟨hEx, hS'⟩ r
        dsimp only [aC, bC, hC]
        split_ifs with h1 h2
        · have hmem : ls_pre[r.1] ∈ S' :=
            (Finset.mem_inter.1 ((S_pre.mem_sort (· ≤ ·)).1 (List.getElem_mem h1))).1
          exact hS' _ hmem
        · exact ⟨t_f, Set.left_mem_Icc.2 le_rfl, hEx_sub hEx⟩
        · have hmem : ls_post[r.1 - (m1 + 1)] ∈ S' :=
            (Finset.mem_inter.1 ((S_post.mem_sort (· ≤ ·)).1
              (List.getElem_mem (show r.1 - (m1 + 1) < ls_post.length by omega)))).1
          exact hS' _ hmem
      have hpre_mem : ∀ (i : ℕ) (hi : i < m1), ls_pre[i] ∈ preIdx := fun i hi =>
        (Finset.mem_inter.1 ((S_pre.mem_sort (· ≤ ·)).1 (List.getElem_mem hi))).2
      have hpost_mem : ∀ (i : ℕ) (hi : i < m2), ls_post[i] ∈ postIdx := fun i hi =>
        (Finset.mem_inter.1 ((S_post.mem_sort (· ≤ ·)).1 (List.getElem_mem hi))).2
      have hchain_prob := epChainProb_sound (kmax := kmax) hv hX hXm hN hvs0 hvs_mono
        aC bC hC wC glC ghC
        (fun r => by dsimp only [aC, bC]; split_ifs <;> [exact hab _; exact le_rfl; exact hab _])
        (fun r => by
          dsimp only [aC, bC, wC]
          split_ifs <;> [exact hw_eq _; exact sub_self t_f; exact hw_eq _])
        (fun i hi => by
          dsimp only [aC, bC, glC]
          by_cases h1 : i + 1 < m1
          · have h0 : i < m1 := by omega
            simp only [h1, h0, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
            exact hg_lo _ _ (hstr_pre i (i + 1) h0 h1 (Nat.lt_succ_self i))
          · by_cases h2 : i + 1 = m1
            · have hm1p : 0 < m1 := by omega
              have h0 : i < m1 := by omega
              simp only [h2, h0, hm1p, lt_irrefl, ↓reduceDIte]
              have heqi : i = m1 - 1 := by omega
              subst heqi; exact (hpre_ok _ (hpre_mem _ h0)).2.2.1
            · by_cases h3 : i + 1 = m1 + 1
              · have hi_eq : i = m1 := by omega
                have hnotlt : ¬ m1 + 1 < m1 := by omega
                have hne : m1 + 1 ≠ m1 := by omega
                simp only [hi_eq, hnotlt, hne, lt_irrefl, ↓reduceDIte, Nat.sub_self]
                exact (hpost_ok _ (hpost_mem 0 (by omega))).2.2.1
              · have h0 : ¬ i < m1 := by omega
                have h0' : i ≠ m1 := by omega
                simp only [h1, h2, h3, h0, h0', ↓reduceDIte]
                have hsub : i + 1 - (m1 + 1) - 1 = i - (m1 + 1) := by omega
                simp_rw [hsub]
                exact hg_lo _ _ (hstr_post _ _ (by omega) (by omega) (by omega)))
        (fun i hi => by
          dsimp only [aC, bC, ghC]
          by_cases h1 : i + 1 < m1
          · have h0 : i < m1 := by omega
            simp only [h1, h0, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
            exact hg_hi _ _ (hstr_pre i (i + 1) h0 h1 (Nat.lt_succ_self i))
          · by_cases h2 : i + 1 = m1
            · have hm1p : 0 < m1 := by omega
              have h0 : i < m1 := by omega
              simp only [h2, h0, hm1p, lt_irrefl, ↓reduceDIte]
              have heqi : i = m1 - 1 := by omega
              subst heqi; exact (hpre_ok _ (hpre_mem _ h0)).2.2.2
            · by_cases h3 : i + 1 = m1 + 1
              · have hi_eq : i = m1 := by omega
                have hnotlt : ¬ m1 + 1 < m1 := by omega
                have hne : m1 + 1 ≠ m1 := by omega
                simp only [hi_eq, hnotlt, hne, lt_irrefl, ↓reduceDIte, Nat.sub_self]
                exact (hpost_ok _ (hpost_mem 0 (by omega))).2.2.2
              · have h0 : ¬ i < m1 := by omega
                have h0' : i ≠ m1 := by omega
                simp only [h1, h2, h3, h0, h0', ↓reduceDIte]
                have hsub : i + 1 - (m1 + 1) - 1 = i - (m1 + 1) := by omega
                simp_rw [hsub]
                exact hg_hi _ _ (hstr_post _ _ (by omega) (by omega) (by omega)))
        (fun r => by
          dsimp only [glC]
          split_ifs with h1 h0 h2 hm1 h3
          · exact hg0 _ _ (hstr_pre _ _ (by omega) h1 (by omega))
          · exact le_rfl
          · exact (hpre_ok _ (hpre_mem _ (by omega))).2.1
          · exact le_rfl
          · exact (hpost_ok _ (hpost_mem 0 (by omega))).2.1
          · exact hg0 _ _ (hstr_post _ _ (by omega) (by omega) (by omega)))
        (fun r => by dsimp only [hC]; split_ifs <;> [exact hh0 _; exact hhf_nn; exact hh0 _])
        (fun _ => by
          dsimp only [glC, ghC]
          by_cases hm1 : 0 < m1
          · simp [hm1]
          · have hm1z : m1 = 0 := by omega
            simp [hm1z])
      have hstate_append : ∀ (l₁ l₂ : List (ℝ × ℝ × ℝ × ℝ)),
          epChainState e M N_ab kmax vs (l₂ ++ l₁)
            = epChainStateFrom e M N_ab kmax vs (epChainState e M N_ab kmax vs l₁) l₂ := by
        intro l₁ l₂; induction l₂ with
        | nil => rfl
        | cons x xs ih =>
          rcases x with ⟨w1, g1, g2, h1⟩
          simp only [List.cons_append, epChainState, epChainStateFrom, ih]
      have hlist_eq : (List.ofFn fun r : Fin (m1 + 1 + m2) => (wC r, glC r, ghC r, hC r))
          = epSubsetCps w_max h g_lo g_hi S_pre
            ++ [(0, (match ls_pre.getLast? with | none => 0 | some il => g_lo_to_tf il),
                    (match ls_pre.getLast? with | none => 0 | some il => g_hi_to_tf il), h_f)]
            ++ epPostCps w_max h g_lo g_hi g_lo_from_tf g_hi_from_tf S_post := by
        have hgl_last : (if hm1 : 0 < m1 then g_lo_to_tf ls_pre[m1 - 1] else 0)
            = match ls_pre.getLast? with | none => 0 | some il => g_lo_to_tf il := by
          by_cases hm1 : 0 < m1
          · rw [dite_eq_left hm1, List.getLast?_eq_getElem?]; simp [m1, hm1]
          · have hnil : ls_pre = [] :=
              List.eq_nil_of_length_eq_zero (by dsimp only [m1] at hm1; omega)
            rw [dite_eq_right hm1, hnil]; rfl
        have hgh_last : (if hm1 : 0 < m1 then g_hi_to_tf ls_pre[m1 - 1] else 0)
            = match ls_pre.getLast? with | none => 0 | some il => g_hi_to_tf il := by
          by_cases hm1 : 0 < m1
          · rw [dite_eq_left hm1, List.getLast?_eq_getElem?]; simp [m1, hm1]
          · have hnil : ls_pre = [] :=
              List.eq_nil_of_length_eq_zero (by dsimp only [m1] at hm1; omega)
            rw [dite_eq_right hm1, hnil]; rfl
        have hpre_eq : epSubsetCps w_max h g_lo g_hi S_pre
            = List.ofFn (fun r : Fin m1 => (w_max ls_pre[r.1],
                if hr : 0 < r.1 then g_lo ls_pre[r.1 - 1] ls_pre[r.1] else 0,
                if hr : 0 < r.1 then g_hi ls_pre[r.1 - 1] ls_pre[r.1] else 0,
                h ls_pre[r.1])) := (list_ofFn_eq_epSubsetCps' w_max h g_lo g_hi ls_pre).symm
        have hpost_eq : epPostCps w_max h g_lo g_hi g_lo_from_tf g_hi_from_tf S_post
            = List.ofFn (fun r : Fin m2 => (w_max ls_post[r.1],
                if hr : 0 < r.1 then g_lo ls_post[r.1 - 1] ls_post[r.1]
                else g_lo_from_tf ls_post[r.1],
                if hr : 0 < r.1 then g_hi ls_post[r.1 - 1] ls_post[r.1]
                else g_hi_from_tf ls_post[r.1],
                h ls_post[r.1])) := (list_ofFn_eq_epPostCps w_max h g_lo g_hi g_lo_from_tf
              g_hi_from_tf ls_post).symm
        rw [hpre_eq, hpost_eq]
        refine List.ext_getElem (by simp; omega) fun idx hidx1 hidx2 => ?_
        simp only [List.getElem_ofFn, List.getElem_append, List.length_append, List.length_ofFn,
          List.length_singleton]
        by_cases h1 : idx < m1
        · have h1' : idx < m1 + 1 := by omega
          simp only [h1, h1', ↓reduceDIte, wC, glC, ghC, hC]
        · by_cases h2 : idx = m1
          · subst h2; simp [wC, glC, ghC, hC, hgl_last, hgh_last]
          · have h1' : ¬ idx < m1 + 1 := by omega
            simp only [h1', ↓reduceDIte, wC, glC, ghC, hC, h1, h2]
            by_cases h4 : idx = m1 + 1
            · subst h4; simp
            · have hpos : 0 < idx - (m1 + 1) := by omega
              simp [h4, hpos]
      refine (measure_mono hcovC).trans (hchain_prob.trans (le_of_eq (congrArg ENNReal.ofReal ?_)))
      unfold epChainProb
      rw [hlist_eq, List.reverse_append, List.reverse_append, List.reverse_singleton,
        hstate_append, hstate_append]
      dsimp only [epChainStateFrom]
      cases ls_pre.getLast? <;> rfl
    | cap t_f p_cap =>
      obtain ⟨hpcap_nn, hPEx, hEx_past, hpre_ok, hpost_ok⟩ :
          0 ≤ p_cap ∧ P Extra ≤ ENNReal.ofReal p_cap
            ∧ PastEvent X t_f Extra
            ∧ (∀ i ∈ preIdx, b i ≤ t_f ∧ 0 ≤ g_lo_to_tf i
                ∧ g_lo_to_tf i ≤ t_f - b i ∧ t_f - b i ≤ g_hi_to_tf i)
            ∧ (∀ i ∈ postIdx, t_f ≤ a i ∧ 0 ≤ g_lo_from_tf i
                ∧ g_lo_from_tf i ≤ a i - t_f ∧ a i - t_f ≤ g_hi_from_tf i) := hmode_ok
      set S_pre := S' ∩ preIdx
      set S_post := S' ∩ postIdx
      let ls_pre := S_pre.sort (· ≤ ·)
      let ls_post := S_post.sort (· ≤ ·)
      have hnd_pre : ls_pre.Nodup := S_pre.sort_nodup (· ≤ ·)
      have hpw_pre : ls_pre.Pairwise (· ≤ ·) := S_pre.pairwise_sort (· ≤ ·)
      have hnd_post : ls_post.Nodup := S_post.sort_nodup (· ≤ ·)
      have hpw_post : ls_post.Pairwise (· ≤ ·) := S_post.pairwise_sort (· ≤ ·)
      have hstr_pre : ∀ (i j : ℕ) (hi : i < ls_pre.length) (hj : j < ls_pre.length),
          i < j → ls_pre[i] < ls_pre[j] := fun i j hi hj hij =>
        lt_of_le_of_ne (List.pairwise_iff_getElem.1 hpw_pre i j hi hj hij) fun heq => by
          have hfin : (⟨i, hi⟩ : Fin ls_pre.length) = ⟨j, hj⟩ :=
            List.nodup_iff_injective_getElem.1 hnd_pre heq
          exact hij.ne (congrArg Fin.val hfin)
      have hstr_post : ∀ (i j : ℕ) (hi : i < ls_post.length) (hj : j < ls_post.length),
          i < j → ls_post[i] < ls_post[j] := fun i j hi hj hij =>
        lt_of_le_of_ne (List.pairwise_iff_getElem.1 hpw_post i j hi hj hij) fun heq => by
          have hfin : (⟨i, hi⟩ : Fin ls_post.length) = ⟨j, hj⟩ :=
            List.nodup_iff_injective_getElem.1 hnd_post heq
          exact hij.ne (congrArg Fin.val hfin)
      have hpre_mem : ∀ (i : ℕ) (hi : i < ls_pre.length), ls_pre[i] ∈ preIdx := fun i hi =>
        (Finset.mem_inter.1 ((S_pre.mem_sort (· ≤ ·)).1 (List.getElem_mem hi))).2
      have hpost_mem : ∀ (i : ℕ) (hi : i < ls_post.length), ls_post[i] ∈ postIdx := fun i hi =>
        (Finset.mem_inter.1 ((S_post.mem_sort (· ≤ ·)).1 (List.getElem_mem hi))).2
      set E_pre_sum : Set Ω := {ω | ∀ i ∈ S_pre,
        h i < backlogM (X ω) (a i) + (X ω (b i) - X ω (a i))}
      set st_pre := epChainState e M N_ab kmax vs (epSubsetCps w_max h g_lo g_hi S_pre).reverse
      set st_at_tf := match ls_pre.getLast? with
        | none => st_pre
        | some il => epGapAdvance e M N_ab kmax vs st_pre (g_lo_to_tf il) (g_hi_to_tf il)
      have hst_pre_nn := epChainState_nonneg (vs := vs) hv M N_ab kmax
        (epSubsetCps w_max h g_lo g_hi S_pre).reverse
      have hE_pre_sum_past : PastEvent X t_f E_pre_sum :=
        PastEvent.epSum hX.rightContinuous S_pre a b h (fun i _ => hab i)
          (fun i hi => (hpre_ok i (Finset.mem_inter.1 hi).2).1)
      have hX_path : ∀ᵐ ω ∂P, Monotone (X ω)
          ∧ (∀ t, ContinuousWithinAt (X ω) (Set.Ici t) t) ∧ GenerativeWorld.Tame (X ω) :=
        (ae_tame_of_subExp hX hv.subExp ((div_lt_one hv.tilt_pos).1 hv.ratio_lt_one)).mono
          fun ω ht =>
          ⟨hX.monotone ω, hX.rightContinuous ω, ht⟩
      have hst_at_tf_bd :
          0 ≤ st_at_tf.1 ∧ (∀ r ≤ M, 0 ≤ st_at_tf.2 r)
          ∧ P E_pre_sum ≤ ENNReal.ofReal st_at_tf.1
          ∧ ∀ r ≤ M, P (E_pre_sum ∩ {ω | vs r < backlogM (X ω) t_f})
              ≤ ENNReal.ofReal (st_at_tf.2 r) := by
        have hlonger_nn : ∀ u : ℝ, 0 ≤ e.longer (fun z => Real.exp (-z)) u := fun u => by
          unfold TwoPhaseEpisodes.longer TwoPhaseEpisodes.load TwoPhaseEpisodes.mean
          have h1 := hv.rate_nonneg; have h2 := hv.weight_nonneg
          have h3 := hv.one_sub_weight_nonneg; have h4 := hv.rate₁_pos
          have h5 := hv.rate₂_pos; have h6 := hv.ratio_nonneg; have h7 := hv.ratio_lt_one
          positivity
        cases hls : S_pre.sort (· ≤ ·) with
        | nil =>
          have hSempty : S_pre = ∅ := by
            ext i; simp only [Finset.notMem_empty, iff_false]
            intro hi; have := (S_pre.mem_sort (· ≤ ·)).2 hi; rw [hls] at this; simp at this
          have hst_eq :
              st_at_tf = (1, fun r => min 1 (e.longer (fun z => Real.exp (-z)) (vs r))) := by
            dsimp only [st_at_tf, st_pre, ls_pre, epSubsetCps]; rw [hls]; rfl
          have hEuniv : E_pre_sum = Set.univ := by ext ω; simp [E_pre_sum, hSempty]
          rw [hst_eq, hEuniv]
          refine ⟨zero_le_one, fun r _ => le_min zero_le_one (hlonger_nn (vs r)),
            by rw [ENNReal.ofReal_one]; exact prob_le_one, fun r hr => ?_⟩
          rw [Set.univ_inter]; dsimp only
          rcases le_total 1 (e.longer (fun z => Real.exp (-z)) (vs r)) with h1 | h1
          · rw [min_eq_left h1, ENNReal.ofReal_one]; exact prob_le_one
          · rw [min_eq_right h1]
            exact hv.measure_gt_le hEexp hX t_f (hvs0 ▸ hvs_mono 0 r (Nat.zero_le r) hr)
        | cons i₀ rest =>
          have hls' : ls_pre = i₀ :: rest := hls
          have hne : ls_pre ≠ [] := by rw [hls']; simp
          have hpos : 0 < ls_pre.length := List.length_pos_of_ne_nil hne
          set il := ls_pre[ls_pre.length - 1]
          have hlast : ls_pre.getLast? = some il := by
            rw [List.getLast?_eq_getElem?]; simp [il, hpos]
          have hst_tf_eq : st_at_tf = epGapAdvance e M N_ab kmax vs st_pre
              (g_lo_to_tf il) (g_hi_to_tf il) := by dsimp only [st_at_tf]; rw [hlast]
          have hinit_eq : ∀ cps, epChainStateFrom e M N_ab kmax vs
              (1, fun r => min 1 (e.longer (fun z => Real.exp (-z)) (vs r))) cps
              = epChainState e M N_ab kmax vs cps := fun cps => by
            induction cps with
            | nil => rfl
            | cons cp tl ih =>
              rcases cp with ⟨w1, g1, g2, h1⟩; simp [epChainStateFrom, epChainState, ih]
          have hcps_pre_eq : (List.ofFn fun r : Fin ls_pre.length =>
                (w_max ls_pre[r.1],
                 if hr : 0 < r.1 then g_lo ls_pre[r.1 - 1] ls_pre[r.1] else 0,
                 if hr : 0 < r.1 then g_hi ls_pre[r.1 - 1] ls_pre[r.1] else 0,
                 h ls_pre[r.1]))
              = epSubsetCps w_max h g_lo g_hi S_pre :=
            list_ofFn_eq_epSubsetCps' w_max h g_lo g_hi ls_pre
          have hinit_nn : 0 ≤ (1 : ℝ)
              ∧ ∀ r ≤ M, 0 ≤ min 1 (e.longer (fun z => Real.exp (-z)) (vs r)) :=
            ⟨zero_le_one, fun r _ => le_min zero_le_one (hlonger_nn (vs r))⟩
          have hB_init : ∀ r ≤ M, P (Set.univ ∩ {ω | vs r < backlogM (X ω) (a i₀)})
              ≤ ENNReal.ofReal (min 1 (e.longer (fun z => Real.exp (-z)) (vs r))) := fun r hr => by
            rw [Set.univ_inter]
            rcases le_total 1 (e.longer (fun z => Real.exp (-z)) (vs r)) with h1 | h1
            · rw [min_eq_left h1, ENNReal.ofReal_one]; exact prob_le_one
            · rw [min_eq_right h1]
              exact hv.measure_gt_le hEexp hX (a i₀) (hvs0 ▸ hvs_mono 0 r (Nat.zero_le r) hr)
          have hpre_from := epChainStateFrom_sum_sound (kmax := kmax) hv hX hXm hN hvs0 hvs_mono
            (t₀ := a i₀) (E₀ := Set.univ) (PastEvent.univ X (a i₀))
            (init := (1, fun r => min 1 (e.longer (fun z => Real.exp (-z)) (vs r))))
            hinit_nn.1 hinit_nn.2
            (by rw [ENNReal.ofReal_one]; exact prob_le_one) hB_init
            (fun r : Fin ls_pre.length => a ls_pre[r.1])
            (fun r : Fin ls_pre.length => b ls_pre[r.1])
            (fun r : Fin ls_pre.length => h ls_pre[r.1])
            (fun r : Fin ls_pre.length => w_max ls_pre[r.1])
            (fun r : Fin ls_pre.length =>
              if hr : 0 < r.1 then g_lo ls_pre[r.1 - 1] ls_pre[r.1] else 0)
            (fun r : Fin ls_pre.length =>
              if hr : 0 < r.1 then g_hi ls_pre[r.1 - 1] ls_pre[r.1] else 0)
            (fun r => hab _) (fun r => hw_eq _)
            (fun _ => by simp [hls']) (fun _ => by simp [hls'])
            (fun i hi => by
              simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
              exact hg_lo _ _ (hstr_pre i (i + 1) (by omega) hi (Nat.lt_succ_self i)))
            (fun i hi => by
              simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
              exact hg_hi _ _ (hstr_pre i (i + 1) (by omega) hi (Nat.lt_succ_self i)))
            (fun r => by
              split_ifs with hr
              · exact hg0 _ _ (hstr_pre _ _ (by omega) r.2 (by omega))
              · exact le_rfl)
            (fun r => hh0 _)
          dsimp only at hpre_from
          rw [hcps_pre_eq, hinit_eq] at hpre_from
          have hEpre_eq : (Set.univ ∩ {ω | ∀ r : Fin ls_pre.length,
              h ls_pre[r.1] < backlogM (X ω) (a ls_pre[r.1])
                + (X ω (b ls_pre[r.1]) - X ω (a ls_pre[r.1]))}) = E_pre_sum := by
            ext ω; simp only [Set.univ_inter, Set.mem_ofPred_eq, E_pre_sum]
            constructor
            · intro h1 i hi
              obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ((S_pre.mem_sort (· ≤ ·)).2 hi)
              exact h1 ⟨idx, hidx⟩
            · intro h1 r
              exact h1 _ ((S_pre.mem_sort (· ≤ ·)).1 (List.getElem_mem r.2))
          rw [hEpre_eq] at hpre_from
          have hil_mem : il ∈ preIdx := hpre_mem (ls_pre.length - 1) (by omega)
          obtain ⟨hbil_le, hglo_nn, hglo_le, hghi_le⟩ := hpre_ok il hil_mem
          have hgap_act : 0 ≤ t_f - b il := sub_nonneg.2 hbil_le
          have hEpre_past_bil : PastEvent X (b il) E_pre_sum :=
            PastEvent.epSum hX.rightContinuous S_pre a b h (fun i _ => hab i) fun i hi => by
              obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ((S_pre.mem_sort (· ≤ ·)).2 hi)
              change idx < ls_pre.length at hidx
              rcases eq_or_lt_of_le (show idx ≤ ls_pre.length - 1 by omega) with heq | hlt'
              · subst heq; exact le_rfl
              · have hlt_i := hstr_pre idx (ls_pre.length - 1) hidx (by omega) hlt'
                have h1 := (hg0 _ _ hlt_i).trans (hg_lo _ _ hlt_i)
                linarith [hab il]
          have hEpre_m : MeasurableSet E_pre_sum := hEpre_past_bil.measurableSet hXm
          rw [hst_tf_eq]; unfold epGapAdvance; dsimp only
          let F_gap := fun u => twoPhasePoisTail e (g_hi_to_tf il) u N_ab kmax
          let F_on := fun u => min (F_gap u) (e.longer (fun z => Real.exp (-z)) u)
          have hFgap_nn : ∀ u, 0 ≤ F_gap u := fun _ => twoPhasePoisTail_nonneg hv N_ab kmax
          have hFgap_le1 : ∀ u, F_gap u ≤ 1 := fun _ => twoPhasePoisTail_le_one e _ _ N_ab kmax
          have hFgap_anti : Antitone F_gap := twoPhasePoisTail_antitone hv N_ab kmax hN
          have hFon_nn : ∀ u, 0 ≤ F_on u := fun u => le_min (hFgap_nn u) (hlonger_nn u)
          have hFon_le : ∀ u, F_on u ≤ F_gap u := fun u => min_le_left _ _
          refine ⟨hst_pre_nn.1, fun r _ => epStepGapGen_nn hst_pre_nn.1 (hst_pre_nn.2 M le_rfl)
              hFon_nn (fun u => (hFon_le u).trans (hFgap_le1 u)) r, hpre_from.1, fun r hr => ?_⟩
          have hY_tail : ∀ u, 0 ≤ u → P {ω | u < X ω t_f - X ω (b il)}
              ≤ ENNReal.ofReal (F_gap u) := fun u _ => by
            have hlaw := hX.law (b il) t_f hbil_le
            have hYeq : P {ω | u < X ω t_f - X ω (b il)}
                = pauseLaw (Real.toNNReal (e.rate * (t_f - b il))) e.law (Set.Ioi u) := by
              rw [← hlaw.map_eq,
              Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Ioi]
              rfl
            rw [hYeq]
            exact (pauseLaw_twoPhase_Ioi_mono_w hv hgap_act hghi_le u).trans
              (pauseLaw_twoPhase_Ioi_le hv (hgap_act.trans hghi_le) u hN kmax)
          have hZ_tail : ∀ u, 0 ≤ u → P {ω | u < backlogOn (X ω) (b il) (t_f - b il)}
              ≤ ENNReal.ofReal (F_on u) := fun u hu => by
            dsimp only [F_on]
            rcases le_total (F_gap u) (e.longer (fun z => Real.exp (-z)) u) with hmin | hmin
            · rw [min_eq_left hmin]
              refine (measure_mono fun ω hω => show u < X ω t_f - X ω (b il) from
                lt_of_lt_of_le hω ?_).trans (hY_tail u hu)
              have hle := backlogOn_le_sub (hX.monotone ω) (hX.rightContinuous ω) (b il) hgap_act
              simpa only [add_sub_cancel] using hle
            · rw [min_eq_right hmin]
              refine (measure_mono_ae (hX_path.mono fun ω ⟨hm, hrc, htm⟩ hω =>
                show u < backlogM (X ω) t_f from lt_of_lt_of_le hω ?_)).trans
                (hv.measure_gt_le hEexp hX t_f hu)
              have hle := backlogOn_le_backlogM hm hrc htm (b il) hgap_act
              simpa only [add_sub_cancel] using hle
          have htf_eq : b il + (t_f - b il) = t_f := add_sub_cancel (b il) t_f
          have hY_tail' : ∀ u, 0 ≤ u →
              P {ω | u < X ω (b il + (t_f - b il)) - X ω (b il)} ≤ ENNReal.ofReal (F_gap u) := by
            simpa only [htf_eq] using hY_tail
          rw [← htf_eq]
          exact epStepGapGen_sound hEpre_m hglo_nn hglo_le hX_path
            (measurable_backlogM_comp hXm measurable_const)
            (fun _ _ hS₁ hS₂ => hEpre_past_bil.indep_gap hX hgap_act hS₁ hS₂)
            hFgap_nn hFgap_le1 hFgap_anti hFon_nn hFon_le hY_tail'
            hvs0 hvs_mono hst_pre_nn.1 hpre_from.1 hst_pre_nn.2 (hpre_from.2 hpos)
            (fun r' hr' => hZ_tail (vs r') (hvs0 ▸ hvs_mono 0 r' (Nat.zero_le r') hr')) hr
      set E₀ : Set Ω := E_pre_sum ∩ Extra
      set p_mid : ℝ := min st_at_tf.1 p_cap
      set st_mid : ℝ × (ℕ → ℝ) := (p_mid, fun r => min p_mid (st_at_tf.2 r))
      have hPE₀ : P E₀ ≤ ENNReal.ofReal p_mid := by
        dsimp only [E₀, p_mid]
        rcases le_total st_at_tf.1 p_cap with h1 | h1
        · rw [min_eq_left h1]; exact (measure_mono Set.inter_subset_left).trans hst_at_tf_bd.2.2.1
        · rw [min_eq_right h1]; exact (measure_mono Set.inter_subset_right).trans hPEx
      have hB₀ : ∀ r ≤ M, P (E₀ ∩ {ω | vs r < backlogM (X ω) t_f})
          ≤ ENNReal.ofReal (st_mid.2 r) := fun r hr => by
        dsimp only [st_mid]
        rcases le_total p_mid (st_at_tf.2 r) with h1 | h1
        · rw [min_eq_left h1]; exact (measure_mono Set.inter_subset_left).trans hPE₀
        · rw [min_eq_right h1]
          exact (measure_mono (Set.inter_subset_inter_left _ Set.inter_subset_left)).trans
            (hst_at_tf_bd.2.2.2 r hr)
      have hpost_from := epChainStateFrom_sound (kmax := kmax) hv hX hXm hN hvs0 hvs_mono
        (t₀ := t_f) (E₀ := E₀) (hE_pre_sum_past.inter hEx_past)
        (le_min hst_at_tf_bd.1 hpcap_nn)
        (fun r hr => le_min (le_min hst_at_tf_bd.1 hpcap_nn) (hst_at_tf_bd.2.1 r hr))
        hPE₀ hB₀
        (fun r : Fin ls_post.length => a ls_post[r.1])
        (fun r : Fin ls_post.length => b ls_post[r.1])
        (fun r : Fin ls_post.length => h ls_post[r.1])
        (fun r : Fin ls_post.length => w_max ls_post[r.1])
        (fun r : Fin ls_post.length =>
          if hr : 0 < r.1 then g_lo ls_post[r.1 - 1] ls_post[r.1] else g_lo_from_tf ls_post[r.1])
        (fun r : Fin ls_post.length =>
          if hr : 0 < r.1 then g_hi ls_post[r.1 - 1] ls_post[r.1] else g_hi_from_tf ls_post[r.1])
        (fun r => hab _) (fun r => hw_eq _)
        (fun h0 => by simp only [lt_irrefl, ↓reduceDIte]; exact (hpost_ok _ (hpost_mem 0 h0)).2.2.1)
        (fun h0 => by simp only [lt_irrefl, ↓reduceDIte]; exact (hpost_ok _ (hpost_mem 0 h0)).2.2.2)
        (fun i hi => by
          simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
          exact hg_lo _ _ (hstr_post i (i + 1) (by omega) hi (Nat.lt_succ_self i)))
        (fun i hi => by
          simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
          exact hg_hi _ _ (hstr_post i (i + 1) (by omega) hi (Nat.lt_succ_self i)))
        (fun r => by
          split_ifs with hr
          · exact hg0 _ _ (hstr_post _ _ (by omega) r.2 (by omega))
          · exact (hpost_ok _ (hpost_mem r.1 r.2)).2.1)
        (fun r => hh0 _)
      rw [list_ofFn_eq_epPostCps] at hpost_from
      have hcov_cap : Extra ∩ {ω | ∀ i ∈ S', ∃ t ∈ Set.Icc (a i) (b i), h i < backlogM (X ω) t}
          ⊆ E₀ ∩ {ω | ∀ r : Fin ls_post.length,
              ∃ t ∈ Set.Icc (a ls_post[r.1]) (b ls_post[r.1]),
                h ls_post[r.1] < backlogM (X ω) t} := by
        rintro ω ⟨hEx, hS'⟩
        refine ⟨⟨fun i hi => ?_, hEx⟩, fun r =>
          hS' _ (Finset.mem_inter.1 ((S_post.mem_sort (· ≤ ·)).1 (List.getElem_mem r.2))).1⟩
        obtain ⟨t, ⟨ht1, ht2⟩, hgt⟩ := hS' i (Finset.mem_inter.1 hi).1
        have hbl := backlog_le_add_sub (hX.monotone ω) ht1
        rw [backlog_eq_backlogM (hX.monotone ω) (hX.rightContinuous ω),
          backlog_eq_backlogM (hX.monotone ω) (hX.rightContinuous ω)] at hbl
        linarith [hX.monotone ω ht2]
      exact (measure_mono hcov_cap).trans hpost_from
  · rw [ite_eq_left hsub_al]
    have hnot : ∃ i ∈ S, i ∉ allowed := by
      by_contra hall; push Not at hall; exact hsub_al hall
    obtain ⟨i₀, hi₀S, hi₀n⟩ := hnot
    have hemp : Extra ∩ {ω | ∀ i ∈ S, i ∈ allowed ∧
          (i ∈ always ∨ ∃ t ∈ Set.Icc (a i) (b i), h i < backlogM (X ω) t)} = ∅ := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro _ hS; exact hi₀n (hS i₀ hi₀S).1
    rw [hemp, measure_empty]; exact bot_le

end EpSubsetCap

end Unisono.Solutions.Adaptive
