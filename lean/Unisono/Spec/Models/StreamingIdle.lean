/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.StreamingReceiverXruns
public import Unisono.Spec.Models.ErgodicMean

/-!
# Stationary idle probabilities and convex antitone envelopes in `StreamingWorld`

Foundational utilities shared by the disturbance and joint-level lower bounds:

* **Convex antitone envelope (`convexAntitoneEnv`):** the supremum of all
  non-increasing affine minorants below `φ` on `[0, ∞)`. Satisfies
  `convexAntitoneEnv_le`, `convexAntitoneEnv_antitone`, weighted Jensen
  (`convexAntitoneEnv_le_sum`), and exact equality of infima with any linear
  penalty (`iInf_linear_add_convexAntitoneEnv`).
* **Exact stationary M/G/1 idle probability
  (`one_sub_load_le_measure_backlogM_zero`):** for any compound-Poisson episode
  process with finite mean length and load `ρ = rate * ∫ x, x ∂F < 1`,
  `ENNReal.ofReal (1 - ρ) ≤ P(backlogM X t = 0)` at every true time `t`, proved
  via discrete Skorokhod reflection, the strong law of large numbers, and
  `lintegral_limsup_average_le` (requiring only finite first moment).
* **Prior wrappers** for `hostPaused`, `linkPaused`, and `outage`.
-/

@[expose] public noncomputable section

namespace Unisono.Spec.StreamingWorld

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open GenerativeWorld (Orientation refOrientation Cells cellsLaw pausedPath pausedBetween cellTotal cellTotal_nonneg
  pausedPath_zero pausedPath_monotone pausedPath_rightContinuous pausedPath_sub
  ae_tame_pausedPath tamePath tamePath_of_tame cellSum_le_cellTotal markIn_le
  hasIndepIncrements_pausedPath hasLaw_pausedPath_sub map_shift_of_hasIncrementLaws
  backlog backlogM measurable_backlogM measurable_backlogM_comp backlogM_eq backlogM_eq_iSup
  isBacklog_backlog)

variable {H : Type} {R : ℕ}

/-! ## Lower convex antitone envelope on `[0, ∞)` -/

/-- The lower convex antitone envelope of `φ : ℝ → ℝ` on `[0, ∞)`: the supremum
of all non-increasing affine functions `B ↦ a - m * B` (`m ≥ 0`) lying below
`φ` on `[0, ∞)`. -/
def convexAntitoneEnv (φ : ℝ → ℝ) (B : ℝ) : ℝ :=
  sSup {y : ℝ | ∃ (a m : ℝ), 0 ≤ m ∧ (∀ x, 0 ≤ x → a - m * x ≤ φ x) ∧ y = a - m * B}

private theorem convexAntitoneEnv_nonempty {φ : ℝ → ℝ} (hφ : ∀ x, 0 ≤ x → 0 ≤ φ x) (B : ℝ) :
    {y : ℝ | ∃ (a m : ℝ), 0 ≤ m ∧ (∀ x, 0 ≤ x → a - m * x ≤ φ x) ∧ y = a - m * B}.Nonempty :=
  ⟨0, 0, 0, le_rfl, fun x hx => by simpa using hφ x hx, by ring⟩

private theorem convexAntitoneEnv_bddAbove {φ : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B) :
    BddAbove {y : ℝ | ∃ (a m : ℝ), 0 ≤ m ∧ (∀ x, 0 ≤ x → a - m * x ≤ φ x) ∧ y = a - m * B} :=
  ⟨φ B, by rintro y ⟨a, m, -, hle, rfl⟩; exact hle B hB⟩

theorem convexAntitoneEnv_nonneg {φ : ℝ → ℝ} (hφ : ∀ x, 0 ≤ x → 0 ≤ φ x) {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ convexAntitoneEnv φ B :=
  le_csSup (convexAntitoneEnv_bddAbove hB)
    ⟨0, 0, le_rfl, fun x hx => by simpa using hφ x hx, by ring⟩

theorem convexAntitoneEnv_le {φ : ℝ → ℝ} (hφ : ∀ x, 0 ≤ x → 0 ≤ φ x) {B : ℝ} (hB : 0 ≤ B) :
    convexAntitoneEnv φ B ≤ φ B :=
  csSup_le (convexAntitoneEnv_nonempty hφ B) fun _ ⟨_, _, _, hle, hy⟩ => hy ▸ hle B hB

theorem convexAntitoneEnv_antitone {φ : ℝ → ℝ} (hφ : ∀ x, 0 ≤ x → 0 ≤ φ x)
    {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hle : B₁ ≤ B₂) :
    convexAntitoneEnv φ B₂ ≤ convexAntitoneEnv φ B₁ := by
  refine csSup_le (convexAntitoneEnv_nonempty hφ B₂) ?_
  rintro y ⟨a, m, hm, haff, rfl⟩
  have h1 : a - m * B₂ ≤ a - m * B₁ := by nlinarith
  exact h1.trans (le_csSup (convexAntitoneEnv_bddAbove hB₁) ⟨a, m, hm, haff, rfl⟩)

/-- **Weighted Jensen inequality for `convexAntitoneEnv`.** -/
theorem convexAntitoneEnv_le_sum {ι : Type*} {s : Finset ι} {w x : ι → ℝ} {φ : ℝ → ℝ}
    (hφ : ∀ t, 0 ≤ t → 0 ≤ φ t) (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (hx : ∀ i ∈ s, 0 ≤ x i) :
    convexAntitoneEnv φ (∑ i ∈ s, w i * x i) ≤ ∑ i ∈ s, w i * φ (x i) := by
  refine csSup_le (convexAntitoneEnv_nonempty hφ _) ?_
  rintro y ⟨a, m, -, haff, rfl⟩
  have hrew : a - m * ∑ i ∈ s, w i * x i = ∑ i ∈ s, w i * (a - m * x i) := by
    calc a - m * ∑ i ∈ s, w i * x i
        = a * (∑ i ∈ s, w i) - ∑ i ∈ s, m * (w i * x i) := by rw [hsum, mul_one, Finset.mul_sum]
      _ = ∑ i ∈ s, a * w i - ∑ i ∈ s, m * (w i * x i) := by rw [Finset.mul_sum]
      _ = ∑ i ∈ s, (a * w i - m * (w i * x i)) := by rw [← Finset.sum_sub_distrib]
      _ = ∑ i ∈ s, w i * (a - m * x i) := Finset.sum_congr rfl fun i _ => by ring
  rw [hrew]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (haff (x i) (hx i hi)) (hw i hi)

/-- **Exactness of `convexAntitoneEnv` under any linear penalty:** replacing `φ`
by `convexAntitoneEnv φ` leaves `⨅ B ≥ 0, (α * B + φ B)` completely unchanged. -/
theorem iInf_linear_add_convexAntitoneEnv {φ : ℝ → ℝ} (hφ : ∀ x, 0 ≤ x → 0 ≤ φ x)
    {α : ℝ} (hα : 0 ≤ α) :
    (⨅ B : {B : ℝ // 0 ≤ B}, (α * B.1 + convexAntitoneEnv φ B.1))
      = ⨅ B : {B : ℝ // 0 ≤ B}, (α * B.1 + φ B.1) := by
  have hbdd1 : BddBelow (Set.range fun B : {B : ℝ // 0 ≤ B} => α * B.1 + convexAntitoneEnv φ B.1) :=
    ⟨0, by rintro _ ⟨B, rfl⟩; exact add_nonneg (mul_nonneg hα B.2) (convexAntitoneEnv_nonneg hφ B.2)⟩
  have hbdd2 : BddBelow (Set.range fun B : {B : ℝ // 0 ≤ B} => α * B.1 + φ B.1) :=
    ⟨0, by rintro _ ⟨B, rfl⟩; exact add_nonneg (mul_nonneg hα B.2) (hφ B.1 B.2)⟩
  refine le_antisymm ?_ ?_
  · exact ciInf_mono hbdd1 fun B => add_le_add le_rfl (convexAntitoneEnv_le hφ B.2)
  · set V := ⨅ B : {B : ℝ // 0 ≤ B}, (α * B.1 + φ B.1)
    refine le_ciInf fun B => ?_
    have haff : ∀ x, 0 ≤ x → V - α * x ≤ φ x := fun x hx => by
      have h1 : V ≤ α * x + φ x := ciInf_le hbdd2 ⟨x, hx⟩
      linarith
    have hle : V - α * B.1 ≤ convexAntitoneEnv φ B.1 :=
      le_csSup (convexAntitoneEnv_bddAbove B.2) ⟨V, α, hα, haff, rfl⟩
    linarith

/-! ## Discrete Skorokhod reflection and stationary idle probability -/

/-- Reflected idle accumulator `S(t) = backlog X t + t - X t`. -/
private def idleAccum (X : Time → ℝ) (t : Time) : ℝ :=
  backlog X t + t - X t

private theorem idleAccum_sub_le {X : Time → ℝ} (htame : GenerativeWorld.Tame X)
    (hmono : Monotone X) {a b : Time} (hab : a ≤ b) :
    idleAccum X b - idleAccum X a ≤ b - a := by
  unfold idleAccum
  have hB_a := isBacklog_backlog htame hmono a
  have hB_b := isBacklog_backlog htame hmono b
  suffices h : backlog X b ≤ backlog X a + (X b - X a) by linarith
  refine hB_b.2 ?_
  rintro x ⟨s, hs, rfl⟩
  rcases le_total s a with hsa | has
  · have h1 : X a - X s - (a - s) ≤ backlog X a := hB_a.1 ⟨s, hsa, rfl⟩
    linarith
  · have h1 : X a ≤ X s := hmono has
    have h2 : 0 ≤ backlog X a := hB_a.nonneg
    linarith

private theorem idleAccum_eq_of_gt {X : Time → ℝ} (htame : GenerativeWorld.Tame X)
    (hmono : Monotone X) {a b : Time} (hgt : b - a < backlog X a) :
    idleAccum X b ≤ idleAccum X a := by
  unfold idleAccum
  have hB_a := isBacklog_backlog htame hmono a
  have hB_b := isBacklog_backlog htame hmono b
  suffices h : backlog X b ≤ backlog X a + (X b - X a) - (b - a) by linarith
  refine hB_b.2 ?_
  rintro x ⟨s, hs, rfl⟩
  rcases le_total s a with hsa | has
  · have h1 : X a - X s - (a - s) ≤ backlog X a := hB_a.1 ⟨s, hsa, rfl⟩
    linarith
  · have h1 : X a ≤ X s := hmono has
    linarith

/-- Discrete Skorokhod reflection bound on `[0, N]` at step size `h = 1 / (q + 1)`:
`N - X N - backlog X 0 ≤ h * ∑_{k < N * (q + 1)} 1_{backlog X (k * h) ≤ h}`. -/
private theorem skorokhod_discrete_bound {X : Time → ℝ} (h0 : X 0 = 0)
    (htame : GenerativeWorld.Tame X) (hmono : Monotone X) (q N : ℕ) :
    let h : ℝ := 1 / ((q : ℝ) + 1)
    (N : ℝ) - X (N : ℝ) - backlog X 0
      ≤ h * ∑ k ∈ Finset.range (N * (q + 1)),
          (if backlog X ((k : ℝ) * h) ≤ h then (1 : ℝ) else 0) := by
  classical
  intro h
  have hqpos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hhpos : 0 < h := div_pos zero_lt_one hqpos
  have hend : ((N * (q + 1) : ℕ) : ℝ) * h = (N : ℝ) := by
    simp only [h]; push_cast; field_simp [hqpos.ne']
  have htele : idleAccum X (N : ℝ) - idleAccum X 0
      = ∑ k ∈ Finset.range (N * (q + 1)),
          (idleAccum X (((k + 1 : ℕ) : ℝ) * h) - idleAccum X ((k : ℝ) * h)) := by
    have h1 := Finset.sum_range_sub (fun k : ℕ => idleAccum X ((k : ℝ) * h)) (N * (q + 1))
    rw [hend, Nat.cast_zero, zero_mul] at h1
    exact h1.symm
  have hlhs : (N : ℝ) - X (N : ℝ) - backlog X 0 ≤ idleAccum X (N : ℝ) - idleAccum X 0 := by
    have hbn : 0 ≤ backlog X (N : ℝ) := (isBacklog_backlog htame hmono (N : ℝ)).nonneg
    unfold idleAccum
    rw [h0]
    linarith
  have hstep : ∀ k : ℕ,
      idleAccum X (((k + 1 : ℕ) : ℝ) * h) - idleAccum X ((k : ℝ) * h)
        ≤ h * (if backlog X ((k : ℝ) * h) ≤ h then (1 : ℝ) else 0) := by
    intro k
    have hdiff : ((k + 1 : ℕ) : ℝ) * h - (k : ℝ) * h = h := by push_cast; ring
    have hle : (k : ℝ) * h ≤ ((k + 1 : ℕ) : ℝ) * h := by linarith
    by_cases hsmall : backlog X ((k : ℝ) * h) ≤ h
    · rw [ite_eq_left hsmall, mul_one]
      have h1 := idleAccum_sub_le htame hmono hle
      linarith
    · rw [ite_eq_right hsmall, mul_zero]
      have hgt : ((k + 1 : ℕ) : ℝ) * h - (k : ℝ) * h < backlog X ((k : ℝ) * h) := by
        rw [hdiff]; exact not_le.mp hsmall
      have h1 := idleAccum_eq_of_gt htame hmono hgt
      linarith
  calc (N : ℝ) - X (N : ℝ) - backlog X 0
      ≤ idleAccum X (N : ℝ) - idleAccum X 0 := hlhs
    _ = ∑ k ∈ Finset.range (N * (q + 1)),
          (idleAccum X (((k + 1 : ℕ) : ℝ) * h) - idleAccum X ((k : ℝ) * h)) := htele
    _ ≤ ∑ k ∈ Finset.range (N * (q + 1)),
          h * (if backlog X ((k : ℝ) * h) ≤ h then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun k _ => hstep k
    _ = h * ∑ k ∈ Finset.range (N * (q + 1)),
          (if backlog X ((k : ℝ) * h) ≤ h then (1 : ℝ) else 0) := (Finset.mul_sum _ _ _).symm

/-- Moving the cells by `k` cells shifts `pausedPath` by `k` seconds. -/
private theorem pausedPath_shiftCells (k : ℤ) (ω : Cells) (t : Time) :
    pausedPath (shiftCells k ω) t = pausedPath ω (t + k) - pausedPath ω k := by
  have h1 : ∀ a b : ℝ, a ≤ b →
      pausedPath (shiftCells k ω) b - pausedPath (shiftCells k ω) a
        = pausedPath ω (b + k) - pausedPath ω (a + k) := fun a b hab => by
    rw [pausedPath_sub hab, pausedPath_sub (by linarith : a + k ≤ b + k),
      GenerativeWorld.pausedBetween_shiftCells]
  rcases le_total 0 t with ht | ht
  · have h := h1 0 t ht
    rw [pausedPath_zero, sub_zero, zero_add] at h
    exact h
  · have h := h1 t 0 ht
    rw [pausedPath_zero, zero_sub, zero_add] at h
    linarith

private theorem backlogM_pausedPath_shiftCells (k : ℤ) (ω : Cells) (t : Time) :
    backlogM (pausedPath (shiftCells k ω)) t = backlogM (pausedPath ω) (t + k) := by
  have hfun : pausedPath (shiftCells k ω) = fun s => pausedPath ω (s + k) - pausedPath ω k :=
    funext fun s => pausedPath_shiftCells k ω s
  rw [hfun]
  have hright_s : ∀ u, ContinuousWithinAt (fun s => pausedPath ω (s + k) - pausedPath ω k)
      (Set.Ici u) u := fun u => by
    have hc : ContinuousWithinAt (fun s : ℝ => s + k) (Set.Ici u) u :=
      (continuous_id.add continuous_const).continuousWithinAt
    have hmap : Set.MapsTo (fun s : ℝ => s + k) (Set.Ici u) (Set.Ici (u + k)) :=
      fun s hs => by simp only [Set.mem_Ici] at hs ⊢; linarith
    exact (ContinuousWithinAt.comp (g := pausedPath ω) (f := fun s : ℝ => s + k)
      (pausedPath_rightContinuous ω (u + k)) hc hmap).sub continuousWithinAt_const
  rw [backlogM_eq_iSup hright_s t, backlogM_eq_iSup (pausedPath_rightContinuous ω) (t + k)]
  congr 1
  funext q
  have hsub : t - (q.1 : ℝ) + (k : ℝ) = (t + (k : ℝ)) - (q.1 : ℝ) := by ring
  rw [hsub]
  ring

/-- Stationarity of `backlogM (pausedPath ω) t` under `cellsLaw rate F`. -/
private theorem measure_pausedPath_backlogM_le (rate : ℝ≥0) (F : Measure ℝ)
    [IsProbabilityMeasure F] (hF : F (Set.Iic 0) = 0) (t b : ℝ) :
    cellsLaw rate F {ω | backlogM (pausedPath ω) t ≤ b}
      = cellsLaw rate F {ω | backlogM (pausedPath ω) 0 ≤ b} := by
  have _ : IsProbabilityMeasure (cellsLaw rate F) := by unfold cellsLaw; infer_instance
  let L : ℝ → ℝ → Measure ℝ := fun s u => GenerativeWorld.pauseLaw (rate * Real.toNNReal (u - s)) F
  have hinc : HasIncrementLaws L (fun u ω => pausedPath ω u) (cellsLaw rate F) :=
    ⟨pausedPath_zero,
      hasIndepIncrements_pausedPath rate F hF,
      fun s u hsu => by
        have h1 := hasLaw_pausedPath_sub rate F hF hsu
        have hnn : Real.toNNReal ((rate : ℝ) * (u - s)) = rate * Real.toNNReal (u - s) := by
          rw [Real.toNNReal_mul rate.coe_nonneg, Real.toNNReal_coe]
        simpa only [L, hnn] using h1⟩
  have hshift := map_shift_of_hasIncrementLaws hinc pausedPath_rightContinuous t
    (fun s u => by simp only [L]; congr 3; ring)
  have hS : MeasurableSet {X : Time → ℝ | backlogM X 0 ≤ b} :=
    measurableSet_Iic.preimage (measurable_backlogM_comp measurable_id measurable_const)
  have hpp_m : Measurable (pausedPath : Cells → Time → ℝ) :=
    measurable_pi_iff.mpr GenerativeWorld.measurable_pausedPath
  have hsh_m : Measurable (fun ω : Cells => fun u : Time => pausedPath ω (u + t) - pausedPath ω t) :=
    (GenerativeWorld.measurable_path_shift_sub t).comp hpp_m
  have hpre : {ω : Cells | backlogM (pausedPath ω) t ≤ b}
      = (fun ω u => pausedPath ω (u + t) - pausedPath ω t) ⁻¹' {X | backlogM X 0 ≤ b} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [backlogM_shift_zero (pausedPath_rightContinuous ω) t]
  rw [hpre, ← Measure.map_apply hsh_m hS, hshift, Measure.map_apply hpp_m hS]
  rfl

/-- Almost surely under `cellsLaw rate F`, `(∑_{i < N + 1} cellTotal (ω i)) / N → load`
and `pausedPath ω N ≤ ∑_{i < N + 1} cellTotal (ω i)`. -/
private theorem ae_limsup_pausedPath_div_le (rate : ℝ≥0) (F : Measure ℝ) [IsProbabilityMeasure F]
    (hF : F (Set.Iic 0) = 0) (hmean : Integrable (fun x : ℝ => x) F) :
    ∀ᵐ ω ∂cellsLaw rate F,
      ∃ Y : ℕ → ℝ,
        (∀ N : ℕ, pausedPath ω (N : ℝ) ≤ Y N) ∧
        Tendsto (fun N : ℕ => Y N / (N : ℝ)) atTop (𝓝 ((rate : ℝ) * ∫ x, x ∂F)) := by
  have _ : IsProbabilityMeasure (cellsLaw rate F) := by unfold cellsLaw; infer_instance
  let Z : ℕ → Cells → ℝ := fun i ω => cellTotal (ω (i : ℤ))
  have hmeasZ : ∀ i, Measurable (Z i) := fun i =>
    GenerativeWorld.measurable_cellTotal.comp (measurable_pi_apply (i : ℤ))
  have heval : ∀ i : ℕ, (cellsLaw rate F).map (fun ω : Cells => ω (i : ℤ))
      = GenerativeWorld.cellLaw rate F := fun i =>
    (measurePreserving_eval_infinitePi (fun _ : ℤ => GenerativeWorld.cellLaw rate F) (i : ℤ)).map_eq
  have hmap : ∀ i, (cellsLaw rate F).map (Z i)
      = (GenerativeWorld.cellLaw rate F).map cellTotal := fun i => by
    rw [show Z i = cellTotal ∘ fun ω : Cells => ω (i : ℤ) from rfl,
      ← Measure.map_map GenerativeWorld.measurable_cellTotal (measurable_pi_apply _), heval i]
  have hint : Integrable (Z 0) (cellsLaw rate F) := by
    have h := GenerativeWorld.integrable_cellTotal rate F hF hmean
    rw [← heval 0] at h
    exact (integrable_map_measure GenerativeWorld.measurable_cellTotal.aestronglyMeasurable
      (measurable_pi_apply _).aemeasurable).mp h
  have hmeanZ : ∫ ω, Z 0 ω ∂cellsLaw rate F = (rate : ℝ) * ∫ x, x ∂F := by
    rw [← GenerativeWorld.integral_cellTotal rate F hF hmean]
    calc ∫ ω, Z 0 ω ∂cellsLaw rate F
        = ∫ c, cellTotal c ∂(cellsLaw rate F).map (fun ω : Cells => ω ((0 : ℕ) : ℤ)) :=
          (integral_map (φ := fun ω : Cells => ω ((0 : ℕ) : ℤ))
            (measurable_pi_apply _).aemeasurable
            GenerativeWorld.measurable_cellTotal.aestronglyMeasurable).symm
      _ = ∫ c, cellTotal c ∂GenerativeWorld.cellLaw rate F := by rw [heval 0]
  have hpair : Pairwise (fun i j => IndepFun (Z i) (Z j) (cellsLaw rate F)) := fun i j hij =>
    ((iIndepFun_infinitePi (fun _ : ℤ => GenerativeWorld.measurable_cellTotal)).indepFun
      (show (i : ℤ) ≠ (j : ℤ) by exact_mod_cast hij))
  have hident : ∀ i, IdentDistrib (Z i) (Z 0) (cellsLaw rate F) (cellsLaw rate F) := fun i =>
    ⟨(hmeasZ i).aemeasurable, (hmeasZ 0).aemeasurable, by rw [hmap i, hmap 0]⟩
  filter_upwards [strong_law_ae_real Z hint hpair hident] with ω hω
  rw [hmeanZ] at hω
  refine ⟨fun N => ∑ i ∈ Finset.range (N + 1), Z i ω, fun N => ?_, ?_⟩
  · have hsub := pausedPath_sub (show (0 : ℝ) ≤ N by positivity) ω
    rw [pausedPath_zero, sub_zero] at hsub
    rw [hsub]
    unfold pausedBetween
    rw [Int.floor_zero, Int.floor_natCast]
    have hIcc : Finset.Icc (0 : ℤ) (N : ℤ) = (Finset.range (N + 1)).map
        ⟨Int.ofNat, fun _ _ h => Int.ofNat.inj h⟩ := by
      ext z
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩
        refine ⟨z.toNat, ?_, Int.toNat_of_nonneg h1⟩; omega
      · rintro ⟨m, hm, rfl⟩
        change (0 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) ≤ (N : ℤ)
        omega
    rw [hIcc, Finset.sum_map]
    exact Finset.sum_le_sum fun i _ => cellSum_le_cellTotal (markIn_le (i : ℤ) 0 N) _
  · have hsucc : Tendsto (fun N : ℕ => (∑ i ∈ Finset.range (N + 1), Z i ω) / ((N + 1 : ℕ) : ℝ))
        atTop (𝓝 ((rate : ℝ) * ∫ x, x ∂F)) := hω.comp (tendsto_add_atTop_nat 1)
    have hratio : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
      have heq : ∀ᶠ N : ℕ in atTop, ((N + 1 : ℕ) : ℝ) / (N : ℝ) = 1 + 1 / (N : ℝ) := by
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp [hN0]
      refine Tendsto.congr' (heq.mono fun _ h => h.symm) ?_
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    have hmul := hsucc.mul hratio
    rw [mul_one] at hmul
    refine Tendsto.congr' ?_ hmul
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
    field_simp [hN1]

/-- **Exact stationary M/G/1 idle probability lower bound:**
for any compound-Poisson episode process with finite mean length and load
`ρ = rate * ∫ x, x ∂F < 1`, the stationary probability that `backlogM` is zero
is at least `1 - ρ`. -/
theorem one_sub_load_le_measure_backlogM_zero
    (rate : ℝ≥0) (F : Measure ℝ) [IsProbabilityMeasure F]
    (hF : F (Set.Iic 0) = 0) (hmean : Integrable (fun x : ℝ => x) F)
    (hload : (rate : ℝ) * ∫ x, x ∂F < 1) :
    ENNReal.ofReal (1 - (rate : ℝ) * ∫ x, x ∂F)
      ≤ cellsLaw rate F {ω | backlogM (pausedPath ω) 0 = 0} := by
  classical
  set μ := cellsLaw rate F
  have _ : IsProbabilityMeasure μ := by unfold μ cellsLaw; infer_instance
  set ρ : ℝ := (rate : ℝ) * ∫ x, x ∂F
  have h1ρ : 0 < 1 - ρ := by linarith
  -- Step 1: for every `q : ℕ`, `ENNReal.ofReal (1 - ρ) ≤ μ {ω | backlogM (pausedPath ω) 0 ≤ 1 / (q + 1)}`.
  have hstep : ∀ q : ℕ,
      ENNReal.ofReal (1 - ρ) ≤ μ {ω | backlogM (pausedPath ω) 0 ≤ 1 / ((q : ℝ) + 1)} := by
    intro q
    set h : ℝ := 1 / ((q : ℝ) + 1)
    have hqpos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
    have hpp_m : Measurable (pausedPath : Cells → Time → ℝ) :=
      measurable_pi_iff.mpr GenerativeWorld.measurable_pausedPath
    let ind (r : ℕ) (ω : Cells) : ℝ≥0∞ :=
      ({ω : Cells | backlogM (pausedPath ω) ((r : ℝ) * h) ≤ h}).indicator (fun _ => (1 : ℝ≥0∞)) ω
    have hind_m : ∀ r, Measurable (ind r) := fun r =>
      measurable_const.indicator
        (measurableSet_Iic.preimage (measurable_backlogM_comp hpp_m measurable_const))
    let Γ (ω : Cells) : ℝ≥0∞ :=
      ((q + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ r ∈ Finset.range (q + 1), ind r ω
    have hΓ_m : Measurable Γ :=
      measurable_const.mul (Finset.measurable_sum _ fun r _ => hind_m r)
    have hT_mp : MeasurePreserving (shiftCells (1 : ℤ)) μ μ :=
      measurePreserving_shiftCells (GenerativeWorld.cellLaw rate F) 1
    have herg := Unisono.Spec.lintegral_limsup_average_le hT_mp hΓ_m
    -- Compute `∫⁻ ω, Γ ω ∂μ = μ {ω | backlogM (pausedPath ω) 0 ≤ h}`.
    have hΓ_int : ∫⁻ ω, Γ ω ∂μ = μ {ω | backlogM (pausedPath ω) 0 ≤ h} := by
      simp only [Γ]
      rw [lintegral_const_mul _ (Finset.measurable_sum _ fun r _ => hind_m r),
        lintegral_finsetSum _ fun r _ => hind_m r]
      have hterm : ∀ r : ℕ, ∫⁻ ω, ind r ω ∂μ = μ {ω | backlogM (pausedPath ω) 0 ≤ h} := by
        intro r
        unfold ind
        have hSm : MeasurableSet {ω : Cells | backlogM (pausedPath ω) ((r : ℝ) * h) ≤ h} :=
          measurableSet_Iic.preimage (measurable_backlogM_comp hpp_m measurable_const)
        rw [lintegral_indicator_const hSm, one_mul]
        exact measure_pausedPath_backlogM_le rate F hF ((r : ℝ) * h) h
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
        ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q))
          (ENNReal.natCast_ne_top _), one_mul]
    -- Show a.e. `ENNReal.ofReal (1 - ρ) ≤ limsup_N ((∑ i < N, Γ ((shiftCells 1)^[i] ω)) / N)`.
    have hae_le : ∀ᵐ ω ∂μ,
        ENNReal.ofReal (1 - ρ)
          ≤ limsup (fun N : ℕ => (∑ i ∈ Finset.range N, Γ ((shiftCells (1 : ℤ))^[i] ω)) / (N : ℝ≥0∞))
              atTop := by
      filter_upwards [ae_tame_pausedPath rate F hF hmean hload,
        ae_limsup_pausedPath_div_le rate F hF hmean] with ω htame ⟨Y, hYle, hYlim⟩
      have hiter : ∀ i : ℕ, (shiftCells (1 : ℤ))^[i] ω = shiftCells (i : ℤ) ω := by
        intro i
        induction i with
        | zero => funext z; simp [shiftCells]
        | succ i ih =>
          rw [Function.iterate_succ_apply', ih]
          funext z; simp only [shiftCells]; congr 1; push_cast; ring
      have hsk_N : ∀ N : ℕ, 1 ≤ N →
          ENNReal.ofReal (1 - Y N / (N : ℝ) - backlog (pausedPath ω) 0 / (N : ℝ))
            ≤ (∑ i ∈ Finset.range N, Γ ((shiftCells (1 : ℤ))^[i] ω)) / (N : ℝ≥0∞) := by
        intro N hN1
        have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
        have hsk := skorokhod_discrete_bound (pausedPath_zero ω) htame (pausedPath_monotone ω) q N
        have hdiv : 1 - Y N / (N : ℝ) - backlog (pausedPath ω) 0 / (N : ℝ)
            ≤ (h / (N : ℝ)) * ∑ k ∈ Finset.range (N * (q + 1)),
                (if backlog (pausedPath ω) ((k : ℝ) * h) ≤ h then (1 : ℝ) else 0) := by
          have h1 : (N : ℝ) - Y N - backlog (pausedPath ω) 0
              ≤ (N : ℝ) - pausedPath ω (N : ℝ) - backlog (pausedPath ω) 0 := by linarith [hYle N]
          have h2 := h1.trans hsk
          have h3 := div_le_div_of_nonneg_right h2 hNpos.le
          have hl : ((N : ℝ) - Y N - backlog (pausedPath ω) 0) / (N : ℝ)
              = 1 - Y N / (N : ℝ) - backlog (pausedPath ω) 0 / (N : ℝ) := by
            field_simp [hNpos.ne']
          have hr : (h * ∑ k ∈ Finset.range (N * (q + 1)),
                (if backlog (pausedPath ω) ((k : ℝ) * h) ≤ h then (1 : ℝ) else 0)) / (N : ℝ)
              = (h / (N : ℝ)) * ∑ k ∈ Finset.range (N * (q + 1)),
                (if backlog (pausedPath ω) ((k : ℝ) * h) ≤ h then (1 : ℝ) else 0) := by ring
          linarith
        refine (ENNReal.ofReal_le_ofReal hdiv).trans_eq ?_
        have hsum_nn : ∀ k : ℕ, (0 : ℝ) ≤ if backlog (pausedPath ω) ((k : ℝ) * h) ≤ h then 1 else 0 :=
          fun k => by split_ifs <;> norm_num
        rw [ENNReal.ofReal_mul (div_nonneg (by positivity) hNpos.le),
          ENNReal.ofReal_sum_of_nonneg (fun k _ => hsum_nn k)]
        -- Re-index `k ∈ range (N * (q + 1))` as `(i, r) ∈ range N × range (q + 1)`.
        have hreindex : ∑ k ∈ Finset.range (N * (q + 1)),
              ENNReal.ofReal (if backlog (pausedPath ω) ((k : ℝ) * h) ≤ h then (1 : ℝ) else 0)
            = ∑ i ∈ Finset.range N, ∑ r ∈ Finset.range (q + 1),
                ind r ((shiftCells (1 : ℤ))^[i] ω) := by
          rw [← Finset.sum_product']
          refine Finset.sum_nbij' (fun k => (k / (q + 1), k % (q + 1)))
            (fun p => p.1 * (q + 1) + p.2) ?_ ?_ ?_ ?_ ?_
          · intro k hk
            simp only [Finset.mem_range, Finset.mem_product] at hk ⊢
            exact ⟨(Nat.div_lt_iff_lt_mul (Nat.succ_pos q)).mpr hk, Nat.mod_lt k (Nat.succ_pos q)⟩
          · rintro ⟨i, r⟩ hp
            simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
            nlinarith
          · intro k _; exact Nat.div_add_mod' k (q + 1)
          · rintro ⟨i, r⟩ hp
            simp only [Finset.mem_product, Finset.mem_range] at hp
            ext
            · dsimp only
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos q),
                Nat.div_eq_of_lt hp.2, Nat.zero_add]
            · dsimp only
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp.2]
          · intro k _
            set i := k / (q + 1)
            set r := k % (q + 1)
            have hkr : ((k : ℝ) * h) = (r : ℝ) * h + (i : ℝ) := by
              have hdiv_eq : k = i * (q + 1) + r := (Nat.div_add_mod' k (q + 1)).symm
              have hcast : (k : ℝ) = (i : ℝ) * ((q : ℝ) + 1) + (r : ℝ) := by
                have h1 : (k : ℝ) = ((i * (q + 1) + r : ℕ) : ℝ) := by exact_mod_cast hdiv_eq
                push_cast at h1; exact h1
              rw [hcast]; simp only [h]; field_simp [hqpos.ne']; ring
            have hbm : backlog (pausedPath ω) ((k : ℝ) * h)
                = backlogM (pausedPath ((shiftCells (1 : ℤ))^[i] ω)) ((r : ℝ) * h) := by
              rw [hiter i, backlogM_pausedPath_shiftCells, Int.cast_natCast, ← hkr]
              exact (backlogM_eq (pausedPath_monotone ω) (pausedPath_rightContinuous ω)
                (isBacklog_backlog htame (pausedPath_monotone ω) _)).symm
            rw [hbm]
            unfold ind
            by_cases hle : backlogM (pausedPath ((shiftCells (1 : ℤ))^[i] ω)) ((r : ℝ) * h) ≤ h
            · rw [ite_eq_left hle, Set.indicator_of_mem hle, ENNReal.ofReal_one]
            · rw [ite_eq_right hle, Set.indicator_of_notMem hle, ENNReal.ofReal_zero]
        rw [hreindex]
        simp only [Γ, ← Finset.mul_sum]
        rw [ENNReal.ofReal_div_of_pos hNpos, ENNReal.ofReal_natCast,
          show ENNReal.ofReal h = ((q + 1 : ℕ) : ℝ≥0∞)⁻¹ by
            simp only [h, one_div]
            rw [ENNReal.ofReal_inv_of_pos hqpos, ← Nat.cast_succ, ENNReal.ofReal_natCast],
          div_eq_mul_inv, div_eq_mul_inv]
        ac_rfl
      have hlim_lhs : Tendsto (fun N : ℕ =>
            ENNReal.ofReal (1 - Y N / (N : ℝ) - backlog (pausedPath ω) 0 / (N : ℝ)))
          atTop (𝓝 (ENNReal.ofReal (1 - ρ))) := by
        have hreal : Tendsto (fun N : ℕ => 1 - Y N / (N : ℝ) - backlog (pausedPath ω) 0 / (N : ℝ))
            atTop (𝓝 (1 - ρ - 0)) :=
          ((tendsto_const_nhds.sub hYlim).sub
            (tendsto_const_div_atTop_nhds_zero_nat (backlog (pausedPath ω) 0)))
        rw [sub_zero] at hreal
        exact (ENNReal.continuous_ofReal.tendsto _).comp hreal
      rw [← hlim_lhs.limsup_eq]
      exact Filter.limsup_le_limsup (eventually_atTop.mpr ⟨1, hsk_N⟩)
    calc ENNReal.ofReal (1 - ρ)
        = ∫⁻ _, ENNReal.ofReal (1 - ρ) ∂μ := by rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ ω, limsup (fun N : ℕ =>
            (∑ i ∈ Finset.range N, Γ ((shiftCells (1 : ℤ))^[i] ω)) / (N : ℝ≥0∞)) atTop ∂μ :=
          lintegral_mono_ae hae_le
      _ ≤ ∫⁻ ω, Γ ω ∂μ := herg
      _ = μ {ω | backlogM (pausedPath ω) 0 ≤ h} := hΓ_int
  -- Step 2: let `q → ∞`, using `0 ≤ backlogM (pausedPath ω) 0` a.e. (`tame` + `monotone`).
  have hpp_m : Measurable (pausedPath : Cells → Time → ℝ) :=
    measurable_pi_iff.mpr GenerativeWorld.measurable_pausedPath
  let S (q : ℕ) : Set Cells := {ω | backlogM (pausedPath ω) 0 ≤ 1 / ((q : ℝ) + 1)}
  have hSm : ∀ q, MeasurableSet (S q) := fun q =>
    measurableSet_Iic.preimage (measurable_backlogM_comp hpp_m measurable_const)
  have hanti : Antitone S := fun a b hab ω hω => by
    have hle : (1 : ℝ) / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hab)
    exact hω.trans hle
  have htend : Tendsto (fun q => μ (S q)) atTop (𝓝 (μ (⋂ q, S q))) :=
    tendsto_measure_iInter_atTop (fun q => (hSm q).nullMeasurableSet) hanti
      ⟨0, measure_ne_top μ _⟩
  have hle_inter : ENNReal.ofReal (1 - ρ) ≤ μ (⋂ q, S q) :=
    ge_of_tendsto' htend hstep
  refine hle_inter.trans ?_
  have hsub : ∀ᵐ ω ∂μ, ω ∈ (⋂ q, S q) → ω ∈ {ω : Cells | backlogM (pausedPath ω) 0 = 0} := by
    filter_upwards [ae_tame_pausedPath rate F hF hmean hload] with ω htame hmem
    have hle0 : backlogM (pausedPath ω) 0 ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨q, hq⟩ := exists_nat_one_div_lt hε
      have h1 : backlogM (pausedPath ω) 0 ≤ 1 / ((q : ℝ) + 1) := Set.mem_iInter.mp hmem q
      linarith
    have hge0 : 0 ≤ backlogM (pausedPath ω) 0 := by
      rw [backlogM_eq (pausedPath_monotone ω) (pausedPath_rightContinuous ω)
        (isBacklog_backlog htame (pausedPath_monotone ω) 0)]
      exact (isBacklog_backlog htame (pausedPath_monotone ω) 0).nonneg
    exact le_antisymm hle0 hge0
  exact measure_mono_ae hsub

/-! ## Stationary idle probabilities in `StreamingWorld` -/

/-- Stationary probability that `hostPaused h` has zero backlog at time `t` is
at least `1 - f.hostPauseRate h * ∫ x, x ∂(f.hostPauseLength h)`. -/
theorem Prior.measure_hostPaused_backlogM_zero_ge [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) (h : H) (t : Time) :
    ENNReal.ofReal (1 - f.hostPauseRate h * ∫ x, x ∂(f.hostPauseLength h))
      ≤ P {ω | backlogM ((D ω).hostPaused h) t = 0} := by
  have hprob := hD.prob
  have hm := hD.aemeasurable
  have := f.hostPauseLength_prob h
  have hload' : ((Real.toNNReal (f.hostPauseRate h) : ℝ≥0) : ℝ)
      * ∫ x, x ∂(f.hostPauseLength h) < 1 := by
    rw [Real.coe_toNNReal _ (f.hostPauseRate_nonneg h)]
    exact f.hostLoad_lt_one h
  have h1 := one_sub_load_le_measure_backlogM_zero (Real.toNNReal (f.hostPauseRate h))
    (f.hostPauseLength h) (f.hostPauseLength_pos h) (f.hostPauseLength_mean h) hload'
  rw [Real.coe_toNNReal _ (f.hostPauseRate_nonneg h)] at h1
  refine h1.trans_eq ?_
  -- Transport from `cellsLaw` to `P` via `Prior.map_shiftTime` and `Prior.map_draw_eq`.
  have hS : MeasurableSet {d : Draw H R | backlogM (d.hostPaused h) 0 = 0} :=
    (measurableSet_singleton 0).preimage
      (measurable_backlogM_comp ((measurable_pi_apply h).comp measurable_draw_hostPaused)
        measurable_const)
  have hstep1 : P {ω | backlogM ((D ω).hostPaused h) t = 0}
      = P {ω | backlogM ((D ω).hostPaused h) 0 = 0} := by
    have hpre : {ω | backlogM ((D ω).hostPaused h) t = 0}
        = (fun ω => (D ω).shiftTime m t) ⁻¹' {d | backlogM (d.hostPaused h) 0 = 0} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      change backlogM ((D ω).hostPaused h) t = 0
        ↔ backlogM (fun s => (D ω).hostPaused h (s + t) - (D ω).hostPaused h t) 0 = 0
      rw [backlogM_shift_zero ((hD.hostPaused_law h).rightContinuous ω) t]
    have hsh_m : AEMeasurable (fun ω => (D ω).shiftTime m t) P :=
      (measurable_shiftTime m t).comp_aemeasurable hm
    rw [hpre, ← Measure.map_apply_of_aemeasurable hsh_m hS, hD.map_shiftTime t,
      Measure.map_apply_of_aemeasurable hm hS]
    rfl
  rw [hstep1]
  have hcan := hD.map_draw_eq (canonicalDraw_prior m f)
  rw [show P {ω | backlogM ((D ω).hostPaused h) 0 = 0}
        = (P.map D) {d | backlogM (d.hostPaused h) 0 = 0}
      from (Measure.map_apply_of_aemeasurable hm hS).symm,
    hcan, Measure.map_apply_of_aemeasurable (canonicalDraw_prior m f).aemeasurable hS]
  have hmp := measurePreserving_eval_infinitePi (partLaw m f) (.hostPaused h)
  have htame_ae : ∀ᵐ c ∂(partLaw m f (.hostPaused h)), tamePath c = pausedPath c :=
    (ae_tame_pausedPath (Real.toNNReal (f.hostPauseRate h)) (f.hostPauseLength h)
      (f.hostPauseLength_pos h) (f.hostPauseLength_mean h) hload').mono
      fun c hc => tamePath_of_tame hc
  have hpre_eq : canonicalDraw f ⁻¹' {d | backlogM (d.hostPaused h) 0 = 0}
      =ᵐ[Measure.infinitePi (partLaw m f)]
      (fun y : (p : Part H R) → p.Coordinate => y (.hostPaused h)) ⁻¹'
        {c | backlogM (pausedPath c) 0 = 0} := by
    refine (hmp.quasiMeasurePreserving.ae htame_ae).mono fun y hy => ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    change backlogM (tamePath (y (.hostPaused h))) 0 = 0
      ↔ backlogM (pausedPath (y (.hostPaused h))) 0 = 0
    rw [hy]
  rw [measure_congr hpre_eq]
  have hSc : MeasurableSet {c : Cells | backlogM (pausedPath c) 0 = 0} :=
    (measurableSet_singleton 0).preimage
      (measurable_backlogM_comp (measurable_pi_iff.mpr GenerativeWorld.measurable_pausedPath)
        measurable_const)
  exact (hmp.measure_preimage hSc.nullMeasurableSet).symm

/-- Stationary probability that `linkPaused i j` has zero backlog at time `t` is
at least `1 - f.linkPauseRate i j * ∫ x, x ∂(f.linkPauseLength i j)`. -/
theorem Prior.measure_linkPaused_backlogM_zero_ge [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) (i j : H) (t : Time) :
    ENNReal.ofReal (1 - f.linkPauseRate i j * ∫ x, x ∂(f.linkPauseLength i j))
      ≤ P {ω | backlogM ((D ω).linkPaused i j) t = 0} := by
  have hprob := hD.prob
  have hm := hD.aemeasurable
  have := f.linkPauseLength_prob i j
  have hload' : ((Real.toNNReal (f.linkPauseRate i j) : ℝ≥0) : ℝ)
      * ∫ x, x ∂(f.linkPauseLength i j) < 1 := by
    rw [Real.coe_toNNReal _ (f.linkPauseRate_nonneg i j)]
    exact f.linkLoad_lt_one i j
  have h1 := one_sub_load_le_measure_backlogM_zero (Real.toNNReal (f.linkPauseRate i j))
    (f.linkPauseLength i j) (f.linkPauseLength_pos i j) (f.linkPauseLength_mean i j) hload'
  rw [Real.coe_toNNReal _ (f.linkPauseRate_nonneg i j)] at h1
  refine h1.trans_eq ?_
  have hS : MeasurableSet {d : Draw H R | backlogM (d.linkPaused i j) 0 = 0} :=
    (measurableSet_singleton 0).preimage
      (measurable_backlogM_comp
        ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_draw_linkPaused))
        measurable_const)
  have hstep1 : P {ω | backlogM ((D ω).linkPaused i j) t = 0}
      = P {ω | backlogM ((D ω).linkPaused i j) 0 = 0} := by
    have hpre : {ω | backlogM ((D ω).linkPaused i j) t = 0}
        = (fun ω => (D ω).shiftTime m t) ⁻¹' {d | backlogM (d.linkPaused i j) 0 = 0} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      change backlogM ((D ω).linkPaused i j) t = 0
        ↔ backlogM (fun s => (D ω).linkPaused i j (s + t) - (D ω).linkPaused i j t) 0 = 0
      rw [backlogM_shift_zero ((hD.linkPaused_law i j).rightContinuous ω) t]
    have hsh_m : AEMeasurable (fun ω => (D ω).shiftTime m t) P :=
      (measurable_shiftTime m t).comp_aemeasurable hm
    rw [hpre, ← Measure.map_apply_of_aemeasurable hsh_m hS, hD.map_shiftTime t,
      Measure.map_apply_of_aemeasurable hm hS]
    rfl
  rw [hstep1]
  have hcan := hD.map_draw_eq (canonicalDraw_prior m f)
  rw [show P {ω | backlogM ((D ω).linkPaused i j) 0 = 0}
        = (P.map D) {d | backlogM (d.linkPaused i j) 0 = 0}
      from (Measure.map_apply_of_aemeasurable hm hS).symm,
    hcan, Measure.map_apply_of_aemeasurable (canonicalDraw_prior m f).aemeasurable hS]
  have hmp := measurePreserving_eval_infinitePi (partLaw m f) (.linkPaused i j)
  have htame_ae : ∀ᵐ c ∂(partLaw m f (.linkPaused i j)), tamePath c = pausedPath c :=
    (ae_tame_pausedPath (Real.toNNReal (f.linkPauseRate i j)) (f.linkPauseLength i j)
      (f.linkPauseLength_pos i j) (f.linkPauseLength_mean i j) hload').mono
      fun c hc => tamePath_of_tame hc
  have hpre_eq : canonicalDraw f ⁻¹' {d | backlogM (d.linkPaused i j) 0 = 0}
      =ᵐ[Measure.infinitePi (partLaw m f)]
      (fun y : (p : Part H R) → p.Coordinate => y (.linkPaused i j)) ⁻¹'
        {c | backlogM (pausedPath c) 0 = 0} := by
    refine (hmp.quasiMeasurePreserving.ae htame_ae).mono fun y hy => ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    change backlogM (tamePath (y (.linkPaused i j))) 0 = 0
      ↔ backlogM (pausedPath (y (.linkPaused i j))) 0 = 0
    rw [hy]
  rw [measure_congr hpre_eq]
  have hSc : MeasurableSet {c : Cells | backlogM (pausedPath c) 0 = 0} :=
    (measurableSet_singleton 0).preimage
      (measurable_backlogM_comp (measurable_pi_iff.mpr GenerativeWorld.measurable_pausedPath)
        measurable_const)
  exact (hmp.measure_preimage hSc.nullMeasurableSet).symm

/-- Stationary probability that `outage i j` has zero backlog at time `t` is
at least `1 - f.outageRate i j * ∫ x, x ∂(f.outageLength i j)`. -/
theorem Prior.measure_outage_backlogM_zero_ge [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) (i j : H) (t : Time) :
    ENNReal.ofReal (1 - f.outageRate i j * ∫ x, x ∂(f.outageLength i j))
      ≤ P {ω | backlogM ((D ω).outage i j) t = 0} := by
  have hprob := hD.prob
  have hm := hD.aemeasurable
  have := f.outageLength_prob i j
  have hload' : ((Real.toNNReal (f.outageRate i j) : ℝ≥0) : ℝ)
      * ∫ x, x ∂(f.outageLength i j) < 1 := by
    rw [Real.coe_toNNReal _ (f.outageRate_nonneg i j)]
    exact f.outageLoad_lt_one i j
  have h1 := one_sub_load_le_measure_backlogM_zero (Real.toNNReal (f.outageRate i j))
    (f.outageLength i j) (f.outageLength_pos i j) (f.outageLength_mean i j) hload'
  rw [Real.coe_toNNReal _ (f.outageRate_nonneg i j)] at h1
  refine h1.trans_eq ?_
  have hS : MeasurableSet {d : Draw H R | backlogM (d.outage i j) 0 = 0} :=
    (measurableSet_singleton 0).preimage
      (measurable_backlogM_comp
        ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_draw_outage))
        measurable_const)
  have hstep1 : P {ω | backlogM ((D ω).outage i j) t = 0}
      = P {ω | backlogM ((D ω).outage i j) 0 = 0} := by
    have hpre : {ω | backlogM ((D ω).outage i j) t = 0}
        = (fun ω => (D ω).shiftTime m t) ⁻¹' {d | backlogM (d.outage i j) 0 = 0} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      change backlogM ((D ω).outage i j) t = 0
        ↔ backlogM (fun s => (D ω).outage i j (s + t) - (D ω).outage i j t) 0 = 0
      rw [backlogM_shift_zero ((hD.outage_law i j).rightContinuous ω) t]
    have hsh_m : AEMeasurable (fun ω => (D ω).shiftTime m t) P :=
      (measurable_shiftTime m t).comp_aemeasurable hm
    rw [hpre, ← Measure.map_apply_of_aemeasurable hsh_m hS, hD.map_shiftTime t,
      Measure.map_apply_of_aemeasurable hm hS]
    rfl
  rw [hstep1]
  have hcan := hD.map_draw_eq (canonicalDraw_prior m f)
  rw [show P {ω | backlogM ((D ω).outage i j) 0 = 0}
        = (P.map D) {d | backlogM (d.outage i j) 0 = 0}
      from (Measure.map_apply_of_aemeasurable hm hS).symm,
    hcan, Measure.map_apply_of_aemeasurable (canonicalDraw_prior m f).aemeasurable hS]
  have hmp := measurePreserving_eval_infinitePi (partLaw m f) (.outage i j)
  have htame_ae : ∀ᵐ c ∂(partLaw m f (.outage i j)), tamePath c = pausedPath c :=
    (ae_tame_pausedPath (Real.toNNReal (f.outageRate i j)) (f.outageLength i j)
      (f.outageLength_pos i j) (f.outageLength_mean i j) hload').mono
      fun c hc => tamePath_of_tame hc
  have hpre_eq : canonicalDraw f ⁻¹' {d | backlogM (d.outage i j) 0 = 0}
      =ᵐ[Measure.infinitePi (partLaw m f)]
      (fun y : (p : Part H R) → p.Coordinate => y (.outage i j)) ⁻¹'
        {c | backlogM (pausedPath c) 0 = 0} := by
    refine (hmp.quasiMeasurePreserving.ae htame_ae).mono fun y hy => ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    change backlogM (tamePath (y (.outage i j))) 0 = 0
      ↔ backlogM (pausedPath (y (.outage i j))) 0 = 0
    rw [hy]
  rw [measure_congr hpre_eq]
  have hSc : MeasurableSet {c : Cells | backlogM (pausedPath c) 0 = 0} :=
    (measurableSet_singleton 0).preimage
      (measurable_backlogM_comp (measurable_pi_iff.mpr GenerativeWorld.measurable_pausedPath)
        measurable_const)
  exact (hmp.measure_preimage hSc.nullMeasurableSet).symm

/-- Combined slow-process idle probability on remote speaker `r`'s sender path:
`(1 - hostLoad m.sender) * (1 - linkLoad m.sender (m.host r)) * (1 - outageLoad m.sender (m.host r))`. -/
def slowIdleProb (m : Told H R) (f : Member m) (r : Fin R) : ℝ :=
  (1 - f.hostPauseRate m.sender * ∫ x, x ∂(f.hostPauseLength m.sender))
    * (1 - f.linkPauseRate m.sender (m.host r) * ∫ x, x ∂(f.linkPauseLength m.sender (m.host r)))
    * (1 - f.outageRate m.sender (m.host r) * ∫ x, x ∂(f.outageLength m.sender (m.host r)))

theorem slowIdleProb_pos (m : Told H R) (f : Member m) (r : Fin R) :
    0 < slowIdleProb m f r := by
  unfold slowIdleProb
  have h1 : 0 < 1 - f.hostPauseRate m.sender * ∫ x, x ∂(f.hostPauseLength m.sender) :=
    sub_pos.mpr (f.hostLoad_lt_one m.sender)
  have h2 : 0 < 1 - f.linkPauseRate m.sender (m.host r)
      * ∫ x, x ∂(f.linkPauseLength m.sender (m.host r)) :=
    sub_pos.mpr (f.linkLoad_lt_one m.sender (m.host r))
  have h3 : 0 < 1 - f.outageRate m.sender (m.host r)
      * ∫ x, x ∂(f.outageLength m.sender (m.host r)) :=
    sub_pos.mpr (f.outageLoad_lt_one m.sender (m.host r))
  positivity

/-- Probability that `hostPaused m.sender`, `linkPaused m.sender (m.host r)`,
and `outage m.sender (m.host r)` are simultaneously idle at true time `t` is
at least `slowIdleProb m f r`. -/
theorem Prior.measure_slowIdle_ge [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) (r : Fin R) (t : Time) :
    ENNReal.ofReal (slowIdleProb m f r)
      ≤ P ({ω | backlogM ((D ω).hostPaused m.sender) t = 0}
          ∩ {ω | backlogM ((D ω).linkPaused m.sender (m.host r)) t = 0}
          ∩ {ω | backlogM ((D ω).outage m.sender (m.host r)) t = 0}) := by
  classical
  let o := refOrientation H
  let p1 : Part H R := .hostPaused m.sender
  let p2 : Part H R := .linkPaused m.sender (m.host r)
  let p3 : Part H R := .outage m.sender (m.host r)
  have hne12 : p1 ≠ p2 := by simp [p1, p2]
  have hne13 : p1 ≠ p3 := by simp [p1, p3]
  have hne23 : p2 ≠ p3 := by simp [p2, p3]
  let S : Finset (Part H R) := {p1, p2, p3}
  let idleSet : Set (Time → ℝ) := {X : Time → ℝ | backlogM X t = 0}
  have hSm : MeasurableSet idleSet :=
    (measurableSet_singleton 0).preimage (measurable_backlogM_comp measurable_id measurable_const)
  let sets : (p : Part H R) → Set p.Val
    | .hostPaused _ => idleSet
    | .linkPaused _ _ => idleSet
    | .outage _ _ => idleSet
    | _ => Set.univ
  have hsets_m : ∀ p ∈ S, MeasurableSet (sets p) := by
    intro p _
    cases p <;> simp only [sets]
    all_goals first | exact hSm | exact MeasurableSet.univ
  have hind := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp (hD.independent o))
    S (sets := sets) hsets_m
  have hLHS : (⋂ p ∈ S, (fun ω => (D ω).part o p) ⁻¹' sets p)
      = {ω | backlogM ((D ω).hostPaused m.sender) t = 0}
          ∩ {ω | backlogM ((D ω).linkPaused m.sender (m.host r)) t = 0}
          ∩ {ω | backlogM ((D ω).outage m.sender (m.host r)) t = 0} := by
    ext ω
    simp only [S, Finset.mem_insert, Finset.mem_singleton, Set.mem_iInter, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨⟨h p1 (Or.inl rfl), h p2 (Or.inr (Or.inl rfl))⟩, h p3 (Or.inr (Or.inr rfl))⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩ p (rfl | rfl | rfl)
      · exact h1
      · exact h2
      · exact h3
  rw [hLHS] at hind
  rw [hind]
  have hprod : ∏ p ∈ S, P ((fun ω => (D ω).part o p) ⁻¹' sets p)
      = P {ω | backlogM ((D ω).hostPaused m.sender) t = 0}
          * P {ω | backlogM ((D ω).linkPaused m.sender (m.host r)) t = 0}
          * P {ω | backlogM ((D ω).outage m.sender (m.host r)) t = 0} := by
    simp only [S]
    rw [Finset.prod_insert (by simp [hne12, hne13]),
      Finset.prod_insert (by simp [hne23]), Finset.prod_singleton, ← mul_assoc]
    rfl
  rw [hprod]
  unfold slowIdleProb
  have ha : 0 ≤ 1 - f.hostPauseRate m.sender * ∫ x, x ∂(f.hostPauseLength m.sender) :=
    (sub_pos.mpr (f.hostLoad_lt_one m.sender)).le
  have hb : 0 ≤ 1 - f.linkPauseRate m.sender (m.host r)
      * ∫ x, x ∂(f.linkPauseLength m.sender (m.host r)) :=
    (sub_pos.mpr (f.linkLoad_lt_one m.sender (m.host r))).le
  rw [ENNReal.ofReal_mul (mul_nonneg ha hb), ENNReal.ofReal_mul ha]
  exact mul_le_mul'
    (mul_le_mul' (hD.measure_hostPaused_backlogM_zero_ge m.sender t)
      (hD.measure_linkPaused_backlogM_zero_ge m.sender (m.host r) t))
    (hD.measure_outage_backlogM_zero_ge m.sender (m.host r) t)

end Unisono.Spec.StreamingWorld
