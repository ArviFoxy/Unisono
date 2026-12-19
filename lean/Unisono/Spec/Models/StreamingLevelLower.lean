/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.StreamingLevelBridge
public import Unisono.Spec.Models.StreamingAsymmetryLower

/-!
# Joint level-disturbance and local-xrun lower bound in `StreamingWorld`

Combines the exact primal sample-to-frame bridge (`StreamingLevelBridge`), the
spliced per-cell disturbance lower bounds across all four disturbance families
(`StreamingDisturbanceSpliced`), the disjoint window sum bound
(`StreamingDisturbanceWindow`), and the irreducible receiver-xrun floor
(`StreamingReceiverXruns`) to prove the end-to-end joint level + disturbance
lower bound for every solution in `Compared m f lookahead c u`:

* `remoteLevelFloor`: exact Beta-averaged convex combination of the three
  primal infimum values `v1Cont`, `v2Cont`, `v3Cont` (no convexity loss on
  disturbance curves; covers both low-latency and lip-sync tracking modes).
* `jointLevelAndRxFloor`: speaker-averaged floor combining `remoteLevelFloor`
  on every remote speaker with the exact `rxXrunRateLower` floor on every local
  speaker (zero double-counting).
* `remote_horizon_lower` and `local_horizon_lower`: deterministic-horizon
  expectation lower bounds returning uniformly `O(T)`-bounded measurable
  observables, directly composable at the same horizon `T`.
* `Compared.joint_level_lower_bound` and `Compared.joint_level_lower_bound_uncapped`:
  long-run expected cost lower bounds via Reverse Fatou (`T → ∞`), discrete
  grid refinement (`ℓ → 0`, `(M - 1) * ℓ → ∞`, `C_cap → ∞`), and `α ↑ 1`.
-/

@[expose] public noncomputable section

namespace Unisono.Spec.StreamingWorld

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open GenerativeWorld (Orientation refOrientation pairOf refOrientation_pairOf Tame
  backlogM measurable_backlogM_comp)

variable {H : Type} {R : ℕ}

/-! ## 1. Joint level-disturbance floor definitions and algebraic properties -/

/-- Effective missed-sample weight remaining for the four disturbance curves
after paying the `O(1 / m.rate)` sample-to-frame bridge and unready-cell
overhead out of `c.missed`. -/
def effMissedWeight (m : Told H R) (c : Weights) (C_lvl u : ℝ) : ℝ :=
  (c.missed : ℝ) - (bridgeMissCoeff m.clockTolerance u + Real.exp m.clockTolerance) * C_lvl / m.rate

/-- Discrete Beta-averaged joint level + disturbance floor for speaker `r`
(zero when `m.host r = m.sender`). -/
def remoteLevelFloorDisc [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights)
    (wM wD u C_cap C_lvl ℓ : ℝ) (M : ℕ) (r : Fin R) : ℝ≥0∞ :=
  if m.host r = m.sender then 0
  else
    let pH := hostClearProb m f r
    let pL := linkIdleProb m f r
    let Rtt := f.roundTrip m.sender (m.host r)
    ∫⁻ s, (ENNReal.ofReal (1 - pH) * v1Disc m f c wM wD u C_cap C_lvl ℓ M r (s * Rtt)
      + ENNReal.ofReal (pH * (1 - pL)) * v2Disc m f c wM wD u C_cap C_lvl ℓ M r (s * Rtt)
      + ENNReal.ofReal (pH * pL) * v3Disc m f c wM wD u C_cap C_lvl ℓ M r (s * Rtt))
      ∂(betaMeasure (m.pairShape m.sender (m.host r)) (m.pairShape m.sender (m.host r)))

/-- Continuous Beta-averaged joint level + disturbance floor (capped at `C_lvl`)
for speaker `r` (zero when `m.host r = m.sender`). -/
def remoteLevelFloor [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights)
    (wM wD u C_lvl : ℝ) (r : Fin R) : ℝ≥0∞ :=
  if m.host r = m.sender then 0
  else
    let pH := hostClearProb m f r
    let pL := linkIdleProb m f r
    let Rtt := f.roundTrip m.sender (m.host r)
    ∫⁻ s, (ENNReal.ofReal (1 - pH) * v1Cont m f c wM wD u C_lvl r (s * Rtt)
      + ENNReal.ofReal (pH * (1 - pL)) * v2Cont m f c wM wD u C_lvl r (s * Rtt)
      + ENNReal.ofReal (pH * pL) * v3Cont m f c wM wD u C_lvl r (s * Rtt))
      ∂(betaMeasure (m.pairShape m.sender (m.host r)) (m.pairShape m.sender (m.host r)))

/-- Uncapped continuous Beta-averaged joint level + disturbance floor for
speaker `r` (zero when `m.host r = m.sender`). -/
def remoteLevelFloorUncapped [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights)
    (wM wD u : ℝ) (r : Fin R) : ℝ≥0∞ :=
  if m.host r = m.sender then 0
  else
    let pH := hostClearProb m f r
    let pL := linkIdleProb m f r
    let Rtt := f.roundTrip m.sender (m.host r)
    ∫⁻ s, (ENNReal.ofReal (1 - pH) * v1Uncapped m f c wM wD u r (s * Rtt)
      + ENNReal.ofReal (pH * (1 - pL)) * v2Uncapped m f c wM wD u r (s * Rtt)
      + ENNReal.ofReal (pH * pL) * v3Uncapped m f c wM wD u r (s * Rtt))
      ∂(betaMeasure (m.pairShape m.sender (m.host r)) (m.pairShape m.sender (m.host r)))

/-- Speaker-averaged joint level-disturbance + local receiver-xrun floor
(with explicit missed-sample weight `wM_loc` on local speakers and `wM` on
remote disturbance curves). -/
def jointLevelAndRxFloor [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights)
    (wM wM_loc u C_lvl : ℝ) : ℝ≥0∞ :=
  (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
    if m.host r = m.sender then ENNReal.ofReal wM_loc * rxXrunRateLower m f r
    else remoteLevelFloor m f c wM c.discontinuities u C_lvl r

/-- Uncapped version of `jointLevelAndRxFloor`. -/
def jointLevelAndRxFloorUncapped [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights)
    (wM wM_loc u : ℝ) : ℝ≥0∞ :=
  (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
    if m.host r = m.sender then ENNReal.ofReal wM_loc * rxXrunRateLower m f r
    else remoteLevelFloorUncapped m f c wM c.discontinuities u r

/-- Exact convex-combination vs telescoping identity in `ℝ≥0∞` (no finiteness needed). -/
theorem convex_comb_eq_telescoping {pH pL : ℝ} (hpH0 : 0 ≤ pH) (hpH1 : pH ≤ 1)
    (hpL0 : 0 ≤ pL) (hpL1 : pL ≤ 1) {v1 v2 v3 : ℝ≥0∞} (h12 : v1 ≤ v2) (h23 : v2 ≤ v3) :
    ENNReal.ofReal (1 - pH) * v1
        + ENNReal.ofReal (pH * (1 - pL)) * v2
        + ENNReal.ofReal (pH * pL) * v3
      = v1 + ENNReal.ofReal pH * (v2 - v1) + ENNReal.ofReal (pH * pL) * (v3 - v2) := by
  have h1pH : 0 ≤ 1 - pH := sub_nonneg.mpr hpH1
  have h1pL : 0 ≤ 1 - pL := sub_nonneg.mpr hpL1
  have hsumL : ENNReal.ofReal (1 - pL) + ENNReal.ofReal pL = 1 := by
    rw [← ENNReal.ofReal_add h1pL hpL0, sub_add_cancel, ENNReal.ofReal_one]
  have hsumH : ENNReal.ofReal (1 - pH) + ENNReal.ofReal pH = 1 := by
    rw [← ENNReal.ofReal_add h1pH hpH0, sub_add_cancel, ENNReal.ofReal_one]
  have hv2 : v2 = v1 + (v2 - v1) := (add_tsub_cancel_of_le h12).symm
  have hv3 : v3 = v2 + (v3 - v2) := (add_tsub_cancel_of_le h23).symm
  have hmid : ENNReal.ofReal (pH * (1 - pL)) * v2 + ENNReal.ofReal (pH * pL) * v3
      = ENNReal.ofReal pH * v2 + ENNReal.ofReal (pH * pL) * (v3 - v2) := by
    rw [ENNReal.ofReal_mul hpH0, ENNReal.ofReal_mul hpH0]
    conv_lhs => rhs; rw [hv3]
    rw [mul_add, ← add_assoc]
    congr 1
    calc ENNReal.ofReal pH * ENNReal.ofReal (1 - pL) * v2
          + ENNReal.ofReal pH * ENNReal.ofReal pL * v2
        = ENNReal.ofReal pH * ((ENNReal.ofReal (1 - pL) + ENNReal.ofReal pL) * v2) := by ring
      _ = ENNReal.ofReal pH * v2 := by rw [hsumL, one_mul]
  rw [add_assoc, hmid, ← add_assoc]
  congr 1
  conv_lhs => rhs; rw [hv2]
  rw [mul_add, ← add_assoc]
  congr 1
  calc ENNReal.ofReal (1 - pH) * v1 + ENNReal.ofReal pH * v1
      = (ENNReal.ofReal (1 - pH) + ENNReal.ofReal pH) * v1 := by ring
    _ = v1 := by rw [hsumH, one_mul]

/-- Scaling `wM` by `α ∈ [0, 1]` scales `stallSampleCost` down by at most `α`. -/
private theorem mul_stallSampleCost_le {α wM wD u : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hwD : 0 ≤ wD) (hu1 : u < 1) (x : ℝ) :
    α * stallSampleCost wM wD u x ≤ stallSampleCost (α * wM) wD u x := by
  unfold stallSampleCost
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  split_ifs with hx
  · have hmin : α * min wM (wD / (1 - u)) ≤ min (α * wM) (wD / (1 - u)) := by
      refine le_min (mul_le_mul_of_nonneg_left (min_le_left _ _) hα0) ?_
      calc α * min wM (wD / (1 - u))
          ≤ α * (wD / (1 - u)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hα0
        _ ≤ 1 * (wD / (1 - u)) := mul_le_mul_of_nonneg_right hα1 (div_nonneg hwD h1u.le)
        _ = wD / (1 - u) := one_mul _
    have hmax : 0 ≤ max (x - 2 * (1 - u)) 0 := le_max_right _ _
    have hwd : α * wD ≤ wD := by nlinarith
    have hprod : α * (min wM (wD / (1 - u)) * max (x - 2 * (1 - u)) 0)
        ≤ min (α * wM) (wD / (1 - u)) * max (x - 2 * (1 - u)) 0 := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hmin hmax
    linarith
  · simp

private theorem mul_expTruncate_eventStall_le (m : Told H R) {α wM wD u lam B off : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hwD : 0 ≤ wD) (hu1 : u < 1) (L : ℝ) :
    ENNReal.ofReal α * expTruncate lam (eventStall m wM wD u B off) L
      ≤ expTruncate lam (eventStall m (α * wM) wD u B off) L := by
  have hev : ∀ t, ENNReal.ofReal α * eventStall m wM wD u B off t
      ≤ eventStall m (α * wM) wD u B off t := fun t => by
    unfold eventStall
    rw [← ENNReal.ofReal_mul hα0]
    exact ENNReal.ofReal_le_ofReal (mul_stallSampleCost_le hα0 hα1 hwD hu1 _)
  unfold expTruncate
  split_ifs
  · rw [mul_zero]
  · rw [mul_add]
    refine add_le_add ?_ ?_
    · calc ENNReal.ofReal α * (ENNReal.ofReal (Real.exp (-lam * L)) * eventStall m wM wD u B off L)
          = ENNReal.ofReal (Real.exp (-lam * L)) * (ENNReal.ofReal α * eventStall m wM wD u B off L) := by ring
        _ ≤ _ := mul_le_mul_right (hev L) _
    · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Ioo fun t _ => ?_
      calc ENNReal.ofReal α * (ENNReal.ofReal (lam * Real.exp (-lam * t)) * eventStall m wM wD u B off t)
          = ENNReal.ofReal (lam * Real.exp (-lam * t))
              * (ENNReal.ofReal α * eventStall m wM wD u B off t) := by ring
        _ ≤ _ := mul_le_mul_right (hev t) _

/-- Scaling `wM` by `α ∈ [0, 1]` scales `remoteLevelFloor` down by at most `α`. -/
theorem mul_remoteLevelFloor_le [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights)
    {α wM wD u C_lvl : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hwD : 0 ≤ wD) (hu1 : u < 1) (r : Fin R) :
    ENNReal.ofReal α * remoteLevelFloor m f c wM wD u C_lvl r
      ≤ remoteLevelFloor m f c (α * wM) wD u C_lvl r := by
  unfold remoteLevelFloor
  by_cases hr : m.host r = m.sender
  · rw [ite_eq_left hr, ite_eq_left hr, mul_zero]
  · rw [ite_eq_right hr, ite_eq_right hr]
    dsimp only
    have hH : ∀ B, ENNReal.ofReal α * hostDisturbanceRaw m f wM wD u r B
        ≤ hostDisturbanceRaw m f (α * wM) wD u r B := fun B => by
      unfold hostDisturbanceRaw; rw [ite_eq_right hr, ite_eq_right hr]; dsimp only
      rw [mul_left_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right (lintegral_mono fun L => mul_expTruncate_eventStall_le m hα0 hα1 hwD hu1 L) _
    have hL : ∀ B, ENNReal.ofReal α * linkSlowDisturbanceRaw m f wM wD u r B
        ≤ linkSlowDisturbanceRaw m f (α * wM) wD u r B := fun B => by
      unfold linkSlowDisturbanceRaw; rw [ite_eq_right hr, ite_eq_right hr]; dsimp only
      rw [mul_add]
      refine add_le_add ?_ ?_
      · rw [mul_left_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right (lintegral_mono fun L => mul_expTruncate_eventStall_le m hα0 hα1 hwD hu1 L) _
      · rw [mul_left_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right (lintegral_mono fun L => mul_expTruncate_eventStall_le m hα0 hα1 hwD hu1 L) _
    have hJ : ∀ B, ENNReal.ofReal α * jitterDisturbanceRaw m f wM wD u r B
        ≤ jitterDisturbanceRaw m f (α * wM) wD u r B := fun B => by
      unfold jitterDisturbanceRaw; rw [ite_eq_right hr, ite_eq_right hr]; dsimp only
      rw [mul_left_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right (lintegral_mono fun L => mul_expTruncate_eventStall_le m hα0 hα1 hwD hu1 L) _
    have hα_le1 : ENNReal.ofReal α ≤ 1 := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hα1
    have hv1 : ∀ δ, ENNReal.ofReal α * v1Cont m f c wM wD u C_lvl r δ
        ≤ v1Cont m f c (α * wM) wD u C_lvl r δ := fun δ => by
      refine le_iInf fun B => le_iInf fun hB => ?_
      calc ENNReal.ofReal α * v1Cont m f c wM wD u C_lvl r δ
          ≤ ENNReal.ofReal α * (ENNReal.ofReal (min (levelPenalty c m.targetLatency δ B) C_lvl)
              + hostDisturbanceRaw m f wM wD u r B) := mul_le_mul_right (iInf₂_le B hB) _
        _ = ENNReal.ofReal α * ENNReal.ofReal (min (levelPenalty c m.targetLatency δ B) C_lvl)
              + ENNReal.ofReal α * hostDisturbanceRaw m f wM wD u r B := mul_add _ _ _
        _ ≤ 1 * ENNReal.ofReal (min (levelPenalty c m.targetLatency δ B) C_lvl)
              + hostDisturbanceRaw m f (α * wM) wD u r B :=
            add_le_add (mul_le_mul_left hα_le1 _) (hH B)
        _ = _ := by rw [one_mul]
    have hv2 : ∀ δ, ENNReal.ofReal α * v2Cont m f c wM wD u C_lvl r δ
        ≤ v2Cont m f c (α * wM) wD u C_lvl r δ := fun δ => by
      refine le_iInf fun B => le_iInf fun hB => ?_
      calc ENNReal.ofReal α * v2Cont m f c wM wD u C_lvl r δ
          ≤ ENNReal.ofReal α * (ENNReal.ofReal (min (levelPenalty c m.targetLatency δ B) C_lvl)
              + hostDisturbanceRaw m f wM wD u r B + linkSlowDisturbanceRaw m f wM wD u r B) :=
            mul_le_mul_right (iInf₂_le B hB) _
        _ = ENNReal.ofReal α * ENNReal.ofReal (min (levelPenalty c m.targetLatency δ B) C_lvl)
              + ENNReal.ofReal α * hostDisturbanceRaw m f wM wD u r B
              + ENNReal.ofReal α * linkSlowDisturbanceRaw m f wM wD u r B := by rw [mul_add, mul_add]
        _ ≤ 1 * ENNReal.ofReal (min (levelPenalty c m.targetLatency δ B) C_lvl)
              + hostDisturbanceRaw m f (α * wM) wD u r B
              + linkSlowDisturbanceRaw m f (α * wM) wD u r B :=
            add_le_add (add_le_add (mul_le_mul_left hα_le1 _) (hH B)) (hL B)
        _ = _ := by rw [one_mul]
    have hv3 : ∀ δ, ENNReal.ofReal α * v3Cont m f c wM wD u C_lvl r δ
        ≤ v3Cont m f c (α * wM) wD u C_lvl r δ := fun δ => by
      refine le_iInf fun B => le_iInf fun hB => ?_
      calc ENNReal.ofReal α * v3Cont m f c wM wD u C_lvl r δ
          ≤ ENNReal.ofReal α * (ENNReal.ofReal (min (levelPenalty c m.targetLatency δ B) C_lvl)
              + hostDisturbanceRaw m f wM wD u r B + linkSlowDisturbanceRaw m f wM wD u r B
              + jitterDisturbanceRaw m f wM wD u r B) :=
            mul_le_mul_right (iInf₂_le B hB) _
        _ = ENNReal.ofReal α * ENNReal.ofReal (min (levelPenalty c m.targetLatency δ B) C_lvl)
              + ENNReal.ofReal α * hostDisturbanceRaw m f wM wD u r B
              + ENNReal.ofReal α * linkSlowDisturbanceRaw m f wM wD u r B
              + ENNReal.ofReal α * jitterDisturbanceRaw m f wM wD u r B := by rw [mul_add, mul_add, mul_add]
        _ ≤ 1 * ENNReal.ofReal (min (levelPenalty c m.targetLatency δ B) C_lvl)
              + hostDisturbanceRaw m f (α * wM) wD u r B
              + linkSlowDisturbanceRaw m f (α * wM) wD u r B
              + jitterDisturbanceRaw m f (α * wM) wD u r B :=
            add_le_add (add_le_add (add_le_add (mul_le_mul_left hα_le1 _) (hH B)) (hL B)) (hJ B)
        _ = _ := by rw [one_mul]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun s => ?_
    rw [mul_add, mul_add, mul_left_comm, mul_left_comm (ENNReal.ofReal α),
      mul_left_comm (ENNReal.ofReal α)]
    exact add_le_add (add_le_add (mul_le_mul_right (hv1 _) _) (mul_le_mul_right (hv2 _) _))
      (mul_le_mul_right (hv3 _) _)

private theorem ennreal_const_mul_liminf_le (c : ℝ≥0∞) (u : ℕ → ℝ≥0∞) :
    c * liminf u atTop ≤ liminf (fun n => c * u n) atTop := by
  rw [Filter.liminf_eq_iSup_iInf_of_nat, Filter.liminf_eq_iSup_iInf_of_nat, ENNReal.mul_iSup]
  refine iSup_mono fun n => ?_
  exact le_iInf fun m => le_iInf fun hm => mul_le_mul_right (iInf₂_le m hm) c

private theorem ennreal_add_liminf_le (u v : ℕ → ℝ≥0∞) :
    liminf u atTop + liminf v atTop ≤ liminf (fun n => u n + v n) atTop := by
  rw [Filter.liminf_eq_iSup_iInf_of_nat, Filter.liminf_eq_iSup_iInf_of_nat,
    Filter.liminf_eq_iSup_iInf_of_nat, ENNReal.iSup_add]
  refine iSup_le fun n₁ => ?_
  rw [ENNReal.add_iSup]
  refine iSup_le fun n₂ => ?_
  exact le_iSup_of_le (max n₁ n₂) (le_iInf fun m => le_iInf fun hm =>
    add_le_add (iInf₂_le m (le_trans (le_max_left _ _) hm))
      (iInf₂_le m (le_trans (le_max_right _ _) hm)))

private theorem ennreal_limsup_add_le (u v : ℕ → ℝ≥0∞) :
    limsup (fun n => u n + v n) atTop ≤ limsup u atTop + limsup v atTop := by
  rw [Filter.limsup_eq_iInf_iSup_of_nat, Filter.limsup_eq_iInf_iSup_of_nat,
    Filter.limsup_eq_iInf_iSup_of_nat, ENNReal.iInf_add]
  refine le_iInf fun n₁ => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun n₂ => ?_
  exact iInf_le_of_le (max n₁ n₂) (iSup₂_le fun m hm =>
    add_le_add (le_iSup₂_of_le m (le_trans (le_max_left _ _) hm) le_rfl)
      (le_iSup₂_of_le m (le_trans (le_max_right _ _) hm) le_rfl))

/-- Discrete-to-continuous `liminf` lower bound for `remoteLevelFloorDisc`
via `liminf_v1/2/3Disc_ge` and Fatou's lemma over `betaMeasure m.shape m.shape`. -/
theorem liminf_remoteLevelFloorDisc_ge [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights)
    {wM wD u C_lvl : ℝ} (hwM : 0 ≤ wM) (hwD : 0 ≤ wD) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hC : 0 ≤ C_lvl) (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    {ℓ C : ℕ → ℝ} {M : ℕ → ℕ}
    (hℓ0 : ∀ n, 0 ≤ ℓ n) (hℓ_lim : Tendsto ℓ atTop (𝓝 0))
    (hRM_lim : Tendsto (fun n => ((M n - 1 : ℕ) : ℝ) * ℓ n) atTop atTop)
    (hC_lim : Tendsto C atTop atTop) (r : Fin R) :
    remoteLevelFloor m f c wM wD u C_lvl r
      ≤ liminf (fun n => remoteLevelFloorDisc m f c wM wD u (C n) C_lvl (ℓ n) (M n) r) atTop := by
  unfold remoteLevelFloor remoteLevelFloorDisc
  by_cases hr : m.host r = m.sender
  · rw [ite_eq_left hr]; simp_rw [ite_eq_left hr]; simp
  · rw [ite_eq_right hr]; simp_rw [ite_eq_right hr]
    set pH := hostClearProb m f r
    set pL := linkIdleProb m f r
    set Rtt := f.roundTrip m.sender (m.host r)
    let fn : ℕ → ℝ → ℝ≥0∞ := fun n s =>
      ENNReal.ofReal (1 - pH) * v1Disc m f c wM wD u (C n) C_lvl (ℓ n) (M n) r (s * Rtt)
        + ENNReal.ofReal (pH * (1 - pL)) * v2Disc m f c wM wD u (C n) C_lvl (ℓ n) (M n) r (s * Rtt)
        + ENNReal.ofReal (pH * pL) * v3Disc m f c wM wD u (C n) C_lvl (ℓ n) (M n) r (s * Rtt)
    have hmeas : ∀ n, Measurable (fn n) := fun n =>
      ((measurable_const.mul ((measurable_v1Disc m f c wM wD u (C n) C_lvl (ℓ n) (M n) r).comp
          (measurable_id.mul measurable_const))).add
        (measurable_const.mul ((measurable_v2Disc m f c wM wD u (C n) C_lvl (ℓ n) (M n) r).comp
          (measurable_id.mul measurable_const)))).add
      (measurable_const.mul ((measurable_v3Disc m f c wM wD u (C n) C_lvl (ℓ n) (M n) r).comp
        (measurable_id.mul measurable_const)))
    have hae_s : ∀ᵐ s ∂(betaMeasure (m.pairShape m.sender (m.host r)) (m.pairShape m.sender (m.host r))),
        0 ≤ s * Rtt := by
      have h0 : betaMeasure (m.pairShape m.sender (m.host r)) (m.pairShape m.sender (m.host r))
          (Set.Ioo (0 : ℝ) 1)ᶜ = 0 :=
        GenerativeWorld.betaMeasure_compl_Ioo _ _
      have hmem : ∀ᵐ s ∂(betaMeasure (m.pairShape m.sender (m.host r)) (m.pairShape m.sender (m.host r))),
          s ∈ Set.Ioo (0 : ℝ) 1 := by
        rw [ae_iff]; exact h0
      exact hmem.mono fun s hs => mul_nonneg hs.1.le (f.roundTrip_pos _ _).le
    have hpt : ∀ᵐ s ∂(betaMeasure (m.pairShape m.sender (m.host r)) (m.pairShape m.sender (m.host r))),
        ENNReal.ofReal (1 - pH) * v1Cont m f c wM wD u C_lvl r (s * Rtt)
            + ENNReal.ofReal (pH * (1 - pL)) * v2Cont m f c wM wD u C_lvl r (s * Rtt)
            + ENNReal.ofReal (pH * pL) * v3Cont m f c wM wD u C_lvl r (s * Rtt)
          ≤ liminf (fun n => fn n s) atTop := by
      filter_upwards [hae_s] with s hs
      have h1 := liminf_v1Disc_ge m f c hwM hwD hu0 hu1 hC hs hpos hℓ0 hℓ_lim hRM_lim hC_lim r
      have h2 := liminf_v2Disc_ge m f c hwM hwD hu0 hu1 hC hs hpos hℓ0 hℓ_lim hRM_lim hC_lim r
      have h3 := liminf_v3Disc_ge m f c hwM hwD hu0 hu1 hC hs hpos hℓ0 hℓ_lim hRM_lim hC_lim r
      have hm1 : ENNReal.ofReal (1 - pH) * v1Cont m f c wM wD u C_lvl r (s * Rtt)
          ≤ liminf (fun n => ENNReal.ofReal (1 - pH) * v1Disc m f c wM wD u (C n) C_lvl (ℓ n) (M n) r (s * Rtt)) atTop :=
        (mul_le_mul_right h1 _).trans (ennreal_const_mul_liminf_le _ _)
      have hm2 : ENNReal.ofReal (pH * (1 - pL)) * v2Cont m f c wM wD u C_lvl r (s * Rtt)
          ≤ liminf (fun n => ENNReal.ofReal (pH * (1 - pL)) * v2Disc m f c wM wD u (C n) C_lvl (ℓ n) (M n) r (s * Rtt)) atTop :=
        (mul_le_mul_right h2 _).trans (ennreal_const_mul_liminf_le _ _)
      have hm3 : ENNReal.ofReal (pH * pL) * v3Cont m f c wM wD u C_lvl r (s * Rtt)
          ≤ liminf (fun n => ENNReal.ofReal (pH * pL) * v3Disc m f c wM wD u (C n) C_lvl (ℓ n) (M n) r (s * Rtt)) atTop :=
        (mul_le_mul_right h3 _).trans (ennreal_const_mul_liminf_le _ _)
      exact (add_le_add (add_le_add hm1 hm2) hm3).trans
        ((add_le_add (ennreal_add_liminf_le _ _) le_rfl).trans (ennreal_add_liminf_le _ _))
    exact (lintegral_mono_ae hpt).trans (lintegral_liminf_le hmeas)

theorem remoteLevelFloor_eq_uncapped_of_le [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights)
    {wM wD u C_lvl : ℝ} {r : Fin R}
    (hcap : ∀ δ ∈ Set.Ioo (0 : ℝ) (f.roundTrip m.sender (m.host r)),
      v3Uncapped m f c wM wD u r δ ≤ ENNReal.ofReal C_lvl) :
    remoteLevelFloor m f c wM wD u C_lvl r = remoteLevelFloorUncapped m f c wM wD u r := by
  unfold remoteLevelFloor remoteLevelFloorUncapped
  by_cases hr : m.host r = m.sender
  · rw [ite_eq_left hr, ite_eq_left hr]
  · rw [ite_eq_right hr, ite_eq_right hr]
    dsimp only
    have hmem : ∀ᵐ s ∂(betaMeasure (m.pairShape m.sender (m.host r)) (m.pairShape m.sender (m.host r))),
        s ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [ae_iff]; exact GenerativeWorld.betaMeasure_compl_Ioo _ _
    refine lintegral_congr_ae (hmem.mono fun s hs => ?_)
    dsimp only
    have hδ : s * f.roundTrip m.sender (m.host r) ∈ Set.Ioo (0 : ℝ) (f.roundTrip m.sender (m.host r)) :=
      ⟨mul_pos hs.1 (f.roundTrip_pos _ _), by nlinarith [hs.2, f.roundTrip_pos m.sender (m.host r)]⟩
    have h3 := hcap _ hδ
    have h2 : v2Uncapped m f c wM wD u r (s * f.roundTrip m.sender (m.host r)) ≤ ENNReal.ofReal C_lvl :=
      (iInf_mono fun B => iInf_mono fun _ => le_self_add).trans h3
    have h1 : v1Uncapped m f c wM wD u r (s * f.roundTrip m.sender (m.host r)) ≤ ENNReal.ofReal C_lvl :=
      (iInf_mono fun B => iInf_mono fun _ => le_self_add).trans h2
    rw [v1Cont_eq_v1Uncapped_of_le m f c h1,
      v2Cont_eq_v2Uncapped_of_le m f c h2,
      v3Cont_eq_v3Uncapped_of_le m f c h3]

/-! ## 2. Split × disturbance independence and unready-cell accounting -/

/-- Independence of `d.split m.sender (m.host r)` from `hostClearSet m f r θ`. -/
theorem Prior.lintegral_hostClear_mul_split [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {r : Fin R} (hr : m.host r ≠ m.sender) {θ : Time} (hθ : 0 ≤ θ)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ENNReal.ofReal (hostClearProb m f r)
        * ∫⁻ s, g (s * f.roundTrip m.sender (m.host r))
            ∂(betaMeasure (m.pairShape m.sender (m.host r)) (m.pairShape m.sender (m.host r)))
      ≤ ∫⁻ ω in D ⁻¹' hostClearSet m f r θ,
          g ((D ω).split m.sender (m.host r) * f.roundTrip m.sender (m.host r)) ∂P := by
  classical
  have hprob := hD.prob
  have hm := hD.aemeasurable
  set s := m.sender
  set h := m.host r
  set Rtt := f.roundTrip s h
  let o := refOrientation H
  let pS : Part H R := .split (pairOf s h hr.symm)
  let pH : Part H R := .hostPaused s
  have hne : pS ≠ pH := by simp [pS, pH]
  have hind_part : IndepFun (fun ω => (D ω).part o pS) (fun ω => (D ω).part o pH) P :=
    (hD.independent o).indepFun hne
  -- Recover `d.split s h` as a measurable function of `d.part o pS`!
  let projS : pS.Val → ℝ := fun x =>
    if (o (pairOf s h hr.symm)).1.1 = s then x else 1 - x
  have hprojS_m : Measurable projS := by
    unfold projS; split_ifs <;> fun_prop
  have hprojS_eq : ∀ ω, projS ((D ω).part o pS) = (D ω).split s h := fun ω => by
    unfold projS
    change (if (o (pairOf s h hr.symm)).1.1 = s then
        (D ω).split (o (pairOf s h hr.symm)).1.1 (o (pairOf s h hr.symm)).1.2
      else 1 - (D ω).split (o (pairOf s h hr.symm)).1.1 (o (pairOf s h hr.symm)).1.2)
      = (D ω).split s h
    rcases refOrientation_pairOf s h hr.symm with hp | hp
    · rw [hp]; simp
    · rw [hp]; simp [hr]; linarith [hD.split_swap ω s h]
  have hind : IndepFun (fun ω => (D ω).split s h) (fun ω => (D ω).hostPaused s) P := by
    have h1 := hind_part.comp hprojS_m measurable_id
    have heq : projS ∘ (fun ω => (D ω).part o pS) = fun ω => (D ω).split s h := funext hprojS_eq
    rw [heq] at h1
    exact h1
  let A_H : Set (Time → ℝ) :=
    if f.hostPauseRate s = 0 then Set.univ
    else {X | backlogM X θ = 0 ∧ X (θ + Rtt) - X θ = 0}
  have hAH_m : MeasurableSet A_H := by
    unfold A_H; split_ifs
    · exact MeasurableSet.univ
    · exact ((measurableSet_singleton 0).preimage (measurable_backlogM_comp measurable_id measurable_const)).inter
        ((measurableSet_singleton 0).preimage ((measurable_pi_apply _).sub (measurable_pi_apply _)))
  have hX1m : AEMeasurable (fun ω => (D ω).split s h) P :=
    ((measurable_pi_apply h).comp ((measurable_pi_apply s).comp measurable_draw_split)).comp_aemeasurable hm
  have hX2m : AEMeasurable (fun ω => (D ω).hostPaused s) P :=
    ((measurable_pi_apply s).comp measurable_draw_hostPaused).comp_aemeasurable hm
  have hlaw_s := (hD.split_law s h hr.symm).map_eq
  have hprod : P.map (fun ω => ((D ω).split s h, (D ω).hostPaused s))
      = (betaMeasure (m.pairShape s h) (m.pairShape s h)).prod (P.map fun ω => (D ω).hostPaused s) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX1m hX2m).mp hind, hlaw_s]
  have _ : IsProbabilityMeasure (betaMeasure (m.pairShape s h) (m.pairShape s h)) :=
    isProbabilityMeasureBeta (m.pairShape_pos s h) (m.pairShape_pos s h)
  have _ : IsProbabilityMeasure (P.map fun ω => (D ω).hostPaused s) :=
    (Measure.isProbabilityMeasure_map_iff hX2m).mpr hprob
  have hg1 : Measurable fun x : ℝ => g (x * Rtt) := hg.comp (measurable_id.mul measurable_const)
  have hg2 : Measurable (A_H.indicator (1 : (Time → ℝ) → ℝ≥0∞)) := measurable_const.indicator hAH_m
  have hpair_m : Measurable fun q : ℝ × (Time → ℝ) =>
      g (q.1 * Rtt) * A_H.indicator (1 : (Time → ℝ) → ℝ≥0∞) q.2 :=
    (hg1.comp measurable_fst).mul (hg2.comp measurable_snd)
  have hpre_eq : (fun ω => (D ω).hostPaused s) ⁻¹' A_H = D ⁻¹' hostClearSet m f r θ := by
    ext ω; unfold A_H hostClearSet; split_ifs <;> rfl
  have hind_eq : ∫⁻ ω in D ⁻¹' hostClearSet m f r θ, g ((D ω).split s h * Rtt) ∂P
      = P (D ⁻¹' hostClearSet m f r θ)
          * ∫⁻ x, g (x * Rtt) ∂(betaMeasure (m.pairShape s h) (m.pairShape s h)) := by
    rw [← lintegral_indicator₀ (hm.nullMeasurable (measurableSet_hostClearSet m f r θ))]
    have hpt : ∀ ω, (D ⁻¹' hostClearSet m f r θ).indicator (fun ω => g ((D ω).split s h * Rtt)) ω
        = (fun q : ℝ × (Time → ℝ) => g (q.1 * Rtt) * A_H.indicator (1 : (Time → ℝ) → ℝ≥0∞) q.2)
            ((D ω).split s h, (D ω).hostPaused s) := fun ω => by
      by_cases hmem : ω ∈ D ⁻¹' hostClearSet m f r θ
      · have hmem' : (D ω).hostPaused s ∈ A_H := by rwa [← hpre_eq] at hmem
        simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
      · have hmem' : (D ω).hostPaused s ∉ A_H := by rwa [← hpre_eq] at hmem
        simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']
    simp_rw [hpt]
    rw [← lintegral_map' hpair_m.aemeasurable (hX1m.prodMk hX2m), hprod,
      lintegral_prod_mul hg1.aemeasurable hg2.aemeasurable, lintegral_indicator_one hAH_m,
      Measure.map_apply_of_aemeasurable hX2m hAH_m, hpre_eq, mul_comm]
  rw [hind_eq]
  exact mul_le_mul_left (hD.measure_hostClear_ge r hθ) _

/-- Independence of `d.split m.sender (m.host r)` from
`hostClearSet m f r θ ∩ linkIdleSet m r θ`. -/
theorem Prior.lintegral_hostClear_inter_linkIdle_mul_split [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {r : Fin R} (hr : m.host r ≠ m.sender) {θ : Time} (hθ : 0 ≤ θ)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ENNReal.ofReal (hostClearProb m f r * linkIdleProb m f r)
        * ∫⁻ s, g (s * f.roundTrip m.sender (m.host r))
            ∂(betaMeasure (m.pairShape m.sender (m.host r)) (m.pairShape m.sender (m.host r)))
      ≤ ∫⁻ ω in D ⁻¹' (hostClearSet m f r θ ∩ linkIdleSet m r θ),
          g ((D ω).split m.sender (m.host r) * f.roundTrip m.sender (m.host r)) ∂P := by
  classical
  have hprob := hD.prob
  have hm := hD.aemeasurable
  set s := m.sender
  set h := m.host r
  set Rtt := f.roundTrip s h
  let o := refOrientation H
  let pS : Part H R := .split (pairOf s h hr.symm)
  let S₀ : Set (Part H R) := {pS}
  let S₁ : Set (Part H R) := {.hostPaused s, .linkPaused s h, .outage s h}
  have hdisj : Disjoint S₀ S₁ := Set.disjoint_left.mpr fun p h0 h1 => by
    simp only [S₀, Set.mem_singleton_iff] at h0
    subst h0
    simp [S₁, pS] at h1
  have hind_set := iIndepFun.indepFun_set₀ hdisj (hD.independent o)
    fun p => (measurable_part o p).comp_aemeasurable hm
  let φ : ((p : S₀) → p.1.Val) → ℝ := fun v =>
    if (o (pairOf s h hr.symm)).1.1 = s then v ⟨pS, rfl⟩ else 1 - v ⟨pS, rfl⟩
  let ψ : ((p : S₁) → p.1.Val) → (Time → ℝ) × (Time → ℝ) × (Time → ℝ) := fun v =>
    (v ⟨.hostPaused s, by simp [S₁]⟩,
      v ⟨.linkPaused s h, by simp [S₁]⟩,
      v ⟨.outage s h, by simp [S₁]⟩)
  have hφ_m : Measurable φ := by
    unfold φ; split_ifs
    · exact measurable_pi_apply (⟨pS, rfl⟩ : S₀)
    · exact measurable_const.sub (measurable_pi_apply (⟨pS, rfl⟩ : S₀))
  have hψ_m : Measurable ψ :=
    (measurable_pi_apply (⟨.hostPaused s, by simp [S₁]⟩ : S₁)).prodMk
      ((measurable_pi_apply (⟨.linkPaused s h, by simp [S₁]⟩ : S₁)).prodMk
        (measurable_pi_apply (⟨.outage s h, by simp [S₁]⟩ : S₁)))
  have hφ_eq : ∀ ω, φ (fun p : S₀ => (D ω).part o p.1) = (D ω).split s h := fun ω => by
    unfold φ
    change (if (o (pairOf s h hr.symm)).1.1 = s then
        (D ω).split (o (pairOf s h hr.symm)).1.1 (o (pairOf s h hr.symm)).1.2
      else 1 - (D ω).split (o (pairOf s h hr.symm)).1.1 (o (pairOf s h hr.symm)).1.2)
      = (D ω).split s h
    rcases refOrientation_pairOf s h hr.symm with hp | hp
    · rw [hp]; simp
    · rw [hp]; simp [hr]; linarith [hD.split_swap ω s h]
  have hind : IndepFun (fun ω => (D ω).split s h)
      (fun ω => ((D ω).hostPaused s, (D ω).linkPaused s h, (D ω).outage s h)) P := by
    have h1 := hind_set.comp hφ_m hψ_m
    have heq1 : φ ∘ (fun ω (p : S₀) => (D ω).part o p.1) = fun ω => (D ω).split s h := funext hφ_eq
    have heq2 : ψ ∘ (fun ω (p : S₁) => (D ω).part o p.1)
        = fun ω => ((D ω).hostPaused s, (D ω).linkPaused s h, (D ω).outage s h) := rfl
    rw [heq1, heq2] at h1
    exact h1
  let A_HL : Set ((Time → ℝ) × (Time → ℝ) × (Time → ℝ)) :=
    {t | (f.hostPauseRate s = 0 ∨ (backlogM t.1 θ = 0 ∧ t.1 (θ + Rtt) - t.1 θ = 0))
      ∧ backlogM t.2.1 θ = 0 ∧ backlogM t.2.2 θ = 0}
  have hAHL_m : MeasurableSet A_HL := by
    have h1 : MeasurableSet {t : (Time → ℝ) × (Time → ℝ) × (Time → ℝ) |
        f.hostPauseRate s = 0 ∨ (backlogM t.1 θ = 0 ∧ t.1 (θ + Rtt) - t.1 θ = 0)} :=
      (MeasurableSet.const _).union
        (((measurableSet_singleton 0).preimage (measurable_backlogM_comp measurable_fst measurable_const)).inter
          ((measurableSet_singleton 0).preimage
            (((measurable_pi_apply (θ + Rtt)).comp measurable_fst).sub
              ((measurable_pi_apply θ).comp measurable_fst))))
    have h2 : MeasurableSet {t : (Time → ℝ) × (Time → ℝ) × (Time → ℝ) | backlogM t.2.1 θ = 0} :=
      (measurableSet_singleton 0).preimage
        (measurable_backlogM_comp (measurable_fst.comp measurable_snd) measurable_const)
    have h3 : MeasurableSet {t : (Time → ℝ) × (Time → ℝ) × (Time → ℝ) | backlogM t.2.2 θ = 0} :=
      (measurableSet_singleton 0).preimage
        (measurable_backlogM_comp (measurable_snd.comp measurable_snd) measurable_const)
    exact h1.inter (h2.inter h3)
  have hX1m : AEMeasurable (fun ω => (D ω).split s h) P :=
    ((measurable_pi_apply h).comp ((measurable_pi_apply s).comp measurable_draw_split)).comp_aemeasurable hm
  have hX2m : AEMeasurable (fun ω => ((D ω).hostPaused s, (D ω).linkPaused s h, (D ω).outage s h)) P :=
    (((measurable_pi_apply s).comp measurable_draw_hostPaused).prodMk
      ((((measurable_pi_apply h).comp ((measurable_pi_apply s).comp measurable_draw_linkPaused))).prodMk
        (((measurable_pi_apply h).comp ((measurable_pi_apply s).comp measurable_draw_outage))))).comp_aemeasurable hm
  have hlaw_s := (hD.split_law s h hr.symm).map_eq
  have hprod : P.map (fun ω => ((D ω).split s h, ((D ω).hostPaused s, (D ω).linkPaused s h, (D ω).outage s h)))
      = (betaMeasure (m.pairShape s h) (m.pairShape s h)).prod
          (P.map fun ω => ((D ω).hostPaused s, (D ω).linkPaused s h, (D ω).outage s h)) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX1m hX2m).mp hind, hlaw_s]
  have _ : IsProbabilityMeasure (betaMeasure (m.pairShape s h) (m.pairShape s h)) :=
    isProbabilityMeasureBeta (m.pairShape_pos s h) (m.pairShape_pos s h)
  have _ : IsProbabilityMeasure (P.map fun ω => ((D ω).hostPaused s, (D ω).linkPaused s h, (D ω).outage s h)) :=
    (Measure.isProbabilityMeasure_map_iff hX2m).mpr hprob
  have hg1 : Measurable fun x : ℝ => g (x * Rtt) := hg.comp (measurable_id.mul measurable_const)
  have hg2 : Measurable (A_HL.indicator (1 : ((Time → ℝ) × (Time → ℝ) × (Time → ℝ)) → ℝ≥0∞)) :=
    measurable_const.indicator hAHL_m
  have hpair_m : Measurable fun q : ℝ × ((Time → ℝ) × (Time → ℝ) × (Time → ℝ)) =>
      g (q.1 * Rtt) * A_HL.indicator (1 : ((Time → ℝ) × (Time → ℝ) × (Time → ℝ)) → ℝ≥0∞) q.2 :=
    (hg1.comp measurable_fst).mul (hg2.comp measurable_snd)
  have hpre_eq : (fun ω => ((D ω).hostPaused s, (D ω).linkPaused s h, (D ω).outage s h)) ⁻¹' A_HL
      = D ⁻¹' (hostClearSet m f r θ ∩ linkIdleSet m r θ) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_inter_iff, A_HL, hostClearSet, linkIdleSet,
      Set.mem_ofPred_eq, s, h, Rtt]
    by_cases hz : f.hostPauseRate m.sender = 0
    · simp [hz]
    · simp [hz]
  have hset_m : MeasurableSet (hostClearSet m f r θ ∩ linkIdleSet m r θ) :=
    (measurableSet_hostClearSet m f r θ).inter (measurableSet_linkIdleSet m r θ)
  have hind_eq : ∫⁻ ω in D ⁻¹' (hostClearSet m f r θ ∩ linkIdleSet m r θ), g ((D ω).split s h * Rtt) ∂P
      = P (D ⁻¹' (hostClearSet m f r θ ∩ linkIdleSet m r θ))
          * ∫⁻ x, g (x * Rtt) ∂(betaMeasure (m.pairShape s h) (m.pairShape s h)) := by
    rw [← lintegral_indicator₀ (hm.nullMeasurable hset_m)]
    have hpt : ∀ ω, (D ⁻¹' (hostClearSet m f r θ ∩ linkIdleSet m r θ)).indicator
          (fun ω => g ((D ω).split s h * Rtt)) ω
        = (fun q : ℝ × ((Time → ℝ) × (Time → ℝ) × (Time → ℝ)) =>
            g (q.1 * Rtt) * A_HL.indicator (1 : ((Time → ℝ) × (Time → ℝ) × (Time → ℝ)) → ℝ≥0∞) q.2)
            ((D ω).split s h, ((D ω).hostPaused s, (D ω).linkPaused s h, (D ω).outage s h)) := fun ω => by
      by_cases hmem : ω ∈ D ⁻¹' (hostClearSet m f r θ ∩ linkIdleSet m r θ)
      · have hmem' : ((D ω).hostPaused s, (D ω).linkPaused s h, (D ω).outage s h) ∈ A_HL := by
          rwa [← hpre_eq] at hmem
        rw [Set.indicator_of_mem hmem]
        dsimp only
        rw [Set.indicator_of_mem hmem', Pi.one_apply, mul_one]
      · have hmem' : ((D ω).hostPaused s, (D ω).linkPaused s h, (D ω).outage s h) ∉ A_HL := by
          rwa [← hpre_eq] at hmem
        rw [Set.indicator_of_notMem hmem]
        dsimp only
        rw [Set.indicator_of_notMem hmem', mul_zero]
    simp_rw [hpt]
    rw [← lintegral_map' hpair_m.aemeasurable (hX1m.prodMk hX2m), hprod,
      lintegral_prod_mul hg1.aemeasurable hg2.aemeasurable, lintegral_indicator_one hAHL_m,
      Measure.map_apply_of_aemeasurable hX2m hAHL_m, hpre_eq, mul_comm]
  rw [hind_eq]
  exact mul_le_mul_left (hD.measure_hostClear_inter_linkIdle_ge r hθ) _

/-- Count of cells `j ∈ I` with `j * ℓ ∈ (a, b]` has total `ℓ`-weight at most `(b - a) + ℓ`. -/
private theorem card_cells_Ioc_le' {ℓ a b : ℝ} (hℓ : 0 < ℓ) (hab : a ≤ b) (I : Finset ℕ) :
    ((I.filter fun j : ℕ => a < (j : ℝ) * ℓ ∧ (j : ℝ) * ℓ ≤ b).card : ℝ) * ℓ
      ≤ (b - a) + ℓ := by
  classical
  set S := I.filter fun j : ℕ => a < (j : ℝ) * ℓ ∧ (j : ℝ) * ℓ ≤ b
  by_cases hne : S.Nonempty
  · set jMin := S.min' hne
    set jMax := S.max' hne
    have hmin_mem : jMin ∈ S := Finset.min'_mem S hne
    have hmax_mem : jMax ∈ S := Finset.max'_mem S hne
    have hsub : S ⊆ Finset.Icc jMin jMax := fun j hj =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le S j hj, Finset.le_max' S j hj⟩
    have hle : jMin ≤ jMax := Finset.min'_le S jMax hmax_mem
    have hcard : S.card ≤ jMax - jMin + 1 := by
      have := Finset.card_le_card hsub; rw [Nat.card_Icc] at this; omega
    have hmin_gt : a < (jMin : ℝ) * ℓ := (Finset.mem_filter.mp hmin_mem).2.1
    have hmax_le : (jMax : ℝ) * ℓ ≤ b := (Finset.mem_filter.mp hmax_mem).2.2
    have hcardR : (S.card : ℝ) ≤ (jMax : ℝ) - (jMin : ℝ) + 1 := by
      have : (S.card : ℝ) ≤ ((jMax - jMin + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
      rw [Nat.cast_add, Nat.cast_sub hle, Nat.cast_one] at this; exact this
    have hmul := mul_le_mul_of_nonneg_right hcardR hℓ.le
    nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero, zero_mul]
    linarith

/-- Measurable unready-cell deficit on `Finset.Ico J₀ J₁`. -/
def unreadyDeficitSG [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights)
    (wM wD u C_cap C_lvl ℓ : ℝ) (M : ℕ) (r : Fin R)
    (S : Fin R → ℕ → Set (Draw H R)) (J₀ J₁ : ℕ) (d : Draw H R) : ℝ≥0∞ := by
  classical
  let δ := d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r)
  let v1 := v1Disc m f c wM wD u C_cap C_lvl ℓ M r δ
  let v2 := v2Disc m f c wM wD u C_cap C_lvl ℓ M r δ
  let v3 := v3Disc m f c wM wD u C_cap C_lvl ℓ M r δ
  exact (∑ j ∈ Finset.Ico J₀ J₁, if d ∉ readyHostSet S m f ℓ r j then ENNReal.ofReal ℓ * v1 else 0)
    + (∑ j ∈ Finset.Ico J₀ J₁,
        if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∧ d ∉ readyLinkSet S m f ℓ r j then
          ENNReal.ofReal ℓ * (v2 - v1) else 0)
    + (∑ j ∈ Finset.Ico J₀ J₁,
        if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)
            ∧ d ∉ readyLinkSet S m f ℓ r j then
          ENNReal.ofReal ℓ * (v3 - v2) else 0)

theorem measurable_unreadyDeficitSG [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights)
    (wM wD u C_cap C_lvl ℓ : ℝ) (M : ℕ) (r : Fin R)
    {S : Fin R → ℕ → Set (Draw H R)} (hSm : ∀ r k, MeasurableSet (S r k)) (J₀ J₁ : ℕ) :
    Measurable (unreadyDeficitSG m f c wM wD u C_cap C_lvl ℓ M r S J₀ J₁) := by
  classical
  have hδm : Measurable fun d : Draw H R =>
      d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r) :=
    ((measurable_pi_apply (m.host r)).comp ((measurable_pi_apply m.sender).comp measurable_draw_split)).mul
      measurable_const
  have hv1m := (measurable_v1Disc m f c wM wD u C_cap C_lvl ℓ M r).comp hδm
  have hv2m := (measurable_v2Disc m f c wM wD u C_cap C_lvl ℓ M r).comp hδm
  have hv3m := (measurable_v3Disc m f c wM wD u C_cap C_lvl ℓ M r).comp hδm
  unfold unreadyDeficitSG
  refine ((Finset.measurable_sum _ fun j _ => ?_).add (Finset.measurable_sum _ fun j _ => ?_)).add
    (Finset.measurable_sum _ fun j _ => ?_)
  · exact Measurable.ite (measurableSet_readyHostSet hSm m f ℓ r j).compl
      (measurable_const.mul hv1m) measurable_const
  · exact Measurable.ite ((measurableSet_hostClearSet m f r ((j : ℝ) * ℓ)).inter
        (measurableSet_readyLinkSet hSm m f ℓ r j).compl)
      (measurable_const.mul (hv2m.sub hv1m)) measurable_const
  · exact Measurable.ite (((measurableSet_hostClearSet m f r ((j : ℝ) * ℓ)).inter
        (measurableSet_linkIdleSet m r ((j : ℝ) * ℓ))).inter
        (measurableSet_readyLinkSet hSm m f ℓ r j).compl)
      (measurable_const.mul (hv3m.sub hv2m)) measurable_const

/-- Uniform cap on `unreadyDeficitSG` (holds unconditionally for every draw `d`). -/
theorem unreadyDeficitSG_le_cap [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights)
    {wM wD u C_cap C_lvl ℓ : ℝ} (hC : 0 ≤ C_lvl) (hℓ : 0 ≤ ℓ) (hu0 : 0 ≤ u) (hu1 : u < 1)
    (M : ℕ) (r : Fin R) (S : Fin R → ℕ → Set (Draw H R)) (J₀ J₁ : ℕ) (d : Draw H R) :
    unreadyDeficitSG m f c wM wD u C_cap C_lvl ℓ M r S J₀ J₁ d
      ≤ ENNReal.ofReal (((J₁ - J₀ : ℕ) : ℝ) * ℓ * C_lvl) := by
  classical
  set δ := d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r)
  set v1 := v1Disc m f c wM wD u C_cap C_lvl ℓ M r δ
  set v2 := v2Disc m f c wM wD u C_cap C_lvl ℓ M r δ
  set v3 := v3Disc m f c wM wD u C_cap C_lvl ℓ M r δ
  have hv12 : v1 ≤ v2 := v1Disc_le_v2Disc m f c wM wD u C_cap C_lvl ℓ M r δ
  have hv23 : v2 ≤ v3 := v2Disc_le_v3Disc m f c wM wD u C_cap C_lvl ℓ M r δ
  have hv3C : v3 ≤ ENNReal.ofReal C_lvl := v3Disc_le_cap m f c hC hℓ hu0 hu1 M r δ
  unfold unreadyDeficitSG
  dsimp only
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  calc ∑ j ∈ Finset.Ico J₀ J₁,
        ((if d ∉ readyHostSet S m f ℓ r j then ENNReal.ofReal ℓ * v1 else 0)
          + (if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∧ d ∉ readyLinkSet S m f ℓ r j then
              ENNReal.ofReal ℓ * (v2 - v1) else 0)
          + (if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)
              ∧ d ∉ readyLinkSet S m f ℓ r j then
              ENNReal.ofReal ℓ * (v3 - v2) else 0))
      ≤ ∑ _ ∈ Finset.Ico J₀ J₁, (ENNReal.ofReal ℓ * ENNReal.ofReal C_lvl) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h1 : (if d ∉ readyHostSet S m f ℓ r j then ENNReal.ofReal ℓ * v1 else 0)
            ≤ ENNReal.ofReal ℓ * v1 := by split_ifs <;> simp
        have h2 : (if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∧ d ∉ readyLinkSet S m f ℓ r j then
              ENNReal.ofReal ℓ * (v2 - v1) else 0) ≤ ENNReal.ofReal ℓ * (v2 - v1) := by
          split_ifs <;> simp
        have h3 : (if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)
              ∧ d ∉ readyLinkSet S m f ℓ r j then
              ENNReal.ofReal ℓ * (v3 - v2) else 0) ≤ ENNReal.ofReal ℓ * (v3 - v2) := by
          split_ifs <;> simp
        calc _ ≤ ENNReal.ofReal ℓ * v1 + ENNReal.ofReal ℓ * (v2 - v1) + ENNReal.ofReal ℓ * (v3 - v2) :=
              add_le_add (add_le_add h1 h2) h3
          _ = ENNReal.ofReal ℓ * (v1 + (v2 - v1) + (v3 - v2)) := by ring
          _ = ENNReal.ofReal ℓ * v3 := by
              rw [add_tsub_cancel_of_le hv12, add_tsub_cancel_of_le hv23]
          _ ≤ ENNReal.ofReal ℓ * ENNReal.ofReal C_lvl := mul_le_mul_right hv3C _
    _ = ENNReal.ofReal (((J₁ - J₀ : ℕ) : ℝ) * ℓ * C_lvl) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul hℓ, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1; ring

/-- Pointwise bound on `unreadyDeficitSG` by `(Δ₀ + ℓ) * C_lvl * missedBefore K`. -/
theorem unreadyDeficitSG_le_missed [DecidableEq H] {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Regular f) {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    (c : Weights) {wM wD u C_cap C_lvl ℓ : ℝ} (hC : 0 ≤ C_lvl) (hℓ : 0 < ℓ)
    (hu0 : 0 ≤ u) (hu1 : u < 1) {M : ℕ} {r : Fin R} {J₀ J₁ K : ℕ}
    (hJ₀_cap : d.captureAt f (m.devBlockSize none - 1) + Real.exp m.clockTolerance / m.rate < ((J₀ : ℝ) * ℓ))
    (hJ₀_out : d.outAt f r 0 + Real.exp m.clockTolerance / m.rate < ((J₀ : ℝ) * ℓ))
    (hJ₁_K : ((J₁ : ℝ) * ℓ) + f.roundTrip m.sender (m.host r) ≤ d.outAt f r K) :
    unreadyDeficitSG m f c wM wD u C_cap C_lvl ℓ M r S J₀ J₁ d
      ≤ ENNReal.ofReal (((Real.exp m.clockTolerance / m.rate + ℓ) * C_lvl)
          * (missedBefore (playsSG S G d r) K : ℝ)) := by
  classical
  set δ := d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r)
  set Δ₀ := Real.exp m.clockTolerance / m.rate
  set v1 := v1Disc m f c wM wD u C_cap C_lvl ℓ M r δ
  set v2 := v2Disc m f c wM wD u C_cap C_lvl ℓ M r δ
  set v3 := v3Disc m f c wM wD u C_cap C_lvl ℓ M r δ
  have hδ0 : 0 ≤ δ := mul_nonneg (hd.split_mem _ _).1.le (f.roundTrip_pos _ _).le
  have hδR : δ ≤ f.roundTrip m.sender (m.host r) := by
    have := (hd.split_mem m.sender (m.host r)).2; nlinarith [f.roundTrip_pos m.sender (m.host r)]
  have hΔ₀ : 0 < Δ₀ := div_pos (Real.exp_pos _) m.rate_pos
  have hv12 : v1 ≤ v2 := v1Disc_le_v2Disc m f c wM wD u C_cap C_lvl ℓ M r δ
  have hv23 : v2 ≤ v3 := v2Disc_le_v3Disc m f c wM wD u C_cap C_lvl ℓ M r δ
  have hv3C : v3 ≤ ENNReal.ofReal C_lvl := v3Disc_le_cap m f c hC hℓ.le hu0 hu1 M r δ
  -- Any `j ∈ Ico J₀ J₁` has `1 ≤ hostCutSample ≤ K` and `1 ≤ linkCutSample ≤ K`.
  have hH_maps : ∀ j ∈ Finset.Ico J₀ J₁,
      1 ≤ hostCutSample m f ℓ r d j ∧ hostCutSample m f ℓ r d j - 1 < K := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hj_ge : (J₀ : ℝ) * ℓ ≤ (j : ℝ) * ℓ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hj.1) hℓ.le
    have hout0 : d.outAt f r 0 < (j : ℝ) * ℓ := by linarith
    have hb := (outSampleFromM_bounds hd r hout0).1
    change 1 ≤ hostCutSample m f ℓ r d j at hb
    have hltK : hostCutSample m f ℓ r d j ≤ K := by
      unfold hostCutSample
      have hjR : (j : ℝ) * ℓ ≤ d.outAt f r K := by
        have hjlt : (j : ℝ) < (J₁ : ℝ) := by exact_mod_cast hj.2
        nlinarith [f.roundTrip_pos m.sender (m.host r)]
      by_contra hgt
      have h1 := outAt_lt_of_lt_outSampleFromM hd r ((j : ℝ) * ℓ) (not_le.mp hgt)
      linarith
    exact ⟨hb, by omega⟩
  have hL_maps : ∀ j ∈ Finset.Ico J₀ J₁,
      1 ≤ linkCutSample m f ℓ r d j ∧ linkCutSample m f ℓ r d j - 1 < K := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hj_ge : (J₀ : ℝ) * ℓ ≤ (j : ℝ) * ℓ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hj.1) hℓ.le
    have hout0 : d.outAt f r 0 < (j : ℝ) * ℓ + δ := by linarith
    have hb := (outSampleFromM_bounds hd r hout0).1
    change 1 ≤ linkCutSample m f ℓ r d j at hb
    have hltK : linkCutSample m f ℓ r d j ≤ K := by
      unfold linkCutSample
      have hjR : (j : ℝ) * ℓ + δ ≤ d.outAt f r K := by
        have hjlt : (j : ℝ) < (J₁ : ℝ) := by exact_mod_cast hj.2
        nlinarith
      by_contra hgt
      have h1 := outAt_lt_of_lt_outSampleFromM hd r ((j : ℝ) * ℓ + δ) (not_le.mp hgt)
      linarith
    exact ⟨hb, by omega⟩
  -- For `j ∈ Ico J₀ J₁`, `d ∉ readyHostSet` forces `d ∉ S r (hostCutSample j - 1)`.
  have hnotH : ∀ j ∈ Finset.Ico J₀ J₁, d ∉ readyHostSet S m f ℓ r j →
      d ∉ S r (hostCutSample m f ℓ r d j - 1) := by
    intro j hj hnot hS
    apply hnot
    rw [Finset.mem_Ico] at hj
    have hj_ge : (J₀ : ℝ) * ℓ ≤ (j : ℝ) * ℓ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hj.1) hℓ.le
    refine ⟨?_, ?_, hS⟩
    · rw [Draw.captureAtM_eq hd]; push_cast; linarith
    · rw [Draw.outAtM_eq hd]; linarith
  have hnotL : ∀ j ∈ Finset.Ico J₀ J₁, d ∉ readyLinkSet S m f ℓ r j →
      d ∉ S r (linkCutSample m f ℓ r d j - 1) := by
    intro j hj hnot hS
    apply hnot
    rw [Finset.mem_Ico] at hj
    have hj_ge : (J₀ : ℝ) * ℓ ≤ (j : ℝ) * ℓ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hj.1) hℓ.le
    refine ⟨?_, ?_, hS⟩
    · rw [Draw.captureAtM_eq hd]; push_cast; linarith
    · rw [Draw.outAtM_eq hd]; linarith
  -- Count of `j ∈ Ico J₀ J₁` with `d ∉ readyHostSet` (resp. `readyLinkSet`) has `ℓ`-weight
  -- `≤ (Δ₀ + ℓ) * missedBefore (playsSG S G d r) K`.
  have hmiss_sum : (∑ k ∈ Finset.range K, (if d ∉ S r k then (1 : ℝ) else 0))
      ≤ (missedBefore (playsSG S G d r) K : ℝ) := by
    have hnat : ∑ k ∈ Finset.range K, (if d ∉ S r k then (1 : ℕ) else 0)
        ≤ missedBefore (playsSG S G d r) K := by
      have hmb : ∀ N, ∑ k ∈ Finset.range N, missedAt (playsSG S G d r) k
          = missedBefore (playsSG S G d r) N := by
        intro N; induction N with
        | zero => rfl
        | succ N ih => rw [Finset.sum_range_succ, missedBefore_succ, ih]
      rw [← hmb K]
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hS : d ∈ S r k
      · rw [ite_eq_right (not_not.mpr hS)]; exact Nat.zero_le _
      · rw [ite_eq_left hS]
        have hp : playsSG S G d r k = none := by unfold playsSG; exact ite_eq_right hS
        unfold missedAt; rw [hp]
    have hcast : (∑ k ∈ Finset.range K, (if d ∉ S r k then (1 : ℝ) else 0))
        = ((∑ k ∈ Finset.range K, if d ∉ S r k then (1 : ℕ) else 0 : ℕ) : ℝ) := by
      push_cast; refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
    rw [hcast]; exact_mod_cast hnat
  have hcardH_le : (((Finset.Ico J₀ J₁).filter fun j => d ∉ readyHostSet S m f ℓ r j).card : ℝ) * ℓ
      ≤ (Δ₀ + ℓ) * (missedBefore (playsSG S G d r) K : ℝ) := by
    set A := (Finset.Ico J₀ J₁).filter fun j => d ∉ readyHostSet S m f ℓ r j
    have hmaps : ∀ j ∈ A, hostCutSample m f ℓ r d j - 1 ∈ Finset.range K := fun j hj =>
      Finset.mem_range.mpr (hH_maps j (Finset.mem_filter.mp hj).1).2
    have hpart : (A.card : ℝ) * ℓ
        = ∑ k ∈ Finset.range K,
            (((A.filter fun j => hostCutSample m f ℓ r d j - 1 = k).card : ℝ) * ℓ) := by
      rw [← Finset.sum_mul]
      congr 1
      have h1 : A.card = ∑ k ∈ Finset.range K, (A.filter fun j => hostCutSample m f ℓ r d j - 1 = k).card := by
        simpa using (Finset.sum_fiberwise_of_maps_to hmaps (fun _ => (1 : ℕ))).symm
      rw [h1]; push_cast; rfl
    rw [hpart]
    calc ∑ k ∈ Finset.range K, (((A.filter fun j => hostCutSample m f ℓ r d j - 1 = k).card : ℝ) * ℓ)
        ≤ ∑ k ∈ Finset.range K, (if d ∉ S r k then Δ₀ + ℓ else 0) := by
          refine Finset.sum_le_sum fun k _ => ?_
          by_cases hns : d ∉ S r k
          · rw [ite_eq_left hns]
            have hsub : A.filter (fun j => hostCutSample m f ℓ r d j - 1 = k)
                ⊆ (Finset.Ico J₀ J₁).filter fun j : ℕ =>
                    d.outAt f r k < (j : ℝ) * ℓ ∧ (j : ℝ) * ℓ ≤ d.outAt f r (k + 1) := by
              intro j hj
              rw [Finset.mem_filter] at hj ⊢
              have hjA := Finset.mem_filter.mp hj.1
              have h1 := (hH_maps j hjA.1).1
              have heq : hostCutSample m f ℓ r d j = k + 1 := by omega
              have hlt : d.outAt f r k < (j : ℝ) * ℓ :=
                outAt_lt_of_lt_outSampleFromM hd r ((j : ℝ) * ℓ) (by change k < hostCutSample m f ℓ r d j; omega)
              have hle : (j : ℝ) * ℓ ≤ d.outAt f r (k + 1) := by
                have := le_outAt_outSampleFromM hd r ((j : ℝ) * ℓ)
                change (j : ℝ) * ℓ ≤ d.outAt f r (hostCutSample m f ℓ r d j) at this
                rwa [heq] at this
              exact ⟨hjA.1, hlt, hle⟩
            have hstep := hd.outAt_succ_sub_bounds r k
            have hmono : d.outAt f r k ≤ d.outAt f r (k + 1) := by
              linarith [hstep.1, div_pos (Real.exp_pos (-m.clockTolerance)) m.rate_pos]
            calc _ ≤ (((Finset.Ico J₀ J₁).filter fun j : ℕ =>
                        d.outAt f r k < (j : ℝ) * ℓ ∧ (j : ℝ) * ℓ ≤ d.outAt f r (k + 1)).card : ℝ) * ℓ :=
                    mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hℓ.le
              _ ≤ (d.outAt f r (k + 1) - d.outAt f r k) + ℓ := card_cells_Ioc_le' hℓ hmono _
              _ ≤ Δ₀ + ℓ := by linarith [hstep.2]
          · rw [ite_eq_right hns]
            have hemp : A.filter (fun j => hostCutSample m f ℓ r d j - 1 = k) = ∅ :=
              Finset.eq_empty_of_forall_notMem fun j hj => by
                rw [Finset.mem_filter] at hj
                have hjA := Finset.mem_filter.mp hj.1
                exact hnotH j hjA.1 hjA.2 (by rw [hj.2]; exact not_not.mp hns)
            rw [hemp]; simp
      _ = (Δ₀ + ℓ) * ∑ k ∈ Finset.range K, (if d ∉ S r k then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
      _ ≤ (Δ₀ + ℓ) * (missedBefore (playsSG S G d r) K : ℝ) :=
          mul_le_mul_of_nonneg_left hmiss_sum (by linarith)
  have hcardL_le : (((Finset.Ico J₀ J₁).filter fun j => d ∉ readyLinkSet S m f ℓ r j).card : ℝ) * ℓ
      ≤ (Δ₀ + ℓ) * (missedBefore (playsSG S G d r) K : ℝ) := by
    set A := (Finset.Ico J₀ J₁).filter fun j => d ∉ readyLinkSet S m f ℓ r j
    have hmaps : ∀ j ∈ A, linkCutSample m f ℓ r d j - 1 ∈ Finset.range K := fun j hj =>
      Finset.mem_range.mpr (hL_maps j (Finset.mem_filter.mp hj).1).2
    have hpart : (A.card : ℝ) * ℓ
        = ∑ k ∈ Finset.range K,
            (((A.filter fun j => linkCutSample m f ℓ r d j - 1 = k).card : ℝ) * ℓ) := by
      rw [← Finset.sum_mul]
      congr 1
      have h1 : A.card = ∑ k ∈ Finset.range K, (A.filter fun j => linkCutSample m f ℓ r d j - 1 = k).card := by
        simpa using (Finset.sum_fiberwise_of_maps_to hmaps (fun _ => (1 : ℕ))).symm
      rw [h1]; push_cast; rfl
    rw [hpart]
    calc ∑ k ∈ Finset.range K, (((A.filter fun j => linkCutSample m f ℓ r d j - 1 = k).card : ℝ) * ℓ)
        ≤ ∑ k ∈ Finset.range K, (if d ∉ S r k then Δ₀ + ℓ else 0) := by
          refine Finset.sum_le_sum fun k _ => ?_
          by_cases hns : d ∉ S r k
          · rw [ite_eq_left hns]
            have hsub : A.filter (fun j => linkCutSample m f ℓ r d j - 1 = k)
                ⊆ (Finset.Ico J₀ J₁).filter fun j : ℕ =>
                    d.outAt f r k - δ < (j : ℝ) * ℓ ∧ (j : ℝ) * ℓ ≤ d.outAt f r (k + 1) - δ := by
              intro j hj
              rw [Finset.mem_filter] at hj ⊢
              have hjA := Finset.mem_filter.mp hj.1
              have h1 := (hL_maps j hjA.1).1
              have heq : linkCutSample m f ℓ r d j = k + 1 := by omega
              have hlt : d.outAt f r k < (j : ℝ) * ℓ + δ :=
                outAt_lt_of_lt_outSampleFromM hd r ((j : ℝ) * ℓ + δ)
                  (by change k < linkCutSample m f ℓ r d j; omega)
              have hle : (j : ℝ) * ℓ + δ ≤ d.outAt f r (k + 1) := by
                have := le_outAt_outSampleFromM hd r ((j : ℝ) * ℓ + δ)
                change (j : ℝ) * ℓ + δ ≤ d.outAt f r (linkCutSample m f ℓ r d j) at this
                rwa [heq] at this
              exact ⟨hjA.1, by linarith, by linarith⟩
            have hstep := hd.outAt_succ_sub_bounds r k
            have hmono : d.outAt f r k - δ ≤ d.outAt f r (k + 1) - δ := by
              linarith [hstep.1, div_pos (Real.exp_pos (-m.clockTolerance)) m.rate_pos]
            calc _ ≤ (((Finset.Ico J₀ J₁).filter fun j : ℕ =>
                        d.outAt f r k - δ < (j : ℝ) * ℓ ∧ (j : ℝ) * ℓ ≤ d.outAt f r (k + 1) - δ).card : ℝ) * ℓ :=
                    mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hℓ.le
              _ ≤ ((d.outAt f r (k + 1) - δ) - (d.outAt f r k - δ)) + ℓ := card_cells_Ioc_le' hℓ hmono _
              _ ≤ Δ₀ + ℓ := by linarith [hstep.2]
          · rw [ite_eq_right hns]
            have hemp : A.filter (fun j => linkCutSample m f ℓ r d j - 1 = k) = ∅ :=
              Finset.eq_empty_of_forall_notMem fun j hj => by
                rw [Finset.mem_filter] at hj
                have hjA := Finset.mem_filter.mp hj.1
                exact hnotL j hjA.1 hjA.2 (by rw [hj.2]; exact not_not.mp hns)
            rw [hemp]; simp
      _ = (Δ₀ + ℓ) * ∑ k ∈ Finset.range K, (if d ∉ S r k then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
      _ ≤ (Δ₀ + ℓ) * (missedBefore (playsSG S G d r) K : ℝ) :=
          mul_le_mul_of_nonneg_left hmiss_sum (by linarith)
  -- Combine the three sums in `unreadyDeficitSG`!
  unfold unreadyDeficitSG
  have hS1 : (∑ j ∈ Finset.Ico J₀ J₁, if d ∉ readyHostSet S m f ℓ r j then ENNReal.ofReal ℓ * v1 else 0)
      ≤ ENNReal.ofReal ((Δ₀ + ℓ) * (missedBefore (playsSG S G d r) K : ℝ)) * v1 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hcardH_le) v1
  have hS2 : (∑ j ∈ Finset.Ico J₀ J₁,
        if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∧ d ∉ readyLinkSet S m f ℓ r j then
          ENNReal.ofReal ℓ * (v2 - v1) else 0)
      ≤ ENNReal.ofReal ((Δ₀ + ℓ) * (missedBefore (playsSG S G d r) K : ℝ)) * (v2 - v1) := by
    have hdrop : (∑ j ∈ Finset.Ico J₀ J₁,
          if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∧ d ∉ readyLinkSet S m f ℓ r j then
            ENNReal.ofReal ℓ * (v2 - v1) else 0)
        ≤ ∑ j ∈ Finset.Ico J₀ J₁,
          if d ∉ readyLinkSet S m f ℓ r j then ENNReal.ofReal ℓ * (v2 - v1) else 0 :=
      Finset.sum_le_sum fun j _ => by split_ifs <;> simp_all
    refine hdrop.trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hcardL_le) _
  have hS3 : (∑ j ∈ Finset.Ico J₀ J₁,
        if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)
            ∧ d ∉ readyLinkSet S m f ℓ r j then
          ENNReal.ofReal ℓ * (v3 - v2) else 0)
      ≤ ENNReal.ofReal ((Δ₀ + ℓ) * (missedBefore (playsSG S G d r) K : ℝ)) * (v3 - v2) := by
    have hdrop : (∑ j ∈ Finset.Ico J₀ J₁,
          if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)
              ∧ d ∉ readyLinkSet S m f ℓ r j then
            ENNReal.ofReal ℓ * (v3 - v2) else 0)
        ≤ ∑ j ∈ Finset.Ico J₀ J₁,
          if d ∉ readyLinkSet S m f ℓ r j then ENNReal.ofReal ℓ * (v3 - v2) else 0 :=
      Finset.sum_le_sum fun j _ => by split_ifs <;> simp_all
    refine hdrop.trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hcardL_le) _
  calc _ ≤ ENNReal.ofReal ((Δ₀ + ℓ) * (missedBefore (playsSG S G d r) K : ℝ)) * v1
          + ENNReal.ofReal ((Δ₀ + ℓ) * (missedBefore (playsSG S G d r) K : ℝ)) * (v2 - v1)
          + ENNReal.ofReal ((Δ₀ + ℓ) * (missedBefore (playsSG S G d r) K : ℝ)) * (v3 - v2) :=
        add_le_add (add_le_add hS1 hS2) hS3
    _ = ENNReal.ofReal ((Δ₀ + ℓ) * (missedBefore (playsSG S G d r) K : ℝ))
          * (v1 + (v2 - v1) + (v3 - v2)) := by ring
    _ = ENNReal.ofReal ((Δ₀ + ℓ) * (missedBefore (playsSG S G d r) K : ℝ)) * v3 := by
        rw [add_tsub_cancel_of_le hv12, add_tsub_cancel_of_le hv23]
    _ ≤ ENNReal.ofReal ((Δ₀ + ℓ) * (missedBefore (playsSG S G d r) K : ℝ)) * ENNReal.ofReal C_lvl :=
        mul_le_mul_right hv3C _
    _ = ENNReal.ofReal (((Δ₀ + ℓ) * C_lvl) * (missedBefore (playsSG S G d r) K : ℝ)) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg (by linarith) (Nat.cast_nonneg _))]
        congr 1; ring

/-! ## 3. Measurable horizon observables and deterministic-`T` lower bounds -/

/-- Deterministic upper bound on `d.captureAt f (m.devBlockSize none - 1)` when
`|d.offset m.sender| ≤ f.offsetRange`. -/
def capBlock0Max (m : Told H R) (f : Member m) : ℝ :=
  Real.exp m.clockTolerance * (|f.captureStart| + f.offsetRange)
    + Real.exp m.clockTolerance * (((m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate)

theorem Draw.Regular.captureAt_block0_le {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Regular f) (hoff : |d.offset m.sender| ≤ f.offsetRange) :
    d.captureAt f (m.devBlockSize none - 1) ≤ capBlock0Max m f := by
  have h0 : d.captureAt f 0 = d.timeOf f m.sender f.captureStart := by
    unfold Draw.captureAt; rw [Nat.cast_zero, zero_div, hd.deviceTime_zero]
  have h0_le : d.captureAt f 0 ≤ Real.exp m.clockTolerance * (|f.captureStart| + f.offsetRange) := by
    rw [h0]; exact (le_abs_self _).trans (hd.abs_timeOf_le hoff _)
  have hsub := (hd.captureAt_bounds (m.devBlockSize none - 1)).2
  have hrate : ((m.devBlockSize none - 1 : ℕ) : ℝ) / (m.rate * Real.exp (-m.clockTolerance))
      = Real.exp m.clockTolerance * (((m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate) := by
    rw [Real.exp_neg]; field_simp [m.rate_pos.ne', (Real.exp_pos _).ne']
  unfold capBlock0Max
  linarith

/-- Deterministic upper bound on `|d.outAt f r 0|` when `|d.offset (m.host r)| ≤ f.offsetRange`. -/
theorem Draw.Regular.abs_outAt_zero_le_speakerStartMax {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Regular f) (r : Fin R) (hoff : |d.offset (m.host r)| ≤ f.offsetRange) :
    |d.outAt f r 0| ≤ speakerStartMax m f r := by
  have h0 : d.outAt f r 0 = d.timeOf f (m.host r) (f.speakerStart (m.device r)) := by
    unfold Draw.outAt; rw [Nat.cast_zero, zero_div, hd.deviceTime_zero]
  rw [h0]; exact hd.abs_timeOf_le hoff _

/-- Uniform deterministic startup bound across capture block 0 and all speakers. -/
def allStartMax (m : Told H R) (f : Member m) (hR : 0 < R) : ℝ :=
  max (max (capBlock0Max m f)
      (Finset.univ.sup' ⟨⟨0, hR⟩, Finset.mem_univ _⟩ (speakerStartMax m f))) 0

theorem allStartMax_nonneg (m : Told H R) (f : Member m) (hR : 0 < R) :
    0 ≤ allStartMax m f hR := le_max_right _ _

/-- Measurable sample-weighted capped level sum up to sample `K d`. -/
def bufLevelSumSG [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights) (C_lvl : ℝ)
    (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ) (r : Fin R)
    (K : Draw H R → ℕ) (d : Draw H R) : ℝ≥0∞ := by
  classical
  exact ∑' k : ℕ, if k < K d ∧ d ∈ S r k then
    ENNReal.ofReal ((d.outAtM f r (k + 1) - d.outAtM f r k)
      * min (levelPenalty c m.targetLatency
          (d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r))
          (bufAtM m f d r k (G r k d))) C_lvl)
  else 0

theorem measurable_bufLevelSumSG [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights) (C_lvl : ℝ)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k)) (r : Fin R)
    {K : Draw H R → ℕ} (hKm : Measurable K) :
    Measurable (bufLevelSumSG m f c C_lvl S G r K) := by
  classical
  have hterm : ∀ k : ℕ, Measurable fun d : Draw H R =>
      if k < K d ∧ d ∈ S r k then
        ENNReal.ofReal ((d.outAtM f r (k + 1) - d.outAtM f r k)
          * min (levelPenalty c m.targetLatency
              (d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r))
              (bufAtM m f d r k (G r k d))) C_lvl)
      else 0 := fun k => by
    have hcond : MeasurableSet {d : Draw H R | k < K d ∧ d ∈ S r k} :=
      (measurableSet_lt measurable_const hKm).inter (hSm r k)
    have hΔm : Measurable fun d : Draw H R => d.outAtM f r (k + 1) - d.outAtM f r k :=
      (measurable_outAtM f r (k + 1)).sub (measurable_outAtM f r k)
    have hδm : Measurable fun d : Draw H R =>
        d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r) :=
      ((measurable_pi_apply (m.host r)).comp ((measurable_pi_apply m.sender).comp measurable_draw_split)).mul
        measurable_const
    have hBm : Measurable fun d : Draw H R => bufAtM m f d r k (G r k d) :=
      measurable_bufAtM f r measurable_const (hGm r k)
    have hpm : Measurable fun d : Draw H R =>
        min (levelPenalty c m.targetLatency
          (d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r))
          (bufAtM m f d r k (G r k d))) C_lvl := by
      unfold levelPenalty
      exact ((measurable_const.mul (hδm.add hBm)).add
        (measurable_const.mul (((hδm.add hBm).sub measurable_const).pow_const 2))).min measurable_const
    exact Measurable.ite hcond (ENNReal.measurable_ofReal.comp (hΔm.mul hpm)) measurable_const
  have heq : bufLevelSumSG m f c C_lvl S G r K
      = fun d => ⨆ N : ℕ, ∑ k ∈ Finset.range N,
          if k < K d ∧ d ∈ S r k then
            ENNReal.ofReal ((d.outAtM f r (k + 1) - d.outAtM f r k)
              * min (levelPenalty c m.targetLatency
                  (d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r))
                  (bufAtM m f d r k (G r k d))) C_lvl)
          else 0 := funext fun d => by
    unfold bufLevelSumSG
    exact ENNReal.tsum_eq_iSup_nat
  rw [heq]
  exact Measurable.iSup fun N => Finset.measurable_sum (Finset.range N) fun k _ => hterm k

open Classical in
theorem bufLevelSumSG_eq_finset [DecidableEq H] {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Regular f) (c : Weights) (C_lvl : ℝ)
    (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ) (r : Fin R)
    (K : Draw H R → ℕ) :
    bufLevelSumSG m f c C_lvl S G r K d
      = ∑ k ∈ Finset.range (K d),
          if d ∈ S r k then
            ENNReal.ofReal ((d.outAt f r (k + 1) - d.outAt f r k)
              * min (levelPenalty c m.targetLatency
                  (d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r))
                  (bufAtM m f d r k (G r k d))) C_lvl)
          else 0 := by
  classical
  unfold bufLevelSumSG
  rw [tsum_eq_sum (s := Finset.range (K d)) fun k hk => by
    have hge : ¬ k < K d := fun hlt => hk (Finset.mem_range.mpr hlt)
    exact ite_eq_right fun h => hge h.1]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hlt : k < K d := Finset.mem_range.mp hk
  rw [Draw.outAtM_eq hd, Draw.outAtM_eq hd]
  by_cases hS : d ∈ S r k
  · rw [ite_eq_left ⟨hlt, hS⟩, ite_eq_left hS]
  · rw [ite_eq_right fun h => hS h.2, ite_eq_right hS]

/-- Measurable capped disturbance window sum over `j ∈ Finset.range J`. -/
def fireCapSumSG [DecidableEq H] (m : Told H R) (f : Member m) (ℓ C_cap : ℝ) (M : ℕ)
    (r : Fin R) (wM wD : ℝ) (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ)
    (J : ℕ) (d : Draw H R) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range J, min (ENNReal.ofReal C_cap) (fireWindowCostSG m f ℓ M r wM wD S G d j)

theorem measurable_fireCapSumSG [DecidableEq H] (m : Told H R) (f : Member m) (ℓ C_cap : ℝ) (M : ℕ)
    (r : Fin R) (wM wD : ℝ) {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k)) (J : ℕ) :
    Measurable (fireCapSumSG m f ℓ C_cap M r wM wD S G J) :=
  Finset.measurable_sum _ fun j _ =>
    measurable_const.min (measurable_fireWindowCostSG m f ℓ M r wM wD hSm hGm j)

/-- Combined measurable remote-speaker horizon observable (truncated at its
uniform `O(T)` deterministic cap so `limsup_lintegral_le_of_bounded` applies
directly even on arbitrary off-support draws). -/
def remoteHorizonObs [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights)
    (wM wD u C_cap C_lvl ℓ : ℝ) (M : ℕ) (r : Fin R)
    (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ)
    (J₀ J₁ J : ℕ) (cap : ℝ≥0∞) (d : Draw H R) : ℝ≥0∞ :=
  let K : Draw H R → ℕ := fun d' =>
    outSampleFromM m f d' r ((J : ℝ) * ℓ + f.roundTrip m.sender (m.host r))
  min (bufLevelSumSG m f c C_lvl S G r K d
        + fireCapSumSG m f ℓ C_cap M r wM wD S G J d
        + unreadyDeficitSG m f c wM wD u C_cap C_lvl ℓ M r S J₀ J₁ d)
      cap

theorem measurable_remoteHorizonObs [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights)
    (wM wD u C_cap C_lvl ℓ : ℝ) (M : ℕ) (r : Fin R)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k))
    (J₀ J₁ J : ℕ) (cap : ℝ≥0∞) :
    Measurable (remoteHorizonObs m f c wM wD u C_cap C_lvl ℓ M r S G J₀ J₁ J cap) :=
  (((measurable_bufLevelSumSG m f c C_lvl hSm hGm r (measurable_outSampleFromM f r measurable_const)).add
    (measurable_fireCapSumSG m f ℓ C_cap M r wM wD hSm hGm J)).add
    (measurable_unreadyDeficitSG m f c wM wD u C_cap C_lvl ℓ M r hSm J₀ J₁)).min measurable_const

/-- Measurable local-speaker receiver-xrun horizon observable for `n_blk` blocks. -/
def localHorizonObs (m : Told H R) (f : Member m) (wM_loc : ℝ) (r : Fin R)
    (n_blk : ℕ) (d : Draw H R) : ℝ≥0∞ :=
  ENNReal.ofReal wM_loc
    * ∑ b ∈ Finset.range n_blk, ∑ j ∈ Finset.range (m.devBlockSize (some (m.device r))),
        (rxSuffEvent m f r b j).indicator (fun _ => (1 : ℝ≥0∞)) d

theorem measurable_localHorizonObs (m : Told H R) (f : Member m) (wM_loc : ℝ) (r : Fin R)
    (n_blk : ℕ) : Measurable (localHorizonObs m f wM_loc r n_blk) :=
  measurable_const.mul (Finset.measurable_sum _ fun b _ =>
    Finset.measurable_sum _ fun j _ =>
      measurable_const.indicator (measurableSet_rxSuffEvent m f r b j))

/-- Extract measurable `(S, G)` and a single measurable null set `N` from
`Compared`, outside which every regular shaped draw matches `playsSG S G`,
satisfies `WithinStep u`, has tame outages on every sender link, and has
all host offsets in `[-f.offsetRange, f.offsetRange]`. -/
theorem exists_measurableSG_of_compared [Fintype H] [DecidableEq H]
    {m : Told H R} {f : Member m} {lookahead : ℕ+} {c : Weights} {u : ℝ}
    {Msg : Type} {τ : Solution H R Msg}
    (hτ : Compared m f lookahead c u Msg τ)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) :
    ∃ (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ) (N : Set (Draw H R)),
      (∀ r k, MeasurableSet (S r k)) ∧ (∀ r k, Measurable (G r k)) ∧ MeasurableSet N ∧
      (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (D : Ω → Draw H R),
        Prior m f P D → P (D ⁻¹' N) = 0) ∧
      ∀ (d : Draw H R) (hd : d.Regular f), d.Shaped f → d ∉ N →
        (∀ r k, τ.plays (drawWorld m f hex d hd) lookahead r k = playsSG S G d r k)
          ∧ τ.WithinStep (drawWorld m f hex d hd) lookahead u
          ∧ (∀ r : Fin R, Tame (d.outage m.sender (m.host r)))
          ∧ (∀ h : H, |d.offset h| ≤ f.offsetRange) := by
  classical
  obtain ⟨S, G, hSm, hGm, hSG_ae⟩ := hτ.playsMeasurable
  obtain ⟨_, N_cmp, _, hNcm, hNc0, _, hNcok⟩ := exists_measurableNull_of_compared hτ hex
  have hP := shapedPrior m f
  -- Extract a measurable null set on `Draw H R` for `plays = playsSG` across all `(r, k)`.
  have hpl_ae : ∀ᵐ x : ShapedDraw m f ∂(shapedMeasure m f),
      ∀ r k, τ.plays (drawWorld m f hex x.1 x.2.1) lookahead r k = playsSG S G x.1 r k := by
    rw [ae_all_iff]; intro r
    rw [ae_all_iff]; intro k
    have h1 := hSG_ae (ShapedDraw m f) (shapedMeasure m f) Subtype.val
      (fun x => drawWorld m f hex x.1 x.2.1) hP
      (fun x => drawWorld_builds m f hex x.1 x.2.1) r k
    exact h1.mono fun x hx => by
      cases hp : τ.plays (drawWorld m f hex x.1 x.2.1) lookahead r k with
      | none =>
        by_cases hS : x.1 ∈ S r k
        · have hsome := (hx (G r k x.1)).mpr ⟨hS, rfl⟩
          rw [hp] at hsome; exact absurd hsome (by simp)
        · simp [playsSG, hS]
      | some v =>
        obtain ⟨hS, hGv⟩ := (hx v).mp hp
        simp [playsSG, hS, hGv]
  rw [ae_iff] at hpl_ae
  obtain ⟨M₁, hsub₁, hM₁m, hM₁0⟩ := exists_measurable_superset_of_null hpl_ae
  rcases MeasurableSpace.measurableSet_comap.mp hM₁m with ⟨N₁, hN₁m, hN₁pre⟩
  -- Tame outages on all sender links.
  have htame_ae : ∀ᵐ x : ShapedDraw m f ∂(shapedMeasure m f),
      ∀ r : Fin R, Tame (x.1.outage m.sender (m.host r)) := by
    rw [ae_all_iff]; intro r
    exact hP.ae_outage_tame m.sender (m.host r)
  rw [ae_iff] at htame_ae
  obtain ⟨M₂, hsub₂, hM₂m, hM₂0⟩ := exists_measurable_superset_of_null htame_ae
  rcases MeasurableSpace.measurableSet_comap.mp hM₂m with ⟨N₂, hN₂m, hN₂pre⟩
  -- Host offsets in `[-f.offsetRange, f.offsetRange]`.
  let N₃ : Set (Draw H R) := {d | ¬ ∀ h : H, |d.offset h| ≤ f.offsetRange}
  have hN₃m : MeasurableSet N₃ := by
    have heq : N₃ = (⋂ h : H, {d : Draw H R | |d.offset h| ≤ f.offsetRange})ᶜ := by
      ext d; simp [N₃]
    rw [heq]
    exact (MeasurableSet.iInter fun h =>
      measurableSet_le ((measurable_pi_apply h).comp measurable_draw_offset).abs measurable_const).compl
  have hN₃0 : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (D : Ω → Draw H R),
      Prior m f P D → P (D ⁻¹' N₃) = 0 := by
    intro Ω _ P D hD
    have hae : ∀ᵐ ω ∂P, ∀ h : H, |(D ω).offset h| ≤ f.offsetRange := by
      rw [ae_all_iff]; intro h
      have hunif := hD.offset_law h
      have hmem : ∀ᵐ ω ∂P, (D ω).offset h ∈ Set.Icc (-f.offsetRange) f.offsetRange := by
        rw [ae_iff]
        have hpre : {ω | (D ω).offset h ∉ Set.Icc (-f.offsetRange) f.offsetRange}
            = (fun ω => (D ω).offset h) ⁻¹' (Set.Icc (-f.offsetRange) f.offsetRange)ᶜ := rfl
        rw [hpre, ← Measure.map_apply_of_aemeasurable hunif.aemeasurable measurableSet_Icc.compl,
          hunif.map_eq]
        exact ae_iff.mp (ProbabilityTheory.ae_cond_mem (μ := volume) measurableSet_Icc)
      exact hmem.mono fun ω hω => abs_le.mpr hω
    exact ae_iff.mp hae
  refine ⟨S, G, N_cmp ∪ N₁ ∪ N₂ ∪ N₃, hSm, hGm, ((hNcm.union hN₁m).union hN₂m).union hN₃m, ?_, ?_⟩
  · intro Ω _ P D hD
    have hmap := hD.map_draw_eq hP
    have h01 : P (D ⁻¹' N₁) = 0 := by
      rw [← Measure.map_apply_of_aemeasurable hD.aemeasurable hN₁m, hmap,
        Measure.map_apply_of_aemeasurable hP.aemeasurable hN₁m, hN₁pre]
      exact hM₁0
    have h02 : P (D ⁻¹' N₂) = 0 := by
      rw [← Measure.map_apply_of_aemeasurable hD.aemeasurable hN₂m, hmap,
        Measure.map_apply_of_aemeasurable hP.aemeasurable hN₂m, hN₂pre]
      exact hM₂0
    exact measure_union_null (measure_union_null (measure_union_null (hNc0 Ω P D hD) h01) h02)
      (hN₃0 Ω P D hD)
  · intro d hd hs hdN
    have hnc : d ∉ N_cmp := fun h => hdN (Or.inl (Or.inl (Or.inl h)))
    have hn1 : d ∉ N₁ := fun h => hdN (Or.inl (Or.inl (Or.inr h)))
    have hn2 : d ∉ N₂ := fun h => hdN (Or.inl (Or.inr h))
    have hn3 : d ∉ N₃ := fun h => hdN (Or.inr h)
    refine ⟨?_, (hNcok d hd hs hnc).2.1, ?_, not_not.mp hn3⟩
    · by_contra hnot
      have hmem : (⟨d, hd, hs⟩ : ShapedDraw m f) ∈ M₁ := hsub₁ hnot
      rw [← hN₁pre] at hmem; exact hn1 hmem
    · by_contra hnot
      have hmem : (⟨d, hd, hs⟩ : ShapedDraw m f) ∈ M₂ := hsub₂ hnot
      rw [← hN₂pre] at hmem; exact hn2 hmem

/-- **Deterministic-horizon remote-speaker lower bound:** for any remote speaker
`r`, any grid `(ℓ, M, C_cap, C_lvl)`, and any deterministic `(J₀, J₁, J, T)`
satisfying the grid packing conditions uniformly over `|offset| ≤ offsetRange`,
the Beta-averaged discrete floor over `Ico J₀ J₁` is bounded above by the
expectation of the uniformly bounded measurable observable `remoteHorizonObs`
plus the `O(ℓ)` grid-packing slack. -/
theorem remote_horizon_lower [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+) (c : Weights)
    {u wM wD C_cap C_lvl ℓ T : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hwM : 0 ≤ wM) (hwD : 0 ≤ wD)
    (hC : 0 ≤ C_lvl) (hCcap : 0 ≤ C_cap) (hℓ : 0 < ℓ)
    {M : ℕ} (hM : 1 ≤ M) {r : Fin R} (hr : m.host r ≠ m.sender)
    (hℓ_rtt : ℓ ≤ f.roundTrip m.sender (m.host r))
    (hframes : σ.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ} {N : Set (Draw H R)}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k))
    (hNm : MeasurableSet N) (hN0 : P (D ⁻¹' N) = 0)
    (hNok : ∀ (d : Draw H R) (hd : d.Regular f), d.Shaped f → d ∉ N →
      (∀ r' k, σ.plays (drawWorld m f hex d hd) lookahead r' k = playsSG S G d r' k)
        ∧ σ.WithinStep (drawWorld m f hex d hd) lookahead u
        ∧ (∀ r' : Fin R, Tame (d.outage m.sender (m.host r')))
        ∧ (∀ h : H, |d.offset h| ≤ f.offsetRange))
    {J₀ J₁ J : ℕ} (hJ₀J₁ : J₀ ≤ J₁) (hJ₁J : J₁ ≤ J)
    (hJ₀_lo : allStartMax m f hR + Real.exp m.clockTolerance / m.rate < (J₀ : ℝ) * ℓ)
    (hJ₁_J : (J₁ : ℝ) * ℓ + f.roundTrip m.sender (m.host r)
        + Real.exp m.clockTolerance / m.rate < (J : ℝ) * ℓ)
    (hJT : ((J + M : ℕ) : ℝ) * ℓ + f.roundTrip m.sender (m.host r)
        + Real.exp m.clockTolerance / m.rate < T) :
    let cap : ℝ≥0∞ := ENNReal.ofReal (C_lvl * (T + allStartMax m f hR)
      + (J : ℝ) * C_cap + ((J₁ - J₀ : ℕ) : ℝ) * ℓ * C_lvl)
    let K_ub : ℝ := 1 + m.rate * Real.exp m.clockTolerance
      * ((J : ℝ) * ℓ + f.roundTrip m.sender (m.host r) + allStartMax m f hR)
    ENNReal.ofReal (((J₁ - J₀ : ℕ) : ℝ) * ℓ)
        * remoteLevelFloorDisc m f c wM wD u C_cap C_lvl ℓ M r
      ≤ (∫⁻ ω, remoteHorizonObs m f c wM wD u C_cap C_lvl ℓ M r S G J₀ J₁ J cap (D ω) ∂P)
        + ENNReal.ofReal (5 * K_ub * ℓ * C_lvl) := by
  classical
  dsimp only
  have hprob := hD.prob
  have hm := hD.aemeasurable
  set s := m.sender
  set h := m.host r
  set Rtt := f.roundTrip s h
  set Δ₀ := Real.exp m.clockTolerance / m.rate
  set t0 := allStartMax m f hR
  set cap : ℝ≥0∞ := ENNReal.ofReal (C_lvl * (T + t0) + (J : ℝ) * C_cap
    + ((J₁ - J₀ : ℕ) : ℝ) * ℓ * C_lvl)
  set K_ub : ℝ := 1 + m.rate * Real.exp m.clockTolerance * ((J : ℝ) * ℓ + Rtt + t0)
  have ht0_nn : 0 ≤ t0 := allStartMax_nonneg m f hR
  have hΔ₀ : 0 < Δ₀ := div_pos (Real.exp_pos _) m.rate_pos
  have hT_pos : 0 < T := by
    have : 0 ≤ ((J + M : ℕ) : ℝ) * ℓ := mul_nonneg (Nat.cast_nonneg _) hℓ.le
    linarith [f.roundTrip_pos s h]
  have hKub_nn : 0 ≤ K_ub := by
    have : 0 ≤ (J : ℝ) * ℓ := mul_nonneg (Nat.cast_nonneg _) hℓ.le
    have : 0 ≤ Rtt := (f.roundTrip_pos s h).le
    have := m.rate_pos
    positivity
  -- 1. Lower bound the `P`-integral of the full `Ico J₀ J₁` telescoping LHS by
  -- `((J₁ - J₀) * ℓ) * remoteLevelFloorDisc` via split independence!
  let δOf : Draw H R → ℝ := fun d => d.split s h * Rtt
  have hδm : Measurable δOf :=
    ((measurable_pi_apply h).comp ((measurable_pi_apply s).comp measurable_draw_split)).mul measurable_const
  let lhsFull : Draw H R → ℝ≥0∞ := fun d =>
    (∑ j ∈ Finset.Ico J₀ J₁, ENNReal.ofReal ℓ * v1Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf d))
      + (∑ j ∈ Finset.Ico J₀ J₁,
          if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) then
            ENNReal.ofReal ℓ * (v2Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf d)
              - v1Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf d)) else 0)
      + (∑ j ∈ Finset.Ico J₀ J₁,
          if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ) then
            ENNReal.ofReal ℓ * (v3Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf d)
              - v2Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf d)) else 0)
  have hv1m := measurable_v1Disc m f c wM wD u C_cap C_lvl ℓ M r
  have hv2m := measurable_v2Disc m f c wM wD u C_cap C_lvl ℓ M r
  have hv3m := measurable_v3Disc m f c wM wD u C_cap C_lvl ℓ M r
  have hlhs_ge : ENNReal.ofReal (((J₁ - J₀ : ℕ) : ℝ) * ℓ)
        * remoteLevelFloorDisc m f c wM wD u C_cap C_lvl ℓ M r
      ≤ ∫⁻ ω, lhsFull (D ω) ∂P := by
    have h1j : ∀ j : ℕ, AEMeasurable (fun ω =>
        ENNReal.ofReal ℓ * v1Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf (D ω))) P := fun j =>
      (measurable_const.mul (hv1m.comp hδm)).comp_aemeasurable hm
    have h2j : ∀ j : ℕ, AEMeasurable (fun ω =>
        if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) then
          ENNReal.ofReal ℓ * (v2Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf (D ω))
            - v1Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf (D ω))) else 0) P := fun j => by
      have hm_d : Measurable fun d : Draw H R =>
          if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) then
            ENNReal.ofReal ℓ * (v2Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf d)
              - v1Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf d)) else 0 :=
        Measurable.ite (measurableSet_hostClearSet m f r ((j : ℝ) * ℓ))
          (measurable_const.mul ((hv2m.comp hδm).sub (hv1m.comp hδm))) measurable_const
      exact hm_d.comp_aemeasurable hm
    have h3j : ∀ j : ℕ, AEMeasurable (fun ω =>
        if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ) then
          ENNReal.ofReal ℓ * (v3Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf (D ω))
            - v2Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf (D ω))) else 0) P := fun j => by
      have hm_d : Measurable fun d : Draw H R =>
          if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ) then
            ENNReal.ofReal ℓ * (v3Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf d)
              - v2Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf d)) else 0 :=
        Measurable.ite ((measurableSet_hostClearSet m f r ((j : ℝ) * ℓ)).inter
            (measurableSet_linkIdleSet m r ((j : ℝ) * ℓ)))
          (measurable_const.mul ((hv3m.comp hδm).sub (hv2m.comp hδm))) measurable_const
      exact hm_d.comp_aemeasurable hm
    have hT1m : AEMeasurable (fun ω =>
        ∑ j ∈ Finset.Ico J₀ J₁, ENNReal.ofReal ℓ * v1Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf (D ω))) P :=
      Finset.aemeasurable_fun_sum _ fun j _ => h1j j
    have hT2m : AEMeasurable (fun ω =>
        ∑ j ∈ Finset.Ico J₀ J₁,
          if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) then
            ENNReal.ofReal ℓ * (v2Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf (D ω))
              - v1Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf (D ω))) else 0) P :=
      Finset.aemeasurable_fun_sum _ fun j _ => h2j j
    have hT12m : AEMeasurable (fun ω =>
        (∑ j ∈ Finset.Ico J₀ J₁, ENNReal.ofReal ℓ * v1Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf (D ω)))
        + (∑ j ∈ Finset.Ico J₀ J₁,
            if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) then
              ENNReal.ofReal ℓ * (v2Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf (D ω))
                - v1Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf (D ω))) else 0)) P :=
      hT1m.add hT2m
    dsimp only [lhsFull]
    rw [lintegral_add_left' hT12m, lintegral_add_left' hT1m,
      lintegral_finsetSum' _ fun j _ => h1j j,
      lintegral_finsetSum' _ fun j _ => h2j j,
      lintegral_finsetSum' _ fun j _ => h3j j]
    -- Evaluate / lower bound each cell `j ∈ Ico J₀ J₁`!
    have hlaw_s := (hD.split_law s h hr.symm).map_eq
    have hSm_sp : AEMeasurable (fun ω => (D ω).split s h) P :=
      ((measurable_pi_apply h).comp ((measurable_pi_apply s).comp measurable_draw_split)).comp_aemeasurable hm
    have hc1 : ∀ j ∈ Finset.Ico J₀ J₁,
        ENNReal.ofReal ℓ * ∫⁻ x, v1Disc m f c wM wD u C_cap C_lvl ℓ M r (x * Rtt)
            ∂(betaMeasure (m.pairShape s h) (m.pairShape s h))
          ≤ ∫⁻ ω, ENNReal.ofReal ℓ * v1Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf (D ω)) ∂P := fun j _ => by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have heq : ∫⁻ ω, v1Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf (D ω)) ∂P
          = ∫⁻ x, v1Disc m f c wM wD u C_cap C_lvl ℓ M r (x * Rtt)
              ∂(betaMeasure (m.pairShape s h) (m.pairShape s h)) := by
        have h1m : Measurable fun x : ℝ => v1Disc m f c wM wD u C_cap C_lvl ℓ M r (x * Rtt) :=
          hv1m.comp (measurable_id.mul measurable_const)
        rw [← hlaw_s, lintegral_map' h1m.aemeasurable hSm_sp]
      rw [heq]
    have hc2 : ∀ j ∈ Finset.Ico J₀ J₁,
        ENNReal.ofReal ℓ * (ENNReal.ofReal (hostClearProb m f r)
          * ∫⁻ x, (v2Disc m f c wM wD u C_cap C_lvl ℓ M r (x * Rtt)
              - v1Disc m f c wM wD u C_cap C_lvl ℓ M r (x * Rtt))
              ∂(betaMeasure (m.pairShape s h) (m.pairShape s h)))
          ≤ ∫⁻ ω, (if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) then
              ENNReal.ofReal ℓ * (v2Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf (D ω))
                - v1Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf (D ω))) else 0) ∂P := fun j _ => by
      have hind : (fun ω => if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) then
            ENNReal.ofReal ℓ * (v2Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf (D ω))
              - v1Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf (D ω))) else 0)
          = (D ⁻¹' hostClearSet m f r ((j : ℝ) * ℓ)).indicator
              (fun ω => ENNReal.ofReal ℓ * (v2Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf (D ω))
                - v1Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf (D ω)))) :=
        funext fun ω => by by_cases hc : D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) <;> simp [hc]
      rw [hind, lintegral_indicator₀ (hm.nullMeasurable (measurableSet_hostClearSet m f r ((j : ℝ) * ℓ))),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right
        (hD.lintegral_hostClear_mul_split hr (mul_nonneg (Nat.cast_nonneg j) hℓ.le) (hv2m.sub hv1m)) _
    have hc3 : ∀ j ∈ Finset.Ico J₀ J₁,
        ENNReal.ofReal ℓ * (ENNReal.ofReal (hostClearProb m f r * linkIdleProb m f r)
          * ∫⁻ x, (v3Disc m f c wM wD u C_cap C_lvl ℓ M r (x * Rtt)
              - v2Disc m f c wM wD u C_cap C_lvl ℓ M r (x * Rtt))
              ∂(betaMeasure (m.pairShape s h) (m.pairShape s h)))
          ≤ ∫⁻ ω, (if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ) then
              ENNReal.ofReal ℓ * (v3Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf (D ω))
                - v2Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf (D ω))) else 0) ∂P := fun j _ => by
      have hind : (fun ω => if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ) then
            ENNReal.ofReal ℓ * (v3Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf (D ω))
              - v2Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf (D ω))) else 0)
          = (D ⁻¹' (hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ))).indicator
              (fun ω => ENNReal.ofReal ℓ * (v3Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf (D ω))
                - v2Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf (D ω)))) :=
        funext fun ω => by
          by_cases hc : D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)
          · rw [ite_eq_left hc, Set.indicator_of_mem (Set.mem_preimage.mpr hc)]
          · rw [ite_eq_right hc, Set.indicator_of_notMem (Set.mem_preimage.not.mpr hc)]
      rw [hind, lintegral_indicator₀ (hm.nullMeasurable
          ((measurableSet_hostClearSet m f r ((j : ℝ) * ℓ)).inter (measurableSet_linkIdleSet m r ((j : ℝ) * ℓ)))),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right
        (hD.lintegral_hostClear_inter_linkIdle_mul_split hr (mul_nonneg (Nat.cast_nonneg j) hℓ.le)
          (hv3m.sub hv2m)) _
    have hsum_comb : ENNReal.ofReal (((J₁ - J₀ : ℕ) : ℝ) * ℓ)
          * remoteLevelFloorDisc m f c wM wD u C_cap C_lvl ℓ M r
        = (∑ _ ∈ Finset.Ico J₀ J₁, ENNReal.ofReal ℓ
            * ∫⁻ x, v1Disc m f c wM wD u C_cap C_lvl ℓ M r (x * Rtt)
                ∂(betaMeasure (m.pairShape s h) (m.pairShape s h)))
          + (∑ _ ∈ Finset.Ico J₀ J₁, ENNReal.ofReal ℓ
            * (ENNReal.ofReal (hostClearProb m f r)
              * ∫⁻ x, (v2Disc m f c wM wD u C_cap C_lvl ℓ M r (x * Rtt)
                  - v1Disc m f c wM wD u C_cap C_lvl ℓ M r (x * Rtt))
                  ∂(betaMeasure (m.pairShape s h) (m.pairShape s h))))
          + (∑ _ ∈ Finset.Ico J₀ J₁, ENNReal.ofReal ℓ
            * (ENNReal.ofReal (hostClearProb m f r * linkIdleProb m f r)
              * ∫⁻ x, (v3Disc m f c wM wD u C_cap C_lvl ℓ M r (x * Rtt)
                  - v2Disc m f c wM wD u C_cap C_lvl ℓ M r (x * Rtt))
                  ∂(betaMeasure (m.pairShape s h) (m.pairShape s h)))) := by
      rw [Finset.sum_const, Finset.sum_const, Finset.sum_const, Nat.card_Ico,
        nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
      have hfl : remoteLevelFloorDisc m f c wM wD u C_cap C_lvl ℓ M r
          = (∫⁻ x, v1Disc m f c wM wD u C_cap C_lvl ℓ M r (x * Rtt)
                ∂(betaMeasure (m.pairShape s h) (m.pairShape s h)))
            + ENNReal.ofReal (hostClearProb m f r)
              * (∫⁻ x, (v2Disc m f c wM wD u C_cap C_lvl ℓ M r (x * Rtt)
                  - v1Disc m f c wM wD u C_cap C_lvl ℓ M r (x * Rtt))
                  ∂(betaMeasure (m.pairShape s h) (m.pairShape s h)))
            + ENNReal.ofReal (hostClearProb m f r * linkIdleProb m f r)
              * (∫⁻ x, (v3Disc m f c wM wD u C_cap C_lvl ℓ M r (x * Rtt)
                  - v2Disc m f c wM wD u C_cap C_lvl ℓ M r (x * Rtt))
                  ∂(betaMeasure (m.pairShape s h) (m.pairShape s h))) := by
        unfold remoteLevelFloorDisc; rw [ite_eq_right hr]; dsimp only
        have hm1 : Measurable fun x : ℝ => v1Disc m f c wM wD u C_cap C_lvl ℓ M r (x * Rtt) :=
          hv1m.comp (measurable_id.mul measurable_const)
        have hm2 : Measurable fun x : ℝ =>
            ENNReal.ofReal (hostClearProb m f r)
              * (v2Disc m f c wM wD u C_cap C_lvl ℓ M r (x * Rtt)
                - v1Disc m f c wM wD u C_cap C_lvl ℓ M r (x * Rtt)) :=
          measurable_const.mul ((hv2m.comp (measurable_id.mul measurable_const)).sub hm1)
        have hm12 : Measurable fun x : ℝ =>
            v1Disc m f c wM wD u C_cap C_lvl ℓ M r (x * Rtt)
              + ENNReal.ofReal (hostClearProb m f r)
                * (v2Disc m f c wM wD u C_cap C_lvl ℓ M r (x * Rtt)
                  - v1Disc m f c wM wD u C_cap C_lvl ℓ M r (x * Rtt)) :=
          hm1.add hm2
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_add_left hm1, ← lintegral_add_left hm12]
        refine lintegral_congr fun x => ?_
        exact convex_comb_eq_telescoping (hostClearProb_pos m f r).le (hostClearProb_le_one m f r)
          (linkIdleProb_pos m f r).le (linkIdleProb_le_one m f r)
          (v1Disc_le_v2Disc _ _ _ _ _ _ _ _ _ _ _ _) (v2Disc_le_v3Disc _ _ _ _ _ _ _ _ _ _ _ _)
      rw [hfl, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      ring
    rw [hsum_comb]
    exact add_le_add (add_le_add (Finset.sum_le_sum hc1) (Finset.sum_le_sum hc2)) (Finset.sum_le_sum hc3)
  -- 2. Pointwise a.s. split `lhsFull d ≤ LHS_ready d + unreadyDeficitSG d`, then apply
  -- `sum_cells_packed_le`!
  let K : Draw H R → ℕ := fun d => outSampleFromM m f d r ((J : ℝ) * ℓ + Rtt)
  let curvesSum : Draw H R → ℝ≥0∞ := fun d =>
    (∑ j ∈ Finset.range J,
        if d ∈ readyHostSet S m f ℓ r j then
          ENNReal.ofReal ℓ * hostCurveDisc m f wM wD u C_cap ℓ M r (bufHostAt G m f ℓ r j d) else 0)
      + (∑ j ∈ Finset.range J,
        if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ readyLinkSet S m f ℓ r j then
          ENNReal.ofReal ℓ * linkSlowCurveDisc m f wM wD u C_cap ℓ M r (bufLinkAt G m f ℓ r j d) else 0)
      + (∑ j ∈ Finset.range J,
        if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)
            ∩ readyLinkSet S m f ℓ r j then
          ENNReal.ofReal ℓ * jitterCurveDisc m f wM wD u C_cap ℓ M r (bufLinkAt G m f ℓ r j d) else 0)
  have hcurves_m : Measurable curvesSum := by
    have hH_m := (hostCurveDisc_antitone m f hwM hwD hu1 C_cap ℓ M r).measurable
    have hL_m := (linkSlowCurveDisc_antitone m f hwM hwD hu1 C_cap ℓ M r).measurable
    have hJ_m := (jitterCurveDisc_antitone m f hwM hwD hu1 C_cap ℓ M r).measurable
    unfold curvesSum
    refine ((Finset.measurable_sum (Finset.range J) fun j _ =>
        Measurable.ite (measurableSet_readyHostSet hSm m f ℓ r j)
          (measurable_const.mul (hH_m.comp (measurable_bufHostAt hGm m f ℓ r j))) measurable_const).add
      (Finset.measurable_sum (Finset.range J) fun j _ =>
        Measurable.ite ((measurableSet_hostClearSet m f r ((j : ℝ) * ℓ)).inter
            (measurableSet_readyLinkSet hSm m f ℓ r j))
          (measurable_const.mul (hL_m.comp (measurable_bufLinkAt hGm m f ℓ r j))) measurable_const)).add
      (Finset.measurable_sum (Finset.range J) fun j _ =>
        Measurable.ite (((measurableSet_hostClearSet m f r ((j : ℝ) * ℓ)).inter
            (measurableSet_linkIdleSet m r ((j : ℝ) * ℓ))).inter
            (measurableSet_readyLinkSet hSm m f ℓ r j))
          (measurable_const.mul (hJ_m.comp (measurable_bufLinkAt hGm m f ℓ r j))) measurable_const)
  have hN_ae : ∀ᵐ ω ∂P, D ω ∉ N := by
    rw [ae_iff]
    have hset : {ω | ¬ D ω ∉ N} = D ⁻¹' N := by ext ω; simp
    rw [hset]; exact hN0
  have hae_pack : ∀ᵐ ω ∂P,
      lhsFull (D ω)
        ≤ bufLevelSumSG m f c C_lvl S G r K (D ω)
          + curvesSum (D ω)
          + unreadyDeficitSG m f c wM wD u C_cap C_lvl ℓ M r S J₀ J₁ (D ω)
          + ENNReal.ofReal (5 * K_ub * ℓ * C_lvl) := by
    filter_upwards [hD.ae_regular, hN_ae] with ω hd hNotN
    have hs := hD.shaped ω
    have hoff := (hNok (D ω) hd hs hNotN).2.2.2
    have hcap_le : (D ω).captureAt f (m.devBlockSize none - 1) ≤ t0 :=
      (hd.captureAt_block0_le (hoff m.sender)).trans ((le_max_left _ _).trans (le_max_left _ _))
    have hout_abs : |(D ω).outAt f r 0| ≤ t0 :=
      (hd.abs_outAt_zero_le_speakerStartMax r (hoff (m.host r))).trans
        ((Finset.le_sup' (speakerStartMax m f) (Finset.mem_univ r)).trans
          ((le_max_right _ _).trans (le_max_left _ _)))
    have hout_le : (D ω).outAt f r 0 ≤ t0 := (le_abs_self _).trans hout_abs
    have hJ₀_cap : (D ω).captureAt f (m.devBlockSize none - 1) + Δ₀ < (J₀ : ℝ) * ℓ := by linarith
    have hJ₀_out : (D ω).outAt f r 0 + Δ₀ < (J₀ : ℝ) * ℓ := by linarith
    have hJ₀_pos : Δ₀ < (J₀ : ℝ) * ℓ := by linarith
    have hJ_K : (J : ℝ) * ℓ + Rtt ≤ (D ω).outAt f r (K (D ω)) :=
      le_outAt_outSampleFromM hd r ((J : ℝ) * ℓ + Rtt)
    have hpack := sum_cells_packed_le (S := S) (G := G) (wM := wM) (wD := wD) (C_cap := C_cap)
      hd c hC hℓ hu0 hu1 (M := M) hJ₀J₁ hJ₁J hJ₀_cap hJ₀_out hJ₀_pos hJ₁_J hJ_K
    dsimp only at hpack
    -- Bound `(K (D ω) : ℝ) ≤ K_ub`.
    have hK_le : (K (D ω) : ℝ) ≤ K_ub := by
      have hout0_lt : (D ω).outAt f r 0 < (J : ℝ) * ℓ + Rtt := by
        have hJ₀J : (J₀ : ℝ) * ℓ ≤ (J : ℝ) * ℓ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hJ₀J₁.trans hJ₁J) hℓ.le
        linarith [f.roundTrip_pos s h]
      have hkb := outSampleFromM_bounds hd r hout0_lt
      have h1 : 1 ≤ K (D ω) := hkb.1
      have hlt : (D ω).outAt f r (K (D ω) - 1) < (J : ℝ) * ℓ + Rtt := hkb.2.1
      have hlb := (hd.outAt_bounds r (K (D ω) - 1)).1
      have hlo_out : -t0 ≤ (D ω).outAt f r 0 := (abs_le.mp hout_abs).1
      have hkm1 : ((K (D ω) - 1 : ℕ) : ℝ)
          ≤ m.rate * Real.exp m.clockTolerance * ((J : ℝ) * ℓ + Rtt + t0) := by
        have hpos : 0 < m.rate * Real.exp m.clockTolerance := mul_pos m.rate_pos (Real.exp_pos _)
        have hdiv : ((K (D ω) - 1 : ℕ) : ℝ) / (m.rate * Real.exp m.clockTolerance)
            ≤ (J : ℝ) * ℓ + Rtt + t0 := by linarith
        rwa [div_le_iff₀ hpos, mul_comm] at hdiv
      have hcast : ((K (D ω) - 1 : ℕ) : ℝ) = (K (D ω) : ℝ) - 1 := by
        rw [Nat.cast_sub h1, Nat.cast_one]
      dsimp only [K_ub]; linarith
    -- Split `lhsFull (D ω) ≤ LHS_ready + unreadyDeficitSG (D ω)`!
    have hsplit : lhsFull (D ω)
        ≤ (∑ j ∈ Finset.Ico J₀ J₁, if D ω ∈ readyHostSet S m f ℓ r j then
              ENNReal.ofReal ℓ * v1Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf (D ω)) else 0)
          + (∑ j ∈ Finset.Ico J₀ J₁,
              if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ readyLinkSet S m f ℓ r j then
                ENNReal.ofReal ℓ * (v2Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf (D ω))
                  - v1Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf (D ω))) else 0)
          + (∑ j ∈ Finset.Ico J₀ J₁,
              if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)
                  ∩ readyLinkSet S m f ℓ r j then
                ENNReal.ofReal ℓ * (v3Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf (D ω))
                  - v2Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf (D ω))) else 0)
          + unreadyDeficitSG m f c wM wD u C_cap C_lvl ℓ M r S J₀ J₁ (D ω) := by
      dsimp only [lhsFull, unreadyDeficitSG]
      have h1 : (∑ j ∈ Finset.Ico J₀ J₁,
            ENNReal.ofReal ℓ * v1Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf (D ω)))
          = (∑ j ∈ Finset.Ico J₀ J₁, if D ω ∈ readyHostSet S m f ℓ r j then
              ENNReal.ofReal ℓ * v1Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf (D ω)) else 0)
            + (∑ j ∈ Finset.Ico J₀ J₁, if D ω ∉ readyHostSet S m f ℓ r j then
              ENNReal.ofReal ℓ * v1Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf (D ω)) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by by_cases hmem : D ω ∈ readyHostSet S m f ℓ r j <;> simp [hmem]
      have h2 : (∑ j ∈ Finset.Ico J₀ J₁,
            if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) then
              ENNReal.ofReal ℓ * (v2Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf (D ω))
                - v1Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf (D ω))) else 0)
          = (∑ j ∈ Finset.Ico J₀ J₁,
              if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ readyLinkSet S m f ℓ r j then
                ENNReal.ofReal ℓ * (v2Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf (D ω))
                  - v1Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf (D ω))) else 0)
            + (∑ j ∈ Finset.Ico J₀ J₁,
              if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∧ D ω ∉ readyLinkSet S m f ℓ r j then
                ENNReal.ofReal ℓ * (v2Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf (D ω))
                  - v1Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf (D ω))) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by
          by_cases h1' : D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) <;>
          by_cases h2' : D ω ∈ readyLinkSet S m f ℓ r j <;> simp [h1', h2']
      have h3 : (∑ j ∈ Finset.Ico J₀ J₁,
            if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ) then
              ENNReal.ofReal ℓ * (v3Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf (D ω))
                - v2Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf (D ω))) else 0)
          = (∑ j ∈ Finset.Ico J₀ J₁,
              if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)
                  ∩ readyLinkSet S m f ℓ r j then
                ENNReal.ofReal ℓ * (v3Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf (D ω))
                  - v2Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf (D ω))) else 0)
            + (∑ j ∈ Finset.Ico J₀ J₁,
              if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)
                  ∧ D ω ∉ readyLinkSet S m f ℓ r j then
                ENNReal.ofReal ℓ * (v3Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf (D ω))
                  - v2Disc m f c wM wD u C_cap C_lvl ℓ M r (δOf (D ω))) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by
          by_cases h1' : D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ) <;>
          by_cases h2' : D ω ∈ readyLinkSet S m f ℓ r j <;> simp [h1', h2']
      rw [h1, h2, h3]; exact le_of_eq (by ac_rfl)
    refine hsplit.trans ?_
    rw [bufLevelSumSG_eq_finset hd c C_lvl S G r K]
    have hK_enn : ENNReal.ofReal (5 * (K (D ω) : ℝ) * ℓ * C_lvl)
        ≤ ENNReal.ofReal (5 * K_ub * ℓ * C_lvl) :=
      ENNReal.ofReal_le_ofReal (by
        have : 0 ≤ ℓ * C_lvl := mul_nonneg hℓ.le hC
        nlinarith)
    have hpack' : _ ≤ (∑ k ∈ Finset.range (K (D ω)),
          if D ω ∈ S r k then
            ENNReal.ofReal (((D ω).outAt f r (k + 1) - (D ω).outAt f r k)
              * min (levelPenalty c m.targetLatency (δOf (D ω)) (bufAtM m f (D ω) r k (G r k (D ω)))) C_lvl)
          else 0) + curvesSum (D ω) + ENNReal.ofReal (5 * K_ub * ℓ * C_lvl) :=
      hpack.trans (by
        dsimp only [curvesSum, δOf, s, h, Rtt]
        calc _ ≤ _ := add_le_add le_rfl hK_enn
          _ = _ := by ac_rfl)
    calc _ ≤ ((∑ k ∈ Finset.range (K (D ω)),
              if D ω ∈ S r k then
                ENNReal.ofReal (((D ω).outAt f r (k + 1) - (D ω).outAt f r k)
                  * min (levelPenalty c m.targetLatency (δOf (D ω)) (bufAtM m f (D ω) r k (G r k (D ω)))) C_lvl)
              else 0) + curvesSum (D ω) + ENNReal.ofReal (5 * K_ub * ℓ * C_lvl))
            + unreadyDeficitSG m f c wM wD u C_cap C_lvl ℓ M r S J₀ J₁ (D ω) :=
          add_le_add hpack' le_rfl
      _ = _ := by ac_rfl
  -- 3. Bound `∫⁻ ω, curvesSum (D ω) ∂P ≤ ∫⁻ ω, fireCapSumSG ... J (D ω) ∂P` via `cell_spliced_all_lower`!
  have hcurves_le : ∫⁻ ω, curvesSum (D ω) ∂P
      ≤ ∫⁻ ω, fireCapSumSG m f ℓ C_cap M r wM wD S G J (D ω) ∂P := by
    have hH_m := (hostCurveDisc_antitone m f hwM hwD hu1 C_cap ℓ M r).measurable
    have hL_m := (linkSlowCurveDisc_antitone m f hwM hwD hu1 C_cap ℓ M r).measurable
    have hJ_m := (jitterCurveDisc_antitone m f hwM hwD hu1 C_cap ℓ M r).measurable
    have hS1j : ∀ j : ℕ, AEMeasurable (fun ω =>
        if D ω ∈ readyHostSet S m f ℓ r j then
          ENNReal.ofReal ℓ * hostCurveDisc m f wM wD u C_cap ℓ M r (bufHostAt G m f ℓ r j (D ω)) else 0) P := fun j => by
      have hm_d : Measurable fun d : Draw H R =>
          if d ∈ readyHostSet S m f ℓ r j then
            ENNReal.ofReal ℓ * hostCurveDisc m f wM wD u C_cap ℓ M r (bufHostAt G m f ℓ r j d) else 0 :=
        Measurable.ite (measurableSet_readyHostSet hSm m f ℓ r j)
          (measurable_const.mul (hH_m.comp (measurable_bufHostAt hGm m f ℓ r j))) measurable_const
      exact hm_d.comp_aemeasurable hm
    have hS2j : ∀ j : ℕ, AEMeasurable (fun ω =>
        if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ readyLinkSet S m f ℓ r j then
          ENNReal.ofReal ℓ * linkSlowCurveDisc m f wM wD u C_cap ℓ M r (bufLinkAt G m f ℓ r j (D ω)) else 0) P := fun j => by
      have hm_d : Measurable fun d : Draw H R =>
          if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ readyLinkSet S m f ℓ r j then
            ENNReal.ofReal ℓ * linkSlowCurveDisc m f wM wD u C_cap ℓ M r (bufLinkAt G m f ℓ r j d) else 0 :=
        Measurable.ite ((measurableSet_hostClearSet m f r ((j : ℝ) * ℓ)).inter
            (measurableSet_readyLinkSet hSm m f ℓ r j))
          (measurable_const.mul (hL_m.comp (measurable_bufLinkAt hGm m f ℓ r j))) measurable_const
      exact hm_d.comp_aemeasurable hm
    have hS3j : ∀ j : ℕ, AEMeasurable (fun ω =>
        if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)
            ∩ readyLinkSet S m f ℓ r j then
          ENNReal.ofReal ℓ * jitterCurveDisc m f wM wD u C_cap ℓ M r (bufLinkAt G m f ℓ r j (D ω)) else 0) P := fun j => by
      have hm_d : Measurable fun d : Draw H R =>
          if d ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)
              ∩ readyLinkSet S m f ℓ r j then
            ENNReal.ofReal ℓ * jitterCurveDisc m f wM wD u C_cap ℓ M r (bufLinkAt G m f ℓ r j d) else 0 :=
        Measurable.ite (((measurableSet_hostClearSet m f r ((j : ℝ) * ℓ)).inter
            (measurableSet_linkIdleSet m r ((j : ℝ) * ℓ))).inter
            (measurableSet_readyLinkSet hSm m f ℓ r j))
          (measurable_const.mul (hJ_m.comp (measurable_bufLinkAt hGm m f ℓ r j))) measurable_const
      exact hm_d.comp_aemeasurable hm
    have hFj : ∀ j : ℕ, AEMeasurable (fun ω =>
        min (ENNReal.ofReal C_cap) (fireWindowCostSG m f ℓ M r wM wD S G (D ω) j)) P := fun j =>
      (measurable_const.min (measurable_fireWindowCostSG m f ℓ M r wM wD hSm hGm j)).comp_aemeasurable hm
    have hS1m : AEMeasurable (fun ω => ∑ j ∈ Finset.range J,
        if D ω ∈ readyHostSet S m f ℓ r j then
          ENNReal.ofReal ℓ * hostCurveDisc m f wM wD u C_cap ℓ M r (bufHostAt G m f ℓ r j (D ω)) else 0) P :=
      Finset.aemeasurable_fun_sum _ fun j _ => hS1j j
    have hS2m : AEMeasurable (fun ω => ∑ j ∈ Finset.range J,
        if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ readyLinkSet S m f ℓ r j then
          ENNReal.ofReal ℓ * linkSlowCurveDisc m f wM wD u C_cap ℓ M r (bufLinkAt G m f ℓ r j (D ω)) else 0) P :=
      Finset.aemeasurable_fun_sum _ fun j _ => hS2j j
    have hS12m : AEMeasurable (fun ω =>
        (∑ j ∈ Finset.range J,
          if D ω ∈ readyHostSet S m f ℓ r j then
            ENNReal.ofReal ℓ * hostCurveDisc m f wM wD u C_cap ℓ M r (bufHostAt G m f ℓ r j (D ω)) else 0)
        + (∑ j ∈ Finset.range J,
          if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ readyLinkSet S m f ℓ r j then
            ENNReal.ofReal ℓ * linkSlowCurveDisc m f wM wD u C_cap ℓ M r (bufLinkAt G m f ℓ r j (D ω)) else 0)) P :=
      hS1m.add hS2m
    dsimp only [curvesSum, fireCapSumSG]
    rw [lintegral_add_left' hS12m, lintegral_add_left' hS1m,
      lintegral_finsetSum' _ fun j _ => hS1j j,
      lintegral_finsetSum' _ fun j _ => hS2j j,
      lintegral_finsetSum' _ fun j _ => hS3j j,
      lintegral_finsetSum' _ fun j _ => hFj j,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hi1 : (∫⁻ ω, (if D ω ∈ readyHostSet S m f ℓ r j then
          ENNReal.ofReal ℓ * hostCurveDisc m f wM wD u C_cap ℓ M r (bufHostAt G m f ℓ r j (D ω)) else 0) ∂P)
        = ∫⁻ ω in D ⁻¹' readyHostSet S m f ℓ r j,
          ENNReal.ofReal ℓ * hostCurveDisc m f wM wD u C_cap ℓ M r (bufHostAt G m f ℓ r j (D ω)) ∂P := by
      rw [← lintegral_indicator₀ (hm.nullMeasurable (measurableSet_readyHostSet hSm m f ℓ r j))]
      exact lintegral_congr fun ω => by by_cases hc : D ω ∈ readyHostSet S m f ℓ r j <;> simp [hc]
    have hi2 : (∫⁻ ω, (if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ readyLinkSet S m f ℓ r j then
          ENNReal.ofReal ℓ * linkSlowCurveDisc m f wM wD u C_cap ℓ M r (bufLinkAt G m f ℓ r j (D ω)) else 0) ∂P)
        = ∫⁻ ω in D ⁻¹' (hostClearSet m f r ((j : ℝ) * ℓ) ∩ readyLinkSet S m f ℓ r j),
          ENNReal.ofReal ℓ * linkSlowCurveDisc m f wM wD u C_cap ℓ M r (bufLinkAt G m f ℓ r j (D ω)) ∂P := by
      rw [← lintegral_indicator₀ (hm.nullMeasurable
        ((measurableSet_hostClearSet m f r ((j : ℝ) * ℓ)).inter (measurableSet_readyLinkSet hSm m f ℓ r j)))]
      exact lintegral_congr fun ω => by
        by_cases hc : D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ readyLinkSet S m f ℓ r j
        · rw [ite_eq_left hc, Set.indicator_of_mem (Set.mem_preimage.mpr hc)]
        · rw [ite_eq_right hc, Set.indicator_of_notMem (Set.mem_preimage.not.mpr hc)]
    have hi3 : (∫⁻ ω, (if D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)
            ∩ readyLinkSet S m f ℓ r j then
          ENNReal.ofReal ℓ * jitterCurveDisc m f wM wD u C_cap ℓ M r (bufLinkAt G m f ℓ r j (D ω)) else 0) ∂P)
        = ∫⁻ ω in D ⁻¹' (hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)
            ∩ readyLinkSet S m f ℓ r j),
          ENNReal.ofReal ℓ * jitterCurveDisc m f wM wD u C_cap ℓ M r (bufLinkAt G m f ℓ r j (D ω)) ∂P := by
      rw [← lintegral_indicator₀ (hm.nullMeasurable
        (((measurableSet_hostClearSet m f r ((j : ℝ) * ℓ)).inter (measurableSet_linkIdleSet m r ((j : ℝ) * ℓ))).inter
          (measurableSet_readyLinkSet hSm m f ℓ r j)))]
      exact lintegral_congr fun ω => by
        by_cases hc : D ω ∈ hostClearSet m f r ((j : ℝ) * ℓ) ∩ linkIdleSet m r ((j : ℝ) * ℓ)
          ∩ readyLinkSet S m f ℓ r j
        · rw [ite_eq_left hc, Set.indicator_of_mem (Set.mem_preimage.mpr hc)]
        · rw [ite_eq_right hc, Set.indicator_of_notMem (Set.mem_preimage.not.mpr hc)]
    rw [hi1, hi2, hi3]
    exact cell_spliced_all_lower (C_cap := C_cap) hex hD σ lookahead hu0 hu1 hwM hwD hM hr hℓ hℓ_rtt j
      hframes hSm hGm hNm hN0 fun d hd hs hN => ⟨(hNok d hd hs hN).1, (hNok d hd hs hN).2.1⟩
  -- 4. Reassemble into `remoteHorizonObs` (which matches the uncapped sum a.s.!).
  have hbuf_m : AEMeasurable (fun ω => bufLevelSumSG m f c C_lvl S G r K (D ω)) P :=
    (measurable_bufLevelSumSG m f c C_lvl hSm hGm r (measurable_outSampleFromM f r measurable_const)).comp_aemeasurable hm
  have hfc_m : AEMeasurable (fun ω => fireCapSumSG m f ℓ C_cap M r wM wD S G J (D ω)) P :=
    (measurable_fireCapSumSG m f ℓ C_cap M r wM wD hSm hGm J).comp_aemeasurable hm
  have hunr_m : AEMeasurable (fun ω => unreadyDeficitSG m f c wM wD u C_cap C_lvl ℓ M r S J₀ J₁ (D ω)) P :=
    (measurable_unreadyDeficitSG m f c wM wD u C_cap C_lvl ℓ M r hSm J₀ J₁).comp_aemeasurable hm
  have hae_cap : ∀ᵐ ω ∂P,
      bufLevelSumSG m f c C_lvl S G r K (D ω)
        + fireCapSumSG m f ℓ C_cap M r wM wD S G J (D ω)
        + unreadyDeficitSG m f c wM wD u C_cap C_lvl ℓ M r S J₀ J₁ (D ω)
        ≤ remoteHorizonObs m f c wM wD u C_cap C_lvl ℓ M r S G J₀ J₁ J cap (D ω) := by
    filter_upwards [hD.ae_regular, hN_ae] with ω hd hNotN
    have hs := hD.shaped ω
    have hoff := (hNok (D ω) hd hs hNotN).2.2.2
    have hout_abs : |(D ω).outAt f r 0| ≤ t0 :=
      (hd.abs_outAt_zero_le_speakerStartMax r (hoff (m.host r))).trans
        ((Finset.le_sup' (speakerStartMax m f) (Finset.mem_univ r)).trans
          ((le_max_right _ _).trans (le_max_left _ _)))
    have hout0_lt : (D ω).outAt f r 0 < (J : ℝ) * ℓ + Rtt := by
      have hJ₀J : (J₀ : ℝ) * ℓ ≤ (J : ℝ) * ℓ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hJ₀J₁.trans hJ₁J) hℓ.le
      linarith [(le_abs_self _).trans hout_abs, f.roundTrip_pos s h]
    have hK_lt_T : (D ω).outAt f r (K (D ω)) < T := by
      have hkb := (outSampleFromM_bounds hd r hout0_lt).2.2.2
      have hJM : (J : ℝ) * ℓ ≤ ((J + M : ℕ) : ℝ) * ℓ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right J M) hℓ.le
      linarith
    have hb1 : bufLevelSumSG m f c C_lvl S G r K (D ω) ≤ ENNReal.ofReal (C_lvl * (T + t0)) := by
      rw [bufLevelSumSG_eq_finset hd c C_lvl S G r K]
      calc _ ≤ ∑ k ∈ Finset.range (K (D ω)),
              ENNReal.ofReal (((D ω).outAt f r (k + 1) - (D ω).outAt f r k) * C_lvl) := by
            refine Finset.sum_le_sum fun k _ => ?_
            split_ifs
            · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (min_le_right _ _) ?_)
              linarith [(hd.outAt_succ_sub_bounds r k).1, div_pos (Real.exp_pos (-m.clockTolerance)) m.rate_pos]
            · exact zero_le
        _ = ENNReal.ofReal (∑ k ∈ Finset.range (K (D ω)),
              ((D ω).outAt f r (k + 1) - (D ω).outAt f r k) * C_lvl) := by
            have hnn : ∀ k ∈ Finset.range (K (D ω)),
                0 ≤ ((D ω).outAt f r (k + 1) - (D ω).outAt f r k) * C_lvl := by
              intro k _
              have hstep_nn : 0 ≤ (D ω).outAt f r (k + 1) - (D ω).outAt f r k := by
                linarith [(hd.outAt_succ_sub_bounds r k).1,
                  div_pos (Real.exp_pos (-m.clockTolerance)) m.rate_pos]
              exact mul_nonneg hstep_nn hC
            rw [← ENNReal.ofReal_sum_of_nonneg hnn]
        _ = ENNReal.ofReal (((D ω).outAt f r (K (D ω)) - (D ω).outAt f r 0) * C_lvl) := by
            rw [← Finset.sum_mul, Finset.sum_range_sub ((D ω).outAt f r) (K (D ω))]
        _ ≤ ENNReal.ofReal (C_lvl * (T + t0)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hlo : -t0 ≤ (D ω).outAt f r 0 := (abs_le.mp hout_abs).1
            nlinarith
    have hb2 : fireCapSumSG m f ℓ C_cap M r wM wD S G J (D ω) ≤ ENNReal.ofReal ((J : ℝ) * C_cap) := by
      unfold fireCapSumSG
      calc _ ≤ ∑ _ ∈ Finset.range J, ENNReal.ofReal C_cap := Finset.sum_le_sum fun _ _ => min_le_left _ _
        _ = ENNReal.ofReal ((J : ℝ) * C_cap) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg J)]
    have hb3 : unreadyDeficitSG m f c wM wD u C_cap C_lvl ℓ M r S J₀ J₁ (D ω)
        ≤ ENNReal.ofReal (((J₁ - J₀ : ℕ) : ℝ) * ℓ * C_lvl) :=
      unreadyDeficitSG_le_cap m f c hC hℓ.le hu0 hu1 M r S J₀ J₁ (D ω)
    unfold remoteHorizonObs
    refine le_min le_rfl ?_
    refine (add_le_add (add_le_add hb1 hb2) hb3).trans_eq ?_
    rw [← ENNReal.ofReal_add (mul_nonneg hC (by linarith)) (mul_nonneg (Nat.cast_nonneg J) hCcap),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hbuf_curv_m : AEMeasurable (fun ω =>
      bufLevelSumSG m f c C_lvl S G r K (D ω) + curvesSum (D ω)) P :=
    hbuf_m.add (hcurves_m.comp_aemeasurable hm)
  have hbuf_curv_unr_m : AEMeasurable (fun ω =>
      bufLevelSumSG m f c C_lvl S G r K (D ω) + curvesSum (D ω)
        + unreadyDeficitSG m f c wM wD u C_cap C_lvl ℓ M r S J₀ J₁ (D ω)) P :=
    hbuf_curv_m.add hunr_m
  have hbuf_fc_m : AEMeasurable (fun ω =>
      bufLevelSumSG m f c C_lvl S G r K (D ω) + fireCapSumSG m f ℓ C_cap M r wM wD S G J (D ω)) P :=
    hbuf_m.add hfc_m
  calc ENNReal.ofReal (((J₁ - J₀ : ℕ) : ℝ) * ℓ)
        * remoteLevelFloorDisc m f c wM wD u C_cap C_lvl ℓ M r
      ≤ ∫⁻ ω, lhsFull (D ω) ∂P := hlhs_ge
    _ ≤ ∫⁻ ω, (bufLevelSumSG m f c C_lvl S G r K (D ω)
          + curvesSum (D ω)
          + unreadyDeficitSG m f c wM wD u C_cap C_lvl ℓ M r S J₀ J₁ (D ω)
          + ENNReal.ofReal (5 * K_ub * ℓ * C_lvl)) ∂P := lintegral_mono_ae hae_pack
    _ = (∫⁻ ω, bufLevelSumSG m f c C_lvl S G r K (D ω) ∂P)
          + (∫⁻ ω, curvesSum (D ω) ∂P)
          + (∫⁻ ω, unreadyDeficitSG m f c wM wD u C_cap C_lvl ℓ M r S J₀ J₁ (D ω) ∂P)
          + ENNReal.ofReal (5 * K_ub * ℓ * C_lvl) := by
        rw [lintegral_add_left' hbuf_curv_unr_m, lintegral_add_left' hbuf_curv_m,
          lintegral_add_left' hbuf_m, lintegral_const, measure_univ, mul_one]
    _ ≤ (∫⁻ ω, bufLevelSumSG m f c C_lvl S G r K (D ω) ∂P)
          + (∫⁻ ω, fireCapSumSG m f ℓ C_cap M r wM wD S G J (D ω) ∂P)
          + (∫⁻ ω, unreadyDeficitSG m f c wM wD u C_cap C_lvl ℓ M r S J₀ J₁ (D ω) ∂P)
          + ENNReal.ofReal (5 * K_ub * ℓ * C_lvl) :=
        add_le_add (add_le_add (add_le_add le_rfl hcurves_le) le_rfl) le_rfl
    _ = (∫⁻ ω, (bufLevelSumSG m f c C_lvl S G r K (D ω)
            + fireCapSumSG m f ℓ C_cap M r wM wD S G J (D ω)
            + unreadyDeficitSG m f c wM wD u C_cap C_lvl ℓ M r S J₀ J₁ (D ω)) ∂P)
          + ENNReal.ofReal (5 * K_ub * ℓ * C_lvl) := by
        rw [lintegral_add_left' hbuf_fc_m, lintegral_add_left' hbuf_m]
    _ ≤ (∫⁻ ω, remoteHorizonObs m f c wM wD u C_cap C_lvl ℓ M r S G J₀ J₁ J cap (D ω) ∂P)
          + ENNReal.ofReal (5 * K_ub * ℓ * C_lvl) :=
        add_le_add (lintegral_mono_ae hae_cap) le_rfl

/-- Pointwise upper bound on `remoteHorizonObs` by speaker `r`'s actual accrued
latency + tracking + missed + discontinuity cost before `T`, plus `bridgeRateErr`
and `bridgeConst`. -/
theorem remoteHorizonObs_le_accrued [Fintype H] [DecidableEq H]
    {m : Told H R} {f : Member m} (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    {d : Draw H R} (hd : d.Regular f) (hs : d.Shaped f)
    {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+) (c : Weights)
    {u wM wD C_cap C_lvl ℓ T : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hC : 0 ≤ C_lvl) (hℓ : 0 < ℓ)
    {M : ℕ} (hM : 1 ≤ M) {r : Fin R} (hr : m.host r ≠ m.sender)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hframes : σ.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    (hplays : ∀ k, σ.plays (drawWorld m f hex d hd) lookahead r k = playsSG S G d r k)
    (hstep : σ.WithinStep (drawWorld m f hex d hd) lookahead u)
    (htame : Tame (d.outage m.sender (m.host r)))
    (hoff : ∀ h : H, |d.offset h| ≤ f.offsetRange)
    {J₀ J₁ J : ℕ} (hJ₀J₁ : J₀ ≤ J₁) (hJ₁J : J₁ ≤ J)
    (hJ₀_lo : allStartMax m f hR + Real.exp m.clockTolerance / m.rate < (J₀ : ℝ) * ℓ)
    (hJT : ((J + M : ℕ) : ℝ) * ℓ + f.roundTrip m.sender (m.host r)
        + Real.exp m.clockTolerance / m.rate < T)
    (hwM_budget : wM + (bridgeMissCoeff m.clockTolerance u + Real.exp m.clockTolerance) * C_lvl / m.rate
        + ℓ * C_lvl ≤ (c.missed : ℝ))
    (hwD_budget : wD ≤ (c.discontinuities : ℝ))
    (hwM0 : 0 ≤ wM) (cap : ℝ≥0∞) :
    let w := drawWorld m f hex d hd
    let plays := σ.plays w lookahead
    remoteHorizonObs m f c wM wD u C_cap C_lvl ℓ M r S G J₀ J₁ J cap d
      ≤ (c.latency : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
            w.latencyAt plays r n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
        + (c.tracking : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
            w.trackingAt plays r n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
        + (c.missed : ℝ≥0∞) * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0)
        + (c.discontinuities : ℝ≥0∞) * (∑' k, if (w.speaker r).out k < T then (discontinuityAt (plays r) k : ℝ≥0∞) else 0)
        + ENNReal.ofReal (bridgeRateErr m c C_lvl u * (T + allStartMax m f hR))
        + ENNReal.ofReal (bridgeConst m c C_lvl u) := by
  classical
  dsimp only
  set w := drawWorld m f hex d hd
  set plays := σ.plays w lookahead
  set Rtt := f.roundTrip m.sender (m.host r)
  set Δ₀ := Real.exp m.clockTolerance / m.rate
  set t0 := allStartMax m f hR
  set K := outSampleFromM m f d r ((J : ℝ) * ℓ + Rtt)
  have ht0_nn : 0 ≤ t0 := allStartMax_nonneg m f hR
  have hΔ₀ : 0 < Δ₀ := div_pos (Real.exp_pos _) m.rate_pos
  have hcap_le : d.captureAt f (m.devBlockSize none - 1) ≤ t0 :=
    (hd.captureAt_block0_le (hoff m.sender)).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hout_abs : |d.outAt f r 0| ≤ t0 :=
    (hd.abs_outAt_zero_le_speakerStartMax r (hoff (m.host r))).trans
      ((Finset.le_sup' (speakerStartMax m f) (Finset.mem_univ r)).trans
        ((le_max_right _ _).trans (le_max_left _ _)))
  have hout_le : d.outAt f r 0 ≤ t0 := (le_abs_self _).trans hout_abs
  have hout_lo : -t0 ≤ d.outAt f r 0 := (abs_le.mp hout_abs).1
  have hout0_lt : d.outAt f r 0 < (J : ℝ) * ℓ + Rtt := by
    have hJ₀J : (J₀ : ℝ) * ℓ ≤ (J : ℝ) * ℓ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hJ₀J₁.trans hJ₁J) hℓ.le
    linarith [f.roundTrip_pos m.sender (m.host r)]
  have hK_lt_T : d.outAt f r K < T := by
    have hkb := (outSampleFromM_bounds hd r hout0_lt).2.2.2
    have hJM : (J : ℝ) * ℓ ≤ ((J + M : ℕ) : ℝ) * ℓ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right J M) hℓ.le
    linarith
  have hT_pos : 0 < T := by
    have : 0 ≤ ((J + M : ℕ) : ℝ) * ℓ := mul_nonneg (Nat.cast_nonneg _) hℓ.le
    linarith [f.roundTrip_pos m.sender (m.host r)]
  have hplays_fun : plays r = playsSG S G d r := funext hplays
  -- Bound `missedBefore (plays r) (K + 1)` and `∑_{k < outSampleFromM T} missedAt` by the `tsum`.
  have hmiss_sum_le : ∀ N : ℕ, (∀ k < N, d.outAt f r k < T) →
      (missedBefore (plays r) N : ℝ≥0∞)
        ≤ ∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0 := by
    intro N hN
    have hmb : ∀ n, ∑ k ∈ Finset.range n, (missedAt (plays r) k : ℝ≥0∞) = (missedBefore (plays r) n : ℝ≥0∞) := by
      intro n; induction n with
      | zero => simp [missedBefore]
      | succ n ih => rw [Finset.sum_range_succ, missedBefore_succ, Nat.cast_add, ih]
    rw [← hmb N]
    calc _ = ∑ k ∈ Finset.range N, (if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0) :=
          Finset.sum_congr rfl fun k hk => (ite_eq_left (hN k (Finset.mem_range.mp hk))).symm
      _ ≤ _ := sum_le_tsum _
  have hK1_lt : ∀ k < K + 1, d.outAt f r k < T := fun k hk => by
    have hle : d.outAt f r k ≤ d.outAt f r K :=
      (hd.deviceTime_strict (some (m.device r)) _).monotone
        (div_le_div_of_nonneg_right (by exact_mod_cast Nat.lt_succ_iff.mp hk) m.rate_pos.le)
    linarith
  have hM_tsum_K1 := hmiss_sum_le (K + 1) hK1_lt
  have hM_tsum_K := hmiss_sum_le K fun k hk => hK1_lt k (Nat.lt_succ_of_lt hk)
  have hM_tsum_T : (∑ k ∈ Finset.range (outSampleFromM m f d r T), (missedAt (plays r) k : ℝ≥0∞))
      ≤ ∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0 := by
    calc _ = ∑ k ∈ Finset.range (outSampleFromM m f d r T),
            (if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0) :=
          Finset.sum_congr rfl fun k hk =>
            (ite_eq_left (outAt_lt_of_lt_outSampleFromM hd r T (Finset.mem_range.mp hk))).symm
      _ ≤ _ := sum_le_tsum _
  have hD_tsum_T : (∑ k ∈ Finset.range (outSampleFromM m f d r T), (discontinuityAt (plays r) k : ℝ≥0∞))
      ≤ ∑' k, if (w.speaker r).out k < T then (discontinuityAt (plays r) k : ℝ≥0∞) else 0 := by
    calc _ = ∑ k ∈ Finset.range (outSampleFromM m f d r T),
            (if (w.speaker r).out k < T then (discontinuityAt (plays r) k : ℝ≥0∞) else 0) :=
          Finset.sum_congr rfl fun k hk =>
            (ite_eq_left (outAt_lt_of_lt_outSampleFromM hd r T (Finset.mem_range.mp hk))).symm
      _ ≤ _ := sum_le_tsum _
  -- 1. `bufLevelSumSG` via `sum_buf_level_le_accrued`.
  have h1 : bufLevelSumSG m f c C_lvl S G r (fun d' => outSampleFromM m f d' r ((J : ℝ) * ℓ + Rtt)) d
      ≤ (c.latency : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
            w.latencyAt plays r n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
        + (c.tracking : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
            w.trackingAt plays r n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
        + ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
            * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0)
        + ENNReal.ofReal (bridgeRateErr m c C_lvl u * (T + t0))
        + ENNReal.ofReal (bridgeConst m c C_lvl u) := by
    have hbr := sum_buf_level_le_accrued hex hd σ lookahead hu0 hu1 hC hframes hstep hr c hpos hK_lt_T.le
    rw [bufLevelSumSG_eq_finset hd c C_lvl S G r]
    have hcongr : (∑ k ∈ Finset.range K,
          if d ∈ S r k then
            ENNReal.ofReal ((d.outAt f r (k + 1) - d.outAt f r k)
              * min (levelPenalty c m.targetLatency
                  (d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r))
                  (bufAtM m f d r k (G r k d))) C_lvl) else 0)
        = ∑ k ∈ Finset.range K,
          if (plays r k).isSome then
            ENNReal.ofReal ((d.outAt f r (k + 1) - d.outAt f r k)
              * min (levelPenalty c m.targetLatency
                  (d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r))
                  (bufAtM m f d r k ((plays r k).getD 0))) C_lvl) else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hplays k]; by_cases hS : d ∈ S r k <;> simp [playsSG, hS]
    rw [hcongr]
    refine hbr.trans ?_
    have hrate_le : ENNReal.ofReal (bridgeRateErr m c C_lvl u * max (T - d.outAt f r 0) 0)
        ≤ ENNReal.ofReal (bridgeRateErr m c C_lvl u * (T + t0)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (max_le (by linarith) (by linarith)) (bridgeRateErr_nonneg m c hC))
    have hmiss_le : ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate
          * (missedBefore (plays r) (K + 1) : ℝ))
        ≤ ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
          * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0) := by
      rw [ENNReal.ofReal_mul (div_nonneg (mul_nonneg (bridgeMissCoeff_nonneg _ hu1) hC) m.rate_pos.le),
        ENNReal.ofReal_natCast]
      exact mul_le_mul_right hM_tsum_K1 _
    gcongr
  -- 2. `fireCapSumSG` via `sum_fireWindowCost_le`.
  have h2 : fireCapSumSG m f ℓ C_cap M r wM wD S G J d
      ≤ ENNReal.ofReal wM * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0)
        + ENNReal.ofReal wD * (∑' k, if (w.speaker r).out k < T then (discontinuityAt (plays r) k : ℝ≥0∞) else 0) := by
    have hdrop : fireCapSumSG m f ℓ C_cap M r wM wD S G J d
        ≤ ∑ j ∈ Finset.Ico 0 J,
          @cellWindowCost wM wD (plays r) (fireStartSample m f ℓ r d j) (fireEndSample m f ℓ M r d j)
            (fireNonempty m f ℓ M r d j) (Classical.propDecidable _) := by
      unfold fireCapSumSG
      rw [Nat.Ico_zero_eq_range]
      refine Finset.sum_le_sum fun j _ => (min_le_right _ _).trans_eq ?_
      unfold fireWindowCostSG
      rw [hplays_fun]
    have hfw := sum_fireWindowCost_le hℓ hM hd hs htame (plays r) wM wD (j₀ := 0) (j₁ := J) (T := T)
      (by linarith)
    exact hdrop.trans (hfw.trans (add_le_add (mul_le_mul_right hM_tsum_T _) (mul_le_mul_right hD_tsum_T _)))
  -- 3. `unreadyDeficitSG` via `unreadyDeficitSG_le_missed`.
  have h3 : unreadyDeficitSG m f c wM wD u C_cap C_lvl ℓ M r S J₀ J₁ d
      ≤ ENNReal.ofReal ((Δ₀ + ℓ) * C_lvl)
          * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0) := by
    have hJ₁_K : (J₁ : ℝ) * ℓ + Rtt ≤ d.outAt f r K := by
      have h1' : (J₁ : ℝ) * ℓ ≤ (J : ℝ) * ℓ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hJ₁J) hℓ.le
      linarith [le_outAt_outSampleFromM hd r ((J : ℝ) * ℓ + Rtt)]
    have hunr := unreadyDeficitSG_le_missed (S := S) (G := G) (wM := wM) (wD := wD) (C_cap := C_cap)
      hd c hC hℓ hu0 hu1 (M := M) (r := r) (J₀ := J₀) (J₁ := J₁) (K := K) (by linarith) (by linarith) hJ₁_K
    rw [← hplays_fun, ENNReal.ofReal_mul (mul_nonneg (by linarith) hC), ENNReal.ofReal_natCast] at hunr
    exact hunr.trans (mul_le_mul_right hM_tsum_K _)
  -- Combine 1, 2, 3 and apply `hwM_budget`, `hwD_budget`!
  unfold remoteHorizonObs
  refine (min_le_left _ _).trans ?_
  have hcomb_M : ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
        + ENNReal.ofReal wM + ENNReal.ofReal ((Δ₀ + ℓ) * C_lvl)
      ≤ (c.missed : ℝ≥0∞) := by
    have hnn1 : 0 ≤ bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate :=
      div_nonneg (mul_nonneg (bridgeMissCoeff_nonneg _ hu1) hC) m.rate_pos.le
    rw [← ENNReal.ofReal_add hnn1 hwM0,
      ← ENNReal.ofReal_add (add_nonneg hnn1 hwM0) (mul_nonneg (by linarith) hC),
      ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [Δ₀]
    have hrew : bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate + wM
          + (Real.exp m.clockTolerance / m.rate + ℓ) * C_lvl
        = wM + (bridgeMissCoeff m.clockTolerance u + Real.exp m.clockTolerance) * C_lvl / m.rate
          + ℓ * C_lvl := by ring
    linarith
  have hcomb_D : ENNReal.ofReal wD ≤ (c.discontinuities : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hwD_budget
  calc _ ≤ ((c.latency : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
              w.latencyAt plays r n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
            + (c.tracking : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
              w.trackingAt plays r n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
            + ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
              * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0)
            + ENNReal.ofReal (bridgeRateErr m c C_lvl u * (T + t0))
            + ENNReal.ofReal (bridgeConst m c C_lvl u))
          + (ENNReal.ofReal wM * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0)
            + ENNReal.ofReal wD * (∑' k, if (w.speaker r).out k < T then (discontinuityAt (plays r) k : ℝ≥0∞) else 0))
          + (ENNReal.ofReal ((Δ₀ + ℓ) * C_lvl)
              * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0)) :=
        add_le_add (add_le_add h1 h2) h3
    _ = (c.latency : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
            w.latencyAt plays r n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
        + (c.tracking : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
            w.trackingAt plays r n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
        + (ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
            + ENNReal.ofReal wM + ENNReal.ofReal ((Δ₀ + ℓ) * C_lvl))
          * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0)
        + ENNReal.ofReal wD * (∑' k, if (w.speaker r).out k < T then (discontinuityAt (plays r) k : ℝ≥0∞) else 0)
        + ENNReal.ofReal (bridgeRateErr m c C_lvl u * (T + t0))
        + ENNReal.ofReal (bridgeConst m c C_lvl u) := by ring
    _ ≤ _ := by gcongr

/-- **Deterministic-horizon local-speaker receiver-xrun lower bound:** exact
expectation and pointwise accrued-cost comparison for `localHorizonObs`. -/
theorem local_horizon_expectation [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    (wM_loc : ℝ) (r : Fin R) (n_blk : ℕ) :
    ∫⁻ ω, localHorizonObs m f wM_loc r n_blk (D ω) ∂P
      = ENNReal.ofReal wM_loc * ((n_blk : ℝ≥0∞) * ∑ j ∈ Finset.range (m.devBlockSize (some (m.device r))),
          rxSampleMissProb m f r (Real.exp m.clockTolerance * (m.speakerLead r + (j : ℝ) / m.rate))) := by
  have hm := hD.aemeasurable
  have hind_am : ∀ b j, AEMeasurable (fun ω =>
      (rxSuffEvent m f r b j).indicator (fun _ => (1 : ℝ≥0∞)) (D ω)) P := fun b j =>
    (measurable_const.indicator (measurableSet_rxSuffEvent m f r b j)).comp_aemeasurable hm
  unfold localHorizonObs
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum' _ fun b _ => Finset.aemeasurable_fun_sum _ fun j _ => hind_am b j]
  congr 1
  have hb : ∀ b : ℕ, ∫⁻ ω, ∑ j ∈ Finset.range (m.devBlockSize (some (m.device r))),
        (rxSuffEvent m f r b j).indicator (fun _ => (1 : ℝ≥0∞)) (D ω) ∂P
      = ∑ j ∈ Finset.range (m.devBlockSize (some (m.device r))),
          rxSampleMissProb m f r (Real.exp m.clockTolerance * (m.speakerLead r + (j : ℝ) / m.rate)) := fun b => by
    rw [lintegral_finsetSum' _ fun j _ => hind_am b j]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpre : (fun ω => (rxSuffEvent m f r b j).indicator (fun _ => (1 : ℝ≥0∞)) (D ω))
        = (D ⁻¹' rxSuffEvent m f r b j).indicator (fun _ => (1 : ℝ≥0∞)) :=
      funext fun ω => by by_cases hc : D ω ∈ rxSuffEvent m f r b j <;> simp [hc]
    rw [hpre, lintegral_indicator_const₀ (hm.nullMeasurable (measurableSet_rxSuffEvent m f r b j)),
      one_mul]
    exact hD.measure_rxSuffEvent r b j
  simp_rw [hb]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem localHorizonObs_le_cap (m : Told H R) (f : Member m) (wM_loc : ℝ) (r : Fin R)
    (n_blk : ℕ) (d : Draw H R) :
    localHorizonObs m f wM_loc r n_blk d
      ≤ ENNReal.ofReal wM_loc * ((n_blk : ℝ≥0∞) * (m.devBlockSize (some (m.device r)) : ℝ≥0∞)) := by
  unfold localHorizonObs
  refine mul_le_mul_right ?_ _
  calc ∑ b ∈ Finset.range n_blk, ∑ j ∈ Finset.range (m.devBlockSize (some (m.device r))),
          (rxSuffEvent m f r b j).indicator (fun _ => (1 : ℝ≥0∞)) d
      ≤ ∑ _b ∈ Finset.range n_blk, ∑ _j ∈ Finset.range (m.devBlockSize (some (m.device r))), (1 : ℝ≥0∞) :=
        Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun j _ => by
          by_cases h : d ∈ rxSuffEvent m f r b j <;> simp [h]
    _ = (n_blk : ℝ≥0∞) * (m.devBlockSize (some (m.device r)) : ℝ≥0∞) := by simp [Finset.sum_const, nsmul_eq_mul]

theorem localHorizonObs_le_accrued [DecidableEq H]
    {m : Told H R} {f : Member m} (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    {d : Draw H R} (hd : d.Regular f) (hs : d.Shaped f)
    {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+) {r : Fin R}
    (hoff : |d.offset (m.host r)| ≤ f.offsetRange)
    {wM_loc T : ℝ} {n_blk : ℕ}
    (hnT : allStartMax m f hR + ((n_blk * m.devBlockSize (some (m.device r)) : ℕ) : ℝ) / (m.rate * Real.exp (-m.clockTolerance)) ≤ T) :
    localHorizonObs m f wM_loc r n_blk d
      ≤ ENNReal.ofReal wM_loc
          * (∑' k, if ((drawWorld m f hex d hd).speaker r).out k < T then
              (missedAt (σ.plays (drawWorld m f hex d hd) lookahead r) k : ℝ≥0∞) else 0) := by
  set w := drawWorld m f hex d hd
  set B := m.devBlockSize (some (m.device r))
  have hBpos : 0 < B := m.devBlockSize_pos (some (m.device r))
  have hρlo : 0 < m.rate * Real.exp (-m.clockTolerance) := mul_pos m.rate_pos (Real.exp_pos _)
  unfold localHorizonObs
  refine mul_le_mul_right ?_ _
  have hreindex : ∑ b ∈ Finset.range n_blk, ∑ j ∈ Finset.range B,
        (rxSuffEvent m f r b j).indicator (fun _ => (1 : ℝ≥0∞)) d
      = ∑ k ∈ Finset.range (n_blk * B),
        (rxSuffEvent m f r (k / B) (k % B)).indicator (fun _ => (1 : ℝ≥0∞)) d := by
    rw [← Finset.sum_product']
    refine Finset.sum_nbij' (fun p => p.1 * B + p.2) (fun k => (k / B, k % B))
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨b, j⟩ hp; simp only [Finset.mem_product, Finset.mem_range] at hp ⊢; nlinarith
    · intro k hk; simp only [Finset.mem_range, Finset.mem_product] at hk ⊢
      exact ⟨(Nat.div_lt_iff_lt_mul hBpos).mpr hk, Nat.mod_lt k hBpos⟩
    · rintro ⟨b, j⟩ hp; simp only [Finset.mem_product, Finset.mem_range] at hp
      ext
      · dsimp only; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hBpos, Nat.div_eq_of_lt hp.2, Nat.zero_add]
      · dsimp only; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp.2]
    · intro k _; exact Nat.div_add_mod' k B
    · rintro ⟨b, j⟩ hp; simp only [Finset.mem_product, Finset.mem_range] at hp
      have h1 : (b * B + j) / B = b := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hBpos, Nat.div_eq_of_lt hp.2, Nat.zero_add]
      have h2 : (b * B + j) % B = j := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp.2]
      rw [h1, h2]
  rw [hreindex]
  have hterm : ∀ k ∈ Finset.range (n_blk * B),
      (rxSuffEvent m f r (k / B) (k % B)).indicator (fun _ => (1 : ℝ≥0∞)) d
        ≤ if (w.speaker r).out k < T then (missedAt (σ.plays w lookahead r) k : ℝ≥0∞) else 0 := by
    intro k hk
    have hk' : k < n_blk * B := Finset.mem_range.mp hk
    have hout_lt : (w.speaker r).out k < T := by
      change d.outAt f r k < T
      have h0 : d.outAt f r 0 ≤ allStartMax m f hR :=
        (hd.outAt_zero_le_speakerStartMax r hoff).trans
          ((Finset.le_sup' (speakerStartMax m f) (Finset.mem_univ r)).trans
            ((le_max_right _ _).trans (le_max_left _ _)))
      have hub := (hd.outAt_bounds r k).2
      have hdiv : (k : ℝ) / (m.rate * Real.exp (-m.clockTolerance))
          < ((n_blk * B : ℕ) : ℝ) / (m.rate * Real.exp (-m.clockTolerance)) :=
        div_lt_div_of_pos_right (by exact_mod_cast hk') hρlo
      linarith
    rw [ite_eq_left hout_lt]
    by_cases hmem : d ∈ rxSuffEvent m f r (k / B) (k % B)
    · rw [Set.indicator_of_mem hmem]
      have hlate := hd.rxLate_of_mem_rxSuffEvent hs hex (Nat.mod_lt k hBpos) hmem
      rw [Nat.div_add_mod' k B] at hlate
      have hmiss := rxMissAt_le_missedAt m w (fun _ _ => rfl) σ lookahead r k
      have hrx1 : rxMissAt m w r k = 1 := by unfold rxMissAt; exact ite_eq_left hlate
      rw [hrx1] at hmiss
      exact_mod_cast hmiss
    · rw [Set.indicator_of_notMem hmem]; exact zero_le
  exact (Finset.sum_le_sum hterm).trans (sum_le_tsum _)

/-! ## 4. Main joint level-disturbance + local-xrun lower bound theorems -/

/-- Elementary real limit package for the deterministic grid schedule `T n → ∞`. -/
private theorem grid_schedule_limits {ℓ t0 Rtt_max Δ₀ ρ_lo B_sz rate_hi C_lvl : ℝ}
    (hℓ : 0 < ℓ) (hρlo : 0 < ρ_lo) (hBpos : 0 < B_sz)
    (J₀ padJ M : ℕ)
    (hJ₀_lo : t0 + Δ₀ < (J₀ : ℝ) * ℓ)
    (ht0_nn : 0 ≤ t0) (hRtt_pos : 0 < Rtt_max) (hΔ₀ : 0 < Δ₀) :
    let J₁ : ℕ → ℕ := fun n => J₀ + n + 1
    let J : ℕ → ℕ := fun n => J₁ n + padJ
    let T : ℕ → ℝ := fun n => ((J n + M : ℕ) : ℝ) * ℓ + Rtt_max + Δ₀ + 1
    let nBlk : ℕ → ℕ := fun n => ⌊(T n - t0) * ρ_lo / B_sz⌋₊
    let K_ub : ℕ → ℝ := fun n => 1 + rate_hi * ((J n : ℝ) * ℓ + Rtt_max + t0)
    Tendsto T atTop atTop
      ∧ Tendsto (fun n : ℕ => ((J₁ n - J₀ : ℕ) : ℝ) * ℓ / T n) atTop (𝓝 1)
      ∧ Tendsto (fun n : ℕ => (nBlk n : ℝ) / T n) atTop (𝓝 (ρ_lo / B_sz))
      ∧ Tendsto (fun n : ℕ => ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl / T n)) atTop
          (𝓝 (ENNReal.ofReal (5 * rate_hi * ℓ * C_lvl))) := by
  dsimp only
  let J₁ : ℕ → ℕ := fun n => J₀ + n + 1
  let J : ℕ → ℕ := fun n => J₁ n + padJ
  let T : ℕ → ℝ := fun n => ((J n + M : ℕ) : ℝ) * ℓ + Rtt_max + Δ₀ + 1
  let nBlk : ℕ → ℕ := fun n => ⌊(T n - t0) * ρ_lo / B_sz⌋₊
  let K_ub : ℕ → ℝ := fun n => 1 + rate_hi * ((J n : ℝ) * ℓ + Rtt_max + t0)
  have hT_gt_t0 : ∀ n, t0 + 1 < T n := fun n => by
    have hJ0_le : (J₀ : ℝ) * ℓ ≤ ((J n + M : ℕ) : ℝ) * ℓ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show J₀ ≤ J n + M by dsimp only [J, J₁]; omega)) hℓ.le
    dsimp only [T]; linarith
  have hT_pos : ∀ n, 1 < T n := fun n => by linarith [hT_gt_t0 n]
  have hT_tendsto : Tendsto T atTop atTop := by
    have hge : ∀ n : ℕ, (n : ℝ) * ℓ ≤ T n := fun n => by
      have h1 : (n : ℝ) ≤ ((J n + M : ℕ) : ℝ) :=
        by exact_mod_cast (show n ≤ J n + M by dsimp only [J, J₁]; omega)
      dsimp only [T]; nlinarith [hRtt_pos, hΔ₀]
    exact tendsto_atTop_mono hge (tendsto_natCast_atTop_atTop.atTop_mul_const hℓ)
  have hlim_ratio : Tendsto (fun n : ℕ => ((J₁ n - J₀ : ℕ) : ℝ) * ℓ / T n) atTop (𝓝 1) := by
    have hrew : ∀ n : ℕ, ((J₁ n - J₀ : ℕ) : ℝ) * ℓ / T n
        = 1 / (1 + (((J₀ + padJ + M : ℕ) : ℝ) * ℓ + Rtt_max + Δ₀ + 1) / (((n + 1 : ℕ) : ℝ) * ℓ)) := by
      intro n
      have hsub : J₁ n - J₀ = n + 1 := by dsimp only [J₁]; omega
      have hJM : J n + M = (n + 1) + (J₀ + padJ + M) := by dsimp only [J, J₁]; omega
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) * ℓ := by positivity
      have hTn_pos : 0 < T n := zero_lt_one.trans (hT_pos n)
      have hTn_eq : T n = ((n + 1 : ℕ) : ℝ) * ℓ
          + (((J₀ + padJ + M : ℕ) : ℝ) * ℓ + Rtt_max + Δ₀ + 1) := by
        dsimp only [T]; rw [hJM, Nat.cast_add]; ring
      rw [hsub, hTn_eq]
      have hden_ne : ((n + 1 : ℕ) : ℝ) * ℓ + (((J₀ + padJ + M : ℕ) : ℝ) * ℓ + Rtt_max + Δ₀ + 1) ≠ 0 := by
        rw [← hTn_eq]; exact hTn_pos.ne'
      field_simp [hn1_pos.ne', hden_ne]
    simp_rw [hrew]
    have hden : Tendsto (fun n : ℕ =>
          1 + (((J₀ + padJ + M : ℕ) : ℝ) * ℓ + Rtt_max + Δ₀ + 1) / (((n + 1 : ℕ) : ℝ) * ℓ))
        atTop (𝓝 (1 + 0)) := by
      refine tendsto_const_nhds.add (tendsto_const_nhds.div_atTop ?_)
      have hnat : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      exact hnat.atTop_mul_const hℓ
    have hdiv : Tendsto (fun n : ℕ =>
          (1 : ℝ) / (1 + (((J₀ + padJ + M : ℕ) : ℝ) * ℓ + Rtt_max + Δ₀ + 1) / (((n + 1 : ℕ) : ℝ) * ℓ)))
        atTop (𝓝 (1 / (1 + 0))) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div hden (by norm_num)
    simpa only [add_zero, div_one] using hdiv
  have hlim_blk : Tendsto (fun n : ℕ => (nBlk n : ℝ) / T n) atTop (𝓝 (ρ_lo / B_sz)) := by
    have hlo : ∀ n, ((T n - t0) * ρ_lo / B_sz - 1) / T n ≤ (nBlk n : ℝ) / T n := fun n => by
      have hTn0 : 0 < T n := zero_lt_one.trans (hT_pos n)
      refine div_le_div_of_nonneg_right ?_ hTn0.le
      linarith [Nat.lt_floor_add_one ((T n - t0) * ρ_lo / B_sz)]
    have hhi : ∀ n, (nBlk n : ℝ) / T n ≤ ((T n - t0) * ρ_lo / B_sz) / T n := fun n => by
      have hTn0 : 0 < T n := zero_lt_one.trans (hT_pos n)
      refine div_le_div_of_nonneg_right ?_ hTn0.le
      exact Nat.floor_le (div_nonneg (mul_nonneg (by linarith [hT_gt_t0 n]) hρlo.le) hBpos.le)
    have hlim_hi : Tendsto (fun n : ℕ => ((T n - t0) * ρ_lo / B_sz) / T n)
        atTop (𝓝 (ρ_lo / B_sz)) := by
      have hrew : ∀ n, ((T n - t0) * ρ_lo / B_sz) / T n
          = ρ_lo / B_sz - (t0 * ρ_lo / B_sz) / T n := fun n => by
        have hTn_ne : T n ≠ 0 := (zero_lt_one.trans (hT_pos n)).ne'
        field_simp [hTn_ne, hBpos.ne']
      simp_rw [hrew]
      simpa only [sub_zero] using
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hT_tendsto)
    have hlim_lo : Tendsto (fun n : ℕ => ((T n - t0) * ρ_lo / B_sz - 1) / T n)
        atTop (𝓝 (ρ_lo / B_sz)) := by
      have hrew : ∀ n, ((T n - t0) * ρ_lo / B_sz - 1) / T n
          = ((T n - t0) * ρ_lo / B_sz) / T n - 1 / T n := fun n => sub_div _ _ _
      simp_rw [hrew]
      simpa only [sub_zero] using hlim_hi.sub (tendsto_const_nhds.div_atTop hT_tendsto)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_lo hlim_hi hlo hhi
  have hlim_K : Tendsto (fun n : ℕ => ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl / T n)) atTop
      (𝓝 (ENNReal.ofReal (5 * rate_hi * ℓ * C_lvl))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    have hJ_rat : Tendsto (fun n : ℕ => (J n : ℝ) * ℓ / T n) atTop (𝓝 1) := by
      have hrew : ∀ n, (J n : ℝ) * ℓ / T n = 1 - ((M : ℝ) * ℓ + Rtt_max + Δ₀ + 1) / T n := fun n => by
        have hTn_ne : T n ≠ 0 := (zero_lt_one.trans (hT_pos n)).ne'
        have hTn_eq : T n = (J n : ℝ) * ℓ + ((M : ℝ) * ℓ + Rtt_max + Δ₀ + 1) := by
          dsimp only [T]; rw [Nat.cast_add]; ring
        rw [hTn_eq] at hTn_ne ⊢
        field_simp [hTn_ne]
        ring
      simp_rw [hrew]
      simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hT_tendsto)
    have hrew : ∀ n, 5 * K_ub n * ℓ * C_lvl / T n
        = (5 * rate_hi * ℓ * C_lvl) * ((J n : ℝ) * ℓ / T n)
          + (5 * (1 + rate_hi * (Rtt_max + t0)) * ℓ * C_lvl) / T n := fun n => by
      have hTn_ne : T n ≠ 0 := (zero_lt_one.trans (hT_pos n)).ne'
      dsimp only [K_ub]; field_simp [hTn_ne]; ring
    simp_rw [hrew]
    simpa only [mul_one, add_zero] using
      (tendsto_const_nhds.mul hJ_rat).add (tendsto_const_nhds.div_atTop hT_tendsto)
  exact ⟨hT_tendsto, hlim_ratio, hlim_blk, hlim_K⟩

/-- Helper: per-grid `(ℓ, M, C_cap)` long-run lower bound via Reverse Fatou (`T → ∞`). -/
private theorem joint_level_lower_fixed_grid [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} {world : Ω → World H R}
    (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    {lookahead : ℕ+} {c : Weights} {u : ℝ} {Msg : Type} {τ : Solution H R Msg}
    (hτ : Compared m f lookahead c u Msg τ)
    {wM C_cap C_lvl ℓ : ℝ} {M : ℕ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hwM : 0 ≤ wM)
    (hC : 0 ≤ C_lvl) (hCcap : 0 ≤ C_cap) (hℓ : 0 < ℓ) (hM : 1 ≤ M)
    (hℓ_rtt : ∀ r : Fin R, m.host r ≠ m.sender → ℓ ≤ f.roundTrip m.sender (m.host r))
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hwM_budget : wM + (bridgeMissCoeff m.clockTolerance u + Real.exp m.clockTolerance) * C_lvl / m.rate
        + ℓ * C_lvl ≤ (c.missed : ℝ)) :
    (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        (if m.host r = m.sender then (c.missed : ℝ≥0∞) * rxXrunRateLower m f r
         else remoteLevelFloorDisc m f c wM c.discontinuities u C_cap C_lvl ℓ M r)
      ≤ τ.leastExpectedCost P world lookahead c
        + ENNReal.ofReal (bridgeRateErr m c C_lvl u)
        + ENNReal.ofReal (5 * m.rate * Real.exp m.clockTolerance * ℓ * C_lvl) := by
  classical
  have hprob := hD.prob
  have hm := hD.aemeasurable
  obtain ⟨S, G, N, hSm, hGm, hNm, hN0, hNok⟩ := exists_measurableSG_of_compared hτ hex
  have hN0P : P (D ⁻¹' N) = 0 := hN0 Ω P D hD
  have hN_ae : ∀ᵐ ω ∂P, D ω ∉ N := by
    rw [ae_iff]
    have hset : {ω | ¬ D ω ∉ N} = D ⁻¹' N := by ext ω; simp
    rw [hset]; exact hN0P
  set t0 := allStartMax m f hR
  set Δ₀ := Real.exp m.clockTolerance / m.rate
  set ρ_lo := m.rate * Real.exp (-m.clockTolerance)
  set Rtt_max := maxHostRtt m f
  have ht0_nn : 0 ≤ t0 := allStartMax_nonneg m f hR
  have hΔ₀ : 0 < Δ₀ := div_pos (Real.exp_pos _) m.rate_pos
  have hρlo : 0 < ρ_lo := mul_pos m.rate_pos (Real.exp_pos _)
  have hRtt_pos : 0 < Rtt_max := maxHostRtt_pos m f
  have hBposR : ∀ r : Fin R, (0 : ℝ) < (m.devBlockSize (some (m.device r)) : ℝ) := fun r => by
    exact_mod_cast m.devBlockSize_pos (some (m.device r))
  -- Deterministic grid schedule indexed by `n : ℕ` (`T n → ∞`):
  set J₀ : ℕ := ⌊(t0 + Δ₀) / ℓ⌋₊ + 2
  set padJ : ℕ := ⌊(Rtt_max + Δ₀) / ℓ⌋₊ + 2
  let J₁ : ℕ → ℕ := fun n => J₀ + n + 1
  let J : ℕ → ℕ := fun n => J₁ n + padJ
  let T : ℕ → ℝ := fun n => ((J n + M : ℕ) : ℝ) * ℓ + Rtt_max + Δ₀ + 1
  let nBlk : Fin R → ℕ → ℕ := fun r n => ⌊(T n - t0) * ρ_lo / (m.devBlockSize (some (m.device r)) : ℝ)⌋₊
  let K_ub : ℕ → ℝ := fun n =>
    1 + m.rate * Real.exp m.clockTolerance * ((J n : ℝ) * ℓ + Rtt_max + t0)
  have hJ₀_lo : t0 + Δ₀ < (J₀ : ℝ) * ℓ := by
    have h1 : (t0 + Δ₀) / ℓ < (J₀ : ℝ) := by
      dsimp only [J₀]; push_cast; linarith [Nat.lt_floor_add_one ((t0 + Δ₀) / ℓ)]
    exact (div_lt_iff₀ hℓ).mp h1
  obtain ⟨hT_tendsto, hlim_ratio, _, hlim_K⟩ :=
    grid_schedule_limits (rate_hi := m.rate * Real.exp m.clockTolerance) (C_lvl := C_lvl)
      hℓ hρlo (hBposR ⟨0, hR⟩) J₀ padJ M hJ₀_lo ht0_nn hRtt_pos hΔ₀
  have hlim_blk : ∀ r : Fin R, Tendsto (fun n : ℕ => (nBlk r n : ℝ) / T n) atTop
      (𝓝 (ρ_lo / (m.devBlockSize (some (m.device r)) : ℝ))) := fun r =>
    (grid_schedule_limits (rate_hi := m.rate * Real.exp m.clockTolerance) (C_lvl := C_lvl)
      hℓ hρlo (hBposR r) J₀ padJ M hJ₀_lo ht0_nn hRtt_pos hΔ₀).2.2.1
  have hJ₁_J : ∀ n r, (J₁ n : ℝ) * ℓ + f.roundTrip m.sender (m.host r) + Δ₀ < (J n : ℝ) * ℓ := by
    intro n r
    have h1 : (Rtt_max + Δ₀) / ℓ < (padJ : ℝ) := by
      dsimp only [padJ]; push_cast; linarith [Nat.lt_floor_add_one ((Rtt_max + Δ₀) / ℓ)]
    have h2 : Rtt_max + Δ₀ < (padJ : ℝ) * ℓ := (div_lt_iff₀ hℓ).mp h1
    have h3 : f.roundTrip m.sender (m.host r) ≤ Rtt_max := le_maxHostRtt m f (m.host r)
    dsimp only [J]; push_cast; nlinarith
  have hJT : ∀ n r, ((J n + M : ℕ) : ℝ) * ℓ + f.roundTrip m.sender (m.host r) + Δ₀ < T n := by
    intro n r
    have h3 : f.roundTrip m.sender (m.host r) ≤ Rtt_max := le_maxHostRtt m f (m.host r)
    dsimp only [T]; linarith
  have hT_gt_t0 : ∀ n, t0 + 1 < T n := fun n => by
    have hJ0_le : (J₀ : ℝ) * ℓ ≤ ((J n + M : ℕ) : ℝ) * ℓ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show J₀ ≤ J n + M by dsimp only [J, J₁]; omega)) hℓ.le
    dsimp only [T]; linarith
  have hT_pos : ∀ n, 1 < T n := fun n => by linarith [hT_gt_t0 n]
  have hnBlk_le : ∀ r n, t0 + ((nBlk r n * m.devBlockSize (some (m.device r)) : ℕ) : ℝ) / ρ_lo ≤ T n := fun r n => by
    have hpos_num : 0 ≤ (T n - t0) * ρ_lo / (m.devBlockSize (some (m.device r)) : ℝ) :=
      div_nonneg (mul_nonneg (by linarith [hT_gt_t0 n]) hρlo.le) (hBposR r).le
    have hfl := Nat.floor_le hpos_num
    have hmul : (nBlk r n : ℝ) * (m.devBlockSize (some (m.device r)) : ℝ) ≤ (T n - t0) * ρ_lo :=
      (le_div_iff₀ (hBposR r)).mp hfl
    have hdiv : ((nBlk r n * m.devBlockSize (some (m.device r)) : ℕ) : ℝ) / ρ_lo ≤ T n - t0 := by
      rw [Nat.cast_mul]; exact (div_le_iff₀ hρlo).mpr hmul
    linarith
  -- Uniform finite cap on `(R⁻¹ ∑ r, obs r n ω) / T n`!
  let capR : ℕ → ℝ≥0∞ := fun n =>
    ENNReal.ofReal (C_lvl * (T n + t0) + (J n : ℝ) * C_cap
      + ((J₁ n - J₀ : ℕ) : ℝ) * ℓ * C_lvl)
  let obs : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
      if m.host r = m.sender then localHorizonObs m f (c.missed : ℝ) r (nBlk r n) (D ω)
      else remoteHorizonObs m f c wM (c.discontinuities : ℝ) u C_cap C_lvl ℓ M r S G
        J₀ (J₁ n) (J n) (capR n) (D ω)) / ENNReal.ofReal (T n)
  set M_bd : ℝ := C_lvl * (2 + t0) + C_cap / ℓ + (c.missed : ℝ) * ρ_lo + 1
  have hM_bound : ∀ n ω, obs n ω ≤ ENNReal.ofReal M_bd := by
    intro n ω
    have hTn : 1 < T n := hT_pos n
    have hTn0 : 0 < T n := zero_lt_one.trans hTn
    have hJ_le_T : (J n : ℝ) * ℓ ≤ T n := by
      have h1 : (J n : ℝ) * ℓ ≤ ((J n + M : ℕ) : ℝ) * ℓ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right (J n) M) hℓ.le
      dsimp only [T]; linarith
    have hJ_div : (J n : ℝ) ≤ T n / ℓ := (le_div_iff₀ hℓ).mpr hJ_le_T
    have hJ1_le : ((J₁ n - J₀ : ℕ) : ℝ) * ℓ ≤ T n := by
      have h1 : ((J₁ n - J₀ : ℕ) : ℝ) ≤ (J n : ℝ) := by
        exact_mod_cast (show J₁ n - J₀ ≤ J n by dsimp only [J, J₁]; omega)
      nlinarith
    have hcap_le : capR n ≤ ENNReal.ofReal (M_bd * T n) := by
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : (J n : ℝ) * C_cap ≤ (C_cap / ℓ) * T n := by
        have := mul_le_mul_of_nonneg_right hJ_div hCcap; linarith [show T n / ℓ * C_cap = C_cap / ℓ * T n by ring]
      have h1t : T n + t0 ≤ (1 + t0) * T n := by nlinarith
      have h2 : C_lvl * (T n + t0) ≤ C_lvl * (1 + t0) * T n :=
        (mul_le_mul_of_nonneg_left h1t hC).trans_eq (by ring)
      have h3 : 0 ≤ (c.missed : ℝ) * ρ_lo * T n := by positivity
      dsimp only [M_bd]; nlinarith
    have hloc_le : ∀ r, localHorizonObs m f (c.missed : ℝ) r (nBlk r n) (D ω)
        ≤ ENNReal.ofReal (M_bd * T n) := fun r => by
      refine (localHorizonObs_le_cap m f (c.missed : ℝ) r (nBlk r n) (D ω)).trans ?_
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul c.missed.coe_nonneg]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : ((nBlk r n * m.devBlockSize (some (m.device r)) : ℕ) : ℝ) ≤ ρ_lo * T n := by
        have := hnBlk_le r n
        have h2 : ((nBlk r n * m.devBlockSize (some (m.device r)) : ℕ) : ℝ) / ρ_lo ≤ T n := by linarith
        exact (div_le_iff₀ hρlo).mp h2 |>.trans_eq (by ring)
      rw [Nat.cast_mul] at h1
      have h2 : (c.missed : ℝ) * ((nBlk r n : ℝ) * (m.devBlockSize (some (m.device r)) : ℝ)) ≤ (c.missed : ℝ) * ρ_lo * T n := by
        nlinarith [c.missed.coe_nonneg]
      have h3 : 0 ≤ (C_lvl * (2 + t0) + C_cap / ℓ + 1) * T n := by positivity
      dsimp only [M_bd]; linarith
    have hRne : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
    have hRtop : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
    have hsum_le : (∑ r : Fin R,
          if m.host r = m.sender then localHorizonObs m f (c.missed : ℝ) r (nBlk r n) (D ω)
          else remoteHorizonObs m f c wM (c.discontinuities : ℝ) u C_cap C_lvl ℓ M r S G
            J₀ (J₁ n) (J n) (capR n) (D ω))
        ≤ (R : ℝ≥0∞) * ENNReal.ofReal (M_bd * T n) := by
      calc _ ≤ ∑ _r : Fin R, ENNReal.ofReal (M_bd * T n) := Finset.sum_le_sum fun r _ => by
            split_ifs
            · exact hloc_le r
            · exact (min_le_right _ _).trans hcap_le
        _ = (R : ℝ≥0∞) * ENNReal.ofReal (M_bd * T n) := by
            simp [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    dsimp only [obs]
    rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hTn0).ne' ENNReal.ofReal_ne_top,
      ← ENNReal.ofReal_mul (by dsimp only [M_bd]; positivity)]
    calc (R : ℝ≥0∞)⁻¹ * _ ≤ (R : ℝ≥0∞)⁻¹ * ((R : ℝ≥0∞) * ENNReal.ofReal (M_bd * T n)) :=
          mul_le_mul_right hsum_le _
      _ = ENNReal.ofReal (M_bd * T n) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hRne hRtop, one_mul]
  -- Pointwise a.s. `limsup_n (obs n ω) ≤ τ.cost (world ω) lookahead c + bridgeRateErr`.
  have hcost_ae : ∀ᵐ ω ∂P, ∀ n, obs n ω
      ≤ (world ω).accruedCost (τ.plays (world ω) lookahead) c (T n) / ENNReal.ofReal (T n)
        + ENNReal.ofReal ((bridgeRateErr m c C_lvl u * (T n + t0) + bridgeConst m c C_lvl u) / T n) := by
    filter_upwards [hD.ae_regular, hN_ae] with ω hd hNotN
    have hs := hD.shaped ω
    have hw_eq : world ω = drawWorld m f hex (D ω) hd := (hB ω).eq_drawWorld hex hd
    have hok := hNok (D ω) hd hs hNotN
    have hpt : ∀ n, obs n ω
        ≤ ((c.latency : ℝ≥0∞) * (world ω).accruedFrames ((world ω).latencyCost (τ.plays (world ω) lookahead)) (T n)
            + (c.tracking : ℝ≥0∞) * (world ω).accruedFrames ((world ω).trackingCost (τ.plays (world ω) lookahead)) (T n)
            + (c.missed : ℝ≥0∞) * (world ω).accruedOutputs (fun r k => (missedAt (τ.plays (world ω) lookahead r) k : ℝ≥0∞)) (T n)
            + (c.discontinuities : ℝ≥0∞) * (world ω).accruedOutputs (fun r k => (discontinuityAt (τ.plays (world ω) lookahead r) k : ℝ≥0∞)) (T n))
            / ENNReal.ofReal (T n)
          + ENNReal.ofReal ((bridgeRateErr m c C_lvl u * (T n + t0) + bridgeConst m c C_lvl u) / T n) := by
      intro n
      have hTn0 : 0 < T n := zero_lt_one.trans (hT_pos n)
      set w := drawWorld m f hex (D ω) hd
      set plays := τ.plays w lookahead
      have hR_sum : ∑ r : Fin R,
            (if m.host r = m.sender then localHorizonObs m f (c.missed : ℝ) r (nBlk r n) (D ω)
             else remoteHorizonObs m f c wM (c.discontinuities : ℝ) u C_cap C_lvl ℓ M r S G
               J₀ (J₁ n) (J n) (capR n) (D ω))
          ≤ (c.latency : ℝ≥0∞) * (∑ r : Fin R, ∑' m', if w.source.capture m' < T n then
                w.latencyAt plays r m' * ENNReal.ofReal (w.source.capture (m' + 1) - w.source.capture m') else 0)
            + (c.tracking : ℝ≥0∞) * (∑ r : Fin R, ∑' m', if w.source.capture m' < T n then
                w.trackingAt plays r m' * ENNReal.ofReal (w.source.capture (m' + 1) - w.source.capture m') else 0)
            + (c.missed : ℝ≥0∞) * (∑ r : Fin R, ∑' k, if (w.speaker r).out k < T n then (missedAt (plays r) k : ℝ≥0∞) else 0)
            + (c.discontinuities : ℝ≥0∞) * (∑ r : Fin R, ∑' k, if (w.speaker r).out k < T n then (discontinuityAt (plays r) k : ℝ≥0∞) else 0)
            + (R : ℝ≥0∞) * ENNReal.ofReal (bridgeRateErr m c C_lvl u * (T n + t0) + bridgeConst m c C_lvl u) := by
        have hper_r : ∀ r : Fin R,
            (if m.host r = m.sender then localHorizonObs m f (c.missed : ℝ) r (nBlk r n) (D ω)
             else remoteHorizonObs m f c wM (c.discontinuities : ℝ) u C_cap C_lvl ℓ M r S G
               J₀ (J₁ n) (J n) (capR n) (D ω))
            ≤ (c.latency : ℝ≥0∞) * (∑' m', if w.source.capture m' < T n then
                  w.latencyAt plays r m' * ENNReal.ofReal (w.source.capture (m' + 1) - w.source.capture m') else 0)
              + (c.tracking : ℝ≥0∞) * (∑' m', if w.source.capture m' < T n then
                  w.trackingAt plays r m' * ENNReal.ofReal (w.source.capture (m' + 1) - w.source.capture m') else 0)
              + (c.missed : ℝ≥0∞) * (∑' k, if (w.speaker r).out k < T n then (missedAt (plays r) k : ℝ≥0∞) else 0)
              + (c.discontinuities : ℝ≥0∞) * (∑' k, if (w.speaker r).out k < T n then (discontinuityAt (plays r) k : ℝ≥0∞) else 0)
              + ENNReal.ofReal (bridgeRateErr m c C_lvl u * (T n + t0) + bridgeConst m c C_lvl u) := by
          intro r
          by_cases hr : m.host r = m.sender
          · rw [ite_eq_left hr]
            have hloc := localHorizonObs_le_accrued (wM_loc := (c.missed : ℝ)) hex hR hd hs τ lookahead
              (hok.2.2.2 (m.host r)) (hnBlk_le r n)
            rw [ENNReal.ofReal_coe_nnreal] at hloc
            exact hloc.trans (le_add_right (le_add_right le_add_self))
          · rw [ite_eq_right hr]
            have hrem := remoteHorizonObs_le_accrued (C_cap := C_cap) hex hR hd hs τ lookahead c hu0 hu1 hC hℓ hM hr
              hpos hτ.carriesFrames (hok.1 r) hok.2.1 (hok.2.2.1 r) hok.2.2.2
              (show J₀ ≤ J₁ n by dsimp only [J₁]; omega)
              (show J₁ n ≤ J n by dsimp only [J]; omega)
              hJ₀_lo (hJT n r) hwM_budget le_rfl hwM (capR n)
            dsimp only at hrem
            refine hrem.trans_eq ?_
            rw [add_assoc, ← ENNReal.ofReal_add
              (mul_nonneg (bridgeRateErr_nonneg m c hC) (by linarith)) (bridgeConst_nonneg m c hC hu1)]
        calc _ ≤ ∑ r : Fin R, ((c.latency : ℝ≥0∞) * (∑' m', if w.source.capture m' < T n then
                    w.latencyAt plays r m' * ENNReal.ofReal (w.source.capture (m' + 1) - w.source.capture m') else 0)
                  + (c.tracking : ℝ≥0∞) * (∑' m', if w.source.capture m' < T n then
                    w.trackingAt plays r m' * ENNReal.ofReal (w.source.capture (m' + 1) - w.source.capture m') else 0)
                  + (c.missed : ℝ≥0∞) * (∑' k, if (w.speaker r).out k < T n then (missedAt (plays r) k : ℝ≥0∞) else 0)
                  + (c.discontinuities : ℝ≥0∞) * (∑' k, if (w.speaker r).out k < T n then (discontinuityAt (plays r) k : ℝ≥0∞) else 0)
                  + ENNReal.ofReal (bridgeRateErr m c C_lvl u * (T n + t0) + bridgeConst m c C_lvl u)) :=
              Finset.sum_le_sum fun r _ => hper_r r
          _ = _ := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
      -- Swap `∑ r` with `∑' m'` inside `accruedFrames (latencyCost / trackingCost)`!
      have hlat_eq : (R : ℝ≥0∞)⁻¹ * (∑ r : Fin R, ∑' m', if w.source.capture m' < T n then
            w.latencyAt plays r m' * ENNReal.ofReal (w.source.capture (m' + 1) - w.source.capture m') else 0)
          = w.accruedFrames (w.latencyCost plays) (T n) := by
        unfold World.accruedFrames World.latencyCost
        rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable), ← ENNReal.tsum_mul_left]
        congr 1; funext m'
        by_cases hc : w.source.capture m' < T n
        · simp only [ite_eq_left hc, ← Finset.sum_mul, mul_assoc]
        · simp [ite_eq_right hc]
      have htrk_eq : (R : ℝ≥0∞)⁻¹ * (∑ r : Fin R, ∑' m', if w.source.capture m' < T n then
            w.trackingAt plays r m' * ENNReal.ofReal (w.source.capture (m' + 1) - w.source.capture m') else 0)
          = w.accruedFrames (w.trackingCost plays) (T n) := by
        unfold World.accruedFrames World.trackingCost
        rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable), ← ENNReal.tsum_mul_left]
        congr 1; funext m'
        by_cases hc : w.source.capture m' < T n
        · simp only [ite_eq_left hc, ← Finset.sum_mul, mul_assoc]
        · simp [ite_eq_right hc]
      have hRne : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
      have hRtop : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
      dsimp only [obs]
      rw [hw_eq]
      calc _ ≤ ((R : ℝ≥0∞)⁻¹ * ((c.latency : ℝ≥0∞) * (∑ r : Fin R, ∑' m', if w.source.capture m' < T n then
                    w.latencyAt plays r m' * ENNReal.ofReal (w.source.capture (m' + 1) - w.source.capture m') else 0)
                  + (c.tracking : ℝ≥0∞) * (∑ r : Fin R, ∑' m', if w.source.capture m' < T n then
                    w.trackingAt plays r m' * ENNReal.ofReal (w.source.capture (m' + 1) - w.source.capture m') else 0)
                  + (c.missed : ℝ≥0∞) * (∑ r : Fin R, ∑' k, if (w.speaker r).out k < T n then (missedAt (plays r) k : ℝ≥0∞) else 0)
                  + (c.discontinuities : ℝ≥0∞) * (∑ r : Fin R, ∑' k, if (w.speaker r).out k < T n then (discontinuityAt (plays r) k : ℝ≥0∞) else 0)
                  + (R : ℝ≥0∞) * ENNReal.ofReal (bridgeRateErr m c C_lvl u * (T n + t0) + bridgeConst m c C_lvl u)))
                / ENNReal.ofReal (T n) :=
            ENNReal.div_le_div_right (mul_le_mul_right hR_sum _) _
        _ = ((c.latency : ℝ≥0∞) * w.accruedFrames (w.latencyCost plays) (T n)
              + (c.tracking : ℝ≥0∞) * w.accruedFrames (w.trackingCost plays) (T n)
              + (c.missed : ℝ≥0∞) * w.accruedOutputs (fun r k => (missedAt (plays r) k : ℝ≥0∞)) (T n)
              + (c.discontinuities : ℝ≥0∞) * w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) (T n))
              / ENNReal.ofReal (T n)
            + ENNReal.ofReal ((bridgeRateErr m c C_lvl u * (T n + t0) + bridgeConst m c C_lvl u) / T n) := by
            rw [mul_add, mul_add, mul_add, mul_add, ← mul_assoc ((R : ℝ≥0∞)⁻¹) (R : ℝ≥0∞),
              ENNReal.inv_mul_cancel hRne hRtop, one_mul,
              mul_left_comm ((R : ℝ≥0∞)⁻¹) (c.latency : ℝ≥0∞), hlat_eq,
              mul_left_comm ((R : ℝ≥0∞)⁻¹) (c.tracking : ℝ≥0∞), htrk_eq,
              mul_left_comm ((R : ℝ≥0∞)⁻¹) (c.missed : ℝ≥0∞),
              mul_left_comm ((R : ℝ≥0∞)⁻¹) (c.discontinuities : ℝ≥0∞),
              ENNReal.add_div, ENNReal.ofReal_div_of_pos hTn0]
            rfl
    let costNum : ℝ → ℝ≥0∞ := fun t =>
      (c.latency : ℝ≥0∞) * (world ω).accruedFrames ((world ω).latencyCost (τ.plays (world ω) lookahead)) t
        + (c.tracking : ℝ≥0∞) * (world ω).accruedFrames ((world ω).trackingCost (τ.plays (world ω) lookahead)) t
        + (c.missed : ℝ≥0∞) * (world ω).accruedOutputs (fun r k => (missedAt (τ.plays (world ω) lookahead r) k : ℝ≥0∞)) t
        + (c.discontinuities : ℝ≥0∞) * (world ω).accruedOutputs (fun r k => (discontinuityAt (τ.plays (world ω) lookahead r) k : ℝ≥0∞)) t
    have hpart : ∀ t, costNum t
        ≤ (world ω).accruedCost (τ.plays (world ω) lookahead) c t := fun t => by
      dsimp only [costNum]
      unfold World.accruedCost
      exact add_le_add
        (add_le_add ((add_le_add le_add_self le_rfl).trans le_self_add) le_rfl) le_rfl
    exact fun n => (hpt n).trans (add_le_add (ENNReal.div_le_div_right (hpart _) _) le_rfl)
  have herr_lim : Tendsto (fun n => ENNReal.ofReal ((bridgeRateErr m c C_lvl u * (T n + t0)
        + bridgeConst m c C_lvl u) / T n)) atTop (𝓝 (ENNReal.ofReal (bridgeRateErr m c C_lvl u))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    have hrew : ∀ n, (bridgeRateErr m c C_lvl u * (T n + t0) + bridgeConst m c C_lvl u) / T n
        = bridgeRateErr m c C_lvl u
          + (bridgeRateErr m c C_lvl u * t0 + bridgeConst m c C_lvl u) / T n := fun n => by
      have hne : T n ≠ 0 := (zero_lt_one.trans (hT_pos n)).ne'
      field_simp [hne]; ring
    simp_rw [hrew]
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hT_tendsto)
  -- Lower bound `∫⁻ ω, obs n ω ∂P` at each `n` using `remote_horizon_lower` + `local_horizon_expectation`!
  have hobs_int_ge : ∀ n,
      (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          (if m.host r = m.sender then
            ENNReal.ofReal ((nBlk r n : ℝ) / T n) * ((c.missed : ℝ≥0∞) * ∑ j ∈ Finset.range (m.devBlockSize (some (m.device r))),
              rxSampleMissProb m f r (Real.exp m.clockTolerance * (m.speakerLead r + (j : ℝ) / m.rate)))
           else
            ENNReal.ofReal (((J₁ n - J₀ : ℕ) : ℝ) * ℓ / T n)
              * remoteLevelFloorDisc m f c wM c.discontinuities u C_cap C_lvl ℓ M r)
        ≤ (∫⁻ ω, obs n ω ∂P) + ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl / T n) := by
    intro n
    have hTn0 : 0 < T n := zero_lt_one.trans (hT_pos n)
    have hTn_ne : ENNReal.ofReal (T n) ≠ 0 := (ENNReal.ofReal_pos.mpr hTn0).ne'
    have hdiv_eq : ∫⁻ ω, obs n ω ∂P
        = ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            ∫⁻ ω, (if m.host r = m.sender then localHorizonObs m f (c.missed : ℝ) r (nBlk r n) (D ω)
              else remoteHorizonObs m f c wM (c.discontinuities : ℝ) u C_cap C_lvl ℓ M r S G
                J₀ (J₁ n) (J n) (capR n) (D ω)) ∂P) / ENNReal.ofReal (T n) := by
      dsimp only [obs]
      simp_rw [div_eq_mul_inv]
      rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hTn_ne),
        lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hR.ne')),
        lintegral_finsetSum' _ fun r _ => by
          by_cases hr : m.host r = m.sender
          · simp_rw [ite_eq_left hr]
            exact (measurable_localHorizonObs m f (c.missed : ℝ) r (nBlk r n)).comp_aemeasurable hm
          · simp_rw [ite_eq_right hr]
            exact (measurable_remoteHorizonObs m f c wM (c.discontinuities : ℝ) u C_cap C_lvl ℓ M r
              hSm hGm J₀ (J₁ n) (J n) (capR n)).comp_aemeasurable hm]
    rw [hdiv_eq]
    have hper_r : ∀ r : Fin R,
        (if m.host r = m.sender then
          ENNReal.ofReal ((nBlk r n : ℝ) / T n) * ((c.missed : ℝ≥0∞) * ∑ j ∈ Finset.range (m.devBlockSize (some (m.device r))),
            rxSampleMissProb m f r (Real.exp m.clockTolerance * (m.speakerLead r + (j : ℝ) / m.rate)))
         else
          ENNReal.ofReal (((J₁ n - J₀ : ℕ) : ℝ) * ℓ / T n)
            * remoteLevelFloorDisc m f c wM c.discontinuities u C_cap C_lvl ℓ M r)
        ≤ (∫⁻ ω, (if m.host r = m.sender then localHorizonObs m f (c.missed : ℝ) r (nBlk r n) (D ω)
            else remoteHorizonObs m f c wM (c.discontinuities : ℝ) u C_cap C_lvl ℓ M r S G
              J₀ (J₁ n) (J n) (capR n) (D ω)) ∂P) / ENNReal.ofReal (T n)
          + ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl / T n) := by
      intro r
      by_cases hr : m.host r = m.sender
      · rw [ite_eq_left hr]; simp_rw [ite_eq_left hr]
        rw [local_horizon_expectation hD (c.missed : ℝ) r (nBlk r n),
          ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_div_of_pos hTn0, ENNReal.ofReal_natCast]
        refine le_trans ?_ le_self_add
        rw [div_eq_mul_inv, div_eq_mul_inv]; exact le_of_eq (by ring)
      · rw [ite_eq_right hr]; simp_rw [ite_eq_right hr]
        have hrem := remote_horizon_lower hex hR hD τ lookahead c hu0 hu1 hwM
          c.discontinuities.coe_nonneg hC hCcap hℓ hM hr (hℓ_rtt r hr) hτ.carriesFrames
          hSm hGm hNm hN0P hNok (show J₀ ≤ J₁ n by dsimp only [J₁]; omega)
          (show J₁ n ≤ J n by dsimp only [J]; omega) hJ₀_lo (hJ₁_J n r) (hJT n r)
        dsimp only at hrem
        have hKub_le : ENNReal.ofReal (5 * (1 + m.rate * Real.exp m.clockTolerance
              * ((J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r) + t0)) * ℓ * C_lvl)
            ≤ ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : f.roundTrip m.sender (m.host r) ≤ Rtt_max := le_maxHostRtt m f (m.host r)
          have h2 : 0 ≤ m.rate * Real.exp m.clockTolerance := mul_nonneg m.rate_pos.le (Real.exp_pos _).le
          have h3 : 0 ≤ ℓ * C_lvl := mul_nonneg hℓ.le hC
          have h4 : 1 + m.rate * Real.exp m.clockTolerance
              * ((J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r) + t0) ≤ K_ub n := by
            dsimp only [K_ub]; nlinarith
          have h5 : (5 * (1 + m.rate * Real.exp m.clockTolerance
              * ((J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r) + t0))) * (ℓ * C_lvl)
              ≤ (5 * K_ub n) * (ℓ * C_lvl) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by norm_num)) h3
          linarith
        have hrem2 := hrem.trans (add_le_add le_rfl hKub_le)
        have hdiv := ENNReal.div_le_div_right hrem2 (ENNReal.ofReal (T n))
        rw [ENNReal.add_div, ← ENNReal.ofReal_div_of_pos hTn0] at hdiv
        refine le_trans ?_ hdiv
        rw [ENNReal.ofReal_div_of_pos hTn0, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
    have hRne : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
    have hRtop : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
    calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, _
        ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            ((∫⁻ ω, (if m.host r = m.sender then localHorizonObs m f (c.missed : ℝ) r (nBlk r n) (D ω)
              else remoteHorizonObs m f c wM (c.discontinuities : ℝ) u C_cap C_lvl ℓ M r S G
                J₀ (J₁ n) (J n) (capR n) (D ω)) ∂P) / ENNReal.ofReal (T n)
              + ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl / T n)) :=
          mul_le_mul_right (Finset.sum_le_sum fun r _ => hper_r r) _
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_add, ← mul_assoc ((R : ℝ≥0∞)⁻¹) (R : ℝ≥0∞),
            ENNReal.inv_mul_cancel hRne hRtop, one_mul]
          congr 1
          simp_rw [div_eq_mul_inv]
          rw [← Finset.sum_mul, mul_assoc]
  -- Check finiteness of each speaker's floor term so `Tendsto.mul_const` applies!
  have hrx_fin : ∀ r : Fin R, (c.missed : ℝ≥0∞) * ∑ j ∈ Finset.range (m.devBlockSize (some (m.device r))),
      rxSampleMissProb m f r (Real.exp m.clockTolerance * (m.speakerLead r + (j : ℝ) / m.rate)) ≠ ⊤ := by
    intro r
    have hprob1 : ∀ j : ℕ, rxSampleMissProb m f r (Real.exp m.clockTolerance * (m.speakerLead r + (j : ℝ) / m.rate)) ≤ 1 := fun j => by
      have _ := f.deviceJitterLaw_prob (some (m.device r))
      have _ := f.hostPauseLength_prob (m.host r)
      have _ : IsProbabilityMeasure (GenerativeWorld.cellsLaw
          (Real.toNNReal (f.hostPauseRate (m.host r))) (f.hostPauseLength (m.host r))) := by
        unfold GenerativeWorld.cellsLaw; infer_instance
      calc _ ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂(f.deviceJitterLaw (some (m.device r))) := lintegral_mono fun _ => prob_le_one
        _ = 1 := by rw [lintegral_const, measure_univ, mul_one]
    have hsum_le : ∑ j ∈ Finset.range (m.devBlockSize (some (m.device r))),
        rxSampleMissProb m f r (Real.exp m.clockTolerance * (m.speakerLead r + (j : ℝ) / m.rate))
          ≤ (m.devBlockSize (some (m.device r)) : ℝ≥0∞) := by
      calc _ ≤ ∑ _j ∈ Finset.range (m.devBlockSize (some (m.device r))), (1 : ℝ≥0∞) := Finset.sum_le_sum fun j _ => hprob1 j
        _ = (m.devBlockSize (some (m.device r)) : ℝ≥0∞) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hsum_fin : ∑ j ∈ Finset.range (m.devBlockSize (some (m.device r))),
        rxSampleMissProb m f r (Real.exp m.clockTolerance * (m.speakerLead r + (j : ℝ) / m.rate)) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.natCast_ne_top (m.devBlockSize (some (m.device r)))) hsum_le
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top hsum_fin
  have hrem_fin : ∀ r : Fin R, remoteLevelFloorDisc m f c wM c.discontinuities u C_cap C_lvl ℓ M r ≠ ⊤ := by
    intro r
    unfold remoteLevelFloorDisc
    by_cases hr : m.host r = m.sender
    · rw [ite_eq_left hr]; simp
    · rw [ite_eq_right hr]; dsimp only
      have _ : IsProbabilityMeasure (betaMeasure (m.pairShape m.sender (m.host r)) (m.pairShape m.sender (m.host r))) :=
        isProbabilityMeasureBeta (m.pairShape_pos _ _) (m.pairShape_pos _ _)
      refine ne_top_of_le_ne_top (b := ENNReal.ofReal C_lvl) ENNReal.ofReal_ne_top ?_
      calc _ ≤ ∫⁻ _, ENNReal.ofReal C_lvl
                ∂(betaMeasure (m.pairShape m.sender (m.host r)) (m.pairShape m.sender (m.host r))) := by
            refine lintegral_mono fun x => ?_
            have h3 := v3Disc_le_cap (wM := wM) (wD := c.discontinuities) (C_cap := C_cap)
              m f c hC hℓ.le hu0 hu1 M r (x * f.roundTrip m.sender (m.host r))
            have h2 := (v2Disc_le_v3Disc m f c wM c.discontinuities u C_cap C_lvl ℓ M r _).trans h3
            have h1 := (v1Disc_le_v2Disc m f c wM c.discontinuities u C_cap C_lvl ℓ M r _).trans h2
            calc _ ≤ ENNReal.ofReal (1 - hostClearProb m f r) * ENNReal.ofReal C_lvl
                    + ENNReal.ofReal (hostClearProb m f r * (1 - linkIdleProb m f r)) * ENNReal.ofReal C_lvl
                    + ENNReal.ofReal (hostClearProb m f r * linkIdleProb m f r) * ENNReal.ofReal C_lvl :=
                  add_le_add (add_le_add (mul_le_mul_right h1 _) (mul_le_mul_right h2 _)) (mul_le_mul_right h3 _)
              _ = (ENNReal.ofReal (1 - hostClearProb m f r)
                    + ENNReal.ofReal (hostClearProb m f r * (1 - linkIdleProb m f r))
                    + ENNReal.ofReal (hostClearProb m f r * linkIdleProb m f r)) * ENNReal.ofReal C_lvl := by ring
              _ = ENNReal.ofReal C_lvl := by
                  have hpH0 := (hostClearProb_pos m f r).le
                  have hpH1 := hostClearProb_le_one m f r
                  have hpL0 := (linkIdleProb_pos m f r).le
                  have hpL1 := linkIdleProb_le_one m f r
                  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hpH1) (mul_nonneg hpH0 (sub_nonneg.mpr hpL1)),
                    ← ENNReal.ofReal_add (add_nonneg (sub_nonneg.mpr hpH1) (mul_nonneg hpH0 (sub_nonneg.mpr hpL1)))
                      (mul_nonneg hpH0 hpL0),
                    show (1 - hostClearProb m f r) + hostClearProb m f r * (1 - linkIdleProb m f r)
                      + hostClearProb m f r * linkIdleProb m f r = 1 by ring,
                    ENNReal.ofReal_one, one_mul]
        _ = ENNReal.ofReal C_lvl := by rw [lintegral_const, measure_univ, mul_one]
  have hlhs_lim : Tendsto (fun n : ℕ =>
        (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          (if m.host r = m.sender then
            ENNReal.ofReal ((nBlk r n : ℝ) / T n) * ((c.missed : ℝ≥0∞) * ∑ j ∈ Finset.range (m.devBlockSize (some (m.device r))),
              rxSampleMissProb m f r (Real.exp m.clockTolerance * (m.speakerLead r + (j : ℝ) / m.rate)))
           else
            ENNReal.ofReal (((J₁ n - J₀ : ℕ) : ℝ) * ℓ / T n)
              * remoteLevelFloorDisc m f c wM c.discontinuities u C_cap C_lvl ℓ M r))
      atTop (𝓝 ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        (if m.host r = m.sender then (c.missed : ℝ≥0∞) * rxXrunRateLower m f r
         else remoteLevelFloorDisc m f c wM c.discontinuities u C_cap C_lvl ℓ M r))) := by
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hR.ne')))
    refine tendsto_finsetSum Finset.univ fun r _ => ?_
    by_cases hr : m.host r = m.sender
    · simp_rw [ite_eq_left hr]
      have h1 := ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto _).comp (hlim_blk r))
        (Or.inr (hrx_fin r))
      have hlim_eq : ENNReal.ofReal (ρ_lo / (m.devBlockSize (some (m.device r)) : ℝ))
          * ((c.missed : ℝ≥0∞) * ∑ j ∈ Finset.range (m.devBlockSize (some (m.device r))),
              rxSampleMissProb m f r (Real.exp m.clockTolerance * (m.speakerLead r + (j : ℝ) / m.rate)))
          = (c.missed : ℝ≥0∞) * rxXrunRateLower m f r := by
        unfold rxXrunRateLower; dsimp only [ρ_lo]; ring
      rw [← hlim_eq]
      exact h1.congr fun _ => rfl
    · simp_rw [ite_eq_right hr]
      have h1 := ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto _).comp hlim_ratio)
        (Or.inr (hrem_fin r))
      rw [ENNReal.ofReal_one, one_mul] at h1
      exact h1.congr fun _ => rfl
  have hrf := τ.limsup_lintegral_le_leastExpectedCost (c := c) hT_tendsto
    (M := ENNReal.ofReal M_bd) ENNReal.ofReal_ne_top hM_bound hcost_ae
  rw [herr_lim.limsup_eq] at hrf
  calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        (if m.host r = m.sender then (c.missed : ℝ≥0∞) * rxXrunRateLower m f r
         else remoteLevelFloorDisc m f c wM c.discontinuities u C_cap C_lvl ℓ M r)
      = limsup (fun n => (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          (if m.host r = m.sender then
            ENNReal.ofReal ((nBlk r n : ℝ) / T n) * ((c.missed : ℝ≥0∞) * ∑ j ∈ Finset.range (m.devBlockSize (some (m.device r))),
              rxSampleMissProb m f r (Real.exp m.clockTolerance * (m.speakerLead r + (j : ℝ) / m.rate)))
           else
            ENNReal.ofReal (((J₁ n - J₀ : ℕ) : ℝ) * ℓ / T n)
              * remoteLevelFloorDisc m f c wM c.discontinuities u C_cap C_lvl ℓ M r)) atTop :=
        hlhs_lim.limsup_eq.symm
    _ ≤ limsup (fun n => (∫⁻ ω, obs n ω ∂P) + ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl / T n)) atTop :=
        Filter.limsup_le_limsup (Eventually.of_forall hobs_int_ge)
          (isCoboundedUnder_le_of_le atTop (x := 0) (fun _ => zero_le))
          (isBoundedUnder_of ⟨⊤, fun _ => le_top⟩)
    _ ≤ limsup (fun n => ∫⁻ ω, obs n ω ∂P) atTop
          + limsup (fun n => ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl / T n)) atTop :=
        ennreal_limsup_add_le (fun n => ∫⁻ ω, obs n ω ∂P)
          (fun n => ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl / T n))
    _ = limsup (fun n => ∫⁻ ω, obs n ω ∂P) atTop
          + ENNReal.ofReal (5 * m.rate * Real.exp m.clockTolerance * ℓ * C_lvl) := by
        have h5 : 5 * (m.rate * Real.exp m.clockTolerance) * ℓ * C_lvl
            = 5 * m.rate * Real.exp m.clockTolerance * ℓ * C_lvl := by ring
        rw [hlim_K.limsup_eq, h5]
    _ ≤ _ := add_le_add hrf le_rfl

/-- **Main Stage-2 + Local-Stage-3 lower bound in `StreamingWorld`:**
for every member `f : Member m` (with all fourteen disturbance processes active
simultaneously), every compared solution `τ : Solution H R Msg`, and any level
cap `C_lvl ≥ 0` with `0 < effMissedWeight m c C_lvl u`, the speaker-averaged
joint level-disturbance + local receiver-xrun floor is a lower bound on
`τ.leastExpectedCost` up to the `O(1 / m.rate)` sample-discretization term
`bridgeRateErr m c C_lvl u`. -/
theorem Compared.joint_level_lower_bound [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {world : Ω → World H R} {lookahead : ℕ+} {c : Weights} {u C_lvl : ℝ} {Msg : Type}
    {τ : Solution H R Msg}
    (hτ : Compared m f lookahead c u Msg τ)
    (hW : Holds m f P world)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hC : 0 ≤ C_lvl)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hwM_pos : 0 < effMissedWeight m c C_lvl u) :
    jointLevelAndRxFloor m f c (effMissedWeight m c C_lvl u) (c.missed : ℝ) u C_lvl
      ≤ τ.leastExpectedCost P world lookahead c + ENNReal.ofReal (bridgeRateErr m c C_lvl u) := by
  classical
  obtain ⟨D, hD, hB⟩ := hW
  set wM₀ := effMissedWeight m c C_lvl u
  -- First prove for every `α ∈ (0, 1)` that `ofReal α * jointLevelAndRxFloor wM₀ ≤ RHS`.
  have hα_bound : ∀ α : ℝ, 0 < α → α < 1 →
      ENNReal.ofReal α * jointLevelAndRxFloor m f c wM₀ (c.missed : ℝ) u C_lvl
        ≤ τ.leastExpectedCost P world lookahead c + ENNReal.ofReal (bridgeRateErr m c C_lvl u) := by
    intro α hα0 hα1
    set minRtt : ℝ := Finset.univ.inf' ⟨⟨0, hR⟩, Finset.mem_univ _⟩ (fun r => f.roundTrip m.sender (m.host r))
    have hminRtt_pos : 0 < minRtt := by
      obtain ⟨r, _, hr⟩ := Finset.exists_mem_eq_inf'
        (⟨⟨0, hR⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin R)).Nonempty)
        (fun r => f.roundTrip m.sender (m.host r))
      change minRtt = f.roundTrip m.sender (m.host r) at hr
      rw [hr]; exact f.roundTrip_pos _ _
    have hminRtt_le : ∀ r : Fin R, minRtt ≤ f.roundTrip m.sender (m.host r) := fun r =>
      Finset.inf'_le (fun r' => f.roundTrip m.sender (m.host r')) (Finset.mem_univ r)
    set gap : ℝ := (1 - α) * wM₀
    have hgap_pos : 0 < gap := mul_pos (sub_pos.mpr hα1) hwM_pos
    set ℓ₀ : ℝ := min minRtt (gap / (C_lvl + 1))
    have hℓ₀_pos : 0 < ℓ₀ := lt_min hminRtt_pos (div_pos hgap_pos (by linarith))
    let ℓ : ℕ → ℝ := fun n => ℓ₀ / ((n : ℝ) + 1)
    let M : ℕ → ℕ := fun n => (n + 1) * (n + 1) + 1
    let C : ℕ → ℝ := fun n => (n : ℝ)
    have hℓ_pos : ∀ n, 0 < ℓ n := fun n => div_pos hℓ₀_pos (by positivity)
    have hℓ_le_ℓ₀ : ∀ n, ℓ n ≤ ℓ₀ := fun n => div_le_self hℓ₀_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hℓ_lim : Tendsto ℓ atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat ℓ₀ |>.comp (tendsto_add_atTop_nat 1)).congr fun n => by
        simp only [Function.comp_apply, ℓ, Nat.cast_add, Nat.cast_one]
    have hRM_lim : Tendsto (fun n => ((M n - 1 : ℕ) : ℝ) * ℓ n) atTop atTop := by
      have hrew : ∀ n : ℕ, ((M n - 1 : ℕ) : ℝ) * ℓ n = ((n : ℝ) + 1) * ℓ₀ := fun n => by
        have h1 : M n - 1 = (n + 1) * (n + 1) := by dsimp only [M]; omega
        rw [h1]; dsimp only [ℓ]; push_cast
        have hne : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hne]
      simp_rw [hrew]
      exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hℓ₀_pos
    have hC_lim : Tendsto C atTop atTop := tendsto_natCast_atTop_atTop
    have hgrid : ∀ n : ℕ,
        (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            (if m.host r = m.sender then (c.missed : ℝ≥0∞) * rxXrunRateLower m f r
             else remoteLevelFloorDisc m f c (α * wM₀) c.discontinuities u (C n) C_lvl (ℓ n) (M n) r)
          ≤ τ.leastExpectedCost P world lookahead c
            + ENNReal.ofReal (bridgeRateErr m c C_lvl u)
            + ENNReal.ofReal (5 * m.rate * Real.exp m.clockTolerance * ℓ n * C_lvl) := by
      intro n
      have hℓ_rtt : ∀ r : Fin R, m.host r ≠ m.sender → ℓ n ≤ f.roundTrip m.sender (m.host r) := fun r _ =>
        (hℓ_le_ℓ₀ n).trans ((min_le_left _ _).trans (hminRtt_le r))
      have hℓC : ℓ n * C_lvl ≤ gap := by
        have h1 : ℓ n ≤ gap / (C_lvl + 1) := (hℓ_le_ℓ₀ n).trans (min_le_right _ _)
        have h2 : ℓ n * (C_lvl + 1) ≤ gap := (le_div_iff₀ (by linarith)).mp h1
        nlinarith [hℓ_pos n]
      have hbud : α * wM₀ + (bridgeMissCoeff m.clockTolerance u + Real.exp m.clockTolerance) * C_lvl / m.rate
            + ℓ n * C_lvl ≤ (c.missed : ℝ) := by
        dsimp only [wM₀, effMissedWeight, gap] at hℓC ⊢; linarith
      exact joint_level_lower_fixed_grid hD hB hex hR hτ hu0 hu1 (mul_nonneg hα0.le hwM_pos.le)
        hC (Nat.cast_nonneg n) (hℓ_pos n) (by dsimp only [M]; omega) hℓ_rtt hpos hbud
    have hlim_err : Tendsto (fun n : ℕ =>
          τ.leastExpectedCost P world lookahead c + ENNReal.ofReal (bridgeRateErr m c C_lvl u)
            + ENNReal.ofReal (5 * m.rate * Real.exp m.clockTolerance * ℓ n * C_lvl))
        atTop (𝓝 (τ.leastExpectedCost P world lookahead c + ENNReal.ofReal (bridgeRateErr m c C_lvl u))) := by
      have h0 : Tendsto (fun n : ℕ => ENNReal.ofReal (5 * m.rate * Real.exp m.clockTolerance * ℓ n * C_lvl))
          atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
        have hrew : ∀ n, 5 * m.rate * Real.exp m.clockTolerance * ℓ n * C_lvl
            = (5 * m.rate * Real.exp m.clockTolerance * C_lvl) * ℓ n := fun _ => by ring
        simp_rw [hrew]
        simpa using tendsto_const_nhds.mul hℓ_lim
      simpa only [add_zero] using tendsto_const_nhds.add h0
    have hliminf_lhs : jointLevelAndRxFloor m f c (α * wM₀) (c.missed : ℝ) u C_lvl
        ≤ liminf (fun n => (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            (if m.host r = m.sender then (c.missed : ℝ≥0∞) * rxXrunRateLower m f r
             else remoteLevelFloorDisc m f c (α * wM₀) c.discontinuities u (C n) C_lvl (ℓ n) (M n) r)) atTop := by
      unfold jointLevelAndRxFloor
      refine le_trans ?_ (ennreal_const_mul_liminf_le _ _)
      refine mul_le_mul_right ?_ _
      have hsum_liminf : ∀ (s : Finset (Fin R)) (g : Fin R → ℕ → ℝ≥0∞),
          ∑ r ∈ s, liminf (fun n => g r n) atTop ≤ liminf (fun n => ∑ r ∈ s, g r n) atTop := by
        intro s g
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.sum_cons]
          simp_rw [Finset.sum_cons]
          exact (add_le_add le_rfl ih).trans (ennreal_add_liminf_le _ _)
      refine le_trans ?_ (hsum_liminf Finset.univ _)
      refine Finset.sum_le_sum fun r _ => ?_
      by_cases hr : m.host r = m.sender
      · rw [ite_eq_left hr]; simp_rw [ite_eq_left hr]
        rw [ENNReal.ofReal_coe_nnreal, Filter.liminf_const]
      · rw [ite_eq_right hr]; simp_rw [ite_eq_right hr]
        exact liminf_remoteLevelFloorDisc_ge m f c (mul_nonneg hα0.le hwM_pos.le)
          c.discontinuities.coe_nonneg hu0 hu1 hC hpos (fun n => (hℓ_pos n).le) hℓ_lim hRM_lim hC_lim r
    have hscale : ENNReal.ofReal α * jointLevelAndRxFloor m f c wM₀ (c.missed : ℝ) u C_lvl
        ≤ jointLevelAndRxFloor m f c (α * wM₀) (c.missed : ℝ) u C_lvl := by
      unfold jointLevelAndRxFloor
      rw [mul_left_comm, Finset.mul_sum]
      refine mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _
      by_cases hr : m.host r = m.sender
      · rw [ite_eq_left hr, ite_eq_left hr]
        have hαle1 : ENNReal.ofReal α ≤ 1 := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hα1.le
        exact (mul_le_mul_left hαle1 _).trans_eq (one_mul _)
      · rw [ite_eq_right hr, ite_eq_right hr]
        exact mul_remoteLevelFloor_le m f c hα0.le hα1.le c.discontinuities.coe_nonneg hu1 r
    calc ENNReal.ofReal α * jointLevelAndRxFloor m f c wM₀ (c.missed : ℝ) u C_lvl
        ≤ jointLevelAndRxFloor m f c (α * wM₀) (c.missed : ℝ) u C_lvl := hscale
      _ ≤ liminf (fun n => (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            (if m.host r = m.sender then (c.missed : ℝ≥0∞) * rxXrunRateLower m f r
             else remoteLevelFloorDisc m f c (α * wM₀) c.discontinuities u (C n) C_lvl (ℓ n) (M n) r)) atTop :=
          hliminf_lhs
      _ ≤ liminf (fun n => τ.leastExpectedCost P world lookahead c + ENNReal.ofReal (bridgeRateErr m c C_lvl u)
            + ENNReal.ofReal (5 * m.rate * Real.exp m.clockTolerance * ℓ n * C_lvl)) atTop :=
          Filter.liminf_le_liminf (Eventually.of_forall hgrid)
            (isBoundedUnder_of ⟨0, fun _ => zero_le⟩)
            (isCoboundedUnder_ge_of_le atTop (x := ⊤) (fun _ => le_top))
      _ = τ.leastExpectedCost P world lookahead c + ENNReal.ofReal (bridgeRateErr m c C_lvl u) :=
          hlim_err.liminf_eq
  -- Take `α_k = 1 - 1 / (k + 2) ↑ 1`!
  let αseq : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2)
  have hα_lim : Tendsto (fun k => ENNReal.ofReal (αseq k)) atTop (𝓝 1) := by
    rw [← ENNReal.ofReal_one]
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [sub_zero] using tendsto_const_nhds.sub h0
  have hfin_or_top : jointLevelAndRxFloor m f c wM₀ (c.missed : ℝ) u C_lvl = ⊤
      ∨ jointLevelAndRxFloor m f c wM₀ (c.missed : ℝ) u C_lvl ≠ ⊤ := eq_or_ne _ _
  rcases hfin_or_top with htop | hfin
  · have hhalf := hα_bound (1 / 2) (by norm_num) (by norm_num)
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by norm_num)).ne'] at hhalf
    rw [htop]; exact hhalf
  · have hlim_lhs : Tendsto (fun k => ENNReal.ofReal (αseq k)
          * jointLevelAndRxFloor m f c wM₀ (c.missed : ℝ) u C_lvl)
        atTop (𝓝 (jointLevelAndRxFloor m f c wM₀ (c.missed : ℝ) u C_lvl)) := by
      simpa only [one_mul] using ENNReal.Tendsto.mul_const hα_lim (Or.inr hfin)
    refine le_of_tendsto hlim_lhs (Eventually.of_forall fun k => ?_)
    have hk0 : 0 < αseq k := by
      dsimp only [αseq]
      have h1 : 1 / ((k : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
      linarith
    have hk1 : αseq k < 1 := by
      dsimp only [αseq]
      have h1 : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      linarith
    exact hα_bound (αseq k) hk0 hk1

/-- **Uncapped corollary:** whenever the level cap `C_lvl` lies above the
uncapped value `v3Uncapped` on every remote speaker and every feasible delay
`δ ∈ (0, roundTrip)`, the `C_lvl` cap disappears completely from the lower bound. -/
theorem Compared.joint_level_lower_bound_uncapped [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {world : Ω → World H R} {lookahead : ℕ+} {c : Weights} {u C_lvl : ℝ} {Msg : Type}
    {τ : Solution H R Msg}
    (hτ : Compared m f lookahead c u Msg τ)
    (hW : Holds m f P world)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hC : 0 ≤ C_lvl)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hwM_pos : 0 < effMissedWeight m c C_lvl u)
    (hcap : ∀ r : Fin R, m.host r ≠ m.sender →
      ∀ δ ∈ Set.Ioo (0 : ℝ) (f.roundTrip m.sender (m.host r)),
        v3Uncapped m f c (effMissedWeight m c C_lvl u) c.discontinuities u r δ ≤ ENNReal.ofReal C_lvl) :
    jointLevelAndRxFloorUncapped m f c (effMissedWeight m c C_lvl u) (c.missed : ℝ) u
      ≤ τ.leastExpectedCost P world lookahead c + ENNReal.ofReal (bridgeRateErr m c C_lvl u) := by
  have heq : jointLevelAndRxFloor m f c (effMissedWeight m c C_lvl u) (c.missed : ℝ) u C_lvl
      = jointLevelAndRxFloorUncapped m f c (effMissedWeight m c C_lvl u) (c.missed : ℝ) u := by
    unfold jointLevelAndRxFloor jointLevelAndRxFloorUncapped
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : m.host r = m.sender
    · rw [ite_eq_left hr, ite_eq_left hr]
    · rw [ite_eq_right hr, ite_eq_right hr]
      exact remoteLevelFloor_eq_uncapped_of_le m f c (hcap r hr)
  rw [← heq]
  exact hτ.joint_level_lower_bound hW hex hR hu0 hu1 hC hpos hwM_pos

end Unisono.Spec.StreamingWorld
