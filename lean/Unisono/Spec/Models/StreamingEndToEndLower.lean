/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.StreamingEndToEndObs

/-!
# True additive end-to-end lower bound in `StreamingWorld`

Combines Stage 1 (peer-graph Bayes sync-asymmetry floor on `c.sync`), Stage 2
(remote joint level-disturbance floor across all four disturbance families),
and Stage 3 (local receiver-xrun floor) at the **same deterministic horizon
`T n`** before passing to `limsup`, with **zero double-counting** of any cost
term in `World.cost`:

* `Compared.end_to_end_lower_bound`: for every member `f : Member m` (with all
  fourteen disturbance processes active simultaneously) and every compared
  solution `τ : Solution H R Msg`,
  ```
  interiorProb m f * bayesAsymRisk m f (syncWeights c)
    + jointLevelAndRxFloor m f c (effMissedWeightE2E m f c C_lvl u)
        (localMissedWeightE2E m f c u) u C_lvl
    ≤ τ.expectedCost P world lookahead c
      + ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u)
  ```
  with only `O(1 / m.rate)` discretization adjustments.
* `Compared.end_to_end_lower_bound_uncapped`: uncapped corollary when `C_lvl`
  lies above `v3Uncapped` on every remote speaker.
* `Compared.end_to_end_combined_lower_bound`: full combined lower bound taking
  the maximum of the true additive end-to-end floor with the standalone full-
  weight peer-graph asymmetry floor (`Compared.asymmetry_lower_bound`) and
  all-speaker receiver-xrun floor (`rxXrunFloor_le_expectedCost`).
-/

@[expose] public noncomputable section

namespace Unisono.Spec.StreamingWorld

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open GenerativeWorld (Orientation refOrientation pairOf refOrientation_pairOf Tame)

variable {H : Type} {R : ℕ}

private theorem e2e_const_mul_liminf_le (a : ℝ≥0∞) (u : ℕ → ℝ≥0∞) :
    a * liminf u atTop ≤ liminf (fun n => a * u n) atTop := by
  rw [Filter.liminf_eq_iSup_iInf_of_nat, Filter.liminf_eq_iSup_iInf_of_nat, ENNReal.mul_iSup]
  refine iSup_mono fun n => ?_
  exact le_iInf fun m => le_iInf fun hm => mul_le_mul_right (iInf₂_le m hm) a

private theorem e2e_add_liminf_le (u v : ℕ → ℝ≥0∞) :
    liminf u atTop + liminf v atTop ≤ liminf (fun n => u n + v n) atTop := by
  rw [Filter.liminf_eq_iSup_iInf_of_nat, Filter.liminf_eq_iSup_iInf_of_nat,
    Filter.liminf_eq_iSup_iInf_of_nat, ENNReal.iSup_add]
  refine iSup_le fun n₁ => ?_
  rw [ENNReal.add_iSup]
  refine iSup_le fun n₂ => ?_
  exact le_iSup_of_le (max n₁ n₂) (le_iInf fun m => le_iInf fun hm =>
    add_le_add (iInf₂_le m (le_trans (le_max_left _ _) hm))
      (iInf₂_le m (le_trans (le_max_right _ _) hm)))

private theorem e2e_limsup_add_le (u v : ℕ → ℝ≥0∞) :
    limsup (fun n => u n + v n) atTop ≤ limsup u atTop + limsup v atTop := by
  rw [Filter.limsup_eq_iInf_iSup_of_nat, Filter.limsup_eq_iInf_iSup_of_nat,
    Filter.limsup_eq_iInf_iSup_of_nat, ENNReal.iInf_add]
  refine le_iInf fun n₁ => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun n₂ => ?_
  exact iInf_le_of_le (max n₁ n₂) (iSup₂_le fun m hm =>
    add_le_add (le_iSup₂_of_le m (le_trans (le_max_left _ _) hm) le_rfl)
      (le_iSup₂_of_le m (le_trans (le_max_right _ _) hm) le_rfl))

/-- Elementary schedule limits for the deterministic grid sequence `(J n, T n, nBlk n)`. -/
private theorem e2e_grid_schedule_limits {ℓ ρ_lo B_sz t0 Rtt_max Δ₀ rate_hi C_lvl : ℝ}
    (hℓ : 0 < ℓ) (hρlo : 0 < ρ_lo) (hBpos : 0 < B_sz)
    (J₀ padJ M : ℕ) (hJ₀_lo : t0 + Δ₀ < (J₀ : ℝ) * ℓ)
    (ht0_nn : 0 ≤ t0) (hRtt_pos : 0 < Rtt_max) (hΔ₀ : 0 < Δ₀) :
    let J₁ : ℕ → ℕ := fun n => J₀ + n + 1
    let J : ℕ → ℕ := fun n => J₁ n + padJ
    let T : ℕ → ℝ := fun n => ((J n + M : ℕ) : ℝ) * ℓ + Rtt_max + Δ₀ + 1
    let nBlk : ℕ → ℕ := fun n => ⌊(T n - t0) * ρ_lo / B_sz⌋₊
    let K_ub : ℕ → ℝ := fun n => 1 + rate_hi * ((J n : ℝ) * ℓ + Rtt_max + t0)
    Tendsto T atTop atTop
      ∧ Tendsto (fun n => (J n : ℝ)) atTop atTop
      ∧ Tendsto (fun n => (J n : ℝ) * ℓ / T n) atTop (𝓝 1)
      ∧ Tendsto (fun n => ((J₁ n - J₀ : ℕ) : ℝ) * ℓ / T n) atTop (𝓝 1)
      ∧ Tendsto (fun n => (nBlk n : ℝ) / T n) atTop (𝓝 (ρ_lo / B_sz))
      ∧ Tendsto (fun n => ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl / T n)) atTop
          (𝓝 (ENNReal.ofReal (5 * rate_hi * ℓ * C_lvl))) := by
  intro J₁ J T nBlk K_ub
  have hT_gt_t0 : ∀ n, t0 + 1 < T n := fun n => by
    have hJ0_le : (J₀ : ℝ) * ℓ ≤ ((J n + M : ℕ) : ℝ) * ℓ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show J₀ ≤ J n + M by dsimp only [J, J₁]; omega)) hℓ.le
    dsimp only [T]; linarith
  have hT_pos : ∀ n, 1 < T n := fun n => by linarith [hT_gt_t0 n]
  have hJ_tendsto : Tendsto (fun n : ℕ => (J n : ℝ)) atTop atTop := by
    have hge : ∀ n : ℕ, (n : ℝ) ≤ (J n : ℝ) := fun n => by
      exact_mod_cast (show n ≤ J n by dsimp only [J, J₁]; omega)
    exact tendsto_atTop_mono hge tendsto_natCast_atTop_atTop
  have hT_tendsto : Tendsto T atTop atTop := by
    have hge : ∀ n : ℕ, (n : ℝ) * ℓ ≤ T n := fun n => by
      have h1 : (n : ℝ) ≤ ((J n + M : ℕ) : ℝ) :=
        by exact_mod_cast (show n ≤ J n + M by dsimp only [J, J₁]; omega)
      dsimp only [T]; nlinarith [hRtt_pos, hΔ₀]
    exact tendsto_atTop_mono hge (tendsto_natCast_atTop_atTop.atTop_mul_const hℓ)
  have hJ_ratio : Tendsto (fun n : ℕ => (J n : ℝ) * ℓ / T n) atTop (𝓝 1) := by
    have hrew : ∀ n, (J n : ℝ) * ℓ / T n = 1 - ((M : ℝ) * ℓ + Rtt_max + Δ₀ + 1) / T n := fun n => by
      have hTn_ne : T n ≠ 0 := (zero_lt_one.trans (hT_pos n)).ne'
      have hTn_eq : T n = (J n : ℝ) * ℓ + ((M : ℝ) * ℓ + Rtt_max + Δ₀ + 1) := by
        dsimp only [T]; rw [Nat.cast_add]; ring
      rw [hTn_eq] at hTn_ne ⊢
      field_simp [hTn_ne]; ring
    simp_rw [hrew]
    simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hT_tendsto)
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
      exact (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const hℓ
    have hdiv := (tendsto_const_nhds (x := (1 : ℝ))).div hden (by norm_num)
    rw [add_zero, div_one] at hdiv
    exact hdiv
  have hlim_blk : Tendsto (fun n : ℕ => (nBlk n : ℝ) / T n) atTop (𝓝 (ρ_lo / B_sz)) := by
    have hlo : ∀ n, ((T n - t0) * ρ_lo / B_sz - 1) / T n ≤ (nBlk n : ℝ) / T n := fun n =>
      div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one ((T n - t0) * ρ_lo / B_sz)])
        (zero_lt_one.trans (hT_pos n)).le
    have hhi : ∀ n, (nBlk n : ℝ) / T n ≤ ((T n - t0) * ρ_lo / B_sz) / T n := fun n =>
      div_le_div_of_nonneg_right
        (Nat.floor_le (div_nonneg (mul_nonneg (by linarith [hT_gt_t0 n]) hρlo.le) hBpos.le))
        (zero_lt_one.trans (hT_pos n)).le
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
    have hrew : ∀ n, 5 * K_ub n * ℓ * C_lvl / T n
        = (5 * rate_hi * ℓ * C_lvl) * ((J n : ℝ) * ℓ / T n)
          + (5 * (1 + rate_hi * (Rtt_max + t0)) * ℓ * C_lvl) / T n := fun n => by
      have hTn_ne : T n ≠ 0 := (zero_lt_one.trans (hT_pos n)).ne'
      dsimp only [K_ub]; field_simp [hTn_ne]; ring
    simp_rw [hrew]
    simpa only [mul_one, add_zero] using
      (tendsto_const_nhds.mul hJ_ratio).add (tendsto_const_nhds.div_atTop hT_tendsto)
  exact ⟨hT_tendsto, hJ_tendsto, hJ_ratio, hlim_ratio, hlim_blk, hlim_K⟩

/-- Per-grid `(ℓ, M, C_cap)` true additive end-to-end lower bound combining
Stage 1 (`asymHorizonObs`), Stage 2 (`remoteHorizonObs`), and Stage 3
(`localHorizonObs`) at the **exact same deterministic horizon `T n`** via a
single Reverse Fatou step. -/
private theorem end_to_end_lower_fixed_grid [Fintype H] [DecidableEq H]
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
    (hC_sync : 0 < maxSyncFrameCost m f c)
    (hwM_loc0 : 0 ≤ localMissedWeightE2E m f c u)
    (hwM_budget : wM + ℓ * e2eLevelCap m f c C_lvl ≤ effMissedWeightE2E m f c C_lvl u) :
    interiorProb m f * bayesAsymRisk m f (syncWeights c)
      + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          (if m.host r = m.sender then ENNReal.ofReal (localMissedWeightE2E m f c u) * rxXrunRateLower m f r
           else remoteLevelFloorDisc m f c wM c.discontinuities u C_cap C_lvl ℓ M r)
      ≤ τ.expectedCost P world lookahead c
        + ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u)
        + ENNReal.ofReal (5 * m.rate * Real.exp m.clockTolerance * ℓ * C_lvl) := by
  classical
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
  set C_tot := e2eLevelCap m f c C_lvl
  set wM_loc := localMissedWeightE2E m f c u
  have ht0_nn : 0 ≤ t0 := allStartMax_nonneg m f hR
  have hΔ₀ : 0 < Δ₀ := div_pos (Real.exp_pos _) m.rate_pos
  have hρlo : 0 < ρ_lo := mul_pos m.rate_pos (Real.exp_pos _)
  have hRtt_pos : 0 < Rtt_max := maxHostRtt_pos m f
  have hBposR : (0 : ℝ) < (m.blockSize : ℝ) := by exact_mod_cast m.blockSize_pos
  have hCtot_nn : 0 ≤ C_tot := hC.trans (e2eLevelCap_ge m f c C_lvl)
  -- Deterministic grid schedule `(J n, T n, nBlk n)`:
  set J₀ : ℕ := ⌊(t0 + Δ₀) / ℓ⌋₊ + 2
  set padJ : ℕ := ⌊(Rtt_max + Δ₀) / ℓ⌋₊ + 2
  let J₁ : ℕ → ℕ := fun n => J₀ + n + 1
  let J : ℕ → ℕ := fun n => J₁ n + padJ
  let T : ℕ → ℝ := fun n => ((J n + M : ℕ) : ℝ) * ℓ + Rtt_max + Δ₀ + 1
  let nBlk : ℕ → ℕ := fun n => ⌊(T n - t0) * ρ_lo / (m.blockSize : ℝ)⌋₊
  let K_ub : ℕ → ℝ := fun n =>
    1 + m.rate * Real.exp m.clockTolerance * ((J n : ℝ) * ℓ + Rtt_max + t0)
  have hJ₀_lo : t0 + Δ₀ < (J₀ : ℝ) * ℓ := by
    have h1 : (t0 + Δ₀) / ℓ < (J₀ : ℝ) := by
      dsimp only [J₀]; push_cast; linarith [Nat.lt_floor_add_one ((t0 + Δ₀) / ℓ)]
    exact (div_lt_iff₀ hℓ).mp h1
  obtain ⟨hT_tendsto, hJ_tendsto, hJ_ratio, hlim_ratio, hlim_blk, hlim_K⟩ :=
    e2e_grid_schedule_limits (rate_hi := m.rate * Real.exp m.clockTolerance) (C_lvl := C_lvl)
      hℓ hρlo hBposR J₀ padJ M hJ₀_lo ht0_nn hRtt_pos hΔ₀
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
  have hnBlk_le : ∀ n, t0 + ((nBlk n * m.blockSize : ℕ) : ℝ) / ρ_lo ≤ T n := fun n => by
    have hfl : (nBlk n : ℝ) ≤ (T n - t0) * ρ_lo / (m.blockSize : ℝ) :=
      Nat.floor_le (div_nonneg (mul_nonneg (by linarith [hT_gt_t0 n]) hρlo.le) hBposR.le)
    have hmul : (nBlk n : ℝ) * (m.blockSize : ℝ) ≤ (T n - t0) * ρ_lo := (le_div_iff₀ hBposR).mp hfl
    have hdiv : ((nBlk n * m.blockSize : ℕ) : ℝ) / ρ_lo ≤ T n - t0 := by
      rw [Nat.cast_mul]; exact (div_le_iff₀ hρlo).mpr hmul
    linarith
  -- Combined measurable observable `obs n = (asymObs n + stage23Obs n) / T n`:
  let capR : ℕ → ℝ≥0∞ := fun n =>
    ENNReal.ofReal (C_lvl * (T n + t0) + (J n : ℝ) * C_cap + ((J₁ n - J₀ : ℕ) : ℝ) * ℓ * C_lvl)
  let asymObs : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    asymHorizonObs m f c u C_lvl ℓ S G (J n) (T n) (D ω) / ENNReal.ofReal (T n)
  let stage23Obs : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
      if m.host r = m.sender then localHorizonObs m f wM_loc r (nBlk n) (D ω)
      else remoteHorizonObs m f c wM (c.discontinuities : ℝ) u C_cap C_lvl ℓ M r S G
        J₀ (J₁ n) (J n) (capR n) (D ω)) / ENNReal.ofReal (T n)
  let obs : ℕ → Ω → ℝ≥0∞ := fun n ω => asymObs n ω + stage23Obs n ω
  -- Uniform finite bound on `obs n ω`:
  set M_23 : ℝ := C_lvl * (2 + t0) + C_cap / ℓ + wM_loc * ρ_lo + 1
  set M_bd : ℝ := asymObsRateCap m f c u + M_23
  have hM_bound : ∀ n ω, obs n ω ≤ ENNReal.ofReal M_bd := by
    intro n ω
    have hTn : 1 < T n := hT_pos n
    have hTn0 : 0 < T n := zero_lt_one.trans hTn
    have hasym_le : asymObs n ω ≤ ENNReal.ofReal (asymObsRateCap m f c u) := by
      dsimp only [asymObs]
      rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hTn0).ne' ENNReal.ofReal_ne_top,
        ← ENNReal.ofReal_mul (asymObsRateCap_nonneg m f c hu1)]
      exact min_le_right _ _
    have hJ_le_T : (J n : ℝ) * ℓ ≤ T n := by
      have h1 : (J n : ℝ) * ℓ ≤ ((J n + M : ℕ) : ℝ) * ℓ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right (J n) M) hℓ.le
      dsimp only [T]; linarith
    have hJ_div : (J n : ℝ) ≤ T n / ℓ := (le_div_iff₀ hℓ).mpr hJ_le_T
    have hJ1_le : ((J₁ n - J₀ : ℕ) : ℝ) * ℓ ≤ T n := by
      have h1 : ((J₁ n - J₀ : ℕ) : ℝ) ≤ (J n : ℝ) := by
        exact_mod_cast (show J₁ n - J₀ ≤ J n by dsimp only [J, J₁]; omega)
      nlinarith
    have hcap_le : capR n ≤ ENNReal.ofReal (M_23 * T n) := by
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : (J n : ℝ) * C_cap ≤ (C_cap / ℓ) * T n := by
        have := mul_le_mul_of_nonneg_right hJ_div hCcap
        linarith [show T n / ℓ * C_cap = C_cap / ℓ * T n by ring]
      have h1t : T n + t0 ≤ (1 + t0) * T n := by nlinarith
      have h2 : C_lvl * (T n + t0) ≤ C_lvl * (1 + t0) * T n :=
        (mul_le_mul_of_nonneg_left h1t hC).trans_eq (by ring)
      have h3 : 0 ≤ wM_loc * ρ_lo * T n := by positivity
      dsimp only [M_23]; nlinarith
    have hloc_le : ∀ r, localHorizonObs m f wM_loc r (nBlk n) (D ω)
        ≤ ENNReal.ofReal (M_23 * T n) := fun r => by
      refine (localHorizonObs_le_cap m f wM_loc r (nBlk n) (D ω)).trans ?_
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul hwM_loc0]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : ((nBlk n * m.blockSize : ℕ) : ℝ) ≤ ρ_lo * T n := by
        have h := hnBlk_le n
        have hdiv : ((nBlk n * m.blockSize : ℕ) : ℝ) / ρ_lo ≤ T n := by linarith
        exact ((div_le_iff₀ hρlo).mp hdiv).trans_eq (by ring)
      rw [Nat.cast_mul] at h1
      have h2 : wM_loc * ((nBlk n : ℝ) * (m.blockSize : ℝ)) ≤ wM_loc * ρ_lo * T n := by
        nlinarith [hwM_loc0]
      have h3 : 0 ≤ (C_lvl * (2 + t0) + C_cap / ℓ + 1) * T n := by positivity
      dsimp only [M_23]; linarith
    have hRne : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
    have hRtop : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
    have hs23_le : stage23Obs n ω ≤ ENNReal.ofReal M_23 := by
      dsimp only [stage23Obs]
      rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hTn0).ne' ENNReal.ofReal_ne_top,
        ← ENNReal.ofReal_mul (by dsimp only [M_23]; positivity)]
      calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, _
          ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R, ENNReal.ofReal (M_23 * T n) :=
            mul_le_mul_right (Finset.sum_le_sum fun r _ => by
              split_ifs
              · exact hloc_le r
              · exact (min_le_right _ _).trans hcap_le) _
        _ = ENNReal.ofReal (M_23 * T n) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, ENNReal.inv_mul_cancel hRne hRtop, one_mul]
    calc obs n ω ≤ ENNReal.ofReal (asymObsRateCap m f c u) + ENNReal.ofReal M_23 :=
          add_le_add hasym_le hs23_le
      _ = ENNReal.ofReal M_bd :=
          (ENNReal.ofReal_add (asymObsRateCap_nonneg m f c hu1) (by dsimp only [M_23]; positivity)).symm
  -- Pointwise a.s. `limsup_n (obs n ω) ≤ τ.cost (world ω) lookahead c + bridgeRateErr(C_tot)`.
  have hcost_ae : ∀ᵐ ω ∂P,
      limsup (fun n => obs n ω) atTop
        ≤ τ.cost (world ω) lookahead c + ENNReal.ofReal (bridgeRateErr m c C_tot u) := by
    filter_upwards [hD.ae_regular, hN_ae] with ω hd hNotN
    have hs := hD.shaped ω
    have hw_eq : world ω = drawWorld m f hex (D ω) hd := (hB ω).eq_drawWorld hex hd
    have hok := hNok (D ω) hd hs hNotN
    let costNum : ℝ → ℝ≥0∞ := fun t =>
      (c.sync : ℝ≥0∞) * (world ω).accruedFrames ((world ω).syncCost (τ.plays (world ω) lookahead)) t
        + (c.latency : ℝ≥0∞) * (world ω).accruedFrames ((world ω).latencyCost (τ.plays (world ω) lookahead)) t
        + (c.tracking : ℝ≥0∞) * (world ω).accruedFrames ((world ω).trackingCost (τ.plays (world ω) lookahead)) t
        + (c.missed : ℝ≥0∞) * (world ω).accruedOutputs (fun r k => (missedAt (τ.plays (world ω) lookahead r) k : ℝ≥0∞)) t
        + (c.discontinuities : ℝ≥0∞) * (world ω).accruedOutputs (fun r k => (discontinuityAt (τ.plays (world ω) lookahead r) k : ℝ≥0∞)) t
    have hpt : ∀ n, obs n ω
        ≤ costNum (T n) / ENNReal.ofReal (T n)
          + ENNReal.ofReal ((bridgeRateErr m c C_tot u * (T n + t0) + bridgeConst m c C_tot u) / T n) := by
      intro n
      have hTn0 : 0 < T n := zero_lt_one.trans (hT_pos n)
      have hacc := asym_add_stage23_le_accrued (C_cap := C_cap) hex hR hd hs τ lookahead c
        hu0 hu1 hC hℓ hM hpos hτ.carriesFrames hok.1 hok.2.1 hok.2.2.1 hok.2.2.2
        (show J₀ ≤ J₁ n by dsimp only [J₁]; omega) (show J₁ n ≤ J n by dsimp only [J]; omega)
        hJ₀_lo (hJT n) (hnBlk_le n) hwM hwM_loc0 hwM_budget (capR n)
      dsimp only [obs, asymObs, stage23Obs, costNum]
      rw [← ENNReal.add_div, hw_eq]
      have hdiv := ENNReal.div_le_div_right hacc (ENNReal.ofReal (T n))
      rw [ENNReal.add_div, ENNReal.add_div, ← ENNReal.ofReal_div_of_pos hTn0] at hdiv
      rw [ENNReal.add_div]
      exact hdiv
    have herr_lim : Tendsto (fun n => ENNReal.ofReal ((bridgeRateErr m c C_tot u * (T n + t0)
          + bridgeConst m c C_tot u) / T n)) atTop (𝓝 (ENNReal.ofReal (bridgeRateErr m c C_tot u))) := by
      refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
      have hrew : ∀ n, (bridgeRateErr m c C_tot u * (T n + t0) + bridgeConst m c C_tot u) / T n
          = bridgeRateErr m c C_tot u
            + (bridgeRateErr m c C_tot u * t0 + bridgeConst m c C_tot u) / T n := fun n => by
        have hne : T n ≠ 0 := (zero_lt_one.trans (hT_pos n)).ne'
        field_simp [hne]; ring
      simp_rw [hrew]
      simpa only [add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hT_tendsto)
    have hcost_lim : limsup (fun n => costNum (T n) / ENNReal.ofReal (T n)) atTop
        ≤ τ.cost (world ω) lookahead c := by
      refine (limsup_le_longRun costNum hT_tendsto).trans ?_
      unfold Solution.cost World.cost longRun
      refine Filter.limsup_le_limsup (Eventually.of_forall fun t => ENNReal.div_le_div_right ?_ _)
        (isCoboundedUnder_le_of_le atTop (x := 0) (fun _ => zero_le))
        (isBoundedUnder_of ⟨⊤, fun _ => le_top⟩)
      dsimp only [costNum]
      exact add_le_add (add_le_add le_self_add le_rfl) le_rfl
    calc limsup (fun n => obs n ω) atTop
        ≤ limsup (fun n => costNum (T n) / ENNReal.ofReal (T n)
            + ENNReal.ofReal ((bridgeRateErr m c C_tot u * (T n + t0) + bridgeConst m c C_tot u) / T n)) atTop :=
          Filter.limsup_le_limsup (Eventually.of_forall hpt)
            (isCoboundedUnder_le_of_le atTop (x := 0) (fun _ => zero_le))
            (isBoundedUnder_of ⟨⊤, fun _ => le_top⟩)
      _ ≤ limsup (fun n => costNum (T n) / ENNReal.ofReal (T n)) atTop
          + limsup (fun n => ENNReal.ofReal ((bridgeRateErr m c C_tot u * (T n + t0)
              + bridgeConst m c C_tot u) / T n)) atTop :=
          e2e_limsup_add_le _ _
      _ = limsup (fun n => costNum (T n) / ENNReal.ofReal (T n)) atTop
          + ENNReal.ofReal (bridgeRateErr m c C_tot u) := by rw [herr_lim.limsup_eq]
      _ ≤ _ := add_le_add hcost_lim le_rfl
  -- Stage 1 `liminf` lower bound from `asym_horizon_liminf_ge`:
  have hasym_liminf : interiorProb m f * bayesAsymRisk m f (syncWeights c)
      ≤ liminf (fun n => ∫⁻ ω, asymObs n ω ∂P) atTop :=
    asym_horizon_liminf_ge hD hex hR hτ hu0 hu1 hℓ hpos hC_sync hSm hGm hNm hN0P
      (fun d hd hs hnot => ⟨(hNok d hd hs hnot).1, (hNok d hd hs hnot).2.1⟩)
      (fun _ => rfl) (fun n => zero_lt_one.trans (hT_pos n)) hT_tendsto hJ_tendsto hJ_ratio
  -- Stage 2 + Stage 3 expectation lower bound at each `n`:
  let lhs23 : ℕ → ℝ≥0∞ := fun n =>
    (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
      if m.host r = m.sender then
        ENNReal.ofReal ((nBlk n : ℝ) / T n) * (ENNReal.ofReal wM_loc * ∑ j ∈ Finset.range m.blockSize,
          rxSampleMissProb m f r (Real.exp m.clockTolerance * (m.lead + (j : ℝ) / m.rate)))
      else
        ENNReal.ofReal (((J₁ n - J₀ : ℕ) : ℝ) * ℓ / T n)
          * remoteLevelFloorDisc m f c wM c.discontinuities u C_cap C_lvl ℓ M r
  have hs23_int_ge : ∀ n, lhs23 n
      ≤ (∫⁻ ω, stage23Obs n ω ∂P) + ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl / T n) := by
    intro n
    have hTn0 : 0 < T n := zero_lt_one.trans (hT_pos n)
    have hTn_ne : ENNReal.ofReal (T n) ≠ 0 := (ENNReal.ofReal_pos.mpr hTn0).ne'
    have hdiv_eq : ∫⁻ ω, stage23Obs n ω ∂P
        = ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            ∫⁻ ω, (if m.host r = m.sender then localHorizonObs m f wM_loc r (nBlk n) (D ω)
              else remoteHorizonObs m f c wM (c.discontinuities : ℝ) u C_cap C_lvl ℓ M r S G
                J₀ (J₁ n) (J n) (capR n) (D ω)) ∂P) / ENNReal.ofReal (T n) := by
      dsimp only [stage23Obs]
      simp_rw [div_eq_mul_inv]
      rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hTn_ne),
        lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hR.ne')),
        lintegral_finsetSum' _ fun r _ => by
          by_cases hr : m.host r = m.sender
          · simp_rw [ite_eq_left hr]
            exact (measurable_localHorizonObs m f wM_loc r (nBlk n)).comp_aemeasurable hm
          · simp_rw [ite_eq_right hr]
            exact (measurable_remoteHorizonObs m f c wM (c.discontinuities : ℝ) u C_cap C_lvl ℓ M r
              hSm hGm J₀ (J₁ n) (J n) (capR n)).comp_aemeasurable hm]
    rw [hdiv_eq]
    have hper_r : ∀ r : Fin R,
        (if m.host r = m.sender then
          ENNReal.ofReal ((nBlk n : ℝ) / T n) * (ENNReal.ofReal wM_loc * ∑ j ∈ Finset.range m.blockSize,
            rxSampleMissProb m f r (Real.exp m.clockTolerance * (m.lead + (j : ℝ) / m.rate)))
         else
          ENNReal.ofReal (((J₁ n - J₀ : ℕ) : ℝ) * ℓ / T n)
            * remoteLevelFloorDisc m f c wM c.discontinuities u C_cap C_lvl ℓ M r)
        ≤ (∫⁻ ω, (if m.host r = m.sender then localHorizonObs m f wM_loc r (nBlk n) (D ω)
            else remoteHorizonObs m f c wM (c.discontinuities : ℝ) u C_cap C_lvl ℓ M r S G
              J₀ (J₁ n) (J n) (capR n) (D ω)) ∂P) / ENNReal.ofReal (T n)
          + ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl / T n) := by
      intro r
      by_cases hr : m.host r = m.sender
      · rw [ite_eq_left hr]; simp_rw [ite_eq_left hr]
        rw [local_horizon_expectation hD wM_loc r (nBlk n),
          ENNReal.ofReal_div_of_pos hTn0, ENNReal.ofReal_natCast]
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
        have hdiv := ENNReal.div_le_div_right (hrem.trans (add_le_add le_rfl hKub_le)) (ENNReal.ofReal (T n))
        rw [ENNReal.add_div, ← ENNReal.ofReal_div_of_pos hTn0] at hdiv
        refine le_trans ?_ hdiv
        rw [ENNReal.ofReal_div_of_pos hTn0, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
    have hRne : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
    have hRtop : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
    calc lhs23 n
        ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            ((∫⁻ ω, (if m.host r = m.sender then localHorizonObs m f wM_loc r (nBlk n) (D ω)
              else remoteHorizonObs m f c wM (c.discontinuities : ℝ) u C_cap C_lvl ℓ M r S G
                J₀ (J₁ n) (J n) (capR n) (D ω)) ∂P) / ENNReal.ofReal (T n)
              + ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl / T n)) :=
          mul_le_mul_right (Finset.sum_le_sum fun r _ => hper_r r) _
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_add, ← mul_assoc ((R : ℝ≥0∞)⁻¹) (R : ℝ≥0∞),
            ENNReal.inv_mul_cancel hRne hRtop, one_mul]
          congr 1; simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, mul_assoc]
  -- Finiteness of each Stage 2 / Stage 3 term and limit of `lhs23 n`:
  have hrx_fin : ∀ r : Fin R, ENNReal.ofReal wM_loc * ∑ j ∈ Finset.range m.blockSize,
      rxSampleMissProb m f r (Real.exp m.clockTolerance * (m.lead + (j : ℝ) / m.rate)) ≠ ⊤ := fun r => by
    have hprob1 : ∀ j : ℕ, rxSampleMissProb m f r (Real.exp m.clockTolerance * (m.lead + (j : ℝ) / m.rate)) ≤ 1 := fun j => by
      have _ := f.deviceJitterLaw_prob (some (m.device r))
      have _ := f.hostPauseLength_prob (m.host r)
      have _ : IsProbabilityMeasure (GenerativeWorld.cellsLaw
          (Real.toNNReal (f.hostPauseRate (m.host r))) (f.hostPauseLength (m.host r))) := by
        unfold GenerativeWorld.cellsLaw; infer_instance
      calc _ ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂(f.deviceJitterLaw (some (m.device r))) := lintegral_mono fun _ => prob_le_one
        _ = 1 := by rw [lintegral_const, measure_univ, mul_one]
    have hsum_fin : ∑ j ∈ Finset.range m.blockSize,
        rxSampleMissProb m f r (Real.exp m.clockTolerance * (m.lead + (j : ℝ) / m.rate)) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.natCast_ne_top m.blockSize)
        ((Finset.sum_le_sum fun j _ => hprob1 j).trans_eq (by simp))
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsum_fin
  have hrem_fin : ∀ r : Fin R, remoteLevelFloorDisc m f c wM c.discontinuities u C_cap C_lvl ℓ M r ≠ ⊤ := fun r => by
    unfold remoteLevelFloorDisc
    by_cases hr : m.host r = m.sender
    · rw [ite_eq_left hr]; simp
    · rw [ite_eq_right hr]; dsimp only
      have _ : IsProbabilityMeasure (betaMeasure m.shape m.shape) :=
        isProbabilityMeasureBeta m.shape_pos m.shape_pos
      refine ne_top_of_le_ne_top (b := ENNReal.ofReal C_lvl) ENNReal.ofReal_ne_top ?_
      calc _ ≤ ∫⁻ _, ENNReal.ofReal C_lvl ∂(betaMeasure m.shape m.shape) := by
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
  have hlhs23_lim : Tendsto lhs23 atTop
      (𝓝 ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        (if m.host r = m.sender then ENNReal.ofReal wM_loc * rxXrunRateLower m f r
         else remoteLevelFloorDisc m f c wM c.discontinuities u C_cap C_lvl ℓ M r))) := by
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hR.ne')))
    refine tendsto_finsetSum Finset.univ fun r _ => ?_
    by_cases hr : m.host r = m.sender
    · simp_rw [ite_eq_left hr]
      have h1 := ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto _).comp hlim_blk)
        (Or.inr (hrx_fin r))
      have hlim_eq : ENNReal.ofReal (ρ_lo / (m.blockSize : ℝ))
          * (ENNReal.ofReal wM_loc * ∑ j ∈ Finset.range m.blockSize,
              rxSampleMissProb m f r (Real.exp m.clockTolerance * (m.lead + (j : ℝ) / m.rate)))
          = ENNReal.ofReal wM_loc * rxXrunRateLower m f r := by
        unfold rxXrunRateLower; dsimp only [ρ_lo]; ring
      rw [← hlim_eq]
      exact h1.congr fun _ => rfl
    · simp_rw [ite_eq_right hr]
      have h1 := ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto _).comp hlim_ratio)
        (Or.inr (hrem_fin r))
      rw [ENNReal.ofReal_one, one_mul] at h1
      exact h1.congr fun _ => rfl
  -- Combine `hasym_liminf` + `hs23_int_ge` at the SAME `n`, then apply ONE Reverse Fatou!
  have hasym_am : ∀ n, AEMeasurable (asymObs n) P := fun n =>
    ((measurable_asymHorizonObs m f c u C_lvl ℓ hSm hGm (J n) (T n)).div_const _).comp_aemeasurable hm
  have hobs_int_eq : ∀ n, ∫⁻ ω, obs n ω ∂P = (∫⁻ ω, asymObs n ω ∂P) + (∫⁻ ω, stage23Obs n ω ∂P) := fun n =>
    lintegral_add_left' (hasym_am n) (stage23Obs n)
  have _ := hD.prob
  have hrf := limsup_lintegral_le_of_bounded (μ := P) (M := ENNReal.ofReal M_bd)
    ENNReal.ofReal_ne_top hM_bound hcost_ae
  have hcost_int : ∫⁻ ω, (τ.cost (world ω) lookahead c + ENNReal.ofReal (bridgeRateErr m c C_tot u)) ∂P
      = τ.expectedCost P world lookahead c + ENNReal.ofReal (bridgeRateErr m c C_tot u) := by
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]; rfl
  rw [hcost_int] at hrf
  calc interiorProb m f * bayesAsymRisk m f (syncWeights c)
          + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              (if m.host r = m.sender then ENNReal.ofReal wM_loc * rxXrunRateLower m f r
               else remoteLevelFloorDisc m f c wM c.discontinuities u C_cap C_lvl ℓ M r)
      = interiorProb m f * bayesAsymRisk m f (syncWeights c) + liminf lhs23 atTop := by
        rw [hlhs23_lim.liminf_eq]
    _ ≤ liminf (fun n => ∫⁻ ω, asymObs n ω ∂P) atTop
          + liminf (fun n => (∫⁻ ω, stage23Obs n ω ∂P) + ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl / T n)) atTop :=
        add_le_add hasym_liminf (Filter.liminf_le_liminf (Eventually.of_forall hs23_int_ge)
          (isBoundedUnder_of ⟨0, fun _ => zero_le⟩) (isCoboundedUnder_ge_of_le atTop (x := ⊤) (fun _ => le_top)))
    _ ≤ liminf (fun n => (∫⁻ ω, asymObs n ω ∂P)
          + ((∫⁻ ω, stage23Obs n ω ∂P) + ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl / T n))) atTop :=
        e2e_add_liminf_le _ _
    _ = liminf (fun n => (∫⁻ ω, obs n ω ∂P) + ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl / T n)) atTop := by
        congr 1; funext n; rw [← add_assoc, ← hobs_int_eq n]
    _ ≤ limsup (fun n => (∫⁻ ω, obs n ω ∂P) + ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl / T n)) atTop :=
        Filter.liminf_le_limsup (isBoundedUnder_of ⟨⊤, fun _ => le_top⟩)
          (isBoundedUnder_of ⟨0, fun _ => zero_le⟩)
    _ ≤ limsup (fun n => ∫⁻ ω, obs n ω ∂P) atTop
          + limsup (fun n => ENNReal.ofReal (5 * K_ub n * ℓ * C_lvl / T n)) atTop :=
        e2e_limsup_add_le _ _
    _ = limsup (fun n => ∫⁻ ω, obs n ω ∂P) atTop
          + ENNReal.ofReal (5 * m.rate * Real.exp m.clockTolerance * ℓ * C_lvl) := by
        have h5 : 5 * (m.rate * Real.exp m.clockTolerance) * ℓ * C_lvl
            = 5 * m.rate * Real.exp m.clockTolerance * ℓ * C_lvl := by ring
        rw [hlim_K.limsup_eq, h5]
    _ ≤ _ := add_le_add hrf le_rfl

/-- **Main True Additive End-to-End Lower Bound in `StreamingWorld`:**
for every member `f : Member m` (with all fourteen disturbance processes active
simultaneously), every compared solution `τ : Solution H R Msg`, and any level
cap `C_lvl ≥ 0` with `0 < effMissedWeightE2E m f c C_lvl u`:
```
interiorProb m f * bayesAsymRisk m f (syncWeights c)
  + jointLevelAndRxFloor m f c (effMissedWeightE2E m f c C_lvl u)
      (localMissedWeightE2E m f c u) u C_lvl
  ≤ τ.expectedCost P world lookahead c
    + ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u)
```
with **zero double-counting** of any cost component in `World.cost`. -/
theorem Compared.end_to_end_lower_bound [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {world : Ω → World H R} {lookahead : ℕ+} {c : Weights} {u C_lvl : ℝ} {Msg : Type}
    {τ : Solution H R Msg}
    (hτ : Compared m f lookahead c u Msg τ)
    (hW : Holds m f P world)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hC : 0 ≤ C_lvl)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hwM_pos : 0 < effMissedWeightE2E m f c C_lvl u) :
    endToEndLowerFloor m f c u C_lvl
      ≤ τ.expectedCost P world lookahead c
        + ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u) := by
  classical
  -- Degenerate case `maxSyncFrameCost m f c = 0` reduces directly to `joint_level_lower_bound`:
  rcases eq_or_lt_of_le (maxSyncFrameCost_nonneg m f c) with hCs0 | hCs_pos
  · have hCs0' : maxSyncFrameCost m f c = 0 := hCs0.symm
    have hsyncW0 : syncMissWeight m f c u = 0 := by unfold syncMissWeight; rw [hCs0']; simp
    have he2eC : e2eLevelCap m f c C_lvl = C_lvl := by unfold e2eLevelCap; rw [hCs0']; ring
    have heff_eq : effMissedWeightE2E m f c C_lvl u = effMissedWeight m c C_lvl u := by
      unfold effMissedWeightE2E; rw [he2eC, hsyncW0, sub_zero]
    have hloc_eq : localMissedWeightE2E m f c u = (c.missed : ℝ) := by
      unfold localMissedWeightE2E; rw [hsyncW0, sub_zero]
    have hbar0 : bayesAsymRisk m f (syncWeights c) = 0 := by
      unfold bayesAsymRisk
      refine (lintegral_congr_ae (g := 0) ?_).trans lintegral_zero
      filter_upwards [ae_fiberZ_pos_lt_top m f] with s ⟨hs, hp, hf⟩
      have hle := bayesAsymRiskAt_le_maxAsymFrameCost hs hp hf (syncWeights c) hR
      have hge := bayesAsymRiskAt_nonneg m f (syncWeights c) s
      change bayesAsymRiskAt m f (syncWeights c) s ≤ maxSyncFrameCost m f c at hle
      rw [hCs0'] at hle
      rw [le_antisymm hle hge, ENNReal.ofReal_zero]; rfl
    unfold endToEndLowerFloor
    rw [hbar0, mul_zero, zero_add, heff_eq, hloc_eq, he2eC]
    exact hτ.joint_level_lower_bound hW hex hR hu0 hu1 hC hpos (by rwa [← heff_eq])
  -- Main case: `0 < maxSyncFrameCost m f c`.
  obtain ⟨D, hD, hB⟩ := hW
  set wM₀ := effMissedWeightE2E m f c C_lvl u
  set wM_loc := localMissedWeightE2E m f c u
  set C_tot := e2eLevelCap m f c C_lvl
  have hwM_loc0 : 0 ≤ wM_loc := hwM_pos.le.trans (effMissedWeightE2E_le_local m f c hC hu1)
  have hCtot_nn : 0 ≤ C_tot := hC.trans (e2eLevelCap_ge m f c C_lvl)
  -- For every `α ∈ (0, 1)`, prove `stage1 + α * stage23 ≤ RHS` by refining `(ℓ n, M n, C n)`:
  have hα_bound : ∀ α : ℝ, 0 < α → α < 1 →
      interiorProb m f * bayesAsymRisk m f (syncWeights c)
        + ENNReal.ofReal α * jointLevelAndRxFloor m f c wM₀ wM_loc u C_lvl
        ≤ τ.expectedCost P world lookahead c + ENNReal.ofReal (bridgeRateErr m c C_tot u) := by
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
    set ℓ₀ : ℝ := min minRtt (gap / (C_tot + 1))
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
        interiorProb m f * bayesAsymRisk m f (syncWeights c)
          + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              (if m.host r = m.sender then ENNReal.ofReal wM_loc * rxXrunRateLower m f r
               else remoteLevelFloorDisc m f c (α * wM₀) c.discontinuities u (C n) C_lvl (ℓ n) (M n) r)
          ≤ τ.expectedCost P world lookahead c + ENNReal.ofReal (bridgeRateErr m c C_tot u)
            + ENNReal.ofReal (5 * m.rate * Real.exp m.clockTolerance * ℓ n * C_lvl) := by
      intro n
      have hℓ_rtt : ∀ r : Fin R, m.host r ≠ m.sender → ℓ n ≤ f.roundTrip m.sender (m.host r) := fun r _ =>
        (hℓ_le_ℓ₀ n).trans ((min_le_left _ _).trans (hminRtt_le r))
      have hℓC : ℓ n * C_tot ≤ gap := by
        have h1 : ℓ n ≤ gap / (C_tot + 1) := (hℓ_le_ℓ₀ n).trans (min_le_right _ _)
        have h2 : ℓ n * (C_tot + 1) ≤ gap := (le_div_iff₀ (by linarith)).mp h1
        nlinarith [hℓ_pos n]
      have hbud : α * wM₀ + ℓ n * C_tot ≤ wM₀ := by dsimp only [gap] at hℓC; linarith
      exact end_to_end_lower_fixed_grid hD hB hex hR hτ hu0 hu1 (mul_nonneg hα0.le hwM_pos.le)
        hC (Nat.cast_nonneg n) (hℓ_pos n) (by dsimp only [M]; omega) hℓ_rtt hpos hCs_pos hwM_loc0 hbud
    have hlim_err : Tendsto (fun n : ℕ =>
          τ.expectedCost P world lookahead c + ENNReal.ofReal (bridgeRateErr m c C_tot u)
            + ENNReal.ofReal (5 * m.rate * Real.exp m.clockTolerance * ℓ n * C_lvl))
        atTop (𝓝 (τ.expectedCost P world lookahead c + ENNReal.ofReal (bridgeRateErr m c C_tot u))) := by
      have h0 : Tendsto (fun n : ℕ => ENNReal.ofReal (5 * m.rate * Real.exp m.clockTolerance * ℓ n * C_lvl))
          atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
        have hrew : ∀ n, 5 * m.rate * Real.exp m.clockTolerance * ℓ n * C_lvl
            = (5 * m.rate * Real.exp m.clockTolerance * C_lvl) * ℓ n := fun _ => by ring
        simp_rw [hrew]
        simpa using tendsto_const_nhds.mul hℓ_lim
      simpa only [add_zero] using tendsto_const_nhds.add h0
    have hliminf_lhs : jointLevelAndRxFloor m f c (α * wM₀) wM_loc u C_lvl
        ≤ liminf (fun n => (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            (if m.host r = m.sender then ENNReal.ofReal wM_loc * rxXrunRateLower m f r
             else remoteLevelFloorDisc m f c (α * wM₀) c.discontinuities u (C n) C_lvl (ℓ n) (M n) r)) atTop := by
      unfold jointLevelAndRxFloor
      refine le_trans ?_ (e2e_const_mul_liminf_le _ _)
      refine mul_le_mul_right ?_ _
      have hsum_liminf : ∀ (s : Finset (Fin R)) (g : Fin R → ℕ → ℝ≥0∞),
          ∑ r ∈ s, liminf (fun n => g r n) atTop ≤ liminf (fun n => ∑ r ∈ s, g r n) atTop := by
        intro s g
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.sum_cons]; simp_rw [Finset.sum_cons]
          exact (add_le_add le_rfl ih).trans (e2e_add_liminf_le _ _)
      refine le_trans ?_ (hsum_liminf Finset.univ _)
      refine Finset.sum_le_sum fun r _ => ?_
      by_cases hr : m.host r = m.sender
      · rw [ite_eq_left hr]; simp_rw [ite_eq_left hr]; rw [Filter.liminf_const]
      · rw [ite_eq_right hr]; simp_rw [ite_eq_right hr]
        exact liminf_remoteLevelFloorDisc_ge m f c (mul_nonneg hα0.le hwM_pos.le)
          c.discontinuities.coe_nonneg hu0 hu1 hC hpos (fun n => (hℓ_pos n).le) hℓ_lim hRM_lim hC_lim r
    have hscale : ENNReal.ofReal α * jointLevelAndRxFloor m f c wM₀ wM_loc u C_lvl
        ≤ jointLevelAndRxFloor m f c (α * wM₀) wM_loc u C_lvl := by
      unfold jointLevelAndRxFloor
      rw [mul_left_comm, Finset.mul_sum]
      refine mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _
      by_cases hr : m.host r = m.sender
      · rw [ite_eq_left hr, ite_eq_left hr]
        have hαle1 : ENNReal.ofReal α ≤ 1 := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hα1.le
        exact (mul_le_mul_left hαle1 _).trans_eq (one_mul _)
      · rw [ite_eq_right hr, ite_eq_right hr]
        exact mul_remoteLevelFloor_le m f c hα0.le hα1.le c.discontinuities.coe_nonneg hu1 r
    calc interiorProb m f * bayesAsymRisk m f (syncWeights c)
            + ENNReal.ofReal α * jointLevelAndRxFloor m f c wM₀ wM_loc u C_lvl
        ≤ liminf (fun _ : ℕ => interiorProb m f * bayesAsymRisk m f (syncWeights c)) atTop
            + liminf (fun n => (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
                (if m.host r = m.sender then ENNReal.ofReal wM_loc * rxXrunRateLower m f r
                 else remoteLevelFloorDisc m f c (α * wM₀) c.discontinuities u (C n) C_lvl (ℓ n) (M n) r)) atTop := by
          rw [Filter.liminf_const]; exact add_le_add le_rfl (hscale.trans hliminf_lhs)
      _ ≤ liminf (fun n => interiorProb m f * bayesAsymRisk m f (syncWeights c)
            + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
                (if m.host r = m.sender then ENNReal.ofReal wM_loc * rxXrunRateLower m f r
                 else remoteLevelFloorDisc m f c (α * wM₀) c.discontinuities u (C n) C_lvl (ℓ n) (M n) r)) atTop :=
          e2e_add_liminf_le _ _
      _ ≤ liminf (fun n => τ.expectedCost P world lookahead c + ENNReal.ofReal (bridgeRateErr m c C_tot u)
            + ENNReal.ofReal (5 * m.rate * Real.exp m.clockTolerance * ℓ n * C_lvl)) atTop :=
          Filter.liminf_le_liminf (Eventually.of_forall hgrid)
            (isBoundedUnder_of ⟨0, fun _ => zero_le⟩)
            (isCoboundedUnder_ge_of_le atTop (x := ⊤) (fun _ => le_top))
      _ = τ.expectedCost P world lookahead c + ENNReal.ofReal (bridgeRateErr m c C_tot u) :=
          hlim_err.liminf_eq
  -- Take `α_k = 1 - 1 / (k + 2) ↑ 1`!
  unfold endToEndLowerFloor
  let αseq : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2)
  have hα_lim : Tendsto (fun k => ENNReal.ofReal (αseq k)) atTop (𝓝 1) := by
    rw [← ENNReal.ofReal_one]
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [sub_zero] using tendsto_const_nhds.sub h0
  rcases eq_or_ne (jointLevelAndRxFloor m f c wM₀ wM_loc u C_lvl) ⊤ with htop | hfin
  · have hhalf := hα_bound (1 / 2) (by norm_num) (by norm_num)
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by norm_num)).ne', add_top] at hhalf
    rw [htop, add_top]; exact hhalf
  · have hlim_lhs : Tendsto (fun k => interiorProb m f * bayesAsymRisk m f (syncWeights c)
          + ENNReal.ofReal (αseq k) * jointLevelAndRxFloor m f c wM₀ wM_loc u C_lvl)
        atTop (𝓝 (interiorProb m f * bayesAsymRisk m f (syncWeights c)
          + jointLevelAndRxFloor m f c wM₀ wM_loc u C_lvl)) := by
      have hmul : Tendsto (fun k => ENNReal.ofReal (αseq k) * jointLevelAndRxFloor m f c wM₀ wM_loc u C_lvl)
          atTop (𝓝 (jointLevelAndRxFloor m f c wM₀ wM_loc u C_lvl)) := by
        simpa only [one_mul] using ENNReal.Tendsto.mul_const hα_lim (Or.inr hfin)
      exact tendsto_const_nhds.add hmul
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

/-- **Uncapped true additive end-to-end lower bound:** whenever `C_lvl` lies
above `v3Uncapped` on every remote speaker and feasible propagation delay
`δ ∈ (0, roundTrip)`, the `C_lvl` cap disappears completely. -/
theorem Compared.end_to_end_lower_bound_uncapped [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {world : Ω → World H R} {lookahead : ℕ+} {c : Weights} {u C_lvl : ℝ} {Msg : Type}
    {τ : Solution H R Msg}
    (hτ : Compared m f lookahead c u Msg τ)
    (hW : Holds m f P world)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hC : 0 ≤ C_lvl)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hwM_pos : 0 < effMissedWeightE2E m f c C_lvl u)
    (hcap : ∀ r : Fin R, m.host r ≠ m.sender →
      ∀ δ ∈ Set.Ioo (0 : ℝ) (f.roundTrip m.sender (m.host r)),
        v3Uncapped m f c (effMissedWeightE2E m f c C_lvl u) c.discontinuities u r δ ≤ ENNReal.ofReal C_lvl) :
    endToEndLowerFloorUncapped m f c u C_lvl
      ≤ τ.expectedCost P world lookahead c
        + ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u) := by
  have heq : endToEndLowerFloor m f c u C_lvl = endToEndLowerFloorUncapped m f c u C_lvl := by
    unfold endToEndLowerFloor endToEndLowerFloorUncapped jointLevelAndRxFloor jointLevelAndRxFloorUncapped
    congr 2
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : m.host r = m.sender
    · rw [ite_eq_left hr, ite_eq_left hr]
    · rw [ite_eq_right hr, ite_eq_right hr]
      exact remoteLevelFloor_eq_uncapped_of_le m f c (hcap r hr)
  rw [← heq]
  exact hτ.end_to_end_lower_bound hW hex hR hu0 hu1 hC hpos hwM_pos

/-- **Combined end-to-end lower bound:** simultaneously dominates the true
additive end-to-end floor (sync asymmetry + remote level/disturbance + local
receiver xruns), the standalone full-weight peer-graph Bayes asymmetry floor
(including `c.tracking`), and the all-speaker receiver-xrun floor. -/
theorem Compared.end_to_end_combined_lower_bound [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {world : Ω → World H R} {lookahead : ℕ+} {c : Weights} {u C_lvl : ℝ} {Msg : Type}
    {τ : Solution H R Msg}
    (hτ : Compared m f lookahead c u Msg τ)
    (hW : Holds m f P world)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hC : 0 ≤ C_lvl)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hwM_pos : 0 < effMissedWeightE2E m f c C_lvl u)
    (hmissed_asym : 12 * (R : ℝ) * maxAsymFrameCost m f c
        ≤ (c.missed : ℝ) * (1 - u) * m.rate * Real.exp (-3 * m.clockTolerance)) :
    max (endToEndLowerFloor m f c u C_lvl)
        (max (interiorProb m f * bayesAsymRisk m f c) (rxXrunFloor m f c))
      ≤ τ.expectedCost P world lookahead c
        + ENNReal.ofReal (bridgeRateErr m c (e2eLevelCap m f c C_lvl) u) := by
  refine max_le (hτ.end_to_end_lower_bound hW hex hR hu0 hu1 hC hpos hwM_pos) (max_le ?_ ?_)
  · exact (hτ.asymmetry_lower_bound hW hex hR hu0 hu1 hmissed_asym).trans le_self_add
  · exact (rxXrunFloor_le_expectedCost hW τ lookahead c).trans le_self_add

end Unisono.Spec.StreamingWorld
