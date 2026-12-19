-- SPDX-License-Identifier: MPL-2.0
module

public import Unisono.Solutions.Adaptive.RunArqDrainRunMaster

/-!
# Piece-1 Measurable Coordinates, `Piece1ProbSpec`, and Per-Coordinate Tail Bounds

Prepares all probabilistic coordinate bounds consumed by `RunArqDrainRun.lean`:

* **Section 1 (`Piece1ExpJitLaws`, `ae_piece1Tame`, `GoodBase`):**
  - `Piece1ExpJitLaws esp p1`: exact exponential jitter laws (`txF, ownF, rxJ, rx0, txR, ownR,
    pktR, pktF`), scaled `TwoPhaseEpisodes.Valid` witnesses for `cs_sc, lpR_sc, ms1_sc`, and
    `rate₂ < rate₁` when active for the 5 `lastZero` episodes.
  - `ae_piece1Tame`: `∀ᵐ ω ∂P, Piece1Tame p1 (D ω)`.
  - `GoodBase pl p1 b`: finite measurable `MaskInvariant` event on `p1PartGroup 0` capturing all
    clock/capture-spacing inequalities needed for fixed-`d₀` tail soundness.
* **Section 2 (Measurable `MaskInvariant` Coordinates):**
  - `pureDelayAgeCardM`, `epCoordZM`, `redrawnWindowHitM`, `jitSubZM`, `cDiffTerm`, `cPosConst`,
    `cPosExcess1`, `cPosExcess2`, `p1CoordZ`, `p1CaseRestr`, `p1CaseSlF`.
  - Measurability, `MaskInvariant` / `keepDraw` factorization on `p1PartGroup`, nonnegativity, and
    exact agreement with `epCoordZ` / `jitSubZ` / `b0_lost_six_cases` on regular shaped draws.
* **Section 3 (`Piece1ProbSpec` & `p1CoordTail_sound`):**
  - `EpUnrestrParams`, `EpLastZeroParams`, `JitSubParams`, `RevDiffPostParams`, `Piece1ProbSpec`.
  - Closed-form per-coordinate restriction caps `p1CoordRestrCap` and tail bounds `p1CoordTail`.
  - `p1CoordRestr_prob_le` and `p1CoordTail_sound` for every fixed `d₀ ∈ GoodBase pl p1 b`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology Unisono.Spec.StreamingWorld.RunMeasurable
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Spec.GenerativeWorld (pauseLaw sumLaw)
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-! ## Section 1 — Exponential Jitter Laws, `ae_piece1Tame`, and `GoodBase` -/

section BaseAndTame

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- Exact exponential jitter laws, scaled reverse-3 `TwoPhaseEpisodes.Valid` witnesses, and
`rate₂ < rate₁` conditions needed by the Piece-1 coordinate tail engines. -/
structure Piece1ExpJitLaws {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    (esp : WifiEpSpecs m f j) {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) where
  a_txF : ℝ
  a_ownF : ℝ
  a_rxJ : ℝ
  a_rx0 : ℝ
  a_txR : ℝ
  a_ownR : ℝ
  a_pktR : ℝ
  a_pktF : ℝ
  ha_txF : 0 < a_txF
  ha_ownF : 0 < a_ownF
  ha_rxJ : 0 < a_rxJ
  ha_rx0 : 0 < a_rx0
  ha_txR : 0 < a_txR
  ha_ownR : 0 < a_ownR
  ha_pktR : 0 < a_pktR
  ha_pktF : 0 < a_pktF
  hlaw_txF : f.txJitterLaw m.sender = expMeasure a_txF
  hlaw_ownF : f.jitterLaw m.sender j = expMeasure a_ownF
  hlaw_rxJ : f.rxJitterLaw j = expMeasure a_rxJ
  hlaw_rx0 : f.rxJitterLaw m.sender = expMeasure a_rx0
  hlaw_txR : f.txJitterLaw j = expMeasure a_txR
  hlaw_ownR : f.jitterLaw j m.sender = expMeasure a_ownR
  hlaw_pktR : f.pktJitterLaw j m.sender = expMeasure a_pktR
  hlaw_pktF : f.pktJitterLaw m.sender j = expMeasure a_pktF
  ha_pktR_le_txR : a_pktR ≤ a_txR
  ha_ownR_eq_pktR : a_ownR = a_pktR
  tilt_cs : ℝ
  tilt_lpR : ℝ
  tilt_ms1 : ℝ
  hcs_sc_valid : 0 < p1.α_cs → (scaleTwoPhaseEpisodes esp.cs (1 / p1.α_cs) tilt_cs).Valid
  hlpR_sc_valid : 0 < p1.α_lpR → (scaleTwoPhaseEpisodes esp.lpR (1 / p1.α_lpR) tilt_lpR).Valid
  hms1_sc_valid : 0 < p1.α_ms1 → (scaleTwoPhaseEpisodes esp.ms1 (1 / p1.α_ms1) tilt_ms1).Valid
  hμ_hp0 : 0 < esp.hp0.rate → esp.hp0.rate₂ < esp.hp0.rate₁
  hμ_outF : 0 < esp.outF.rate → esp.outF.rate₂ < esp.outF.rate₁
  hμ_lpF : 0 < esp.lpF.rate → esp.lpF.rate₂ < esp.lpF.rate₁
  hμ_ms0 : 0 < esp.ms0.rate → esp.ms0.rate₂ < esp.ms0.rate₁
  hμ_cs : 0 < esp.cs.rate → esp.cs.rate₂ < esp.cs.rate₁

omit [DecidableEq H] in
/-- For `expMeasure a` (`a > 0`), `Set.Ici g` has measure `ENNReal.ofReal (exp (-a * g))` for
`0 ≤ g` (since `expMeasure a` has a density, hence zero singletons). -/
theorem expMeasure_Ici_eq {a g : ℝ} (ha : 0 < a) (hg : 0 ≤ g) :
    expMeasure a (Set.Ici g) = ENNReal.ofReal (Real.exp (-a * g)) := by
  have _ := isProbabilityMeasure_expMeasure ha
  have hsingle : expMeasure a {g} = 0 := by
    rw [expMeasure, gammaMeasure, withDensity_apply _ (measurableSet_singleton g)]
    exact setLIntegral_measure_zero _ _ (by simp)
  have hsplit : Set.Ici g = {g} ∪ Set.Ioi g := by
    ext x; simp only [Set.mem_Ici, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioi]
    exact le_iff_eq_or_lt.trans (or_congr eq_comm Iff.rfl)
  rw [hsplit, measure_union (Set.disjoint_singleton_left.2 (lt_irrefl g)) measurableSet_Ioi,
    hsingle, zero_add]
  have h1 := sumLaw_expMeasure_Ioi_all ha 1 g
  have hs1 : sumLaw (expMeasure a) 1 = expMeasure a := by simp [sumLaw]
  rw [hs1] at h1; rw [h1]; congr 1
  unfold erlangTail; rw [ite_eq_right (not_lt.2 hg)]
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
    neg_mul]

omit [DecidableEq H] in
/-- Upper bound on `drawLaw f (u, v) {z | z.2 = true ∨ g ≤ z.1}` when `pktJitterLaw u v = exp a`. -/
theorem drawLaw_dropOrGe_exp_le {m : Told H R} {f : Member m} (u v : H) {a g : ℝ}
    (ha : 0 < a) (hg : 0 ≤ g) (hlaw : f.pktJitterLaw u v = expMeasure a) :
    drawLaw f (u, v) {z : ℝ × Bool | z.2 = true ∨ g ≤ z.1}
      ≤ ENNReal.ofReal (f.lossProbability u v + Real.exp (-a * g)) := by
  have _ := f.pktJitterLaw_prob u v
  have hprod : drawLaw f (u, v) = (f.pktJitterLaw u v).prod (dropLaw (f.lossProbability u v)) := rfl
  have hunion : {z : ℝ × Bool | z.2 = true ∨ g ≤ z.1}
      = (Set.univ ×ˢ ({true} : Set Bool)) ∪ (Set.Ici g ×ˢ Set.univ) := by
    ext ⟨x, b⟩; simp
  rw [hunion]
  refine (measure_union_le _ _).trans ?_
  rw [hprod, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul, mul_one,
    hlaw, expMeasure_Ici_eq ha hg]
  have hdrop : dropLaw (f.lossProbability u v) {true}
      = ENNReal.ofReal (f.lossProbability u v) := by
    unfold dropLaw
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton true), Set.indicator_of_mem,
      Set.mem_singleton_iff, Bool.false_eq_true, not_false_eq_true, Set.indicator_of_notMem,
      Pi.one_apply, mul_one, mul_zero, add_zero]
  rw [hdrop, ENNReal.ofReal_add (f.lossProbability_nonneg u v) (Real.exp_pos _).le]

omit [DecidableEq H] in
/-- Upper bound on `drawLaw f (u, v) {z | g ≤ z.1}` when `pktJitterLaw u v = exp a`. -/
theorem drawLaw_ge_exp_le {m : Told H R} {f : Member m} (u v : H) {a g : ℝ}
    (ha : 0 < a) (hg : 0 ≤ g) (hlaw : f.pktJitterLaw u v = expMeasure a) :
    drawLaw f (u, v) {z : ℝ × Bool | g ≤ z.1} ≤ ENNReal.ofReal (Real.exp (-a * g)) := by
  have _ := f.pktJitterLaw_prob u v
  have hprod : drawLaw f (u, v) = (f.pktJitterLaw u v).prod (dropLaw (f.lossProbability u v)) := rfl
  have heq : {z : ℝ × Bool | g ≤ z.1} = Set.Ici g ×ˢ (Set.univ : Set Bool) := by ext ⟨x, b⟩; simp
  rw [heq, hprod, Measure.prod_prod, measure_univ, mul_one, hlaw, expMeasure_Ici_eq ha hg]

omit [DecidableEq H] in
/-- Exact measure of `{z | z.2 = true}` under `drawLaw f (u, v)`. -/
theorem drawLaw_drop_le {m : Told H R} {f : Member m} (u v : H) :
    drawLaw f (u, v) {z : ℝ × Bool | z.2 = true}
      ≤ ENNReal.ofReal (f.lossProbability u v) := by
  have _ := f.pktJitterLaw_prob u v
  have hprod : drawLaw f (u, v) = (f.pktJitterLaw u v).prod (dropLaw (f.lossProbability u v)) := rfl
  have heq : {z : ℝ × Bool | z.2 = true} = (Set.univ : Set ℝ) ×ˢ ({true} : Set Bool) := by
    ext ⟨x, b⟩; simp
  rw [heq, hprod, Measure.prod_prod, measure_univ, one_mul]
  unfold dropLaw
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton true), Set.indicator_of_mem,
    Set.mem_singleton_iff, Bool.false_eq_true, not_false_eq_true, Set.indicator_of_notMem,
    Pi.one_apply, mul_one, mul_zero, add_zero, le_rfl]

omit [DecidableEq H] in
/-- Effective `TwoPhaseEpisodes` for each of the 9 Piece-1 episode coordinates (`epPath i`):
uses `scaleTwoPhaseEpisodes` on `i ∈ {4, 7, 8}` when `α > 0`. -/
def Piece1ExpJitLaws.epSpec {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} {p1 : Piece1Spec sp cp esp ps}
    (jl : Piece1ExpJitLaws esp p1) : Fin 9 → TwoPhaseEpisodes
  | ⟨0, _⟩ => esp.hp0
  | ⟨1, _⟩ => esp.outF
  | ⟨2, _⟩ => esp.lpF
  | ⟨3, _⟩ => esp.ms0
  | ⟨4, _⟩ => if 0 < p1.α_cs then scaleTwoPhaseEpisodes esp.cs (1 / p1.α_cs) jl.tilt_cs
              else esp.cs
  | ⟨5, _⟩ => esp.hp1
  | ⟨6, _⟩ => esp.outR
  | ⟨7, _⟩ => if 0 < p1.α_lpR then scaleTwoPhaseEpisodes esp.lpR (1 / p1.α_lpR) jl.tilt_lpR
              else esp.lpR
  | ⟨8, _⟩ => if 0 < p1.α_ms1 then scaleTwoPhaseEpisodes esp.ms1 (1 / p1.α_ms1) jl.tilt_ms1
              else esp.ms1

omit [DecidableEq H] in
theorem Piece1ExpJitLaws.epSpec_valid {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} {p1 : Piece1Spec sp cp esp ps}
    (jl : Piece1ExpJitLaws esp p1) (i : Fin 9) : (jl.epSpec i).Valid := by
  fin_cases i
  · exact esp.hhp0
  · exact esp.houtF
  · exact esp.hlpF
  · exact esp.hms0
  · dsimp only [Piece1ExpJitLaws.epSpec]; split_ifs with h
    · exact jl.hcs_sc_valid h
    · exact esp.hcs
  · exact esp.hhp1
  · exact esp.houtR
  · dsimp only [Piece1ExpJitLaws.epSpec]; split_ifs with h
    · exact jl.hlpR_sc_valid h
    · exact esp.hlpR
  · dsimp only [Piece1ExpJitLaws.epSpec]; split_ifs with h
    · exact jl.hms1_sc_valid h
    · exact esp.hms1

omit [DecidableEq H] in
/-- Each Piece-1 episode path `p1.epPath i (D ω)` is an `EpisodeProcess` with law `jl.epSpec i`
(provided its rate is positive, or unconditionally for `i ∉ {4, 7, 8}`). -/
theorem Piece1ExpJitLaws.epPath_process {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} {p1 : Piece1Spec sp cp esp ps}
    (jl : Piece1ExpJitLaws esp p1) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw H R} (hD : Prior m f P D) (i : Fin 9) (hr : 0 < (jl.epSpec i).rate) :
    EpisodeProcess (jl.epSpec i).rate (jl.epSpec i).law (fun ω => p1.epPath i (D ω)) P := by
  fin_cases i
  · exact esp.hhp0_r ▸ esp.hhp0_l ▸ episodeProcess_hostPaused hD m.sender
  · exact esp.houtF_r ▸ esp.houtF_l ▸ episodeProcess_outage hD m.sender j
  · exact esp.hlpF_r ▸ esp.hlpF_l ▸ episodeProcess_linkPaused hD m.sender j
  · exact esp.hms0_r ▸ esp.hms0_l ▸ episodeProcess_mediumStorm hD m.sender
  · have hpos : 0 < esp.cs.rate := by
      dsimp only [Piece1ExpJitLaws.epSpec] at hr; split_ifs at hr <;> exact hr
    have hα : 0 < p1.α_cs := p1.hα_cs_pos hpos
    dsimp only [Piece1ExpJitLaws.epSpec, Piece1Spec.epPath]; simp only [hα, ↓reduceIte]
    exact episodeProcess_scale esp.hcs
      (esp.hcs_r ▸ esp.hcs_l ▸ episodeProcess_channelStorm hD) (one_div_pos.2 hα) jl.tilt_cs
  · exact esp.hhp1_r ▸ esp.hhp1_l ▸ episodeProcess_hostPaused hD j
  · exact esp.houtR_r ▸ esp.houtR_l ▸ episodeProcess_outage hD j m.sender
  · have hpos : 0 < esp.lpR.rate := by
      dsimp only [Piece1ExpJitLaws.epSpec] at hr; split_ifs at hr <;> exact hr
    have hα : 0 < p1.α_lpR := p1.hα_lpR_pos hpos
    dsimp only [Piece1ExpJitLaws.epSpec, Piece1Spec.epPath]; simp only [hα, ↓reduceIte]
    exact episodeProcess_scale esp.hlpR
      (esp.hlpR_r ▸ esp.hlpR_l ▸ episodeProcess_linkPaused hD j m.sender) (one_div_pos.2 hα)
      jl.tilt_lpR
  · have hpos : 0 < esp.ms1.rate := by
      dsimp only [Piece1ExpJitLaws.epSpec] at hr; split_ifs at hr <;> exact hr
    have hα : 0 < p1.α_ms1 := p1.hα_ms1_pos hpos
    dsimp only [Piece1ExpJitLaws.epSpec, Piece1Spec.epPath]; simp only [hα, ↓reduceIte]
    exact episodeProcess_scale esp.hms1
      (esp.hms1_r ▸ esp.hms1_l ▸ episodeProcess_mediumStorm hD j) (one_div_pos.2 hα) jl.tilt_ms1

omit [DecidableEq H] in
/-- When `(jl.epSpec i).rate = 0`, `p1.epPath i (D ω)` is identically `0` a.e. -/
theorem Piece1ExpJitLaws.epPath_ae_zero_of_rate_zero {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl}
    {cp : WifiConsParams pl} {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    {p1 : Piece1Spec sp cp esp ps} (jl : Piece1ExpJitLaws esp p1)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    (i : Fin 9) (hr0 : ¬ 0 < (jl.epSpec i).rate) :
    ∀ᵐ ω ∂P, ∀ t : Time, p1.epPath i (D ω) t = 0 := by
  have hzero : (jl.epSpec i).rate = 0 :=
    le_antisymm (not_lt.1 hr0) (jl.epSpec_valid i).rate_nonneg
  fin_cases i
  · exact episodeProcess_rate_zero_ae_eq_zero
      (hzero ▸ esp.hhp0_r ▸ esp.hhp0_l ▸ episodeProcess_hostPaused hD m.sender)
  · exact episodeProcess_rate_zero_ae_eq_zero
      (hzero ▸ esp.houtF_r ▸ esp.houtF_l ▸ episodeProcess_outage hD m.sender j)
  · exact episodeProcess_rate_zero_ae_eq_zero
      (hzero ▸ esp.hlpF_r ▸ esp.hlpF_l ▸ episodeProcess_linkPaused hD m.sender j)
  · exact episodeProcess_rate_zero_ae_eq_zero
      (hzero ▸ esp.hms0_r ▸ esp.hms0_l ▸ episodeProcess_mediumStorm hD m.sender)
  · have hcs0 : esp.cs.rate = 0 := by
      dsimp only [Piece1ExpJitLaws.epSpec] at hzero; split_ifs at hzero <;> exact hzero
    have hae := episodeProcess_rate_zero_ae_eq_zero
      (hcs0 ▸ esp.hcs_r ▸ esp.hcs_l ▸ episodeProcess_channelStorm hD)
    filter_upwards [hae] with ω hω t
    dsimp only [Piece1Spec.epPath]; split_ifs <;> simp [hω t]
  · exact episodeProcess_rate_zero_ae_eq_zero
      (hzero ▸ esp.hhp1_r ▸ esp.hhp1_l ▸ episodeProcess_hostPaused hD j)
  · exact episodeProcess_rate_zero_ae_eq_zero
      (hzero ▸ esp.houtR_r ▸ esp.houtR_l ▸ episodeProcess_outage hD j m.sender)
  · have hlp0 : esp.lpR.rate = 0 := by
      dsimp only [Piece1ExpJitLaws.epSpec] at hzero; split_ifs at hzero <;> exact hzero
    have hae := episodeProcess_rate_zero_ae_eq_zero
      (hlp0 ▸ esp.hlpR_r ▸ esp.hlpR_l ▸ episodeProcess_linkPaused hD j m.sender)
    filter_upwards [hae] with ω hω t
    dsimp only [Piece1Spec.epPath]; split_ifs <;> simp [hω t]
  · have hms0 : esp.ms1.rate = 0 := by
      dsimp only [Piece1ExpJitLaws.epSpec] at hzero; split_ifs at hzero <;> exact hzero
    have hae := episodeProcess_rate_zero_ae_eq_zero
      (hms0 ▸ esp.hms1_r ▸ esp.hms1_l ▸ episodeProcess_mediumStorm hD j)
    filter_upwards [hae] with ω hω t
    dsimp only [Piece1Spec.epPath]; split_ifs <;> simp [hω t]

private theorem tame_convex_sum3 {X₁ X₂ X₃ : Time → ℝ} {α₁ α₂ α₃ : ℝ}
    (h1 : 0 ≤ α₁) (h2 : 0 ≤ α₂) (h3 : 0 ≤ α₃) (hsum : α₁ + α₂ + α₃ = 1)
    (ht1 : 0 < α₁ → GenerativeWorld.Tame (fun t => (1 / α₁) * X₁ t))
    (hf1 : α₁ = 0 → ∀ t, X₁ t = 0)
    (ht2 : 0 < α₂ → GenerativeWorld.Tame (fun t => (1 / α₂) * X₂ t))
    (hf2 : α₂ = 0 → ∀ t, X₂ t = 0)
    (ht3 : 0 < α₃ → GenerativeWorld.Tame (fun t => (1 / α₃) * X₃ t))
    (hf3 : α₃ = 0 → ∀ t, X₃ t = 0) :
    GenerativeWorld.Tame (fun t => X₁ t + X₂ t + X₃ t) := by
  have hpart : ∀ {Y : Time → ℝ} {α : ℝ}, 0 ≤ α →
      (0 < α → GenerativeWorld.Tame (fun t => (1 / α) * Y t)) →
      (α = 0 → ∀ t, Y t = 0) →
      ∃ B : ℕ, ∀ k : ℕ, Y 0 - Y (-(k : ℝ)) ≤ α * ((k : ℝ) + (B : ℝ)) := by
    intro Y α hα ht hf
    by_cases hpos : 0 < α
    · obtain ⟨B, hB⟩ := ht hpos
      refine ⟨B, fun k => ?_⟩
      have hk := hB k
      have hmul := mul_le_mul_of_nonneg_left hk hα
      have hsimp : α * ((1 / α) * Y 0 - (1 / α) * Y (-(k : ℝ))) = Y 0 - Y (-(k : ℝ)) := by
        field_simp [hpos.ne']
      linarith
    · have h0 : α = 0 := le_antisymm (not_lt.1 hpos) hα
      exact ⟨0, fun k => by simp [hf h0, h0]⟩
  obtain ⟨B₁, hB₁⟩ := hpart h1 ht1 hf1
  obtain ⟨B₂, hB₂⟩ := hpart h2 ht2 hf2
  obtain ⟨B₃, hB₃⟩ := hpart h3 ht3 hf3
  refine ⟨max B₁ (max B₂ B₃), fun k => ?_⟩
  have h1k := hB₁ k; have h2k := hB₂ k; have h3k := hB₃ k
  have hm1 : (B₁ : ℝ) ≤ ((max B₁ (max B₂ B₃) : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
  have hm2 : (B₂ : ℝ) ≤ ((max B₁ (max B₂ B₃) : ℕ) : ℝ) := by
    exact_mod_cast (le_max_left _ _).trans (le_max_right _ _)
  have hm3 : (B₃ : ℝ) ≤ ((max B₁ (max B₂ B₃) : ℕ) : ℝ) := by
    exact_mod_cast (le_max_right _ _).trans (le_max_right _ _)
  nlinarith

/-- Almost-sure path tameness and rate-0 flatness bundle for Piece 1 (`ae_piece1Tame`). -/
theorem ae_piece1Tame [Countable H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} {p1 : Piece1Spec sp cp esp ps}
    (jl : Piece1ExpJitLaws esp p1) (hj : j ≠ m.sender)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) :
    ∀ᵐ ω ∂P, Piece1Tame p1 (D ω) := by
  have hms0 : ∀ᵐ ω ∂P, GenerativeWorld.Tame ((D ω).mediumStorm m.sender) :=
    ae_tame_of_subExp (esp.hms0_r ▸ esp.hms0_l ▸ episodeProcess_mediumStorm hD m.sender)
      esp.hms0.subExp ((div_lt_one esp.hms0.tilt_pos).1 esp.hms0.ratio_lt_one)
  have hcs : ∀ᵐ ω ∂P, GenerativeWorld.Tame (D ω).channelStorm :=
    ae_tame_of_subExp (esp.hcs_r ▸ esp.hcs_l ▸ episodeProcess_channelStorm hD)
      esp.hcs.subExp ((div_lt_one esp.hcs.tilt_pos).1 esp.hcs.ratio_lt_one)
  have hcs_s : ∀ᵐ ω ∂P, 0 < p1.α_cs →
      GenerativeWorld.Tame fun t => (1 / p1.α_cs) * (D ω).channelStorm t := by
    by_cases hα : 0 < p1.α_cs
    · have hv := jl.hcs_sc_valid hα
      have hep := episodeProcess_scale esp.hcs
        (esp.hcs_r ▸ esp.hcs_l ▸ episodeProcess_channelStorm hD) (one_div_pos.2 hα) jl.tilt_cs
      exact (ae_tame_of_subExp hep hv.subExp ((div_lt_one hv.tilt_pos).1 hv.ratio_lt_one)).mono
        fun _ ht _ => ht
    · exact ae_of_all _ fun _ h => absurd h hα
  have hlpR_s : ∀ᵐ ω ∂P, 0 < p1.α_lpR →
      GenerativeWorld.Tame fun t => (1 / p1.α_lpR) * (D ω).linkPaused j m.sender t := by
    by_cases hα : 0 < p1.α_lpR
    · have hv := jl.hlpR_sc_valid hα
      have hep := episodeProcess_scale esp.hlpR
        (esp.hlpR_r ▸ esp.hlpR_l ▸ episodeProcess_linkPaused hD j m.sender) (one_div_pos.2 hα)
        jl.tilt_lpR
      exact (ae_tame_of_subExp hep hv.subExp ((div_lt_one hv.tilt_pos).1 hv.ratio_lt_one)).mono
        fun _ ht _ => ht
    · exact ae_of_all _ fun _ h => absurd h hα
  have hms1_s : ∀ᵐ ω ∂P, 0 < p1.α_ms1 →
      GenerativeWorld.Tame fun t => (1 / p1.α_ms1) * (D ω).mediumStorm j t := by
    by_cases hα : 0 < p1.α_ms1
    · have hv := jl.hms1_sc_valid hα
      have hep := episodeProcess_scale esp.hms1
        (esp.hms1_r ▸ esp.hms1_l ▸ episodeProcess_mediumStorm hD j) (one_div_pos.2 hα) jl.tilt_ms1
      exact (ae_tame_of_subExp hep hv.subExp ((div_lt_one hv.tilt_pos).1 hv.ratio_lt_one)).mono
        fun _ ht _ => ht
    · exact ae_of_all _ fun _ h => absurd h hα
  have hflat_cs : ∀ᵐ ω ∂P, p1.α_cs = 0 → ∀ t, (D ω).channelStorm t = 0 := by
    by_cases h0 : p1.α_cs = 0
    · have hr0 : esp.cs.rate = 0 := le_antisymm
        (not_lt.1 fun hr => (p1.hα_cs_pos hr).ne' h0) esp.hcs.rate_nonneg
      exact (episodeProcess_rate_zero_ae_eq_zero
        (hr0 ▸ esp.hcs_r ▸ esp.hcs_l ▸ episodeProcess_channelStorm hD)).mono fun _ h _ => h
    · exact ae_of_all _ fun _ h => absurd h h0
  have hflat_lpR : ∀ᵐ ω ∂P, p1.α_lpR = 0 → ∀ t, (D ω).linkPaused j m.sender t = 0 := by
    by_cases h0 : p1.α_lpR = 0
    · have hr0 : esp.lpR.rate = 0 := le_antisymm
        (not_lt.1 fun hr => (p1.hα_lpR_pos hr).ne' h0) esp.hlpR.rate_nonneg
      exact (episodeProcess_rate_zero_ae_eq_zero
        (hr0 ▸ esp.hlpR_r ▸ esp.hlpR_l ▸ episodeProcess_linkPaused hD j m.sender)).mono
          fun _ h _ => h
    · exact ae_of_all _ fun _ h => absurd h h0
  have hflat_ms1 : ∀ᵐ ω ∂P, p1.α_ms1 = 0 → ∀ t, (D ω).mediumStorm j t = 0 := by
    by_cases h0 : p1.α_ms1 = 0
    · have hr0 : esp.ms1.rate = 0 := le_antisymm
        (not_lt.1 fun hr => (p1.hα_ms1_pos hr).ne' h0) esp.hms1.rate_nonneg
      exact (episodeProcess_rate_zero_ae_eq_zero
        (hr0 ▸ esp.hms1_r ▸ esp.hms1_l ▸ episodeProcess_mediumStorm hD j)).mono fun _ h _ => h
    · exact ae_of_all _ fun _ h => absurd h h0
  filter_upwards [hD.ae_regular, hms0, hcs, hcs_s, hlpR_s, hms1_s, hflat_cs, hflat_lpR,
    hflat_ms1] with ω hd t_ms0 t_cs t_css t_lps t_mss f_cs f_lp f_ms
  have hsh := hD.shaped ω
  have ht_rev3 : GenerativeWorld.Tame (X_rev3 f j (D ω)) := by
    set s_rev : ℝ := splitPart (D ω) j m.sender * f.roundTrip j m.sender
    have hs_nn : 0 ≤ s_rev := by
      dsimp only [s_rev]; rw [splitPart_eq_split hsh hj]
      exact mul_nonneg (hd.split_mem j m.sender).1.le (f.roundTrip_pos j m.sender).le
    have hcs_sh : 0 < p1.α_cs →
        GenerativeWorld.Tame (fun t => (1 / p1.α_cs) * (D ω).channelStorm (t + s_rev)) := by
      intro hα
      obtain ⟨B, hB⟩ := t_css hα
      refine ⟨B + Nat.ceil ((1 / p1.α_cs) * (D ω).channelStorm s_rev
          - (1 / p1.α_cs) * (D ω).channelStorm 0), fun k => ?_⟩
      have hk := hB k
      have hmo : (1 / p1.α_cs) * (D ω).channelStorm (-(k : ℝ))
          ≤ (1 / p1.α_cs) * (D ω).channelStorm (-(k : ℝ) + s_rev) :=
        mul_le_mul_of_nonneg_left (hsh.channelStorm_monotone (by linarith)) (one_div_nonneg.2 hα.le)
      have hcl := Nat.le_ceil ((1 / p1.α_cs) * (D ω).channelStorm s_rev
        - (1 / p1.α_cs) * (D ω).channelStorm 0)
      dsimp only at hk ⊢; rw [zero_add]; push_cast; linarith
    have hf_sh : p1.α_cs = 0 → ∀ t, (D ω).channelStorm (t + s_rev) = 0 := fun h0 t =>
      f_cs h0 (t + s_rev)
    exact tame_convex_sum3 p1.hα_lpR_nn p1.hα_ms1_nn p1.hα_cs_nn p1.hα_sum
      t_lps f_lp t_mss f_ms hcs_sh hf_sh
  exact ⟨ht_rev3, t_ms0, t_cs, t_css, t_lps, t_mss, f_cs, f_lp, f_ms⟩

/-- Finite `MaskInvariant` event on `p1PartGroup m j 0` (`clockSplitParts ∪ {.deviceJitter none}`)
capturing every deterministic clock, grid-step, capture-spacing, and `readyAtM` inequality needed
by the fixed-`d₀` per-coordinate tail bounds. -/
def GoodBase {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (b : ℕ) : Set (Draw H R) :=
  {d | (∀ k ∈ Finset.Ico (-(p1.K_start : ℤ) - 5) ((max pl.K_L p1.M_post_jit : ℤ) + 2),
          pl.tickLo ≤ pl.gridTime b (k + 1) d - pl.gridTime b k d
            ∧ pl.gridTime b (k + 1) d - pl.gridTime b k d ≤ pl.tickHi)
      ∧ (∀ s ∈ Finset.range b, ∀ s' ∈ Finset.range (b + 1), s ≤ s' →
          ((s' - s : ℕ) : ℝ) * pl.blkLo
            ≤ d.captureAtM f ((s' + 1) * m.devBlockSize none - 1)
              - d.captureAtM f ((s + 1) * m.devBlockSize none - 1))
      ∧ (∀ s ∈ Finset.range (b + 1),
          d.captureAtM f ((s + 1) * m.devBlockSize none - 1) ≤ readyAtM f s d)
      ∧ readyAtM f b d ≤ d.captureAtM f ((b + 1) * m.devBlockSize none - 1) + pl.τ_can
      ∧ d.captureAtM f ((b + 1) * m.devBlockSize none - 1) + pl.D_trig ≤ pl.gridTime b 0 d
      ∧ pl.gridTime b 0 d
          ≤ d.captureAtM f ((b + 1) * m.devBlockSize none - 1)
            + blkHi1 m + pl.D_trig + 2 * pl.tickHi}

private theorem keepDraw_sub_eq {A B : Set (Part H R)} (hAB : A ⊆ B) (d : Draw H R) :
    keepDraw A (keepDraw B d) = keepDraw A d := by
  classical
  have hof : (Draw.ofParts (keepParts B (d.part (GenerativeWorld.refOrientation H)))).part
      (GenerativeWorld.refOrientation H)
      = keepParts B (d.part (GenerativeWorld.refOrientation H)) := by
    funext pt
    cases pt with
    | split z =>
      have hne : (GenerativeWorld.refOrientation H z).1.1
          ≠ (GenerativeWorld.refOrientation H z).1.2 := fun heq => z.2 (by
        rw [← (GenerativeWorld.refOrientation H z).2, heq]; exact Sym2.mk_isDiag_iff.mpr rfl)
      have hp : GenerativeWorld.pairOf _ _ hne = z :=
        Subtype.ext (GenerativeWorld.refOrientation H z).2
      show (Draw.ofParts _).split _ _ = _
      simp only [Draw.ofParts, dite_eq_right hne]; rw [hp]; exact ite_eq_left rfl
    | _ => rfl
  unfold keepDraw; congr 1; rw [hof]
  funext pt; unfold keepParts
  by_cases hA : pt ∈ A
  · rw [ite_eq_left hA, ite_eq_left (hAB hA), ite_eq_left hA]
  · rw [ite_eq_right hA, ite_eq_right hA]

theorem keepDraw_p1Base_captureAtM {m : Told H R} (f : Member m) (j : H) (n : ℕ) (d : Draw H R) :
    (keepDraw (p1PartGroup m j 0) d).captureAtM f n = d.captureAtM f n := by
  have hsub : clockSplitParts H R ⊆ p1PartGroup m j 0 := Set.subset_union_left
  rw [← keepDraw_clockSplit_captureAtM f (keepDraw (p1PartGroup m j 0) d) n,
    keepDraw_sub_eq hsub d, keepDraw_clockSplit_captureAtM]

theorem keepDraw_p1Base_gridTime {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} (pl : WifiArqPlan m f p j L) (b : ℕ) (k : ℤ) (d : Draw H R) :
    pl.gridTime b k (keepDraw (p1PartGroup m j 0) d) = pl.gridTime b k d := by
  have hsub : clockSplitParts H R ⊆ p1PartGroup m j 0 := Set.subset_union_left
  rw [← pl.gridTime_keepDraw_clockSplit b k (keepDraw (p1PartGroup m j 0) d),
    keepDraw_sub_eq hsub d, pl.gridTime_keepDraw_clockSplit]

theorem keepDraw_p1Base_readyAtM {m : Told H R} (f : Member m) (j : H) (s : ℕ) (d : Draw H R) :
    readyAtM f s (keepDraw (p1PartGroup m j 0) d) = readyAtM f s d := by
  classical
  have hdj : (keepDraw (p1PartGroup m j 0) d).deviceJitter none = d.deviceJitter none := by
    have hmem : Part.deviceJitter (H := H) (R := R) none ∈ p1PartGroup m j 0 :=
      Set.mem_union_right _ (Set.mem_singleton _)
    change keepParts (p1PartGroup m j 0) (d.part (GenerativeWorld.refOrientation H))
      (.deviceJitter none) = _
    unfold keepParts; rw [ite_eq_left hmem]; rfl
  unfold readyAtM
  have hfn : (fun b' => (keepDraw (p1PartGroup m j 0) d).captureAtM f
        ((b' + 1) * m.devBlockSize none - 1)
      + (keepDraw (p1PartGroup m j 0) d).deviceJitter none b')
      = fun b' => d.captureAtM f ((b' + 1) * m.devBlockSize none - 1) + d.deviceJitter none b' := by
    funext b'; rw [keepDraw_p1Base_captureAtM, hdj]
  rw [hfn]

theorem keepDraw_p1Base_maskDraw {m : Told H R} (j : H) (c : H × H → ℕ) (d : Draw H R) :
    keepDraw (p1PartGroup m j 0) (maskDraw c d) = keepDraw (p1PartGroup m j 0) d := by
  classical
  unfold keepDraw; congr 1; funext pt; unfold keepParts
  by_cases h : pt ∈ p1PartGroup m j 0
  · rw [ite_eq_left h, ite_eq_left h]
    rcases h with hcs | rfl
    · cases pt <;> simp [clockSplitParts] at hcs <;> rfl
    · rfl
  · rw [ite_eq_right h, ite_eq_right h]

omit [DecidableEq H] in
theorem measurableSet_goodBase {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} (pl : WifiArqPlan m f p j L) {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (b : ℕ) :
    MeasurableSet (GoodBase pl p1 b) := by
  unfold GoodBase
  have hm1 : MeasurableSet {d : Draw H R | ∀ k ∈ Finset.Ico (-(p1.K_start : ℤ) - 5)
      ((max pl.K_L p1.M_post_jit : ℤ) + 2),
      pl.tickLo ≤ pl.gridTime b (k + 1) d - pl.gridTime b k d
        ∧ pl.gridTime b (k + 1) d - pl.gridTime b k d ≤ pl.tickHi} := by
    have heq : {d : Draw H R | ∀ k ∈ Finset.Ico (-(p1.K_start : ℤ) - 5)
        ((max pl.K_L p1.M_post_jit : ℤ) + 2),
        pl.tickLo ≤ pl.gridTime b (k + 1) d - pl.gridTime b k d
          ∧ pl.gridTime b (k + 1) d - pl.gridTime b k d ≤ pl.tickHi}
        = ⋂ k ∈ Finset.Ico (-(p1.K_start : ℤ) - 5) ((max pl.K_L p1.M_post_jit : ℤ) + 2),
          ({d | pl.tickLo ≤ pl.gridTime b (k + 1) d - pl.gridTime b k d}
            ∩ {d | pl.gridTime b (k + 1) d - pl.gridTime b k d ≤ pl.tickHi}) := by ext d; simp
    rw [heq]
    exact Finset.measurableSet_biInter _ fun k _ =>
      (measurableSet_le measurable_const
        ((pl.measurable_gridTime b _).sub (pl.measurable_gridTime b _))).inter
      (measurableSet_le ((pl.measurable_gridTime b _).sub (pl.measurable_gridTime b _))
        measurable_const)
  have hm2 : MeasurableSet {d : Draw H R | ∀ s ∈ Finset.range b, ∀ s' ∈ Finset.range (b + 1),
      s ≤ s' → ((s' - s : ℕ) : ℝ) * pl.blkLo
        ≤ d.captureAtM f ((s' + 1) * m.devBlockSize none - 1)
          - d.captureAtM f ((s + 1) * m.devBlockSize none - 1)} := by
    have heq : {d : Draw H R | ∀ s ∈ Finset.range b, ∀ s' ∈ Finset.range (b + 1), s ≤ s' →
        ((s' - s : ℕ) : ℝ) * pl.blkLo
          ≤ d.captureAtM f ((s' + 1) * m.devBlockSize none - 1)
            - d.captureAtM f ((s + 1) * m.devBlockSize none - 1)}
        = ⋂ s ∈ Finset.range b, ⋂ s' ∈ Finset.range (b + 1), ⋂ (_ : s ≤ s'),
          {d | ((s' - s : ℕ) : ℝ) * pl.blkLo
            ≤ d.captureAtM f ((s' + 1) * m.devBlockSize none - 1)
              - d.captureAtM f ((s + 1) * m.devBlockSize none - 1)} := by ext d; simp
    rw [heq]
    exact Finset.measurableSet_biInter _ fun s _ =>
      Finset.measurableSet_biInter _ fun s' _ => MeasurableSet.iInter fun _ =>
        measurableSet_le measurable_const
          ((measurable_captureAtM f _).sub (measurable_captureAtM f _))
  have hm3 : MeasurableSet {d : Draw H R | ∀ s ∈ Finset.range (b + 1),
      d.captureAtM f ((s + 1) * m.devBlockSize none - 1) ≤ readyAtM f s d} := by
    have heq : {d : Draw H R | ∀ s ∈ Finset.range (b + 1),
        d.captureAtM f ((s + 1) * m.devBlockSize none - 1) ≤ readyAtM f s d}
        = ⋂ s ∈ Finset.range (b + 1),
          {d | d.captureAtM f ((s + 1) * m.devBlockSize none - 1) ≤ readyAtM f s d} := by
      ext d; simp
    rw [heq]
    exact Finset.measurableSet_biInter _ fun s _ =>
      measurableSet_le (measurable_captureAtM f _) (measurable_readyAtM f s)
  have hm4 : MeasurableSet {d : Draw H R | readyAtM f b d
      ≤ d.captureAtM f ((b + 1) * m.devBlockSize none - 1) + pl.τ_can} :=
    measurableSet_le (measurable_readyAtM f b) ((measurable_captureAtM f _).add_const _)
  have hm5 : MeasurableSet {d : Draw H R | d.captureAtM f ((b + 1) * m.devBlockSize none - 1)
      + pl.D_trig ≤ pl.gridTime b 0 d} :=
    measurableSet_le ((measurable_captureAtM f _).add_const _) (pl.measurable_gridTime b 0)
  have hm6 : MeasurableSet {d : Draw H R | pl.gridTime b 0 d
      ≤ d.captureAtM f ((b + 1) * m.devBlockSize none - 1)
        + blkHi1 m + pl.D_trig + 2 * pl.tickHi} :=
    measurableSet_le (pl.measurable_gridTime b 0)
      ((((measurable_captureAtM f _).add_const _).add_const _).add_const _)
  exact hm1.inter (hm2.inter (hm3.inter (hm4.inter (hm5.inter hm6))))

theorem goodBase_keepDraw {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (b : ℕ) (d : Draw H R) :
    keepDraw (p1PartGroup m j 0) d ∈ GoodBase pl p1 b ↔ d ∈ GoodBase pl p1 b := by
  simp only [GoodBase, Set.mem_ofPred_eq, keepDraw_p1Base_gridTime, keepDraw_p1Base_captureAtM,
    keepDraw_p1Base_readyAtM]

theorem goodBase_maskInvariant {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (b : ℕ) :
    MaskInvariant (GoodBase pl p1 b) :=
  ⟨measurableSet_goodBase pl p1 b, fun c d => by
    rw [← goodBase_keepDraw pl p1 b (maskDraw c d), keepDraw_p1Base_maskDraw,
      goodBase_keepDraw]⟩

/-- Every regular shaped draw satisfying `GoodPiece0Jit` belongs to `GoodBase`. -/
theorem goodBase_of_goodPiece0Jit {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (su : WifiRunSetup m f p j) {w : World H R} {la : ℕ+} {b : ℕ}
    {d : Draw H R} (hd : d.Regular f) (hsh : d.Shaped f) (hgood0 : GoodPiece0Jit ps w la b d) :
    d ∈ GoodBase pl p1 b := by
  refine ⟨fun k _ => ?_, fun s _ s' _ hle => ?_, fun s _ => ?_, hgood0.2.1, ?_, ?_⟩
  · have h := pl.gridTime_diff_bounds su.htick hd b (k₁ := k) (k₂ := k + 1) (by omega)
    have h1 : (((k + 1) - k : ℤ) : ℝ) = 1 := by push_cast; ring
    rw [h1, one_mul, one_mul] at h; exact h
  · rw [Draw.captureAtM_eq hd, Draw.captureAtM_eq hd]
    have hbs := m.devBlockSize_pos none
    have hidx : (s + 1) * m.devBlockSize none - 1 ≤ (s' + 1) * m.devBlockSize none - 1 := by
      have : (s + 1) * m.devBlockSize none ≤ (s' + 1) * m.devBlockSize none :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hdiff := (hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
      (div_le_div_of_nonneg_right (Nat.cast_le.2 hidx) m.rate_pos.le)).1
    have hgap : ((s' - s : ℕ) : ℝ) * pl.blkLo
        ≤ Real.exp (-m.clockTolerance)
          * ((((s' + 1) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate
            - (((s + 1) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate) := by
      have hpos1 : 1 ≤ (s + 1) * m.devBlockSize none := Nat.mul_pos (Nat.succ_pos s) hbs
      have hsub : ((s' + 1) * m.devBlockSize none - 1) - ((s + 1) * m.devBlockSize none - 1)
          = (s' - s) * m.devBlockSize none := by
        have hmul : (s' + 1) * m.devBlockSize none - (s + 1) * m.devBlockSize none
            = (s' - s) * m.devBlockSize none := by rw [← Nat.sub_mul]; congr 1; omega
        omega
      rw [← sub_div, ← Nat.cast_sub hidx, hsub, Nat.cast_mul, mul_div_assoc]
      unfold WifiArqPlan.blkLo; linarith
    unfold Draw.captureAt; linarith
  · rw [Draw.captureAtM_eq hd]
    have h0 := captureAt_add_le_readyAtM hd hsh (b := s) le_rfl
    rw [sub_self, mul_zero, add_zero] at h0; exact h0
  · set t_ref := d.captureAt f ((b + 2) * m.devBlockSize none) + pl.D_trig
    have hsm : StrictMono (d.reading f j) := fun a c hac => by
      have := (WifiArqPlan.hostClock_diff_bounds (f := f) hd j hac.le).1
      linarith [mul_pos (Real.exp_pos (-m.clockTolerance)) (sub_pos.2 hac)]
    have hfl := Int.lt_floor_add_one (d.reading f j t_ref / p.tick)
    have hread0 : d.reading f j (pl.gridTime b 0 d) = (pl.z0 b d : ℝ) * p.tick := by
      unfold WifiArqPlan.gridTime; rw [add_zero, Draw.timeOfM_eq hd, hd.reading_timeOf]
    have hz0_eq : (pl.z0 b d : ℝ) = (⌊d.reading f j t_ref / p.tick⌋ : ℝ) + 2 := by
      unfold WifiArqPlan.z0; rw [Draw.captureAtM_eq hd, Draw.readingAtM_eq hd]; push_cast; rfl
    have hlt_r : d.reading f j t_ref < d.reading f j (pl.gridTime b 0 d) := by
      rw [hread0, hz0_eq]
      have := (div_lt_iff₀ su.htick).1 hfl
      nlinarith [su.htick]
    have ht_le : t_ref ≤ pl.gridTime b 0 d := (hsm.lt_iff_lt.1 hlt_r).le
    have hcap_le : d.captureAt f ((b + 1) * m.devBlockSize none - 1)
        ≤ d.captureAt f ((b + 2) * m.devBlockSize none) := by
      have hbs := m.devBlockSize_pos none
      have hidx : (b + 1) * m.devBlockSize none - 1 ≤ (b + 2) * m.devBlockSize none := by
        have : (b + 1) * m.devBlockSize none ≤ (b + 2) * m.devBlockSize none :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      have hdiff := (hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
        (div_le_div_of_nonneg_right (Nat.cast_le.2 hidx) m.rate_pos.le)).1
      have hnn : 0 ≤ Real.exp (-m.clockTolerance)
          * ((((b + 2) * m.devBlockSize none : ℕ) : ℝ) / m.rate
            - (((b + 1) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate) :=
        mul_nonneg (Real.exp_pos _).le (sub_nonneg.2
          (div_le_div_of_nonneg_right (Nat.cast_le.2 hidx) m.rate_pos.le))
      unfold Draw.captureAt; linarith
    rw [Draw.captureAtM_eq hd]; linarith
  · set t_ref := d.captureAt f ((b + 2) * m.devBlockSize none) + pl.D_trig
    have hsm : StrictMono (d.reading f j) := fun a c hac => by
      have := (WifiArqPlan.hostClock_diff_bounds (f := f) hd j hac.le).1
      linarith [mul_pos (Real.exp_pos (-m.clockTolerance)) (sub_pos.2 hac)]
    have hfl_lt := Int.lt_floor_add_one (d.reading f j t_ref / p.tick)
    have hfl_le := Int.floor_le (d.reading f j t_ref / p.tick)
    have hread0 : d.reading f j (pl.gridTime b 0 d) = (pl.z0 b d : ℝ) * p.tick := by
      unfold WifiArqPlan.gridTime; rw [add_zero, Draw.timeOfM_eq hd, hd.reading_timeOf]
    have hz0_eq : (pl.z0 b d : ℝ) = (⌊d.reading f j t_ref / p.tick⌋ : ℝ) + 2 := by
      unfold WifiArqPlan.z0; rw [Draw.captureAtM_eq hd, Draw.readingAtM_eq hd]; push_cast; rfl
    have ht_le : t_ref ≤ pl.gridTime b 0 d := by
      refine (hsm.lt_iff_lt.1 ?_).le
      rw [hread0, hz0_eq]; have := (div_lt_iff₀ su.htick).1 hfl_lt; nlinarith [su.htick]
    have hclk := (WifiArqPlan.hostClock_diff_bounds (f := f) hd j ht_le).1
    rw [hread0, hz0_eq] at hclk
    have hrmax : ((⌊d.reading f j t_ref / p.tick⌋ : ℝ) + 2) * p.tick - d.reading f j t_ref
        ≤ 2 * p.tick := by
      have := (le_div_iff₀ su.htick).1 hfl_le; nlinarith
    have hsc := mul_le_mul_of_nonneg_left (hclk.trans hrmax) (Real.exp_pos m.clockTolerance).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hsc
    have hcap_diff : d.captureAt f ((b + 2) * m.devBlockSize none)
        - d.captureAt f ((b + 1) * m.devBlockSize none - 1) ≤ blkHi1 m := by
      have hbs := m.devBlockSize_pos none
      have hpos1 : 1 ≤ (b + 1) * m.devBlockSize none := Nat.mul_pos (Nat.succ_pos b) hbs
      have hidx : (b + 1) * m.devBlockSize none - 1 ≤ (b + 2) * m.devBlockSize none := by
        have : (b + 1) * m.devBlockSize none ≤ (b + 2) * m.devBlockSize none :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      have hsub : (b + 2) * m.devBlockSize none - ((b + 1) * m.devBlockSize none - 1)
          = m.devBlockSize none + 1 := by
        have hmul : (b + 2) * m.devBlockSize none - (b + 1) * m.devBlockSize none
            = m.devBlockSize none := by rw [← Nat.sub_mul]; simp
        omega
      have hdiff := (hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
        (div_le_div_of_nonneg_right (Nat.cast_le.2 hidx) m.rate_pos.le)).2
      rw [← sub_div, ← Nat.cast_sub hidx, hsub] at hdiff
      unfold Draw.captureAt blkHi1; linarith
    rw [Draw.captureAtM_eq hd]; unfold WifiArqPlan.tickHi; linarith

end BaseAndTame

/-! ## Section 2 — Measurable `MaskInvariant` Decoupled Coordinates -/

section MeasurableCoords

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- Measurable version of `pureDelayAgeCard` taking explicit base draw `d₀` and episode path `X`
(uses `d₀.captureAtM` in place of `d.captureAt`). -/
def pureDelayAgeCardM {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b : ℕ) (X : Time → ℝ) (c_shift : ℝ) (t_anc : Time)
    (d₀ : Draw H R) : ℝ := by
  classical
  exact (((Finset.range b).filter fun s =>
    readyAtM f s d₀ ≤ d₀.captureAtM f ((s + 1) * m.devBlockSize none - 1) + pl.τ_can
      ∧ readyAtM f s d₀ ≤ t_anc
      ∧ t_anc + c_shift < readyAtM f s d₀ + c_shift
          + backlogM X (readyAtM f s d₀ + c_shift)).card : ℝ)

omit [DecidableEq H] in
theorem pureDelayAgeCardM_eq {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b : ℕ) (X : Time → ℝ) (c_shift : ℝ) (t_anc : Time)
    {d : Draw H R} (hd : d.Regular f) :
    pureDelayAgeCardM pl b X c_shift t_anc d = pureDelayAgeCard pl b X c_shift t_anc d := by
  classical
  unfold pureDelayAgeCardM pureDelayAgeCard
  congr 2; ext s; simp [Draw.captureAtM_eq hd]

omit [DecidableEq H] in
theorem pureDelayAgeCardM_nonneg {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} (pl : WifiArqPlan m f p j L) (b : ℕ) (X : Time → ℝ) (c_shift : ℝ) (t_anc : Time)
    (d₀ : Draw H R) : 0 ≤ pureDelayAgeCardM pl b X c_shift t_anc d₀ :=
  Nat.cast_nonneg _

omit [DecidableEq H] in
/-- For any `d₀ ∈ GoodBase pl p1 b` and monotone right-continuous tame `X`, `pureDelayAgeCardM`
vanishes if `backlogM X (t_b0 + c_shift) = 0`, and satisfies the exact `hD_age` condition of
`measure_lastZero_coupled_post_tail_le` with `f_age i = floor ((s (i+1) + τ_can) / blkLo) + 1`. -/
theorem pureDelayAgeCardM_goodBase_age {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp} {p1 : Piece1Spec sp cp esp ps}
    {b : ℕ} {d₀ : Draw H R} (hgb : d₀ ∈ GoodBase pl p1 b)
    {X : Time → ℝ} (hmono : Monotone X) (hrc : ∀ t, ContinuousWithinAt X (Set.Ici t) t)
    (htame : GenerativeWorld.Tame X) (c_shift : ℝ) :
    let t_b0 := readyAtM f b d₀
    (backlogM X (t_b0 + c_shift) = 0 → pureDelayAgeCardM pl b X c_shift t_b0 d₀ = 0)
    ∧ (∀ {e_thresh : ℝ}, 0 ≤ e_thresh → e_thresh < backlogM X (t_b0 + c_shift) →
        ∀ {M_s : ℕ} {s : ℕ → ℝ},
          ∃ T ≤ t_b0 + c_shift, (∀ r ∈ Set.Icc T (t_b0 + c_shift), 0 < backlogM X r)
            ∧ ∀ i : Fin M_s, t_b0 + c_shift - s (i.1 + 1) ≤ T →
                pureDelayAgeCardM pl b X c_shift t_b0 d₀
                  ≤ ((Nat.floor ((s (i.1 + 1) + pl.τ_can) / pl.blkLo) + 1 : ℕ) : ℝ)) := by
  classical
  intro t_b0
  have hpush_le : ∀ {r u : Time}, r ≤ u → backlogM X u = 0 → r + backlogM X r ≤ u := by
    intro r u hru hu0
    by_contra hgt; push Not at hgt
    have hr_eq := backlog_eq_backlogM hmono hrc r
    have hu_eq := backlog_eq_backlogM hmono hrc u
    have his_u := GenerativeWorld.isBacklog_backlog htame hmono u
    have his_r := GenerativeWorld.isBacklog_backlog htame hmono r
    have hle : backlogM X r ≤ u - r := by
      rw [← hr_eq]
      exact his_r.2 fun _ ⟨v, hvr, hv⟩ => by
        have h1 : X u - X v - (u - v) ≤ 0 := by
          have := his_u.1 ⟨v, hvr.trans hru, rfl⟩; linarith
        have := hmono hru; linarith
    linarith
  have hblk_pos : 0 < pl.blkLo :=
    mul_pos (Real.exp_pos _) (div_pos (by exact_mod_cast m.devBlockSize_pos none) m.rate_pos)
  let S := (Finset.range b).filter fun s =>
    readyAtM f s d₀ ≤ d₀.captureAtM f ((s + 1) * m.devBlockSize none - 1) + pl.τ_can
      ∧ readyAtM f s d₀ ≤ t_b0
      ∧ t_b0 + c_shift < readyAtM f s d₀ + c_shift + backlogM X (readyAtM f s d₀ + c_shift)
  refine ⟨fun h0 => ?_, fun {e_thresh} he hbl {M_s} {s} => ?_⟩
  · have hemp : S = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun s' hs' => by
      obtain ⟨-, -, hrd, hgt⟩ := Finset.mem_filter.1 hs'
      have := hpush_le (by linarith : readyAtM f s' d₀ + c_shift ≤ t_b0 + c_shift) h0
      linarith
    unfold pureDelayAgeCardM; change (S.card : ℝ) = 0; rw [hemp, Finset.card_empty, Nat.cast_zero]
  · by_cases hne : S.Nonempty
    · let T_set := S.image fun s' => readyAtM f s' d₀ + c_shift
      have hTne : T_set.Nonempty := hne.image _
      set T := T_set.min' hTne
      obtain ⟨s₀, hs₀S, hs₀_eq⟩ := Finset.mem_image.1 (Finset.min'_mem T_set hTne)
      obtain ⟨-, -, hs₀_le, hs₀_gt⟩ := Finset.mem_filter.1 hs₀S
      refine ⟨T, by linarith, fun r hr => ?_, fun i hiT => ?_⟩
      · by_contra hle; push Not at hle
        have hr0 : backlogM X r = 0 := le_antisymm hle (backlogM_nonneg hrc r)
        have hT_eq : readyAtM f s₀ d₀ + c_shift = T := hs₀_eq
        have := hpush_le (by linarith [hr.1] : readyAtM f s₀ d₀ + c_shift ≤ r) hr0
        linarith [hr.2]
      · set smin := S.min' hne
        set smax := S.max' hne
        have hsmin_m := Finset.min'_mem S hne
        have hsmax_m := Finset.max'_mem S hne
        have hsmin_lt : smin < b := Finset.mem_range.1 (Finset.mem_filter.1 hsmin_m).1
        have hsmax_lt : smax < b := Finset.mem_range.1 (Finset.mem_filter.1 hsmax_m).1
        have hsmin_le : smin ≤ smax := Finset.min'_le S smax hsmax_m
        have hT_le_smin : T ≤ readyAtM f smin d₀ + c_shift :=
          Finset.min'_le T_set _ (Finset.mem_image_of_mem _ hsmin_m)
        have hcap_diff := hgb.2.1 smin (Finset.mem_range.2 hsmin_lt) smax
          (Finset.mem_range.2 (by omega)) hsmin_le
        have hcap_max_le : d₀.captureAtM f ((smax + 1) * m.devBlockSize none - 1) ≤ t_b0 :=
          (hgb.2.2.1 smax (Finset.mem_range.2 (by omega))).trans (Finset.mem_filter.1 hsmax_m).2.2.1
        have hcap_min_ge : t_b0 - s (i.1 + 1) - pl.τ_can
            ≤ d₀.captureAtM f ((smin + 1) * m.devBlockSize none - 1) := by
          have := (Finset.mem_filter.1 hsmin_m).2.1; linarith
        have hspan : ((smax - smin : ℕ) : ℝ) * pl.blkLo ≤ s (i.1 + 1) + pl.τ_can := by linarith
        have hdiv : ((smax - smin : ℕ) : ℝ) ≤ (s (i.1 + 1) + pl.τ_can) / pl.blkLo :=
          (le_div_iff₀ hblk_pos).2 hspan
        have hfl : smax - smin ≤ Nat.floor ((s (i.1 + 1) + pl.τ_can) / pl.blkLo) :=
          Nat.le_floor hdiv
        have hsub : S ⊆ Finset.Ico smin (smax + 1) := fun s' hs' =>
          Finset.mem_Ico.2 ⟨Finset.min'_le S s' hs', Nat.lt_succ_of_le (Finset.le_max' S s' hs')⟩
        have hcard : S.card ≤ Nat.floor ((s (i.1 + 1) + pl.τ_can) / pl.blkLo) + 1 := by
          have := (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]); omega
        unfold pureDelayAgeCardM; exact_mod_cast hcard
    · refine ⟨t_b0 + c_shift, le_rfl, fun r hr => ?_, fun i _ => ?_⟩
      · have heq : r = t_b0 + c_shift := le_antisymm hr.2 hr.1
        rw [heq]; linarith
      · have hemp : S = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
        unfold pureDelayAgeCardM; change (S.card : ℝ) ≤ _
        rw [hemp, Finset.card_empty, Nat.cast_zero]; exact Nat.cast_nonneg _

/-- Measurable decoupled episode coordinate `epCoordZM i b d₀ d` (`d₀` supplies `epULo/epUHi`,
`captureAtM`, `readyAtM`; `d` supplies `p1.epPath i d`). -/
def epCoordZM {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (i : Fin 9) (b : ℕ) (d₀ d : Draw H R) : ℝ := by
  classical
  let cl := Piece1Spec.cleanPastM (p1.epPath i d) (p1.epULo i b d₀) (p1.epUHi i b d₀)
  let Q := realLindley (p1.A_ep i) (p1.c_ep i) (p.arqBatchCap : ℝ) cl
    (fun n => if cl n then 0 else p1.epStepArr i) p1.K_start
  let D_age := match i with
    | ⟨2, _⟩ => pureDelayAgeCardM pl b (p1.epPath 2 d) 0 (readyAtM f b d₀) d₀
    | ⟨3, _⟩ => pureDelayAgeCardM pl b (p1.epPath 3 d) 0 (readyAtM f b d₀) d₀
    | ⟨4, _⟩ => pureDelayAgeCardM pl b (p1.epPath 4 d) p1.c0Shift (readyAtM f b d₀) d₀
    | _ => 0
  let XP := (p.arqBatchCap : ℝ) * (((Finset.Ico p1.K_start (p1.K_start + pl.K_L)).filter
    fun n => ¬ cl n).card : ℝ)
  exact Q + D_age + XP

omit [DecidableEq H] in
theorem epCoordZM_nonneg {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (i : Fin 9) (b : ℕ) (d₀ d : Draw H R) :
    0 ≤ epCoordZM p1 i b d₀ d := by
  classical
  unfold epCoordZM
  have hstep : ∀ n, 0 ≤ if Piece1Spec.cleanPastM (p1.epPath i d) (p1.epULo i b d₀)
      (p1.epUHi i b d₀) n then 0 else p1.epStepArr i := fun n => by
    split_ifs
    · exact le_rfl
    · fin_cases i <;> dsimp only [Piece1Spec.epStepArr] <;> norm_num
  have hQ := realLindley_nonneg (p1.A_ep i) (p1.c_ep i) (p.arqBatchCap : ℝ) (p1.c_ep_le_B i)
    (Piece1Spec.cleanPastM (p1.epPath i d) (p1.epULo i b d₀) (p1.epUHi i b d₀)) hstep p1.K_start
  have hD : 0 ≤ match i with
      | ⟨2, _⟩ => pureDelayAgeCardM pl b (p1.epPath 2 d) 0 (readyAtM f b d₀) d₀
      | ⟨3, _⟩ => pureDelayAgeCardM pl b (p1.epPath 3 d) 0 (readyAtM f b d₀) d₀
      | ⟨4, _⟩ => pureDelayAgeCardM pl b (p1.epPath 4 d) p1.c0Shift (readyAtM f b d₀) d₀
      | _ => (0 : ℝ) := by
    fin_cases i <;> try exact le_rfl
    all_goals exact pureDelayAgeCardM_nonneg _ _ _ _ _ _
  have hXP : 0 ≤ (p.arqBatchCap : ℝ) * (((Finset.Ico p1.K_start (p1.K_start + pl.K_L)).filter
      fun n => ¬ Piece1Spec.cleanPastM (p1.epPath i d) (p1.epULo i b d₀) (p1.epUHi i b d₀) n
      ).card : ℝ) := by
    positivity
  linarith

omit [DecidableEq H] in
theorem epCoordZM_eq_epCoordZ {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (i : Fin 9) (b : ℕ) {d : Draw H R}
    (hd : d.Regular f) (hsh : d.Shaped f) :
    epCoordZM p1 i b d d = p1.epCoordZ i b d := by
  classical
  have hrc : ∀ t, ContinuousWithinAt (p1.epPath i d) (Set.Ici t) t := by
    fin_cases i
    · exact hsh.hostPaused_right m.sender
    · exact hsh.outage_right m.sender j
    · exact hsh.linkPaused_right m.sender j
    · exact hsh.mediumStorm_right m.sender
    · intro t; dsimp only [Piece1Spec.epPath]; split_ifs
      · exact continuousWithinAt_const.mul (hsh.channelStorm_right t)
      · exact continuousWithinAt_const
    · exact hsh.hostPaused_right j
    · exact hsh.outage_right j m.sender
    · intro t; dsimp only [Piece1Spec.epPath]; split_ifs
      · exact continuousWithinAt_const.mul (hsh.linkPaused_right j m.sender t)
      · exact continuousWithinAt_const
    · intro t; dsimp only [Piece1Spec.epPath]; split_ifs
      · exact continuousWithinAt_const.mul (hsh.mediumStorm_right j t)
      · exact continuousWithinAt_const
  have hcl : Piece1Spec.cleanPastM (p1.epPath i d) (p1.epULo i b d) (p1.epUHi i b d)
      = cleanPast (p1.epPath i d) (p1.epULo i b d) (p1.epUHi i b d) :=
    funext fun n => propext (Piece1Spec.cleanPastM_iff_cleanPast hrc)
  unfold epCoordZM Piece1Spec.epCoordZ; dsimp only
  rw [hcl]; congr 1; congr 1
  fin_cases i
  all_goals first | rfl | exact pureDelayAgeCardM_eq pl b _ _ _ hd

/-- Measurable `valueAfter`-based redrawn window hit (coincides with `redrawnWindowHit` on every
right-continuous count path `C`). -/
def redrawnWindowHitM (C : Time → ℝ) (L : ℤ → ℝ) (u_lo u_hi : ℕ → Time) (d_thr : ℝ) (i : ℕ) :
    Prop :=
  ∃ z : ℤ, ⌊valueAfter C (u_lo i)⌋ ≤ z ∧ z ≤ ⌊valueAfter C (u_hi i)⌋ ∧ d_thr < L z

theorem redrawnWindowHitM_iff {C : Time → ℝ} (hrc : ∀ t, ContinuousWithinAt C (Set.Ici t) t)
    {L : ℤ → ℝ} {u_lo u_hi : ℕ → Time} {d_thr : ℝ} {i : ℕ} :
    redrawnWindowHitM C L u_lo u_hi d_thr i ↔ redrawnWindowHit C L u_lo u_hi d_thr i := by
  unfold redrawnWindowHitM redrawnWindowHit
  rw [valueAfter_eq (hrc _), valueAfter_eq (hrc _)]

/-- Measurable decoupled redrawn-jitter sub-queue `jitSubZM q b d₀ d`. -/
def jitSubZM {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (q : Fin 10) (b : ℕ) (d₀ d : Draw H R) : ℝ := by
  classical
  let hit := redrawnWindowHitM (p1.jitCount q d) (p1.jitLevel q d)
    (p1.jitULo q b d₀) (p1.jitUHi q b d₀) (p1.jitThr q)
  let cl : ℕ → Prop := fun n => ¬ hit n
  match q with
  | ⟨0, _⟩ | ⟨2, _⟩ | ⟨4, _⟩ =>
    exact realLindley (p1.A_jit q) (p1.c_jit q) (p1.jitPreB q) cl
      (fun n => if cl n then 0 else p1.jitStepArr q) p1.K_start
  | ⟨1, _⟩ | ⟨3, _⟩ | ⟨5, _⟩ =>
    exact realLindley (p1.A_jit q) (p1.c_jit q) (p1.jitPreB q) cl
        (fun n => if cl n then 0 else p1.jitStepArr q) p1.K_start
      + p1.jitPostWt q * (((Finset.Ico p1.K_start (p1.K_start + p1.M_post_jit)).filter
          hit).card : ℝ)
  | ⟨6, _⟩ =>
    exact realLindley (p1.A_jit q) (p1.c_jit q) (p1.jitPreB q) cl
        (fun n => if cl n then 0 else p1.jitStepArr q) p1.K_start
      + p1.jitPostWt q * (((Finset.Ico p1.K_start (p1.K_start + pl.K_L)).filter hit).card : ℝ)
  | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ =>
    exact realLindley (p1.A_jit q) (p1.c_jit q) (p1.jitPreB q) cl
        (fun n => if cl n then 0 else p1.jitStepArr q) (p1.K_start - 3)
      + p1.jitPostWt q * (((Finset.Ico (p1.K_start - 3) (p1.K_start + pl.K_L)).filter
          hit).card : ℝ)

omit [DecidableEq H] in
theorem jitSubZM_nonneg {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (q : Fin 10) (b : ℕ) (d₀ d : Draw H R) :
    0 ≤ jitSubZM p1 q b d₀ d := by
  classical
  have hcB : p1.c_jit q ≤ p1.jitPreB q := by
    fin_cases q <;> dsimp only [Piece1Spec.jitPreB]
    any_goals exact le_rfl
    all_goals exact p1.c_jit_le_B _
  have hst : 0 ≤ p1.jitStepArr q := by
    fin_cases q <;> dsimp only [Piece1Spec.jitStepArr] <;> positivity
  have hpw : 0 ≤ p1.jitPostWt q := by
    fin_cases q <;> dsimp only [Piece1Spec.jitPostWt] <;> positivity
  have hQ : ∀ N, 0 ≤ realLindley (p1.A_jit q) (p1.c_jit q) (p1.jitPreB q)
      (fun n => ¬ redrawnWindowHitM (p1.jitCount q d) (p1.jitLevel q d)
        (p1.jitULo q b d₀) (p1.jitUHi q b d₀) (p1.jitThr q) n)
      (fun n => if ¬ redrawnWindowHitM (p1.jitCount q d) (p1.jitLevel q d)
        (p1.jitULo q b d₀) (p1.jitUHi q b d₀) (p1.jitThr q) n then 0 else p1.jitStepArr q) N :=
    fun N => realLindley_nonneg _ _ _ hcB _ (fun _ => by split_ifs <;> linarith) N
  fin_cases q <;> dsimp only [jitSubZM]
  any_goals exact hQ _
  all_goals exact add_nonneg (hQ _) (mul_nonneg hpw (Nat.cast_nonneg _))

omit [DecidableEq H] in
theorem jitSubZM_eq_jitSubZ {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (q : Fin 10) (b : ℕ) {d : Draw H R} (hsh : d.Shaped f) :
    jitSubZM p1 q b d d = p1.jitSubZ q b d := by
  classical
  have hrc : ∀ t, ContinuousWithinAt (p1.jitCount q d) (Set.Ici t) t := by
    fin_cases q <;> dsimp only [Piece1Spec.jitCount]
    · exact hsh.txJitterCount_right m.sender
    · exact hsh.txJitterCount_right m.sender
    · exact hsh.jitterCount_right m.sender j
    · exact hsh.jitterCount_right m.sender j
    · exact hsh.rxJitterCount_right j
    · exact hsh.rxJitterCount_right j
    · exact hsh.rxJitterCount_right m.sender
    · exact hsh.rxJitterCount_right m.sender
    · exact hsh.txJitterCount_right j
    · exact hsh.jitterCount_right j m.sender
  have hhit : redrawnWindowHitM (p1.jitCount q d) (p1.jitLevel q d)
        (p1.jitULo q b d) (p1.jitUHi q b d) (p1.jitThr q)
      = redrawnWindowHit (p1.jitCount q d) (p1.jitLevel q d)
        (p1.jitULo q b d) (p1.jitUHi q b d) (p1.jitThr q) :=
    funext fun n => propext (redrawnWindowHitM_iff hrc)
  fin_cases q <;> dsimp only [jitSubZM, Piece1Spec.jitSubZ] <;> simp only [hhit]

/-- Decoupled `revDiffAB` using `d₀` for `gridTime` and `d` for `(txR, ownR)`. -/
def revDiffABD {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b : ℕ) (k : ℤ) (d₀ d : Draw H R) : ℝ :=
  let c1a := ⌊valueAfter (d.txJitterCount j) (pl.gridTime b (k - 1) d₀)⌋
  let c1b := ⌊valueAfter (d.txJitterCount j) (pl.gridTime b k d₀)⌋
  let c2a := ⌊valueAfter (d.jitterCount j m.sender) (pl.gridTime b (k - 1) d₀)⌋
  let c2b := ⌊valueAfter (d.jitterCount j m.sender) (pl.gridTime b k d₀)⌋
  (if c1a < c1b then d.txJitterLevel j c1a else 0)
    + (if c2a < c2b then d.jitterLevel j m.sender c2a else 0)

/-- Maximum Tier-1 threshold `t_max = tickLo - t34 - d_rx_diff`. -/
def p1TMax {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) : ℝ :=
  pl.tickLo - t34 m p - p1.d_rx_diff

/-- Decoupled `C_diff` centering term for Coord 13. -/
def p1CDiffTerm {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (a_pkt : ℝ) (L_bins : ℕ) (θ : ℝ)
    (b : ℕ) (k_lo : ℤ) (M_d : ℕ) (d₀ d : Draw H R) : ℝ :=
  let t_max := p1TMax p1
  let δ_g := t_max / (L_bins : ℝ)
  let α₁ := (Real.exp (θ * (p.arqBatchCap : ℝ)) - 1) / θ
  α₁ * Real.exp (a_pkt * δ_g)
    * ∑ k : Fin M_d, Real.exp (-a_pkt * min t_max (max 0
        (t_max - revDiffABD pl b (k_lo + (k.1 : ℤ) + 1) d₀ d)))

/-- Deterministic constant baseline of `C_pos` shifted onto the threshold LHS. -/
def p1CPosConst {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (a_pkt θ a₃ : ℝ) (M_d : ℕ) : ℝ :=
  let α₃ := (Real.exp (θ * a₃) - 1) / θ
  let d₁ := cp.B_rev_pos - p1.d_rx_pos - p1.x1_txR - p1.y1_ownR
  α₃ * (M_d : ℝ) * Real.exp (-a_pkt * d₁)

/-- Decoupled excess `C_pos` indicator sum (`s = 0` for `y₁ < ownR`, `s = 1` for `y₂ < ownR`)
using `redrawnWindowHitM` at the exact point `u_lo = u_hi = gridTime b (k_lo + k)`. -/
def p1CPosExcess {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (a_pkt θ a₃ : ℝ) (b : ℕ) (k_lo : ℤ) (M_d : ℕ)
    (lvl : Fin 2) (d₀ d : Draw H R) : ℝ := by
  classical
  let α₃ := (Real.exp (θ * a₃) - 1) / θ
  let y_thr := match lvl with | ⟨0, _⟩ => p1.y1_ownR | ⟨1, _⟩ => p1.y2_ownR
  let d_thr := match lvl with
    | ⟨0, _⟩ => cp.B_rev_pos - p1.d_rx_pos - p1.x1_txR - p1.y2_ownR
    | ⟨1, _⟩ => cp.B_rev_pos - p1.d_rx_pos - p1.x1_txR - p1.y3_ownR
  let u_pt : ℕ → Time := fun i => pl.gridTime b (k_lo + (i : ℤ)) d₀
  exact α₃ * Real.exp (-a_pkt * d_thr)
    * (((Finset.Ico 0 M_d).filter fun i =>
        redrawnWindowHitM (d.jitterCount j m.sender) (d.jitterLevel j m.sender) u_pt u_pt y_thr i
      ).card : ℝ)

omit [DecidableEq H] in
theorem p1CPos_le_const_add_excess {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) {a_pkt θ a₃ : ℝ} (hθ : 0 < θ) (ha3 : 0 ≤ a₃)
    (b : ℕ) (k_lo : ℤ) (M_d : ℕ) (d : Draw H R) :
    let α₃ := (Real.exp (θ * a₃) - 1) / θ
    α₃ * ∑ k : Fin M_d, Real.exp (-a_pkt * p1.revPosThr (p1.revPosIdx b k_lo k d))
      ≤ p1CPosConst p1 a_pkt θ a₃ M_d
        + p1CPosExcess p1 a_pkt θ a₃ b k_lo M_d 0 d d
        + p1CPosExcess p1 a_pkt θ a₃ b k_lo M_d 1 d d := by
  classical
  intro α₃
  have hα3 : 0 ≤ α₃ := div_nonneg (sub_nonneg.2 (Real.one_le_exp (mul_nonneg hθ.le ha3))) hθ.le
  set d₁ := cp.B_rev_pos - p1.d_rx_pos - p1.x1_txR - p1.y1_ownR
  set d₂ := cp.B_rev_pos - p1.d_rx_pos - p1.x1_txR - p1.y2_ownR
  set d₃ := cp.B_rev_pos - p1.d_rx_pos - p1.x1_txR - p1.y3_ownR
  let u_pt : ℕ → Time := fun i => pl.gridTime b (k_lo + (i : ℤ)) d
  have hpt : ∀ k : Fin M_d,
      Real.exp (-a_pkt * p1.revPosThr (p1.revPosIdx b k_lo k d))
        ≤ Real.exp (-a_pkt * d₁)
          + (if redrawnWindowHitM (d.jitterCount j m.sender) (d.jitterLevel j m.sender)
                u_pt u_pt p1.y1_ownR k.1 then Real.exp (-a_pkt * d₂) else 0)
          + (if redrawnWindowHitM (d.jitterCount j m.sender) (d.jitterLevel j m.sender)
                u_pt u_pt p1.y2_ownR k.1 then Real.exp (-a_pkt * d₃) else 0) := fun k => by
    have h1 := exp_revPos3Thr_le (a_pkt := a_pkt) (y₁ := p1.y1_ownR) (y₂ := p1.y2_ownR)
      (d₁ := d₁) (d₂ := d₂) (d₃ := d₃)
      (ownR := redrawnM (d.jitterCount j m.sender) (d.jitterLevel j m.sender) (u_pt k.1))
    have hiff : ∀ y : ℝ,
        y < redrawnM (d.jitterCount j m.sender) (d.jitterLevel j m.sender) (u_pt k.1)
          ↔ redrawnWindowHitM (d.jitterCount j m.sender) (d.jitterLevel j m.sender)
              u_pt u_pt y k.1 := fun y => by
      unfold redrawnWindowHitM redrawnM; constructor
      · intro hlt; exact ⟨⌊valueAfter (d.jitterCount j m.sender) (u_pt k.1)⌋, le_rfl, le_rfl, hlt⟩
      · rintro ⟨z, h1, h2, hlt⟩; have hz := le_antisymm h2 h1; rwa [← hz]
    simpa only [Piece1Spec.revPosThr, Piece1Spec.revPosIdx, u_pt, hiff] using h1
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hpt k
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have hcard : ∀ (y c_w : ℝ),
      ∑ k : Fin M_d, (if redrawnWindowHitM (d.jitterCount j m.sender) (d.jitterLevel j m.sender)
            u_pt u_pt y k.1 then c_w else 0)
        = c_w * (((Finset.Ico 0 M_d).filter fun i =>
            redrawnWindowHitM (d.jitterCount j m.sender) (d.jitterLevel j m.sender)
              u_pt u_pt y i).card : ℝ) := fun y c_w => by
    rw [Fin.sum_univ_eq_sum_range (fun i =>
      if redrawnWindowHitM (d.jitterCount j m.sender) (d.jitterLevel j m.sender)
        u_pt u_pt y i then c_w else 0) M_d, ← Nat.Ico_zero_eq_range,
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hcard p1.y1_ownR, hcard p1.y2_ownR] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum hα3
  unfold p1CPosConst p1CPosExcess; dsimp only [α₃, d₁, d₂, d₃, u_pt] at hmul ⊢
  linarith

/-- The 14 independent Piece-1 coordinates `p1CoordZ` (`0..8` episodes, `9..12` forward+rx0
redrawn jitters, `13` reverse `(txR, ownR)` + `C_diff` + `C_pos_excess`), decoupled as functions of
`(d₀, d)`. -/
def p1CoordZ {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (a_pkt : ℝ) (L_bins : ℕ) (θ a₃ : ℝ)
    (b : ℕ) (k_lo : ℤ) (M_d : ℕ) (i : Fin 14) (d₀ d : Draw H R) : ℝ :=
  match i with
  | ⟨0, _⟩ => epCoordZM p1 0 b d₀ d
  | ⟨1, _⟩ => epCoordZM p1 1 b d₀ d
  | ⟨2, _⟩ => epCoordZM p1 2 b d₀ d
  | ⟨3, _⟩ => epCoordZM p1 3 b d₀ d
  | ⟨4, _⟩ => epCoordZM p1 4 b d₀ d
  | ⟨5, _⟩ => epCoordZM p1 5 b d₀ d
  | ⟨6, _⟩ => epCoordZM p1 6 b d₀ d
  | ⟨7, _⟩ => epCoordZM p1 7 b d₀ d
  | ⟨8, _⟩ => epCoordZM p1 8 b d₀ d
  | ⟨9, _⟩ => jitSubZM p1 0 b d₀ d + jitSubZM p1 1 b d₀ d
  | ⟨10, _⟩ => jitSubZM p1 2 b d₀ d + jitSubZM p1 3 b d₀ d
  | ⟨11, _⟩ => jitSubZM p1 4 b d₀ d + jitSubZM p1 5 b d₀ d
  | ⟨12, _⟩ => jitSubZM p1 6 b d₀ d + jitSubZM p1 7 b d₀ d
  | ⟨13, _⟩ => jitSubZM p1 8 b d₀ d + jitSubZM p1 9 b d₀ d
      + p1CDiffTerm p1 a_pkt L_bins θ b k_lo M_d d₀ d
      + p1CPosExcess p1 a_pkt θ a₃ b k_lo M_d 0 d₀ d
      + p1CPosExcess p1 a_pkt θ a₃ b k_lo M_d 1 d₀ d

omit [DecidableEq H] in
theorem p1CoordZ_nonneg {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) {a_pkt θ a₃ : ℝ} (hθ : 0 < θ) (ha3 : 0 ≤ a₃)
    (L_bins b : ℕ) (k_lo : ℤ) (M_d : ℕ) (i : Fin 14) (d₀ d : Draw H R) :
    0 ≤ p1CoordZ p1 a_pkt L_bins θ a₃ b k_lo M_d i d₀ d := by
  fin_cases i <;> dsimp only [p1CoordZ]
  · exact epCoordZM_nonneg p1 0 b d₀ d
  · exact epCoordZM_nonneg p1 1 b d₀ d
  · exact epCoordZM_nonneg p1 2 b d₀ d
  · exact epCoordZM_nonneg p1 3 b d₀ d
  · exact epCoordZM_nonneg p1 4 b d₀ d
  · exact epCoordZM_nonneg p1 5 b d₀ d
  · exact epCoordZM_nonneg p1 6 b d₀ d
  · exact epCoordZM_nonneg p1 7 b d₀ d
  · exact epCoordZM_nonneg p1 8 b d₀ d
  · exact add_nonneg (jitSubZM_nonneg p1 0 b d₀ d) (jitSubZM_nonneg p1 1 b d₀ d)
  · exact add_nonneg (jitSubZM_nonneg p1 2 b d₀ d) (jitSubZM_nonneg p1 3 b d₀ d)
  · exact add_nonneg (jitSubZM_nonneg p1 4 b d₀ d) (jitSubZM_nonneg p1 5 b d₀ d)
  · exact add_nonneg (jitSubZM_nonneg p1 6 b d₀ d) (jitSubZM_nonneg p1 7 b d₀ d)
  have h1 := jitSubZM_nonneg p1 8 b d₀ d
  have h2 := jitSubZM_nonneg p1 9 b d₀ d
  have hα1 : 0 ≤ (Real.exp (θ * (p.arqBatchCap : ℝ)) - 1) / θ :=
    div_nonneg (sub_nonneg.2 (Real.one_le_exp (mul_nonneg hθ.le (Nat.cast_nonneg _)))) hθ.le
  have hα3 : 0 ≤ (Real.exp (θ * a₃) - 1) / θ :=
    div_nonneg (sub_nonneg.2 (Real.one_le_exp (mul_nonneg hθ.le ha3))) hθ.le
  have h3 : 0 ≤ p1CDiffTerm p1 a_pkt L_bins θ b k_lo M_d d₀ d := by
    unfold p1CDiffTerm; exact mul_nonneg (mul_nonneg hα1 (Real.exp_pos _).le)
      (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  have h4 : 0 ≤ p1CPosExcess p1 a_pkt θ a₃ b k_lo M_d 0 d₀ d := by
    unfold p1CPosExcess; exact mul_nonneg (mul_nonneg hα3 (Real.exp_pos _).le) (Nat.cast_nonneg _)
  have h5 : 0 ≤ p1CPosExcess p1 a_pkt θ a₃ b k_lo M_d 1 d₀ d := by
    unfold p1CPosExcess; exact mul_nonneg (mul_nonneg hα3 (Real.exp_pos _).le) (Nat.cast_nonneg _)
  linarith

/-- Per-coordinate restriction predicate `p1CaseRestr c i b d₀ d` for each of the 7 cases of
`b0_lost_six_cases` (`c : Fin 7`, `i : Fin 14`):
- `c = 0` (`b0` drop): all `True`
- `c = 1` (`outF`): `i = 1` has `0 < backlogM outF t_b0`
- `c = 2` (`hp0`): `i = 0` has `0 < backlogM hp0 t_b0`
- `c = 3` (`ms0 & slF`): `i = 3` has `0 < backlogM ms0 t_b0`
- `c = 4` (`cs & slF`): `i = 4` has `0 < backlogM (epPath 4 d) (t_b0 + c0)`
- `c = 5` (`H_lpF_cap < lpF`): `i = 2` has `H_lpF_cap < backlogM lpF t_b0`
- `c = 6` (`lpF & outF_inc`): `i = 2` has `0 < backlogM lpF t_b0`, `i = 1` has
  `0 < valueAfter outF (t_b0 + H_lpF_cap) - valueAfter outF t_b0`. -/
def p1CaseRestr {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (c : Fin 7) (i : Fin 14) (b : ℕ) (d₀ d : Draw H R) : Prop :=
  let t_b0 := readyAtM f b d₀
  match c, i with
  | ⟨1, _⟩, ⟨1, _⟩ => 0 < backlogM (d.outage m.sender j) t_b0
  | ⟨2, _⟩, ⟨0, _⟩ => 0 < backlogM (d.hostPaused m.sender) t_b0
  | ⟨3, _⟩, ⟨3, _⟩ => 0 < backlogM (d.mediumStorm m.sender) t_b0
  | ⟨4, _⟩, ⟨4, _⟩ => 0 < backlogM (p1.epPath 4 d) (t_b0 + p1.c0Shift)
  | ⟨5, _⟩, ⟨2, _⟩ => p1.H_lpF_cap < backlogM (d.linkPaused m.sender j) t_b0
  | ⟨6, _⟩, ⟨2, _⟩ => 0 < backlogM (d.linkPaused m.sender j) t_b0
  | ⟨6, _⟩, ⟨1, _⟩ =>
      0 < valueAfter (d.outage m.sender j) (t_b0 + p1.H_lpF_cap)
          - valueAfter (d.outage m.sender j) t_b0
  | _, _ => True

/-- `slF` (`p1PartGroup 1`) case predicate: active in Cases 3 and 4 (`ms0 & slF`, `cs & slF`). -/
def p1CaseSlF {m : Told H R} (f : Member m) (j : H) (c : Fin 7) (b : ℕ) (d₀ d : Draw H R) :
    Prop :=
  match c with
  | ⟨3, _⟩ | ⟨4, _⟩ => 0 < backlogM (d.stormLoss m.sender j) (readyAtM f b d₀)
  | _ => True

/-- Number of forced `b0`-drop `ChosenMessage`s in Case `c`: `1` in Case `0`, `0` otherwise. -/
def p1CaseNf (c : Fin 7) : ℕ := if c.1 = 0 then 1 else 0

/-- Decoupled `keepDraw` invariance for `epPath i` under `p1PartGroup (i + 2)`. -/
theorem keepDraw_p1Coord_epPath {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (i : Fin 9) (d : Draw H R) :
    p1.epPath i (keepDraw (p1PartGroup m j ⟨i.1 + 2, by omega⟩) d) = p1.epPath i d := by
  classical
  fin_cases i <;>
    simp only [Piece1Spec.epPath, p1PartGroup, keepDraw, keepParts, Draw.ofParts, Draw.part,
      Set.mem_singleton_iff, ↓reduceIte]

/-- Decoupled `keepDraw` invariance for `jitCount`/`jitLevel` under `p1PartGroup (coord + 2)`. -/
theorem keepDraw_p1Coord_jit {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (q : Fin 10) (d : Draw H R) :
    let grp : Fin 16 := match q with
      | ⟨0, _⟩ | ⟨1, _⟩ => 11
      | ⟨2, _⟩ | ⟨3, _⟩ => 12
      | ⟨4, _⟩ | ⟨5, _⟩ => 13
      | ⟨6, _⟩ | ⟨7, _⟩ => 14
      | ⟨8, _⟩ | ⟨9, _⟩ => 15
    p1.jitCount q (keepDraw (p1PartGroup m j grp) d) = p1.jitCount q d
      ∧ p1.jitLevel q (keepDraw (p1PartGroup m j grp) d) = p1.jitLevel q d := by
  classical
  have h11 : p1PartGroup m j 11 = {Part.txJitterCount m.sender, Part.txJitterLevel m.sender} := rfl
  have h12 : p1PartGroup m j 12 = {Part.jitterCount m.sender j, Part.jitterLevel m.sender j} := rfl
  have h13 : p1PartGroup m j 13 = {Part.rxJitterCount j, Part.rxJitterLevel j} := rfl
  have h14 : p1PartGroup m j 14 = {Part.rxJitterCount m.sender, Part.rxJitterLevel m.sender} := rfl
  have h15 : p1PartGroup m j 15 = {Part.txJitterCount j, Part.txJitterLevel j,
      Part.jitterCount j m.sender, Part.jitterLevel j m.sender} := rfl
  fin_cases q <;>
    simp only [Piece1Spec.jitCount, Piece1Spec.jitLevel, h11, h12, h13, h14, h15,
      keepDraw, keepParts, Draw.ofParts, Draw.part, Set.mem_insert_iff, Set.mem_singleton_iff,
      true_or, or_true, ↓reduceIte, and_self]

theorem keepDraw_p1Coord_coordZ {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (a_pkt : ℝ) (L_bins : ℕ) (θ a₃ : ℝ)
    (b : ℕ) (k_lo : ℤ) (M_d : ℕ) (i : Fin 14) (d₀ d : Draw H R) :
    p1CoordZ p1 a_pkt L_bins θ a₃ b k_lo M_d i
        (keepDraw (p1PartGroup m j 0) d₀)
        (keepDraw (p1PartGroup m j ⟨i.1 + 2, by omega⟩) d)
      = p1CoordZ p1 a_pkt L_bins θ a₃ b k_lo M_d i d₀ d := by
  have hbase_ep : ∀ (k : Fin 9),
      p1.epULo k b (keepDraw (p1PartGroup m j 0) d₀) = p1.epULo k b d₀
        ∧ p1.epUHi k b (keepDraw (p1PartGroup m j 0) d₀) = p1.epUHi k b d₀ := fun k => by
    constructor <;> funext n <;>
      simp [Piece1Spec.epULo, Piece1Spec.epUHi, keepDraw_p1Base_gridTime]
  have hbase_jit : ∀ (q : Fin 10),
      p1.jitULo q b (keepDraw (p1PartGroup m j 0) d₀) = p1.jitULo q b d₀
        ∧ p1.jitUHi q b (keepDraw (p1PartGroup m j 0) d₀) = p1.jitUHi q b d₀ := fun q => by
    constructor <;> funext n <;> fin_cases q <;>
      simp [Piece1Spec.jitULo, Piece1Spec.jitUHi, keepDraw_p1Base_gridTime]
  have hbase_age : ∀ (X : Time → ℝ) (c_s : ℝ),
      pureDelayAgeCardM pl b X c_s (readyAtM f b (keepDraw (p1PartGroup m j 0) d₀))
          (keepDraw (p1PartGroup m j 0) d₀)
        = pureDelayAgeCardM pl b X c_s (readyAtM f b d₀) d₀ := fun X c_s => by
    unfold pureDelayAgeCardM
    simp only [keepDraw_p1Base_readyAtM, keepDraw_p1Base_captureAtM]
  have hep_eq : ∀ (k : Fin 9),
      epCoordZM p1 k b (keepDraw (p1PartGroup m j 0) d₀)
          (keepDraw (p1PartGroup m j ⟨k.1 + 2, by omega⟩) d)
        = epCoordZM p1 k b d₀ d := fun k => by
    unfold epCoordZM; dsimp only
    rw [keepDraw_p1Coord_epPath p1 k d, (hbase_ep k).1, (hbase_ep k).2]
    refine congrArg (fun x => _ + x + _) ?_
    fin_cases k
    · exact Eq.trans (rfl : _ = (0 : ℝ)) rfl
    · exact Eq.trans (rfl : _ = (0 : ℝ)) rfl
    · exact (hbase_age _ _).trans (congrArg (fun X => pureDelayAgeCardM pl b X 0 _ _)
        (keepDraw_p1Coord_epPath p1 2 d))
    · exact (hbase_age _ _).trans (congrArg (fun X => pureDelayAgeCardM pl b X 0 _ _)
        (keepDraw_p1Coord_epPath p1 3 d))
    · exact (hbase_age _ _).trans (congrArg (fun X => pureDelayAgeCardM pl b X p1.c0Shift _ _)
        (keepDraw_p1Coord_epPath p1 4 d))
    · exact Eq.trans (rfl : _ = (0 : ℝ)) rfl
    · exact Eq.trans (rfl : _ = (0 : ℝ)) rfl
    · exact Eq.trans (rfl : _ = (0 : ℝ)) rfl
    · exact Eq.trans (rfl : _ = (0 : ℝ)) rfl
  have hjit_eq : ∀ (q : Fin 10),
      let grp : Fin 16 := match q with
        | ⟨0, _⟩ | ⟨1, _⟩ => 11 | ⟨2, _⟩ | ⟨3, _⟩ => 12 | ⟨4, _⟩ | ⟨5, _⟩ => 13
        | ⟨6, _⟩ | ⟨7, _⟩ => 14 | ⟨8, _⟩ | ⟨9, _⟩ => 15
      jitSubZM p1 q b (keepDraw (p1PartGroup m j 0) d₀) (keepDraw (p1PartGroup m j grp) d)
        = jitSubZM p1 q b d₀ d := fun q => by
    have hj := keepDraw_p1Coord_jit p1 q d
    dsimp only at hj
    unfold jitSubZM; dsimp only
    rw [hj.1, hj.2, (hbase_jit q).1, (hbase_jit q).2]
  fin_cases i
  · exact hep_eq 0
  · exact hep_eq 1
  · exact hep_eq 2
  · exact hep_eq 3
  · exact hep_eq 4
  · exact hep_eq 5
  · exact hep_eq 6
  · exact hep_eq 7
  · exact hep_eq 8
  · dsimp only [p1CoordZ]
    have hg : (⟨9 + 2, by omega⟩ : Fin 16) = 11 := rfl
    rw [hg]; exact congrArg₂ (· + ·) (hjit_eq 0) (hjit_eq 1)
  · dsimp only [p1CoordZ]
    have hg : (⟨10 + 2, by omega⟩ : Fin 16) = 12 := rfl
    rw [hg]; exact congrArg₂ (· + ·) (hjit_eq 2) (hjit_eq 3)
  · dsimp only [p1CoordZ]
    have hg : (⟨11 + 2, by omega⟩ : Fin 16) = 13 := rfl
    rw [hg]; exact congrArg₂ (· + ·) (hjit_eq 4) (hjit_eq 5)
  · dsimp only [p1CoordZ]
    have hg : (⟨12 + 2, by omega⟩ : Fin 16) = 14 := rfl
    rw [hg]; exact congrArg₂ (· + ·) (hjit_eq 6) (hjit_eq 7)
  -- Coordinate 13: `(txR, ownR)`
  dsimp only [p1CoordZ]
  have hg15 : (⟨13 + 2, by omega⟩ : Fin 16) = 15 := rfl
  rw [hg15]
  have h15_txC : (keepDraw (p1PartGroup m j 15) d).txJitterCount j = d.txJitterCount j := by
    have hmem : Part.txJitterCount (R := R) j ∈ p1PartGroup m j 15 := Or.inl rfl
    change keepParts (p1PartGroup m j 15) (d.part (GenerativeWorld.refOrientation H))
      (.txJitterCount j) = _
    unfold keepParts; rw [ite_eq_left hmem]; rfl
  have h15_txL : (keepDraw (p1PartGroup m j 15) d).txJitterLevel j = d.txJitterLevel j := by
    have hmem : Part.txJitterLevel (R := R) j ∈ p1PartGroup m j 15 := Or.inr (Or.inl rfl)
    change keepParts (p1PartGroup m j 15) (d.part (GenerativeWorld.refOrientation H))
      (.txJitterLevel j) = _
    unfold keepParts; rw [ite_eq_left hmem]; rfl
  have h15_oC : (keepDraw (p1PartGroup m j 15) d).jitterCount j m.sender
      = d.jitterCount j m.sender := by
    have hmem : Part.jitterCount (R := R) j m.sender ∈ p1PartGroup m j 15 :=
      Or.inr (Or.inr (Or.inl rfl))
    change keepParts (p1PartGroup m j 15) (d.part (GenerativeWorld.refOrientation H))
      (.jitterCount j m.sender) = _
    unfold keepParts; rw [ite_eq_left hmem]; rfl
  have h15_oL : (keepDraw (p1PartGroup m j 15) d).jitterLevel j m.sender
      = d.jitterLevel j m.sender := by
    have hmem : Part.jitterLevel (R := R) j m.sender ∈ p1PartGroup m j 15 :=
      Or.inr (Or.inr (Or.inr rfl))
    change keepParts (p1PartGroup m j 15) (d.part (GenerativeWorld.refOrientation H))
      (.jitterLevel j m.sender) = _
    unfold keepParts; rw [ite_eq_left hmem]; rfl
  have hcdiff : p1CDiffTerm p1 a_pkt L_bins θ b k_lo M_d
        (keepDraw (p1PartGroup m j 0) d₀) (keepDraw (p1PartGroup m j 15) d)
      = p1CDiffTerm p1 a_pkt L_bins θ b k_lo M_d d₀ d := by
    unfold p1CDiffTerm revDiffABD
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun k _ => ?_)
    simp only [keepDraw_p1Base_gridTime, h15_txC, h15_txL, h15_oC, h15_oL]
  have hcpos : ∀ lvl : Fin 2, p1CPosExcess p1 a_pkt θ a₃ b k_lo M_d lvl
        (keepDraw (p1PartGroup m j 0) d₀) (keepDraw (p1PartGroup m j 15) d)
      = p1CPosExcess p1 a_pkt θ a₃ b k_lo M_d lvl d₀ d := fun lvl => by
    unfold p1CPosExcess
    have hgt : (fun n : ℕ => pl.gridTime b (k_lo + (n : ℤ)) (keepDraw (p1PartGroup m j 0) d₀))
        = fun n : ℕ => pl.gridTime b (k_lo + (n : ℤ)) d₀ :=
      funext fun n => keepDraw_p1Base_gridTime pl b _ d₀
    rw [hgt, h15_oC, h15_oL]
  rw [hjit_eq 8, hjit_eq 9, hcdiff, hcpos 0, hcpos 1]

theorem keepDraw_p1Coord_caseRestr {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (c : Fin 7) (i : Fin 14) (b : ℕ) (d₀ d : Draw H R) :
    p1CaseRestr p1 c i b (keepDraw (p1PartGroup m j 0) d₀)
        (keepDraw (p1PartGroup m j ⟨i.1 + 2, by omega⟩) d)
      ↔ p1CaseRestr p1 c i b d₀ d := by
  have h2 : (keepDraw (p1PartGroup m j 2) d).hostPaused m.sender = d.hostPaused m.sender := by
    have hmem : Part.hostPaused (R := R) m.sender ∈ p1PartGroup m j 2 := rfl
    change keepParts (p1PartGroup m j 2) (d.part (GenerativeWorld.refOrientation H))
      (.hostPaused m.sender) = _
    unfold keepParts; rw [ite_eq_left hmem]; rfl
  have h3 : (keepDraw (p1PartGroup m j 3) d).outage m.sender j = d.outage m.sender j := by
    have hmem : Part.outage (R := R) m.sender j ∈ p1PartGroup m j 3 := rfl
    change keepParts (p1PartGroup m j 3) (d.part (GenerativeWorld.refOrientation H))
      (.outage m.sender j) = _
    unfold keepParts; rw [ite_eq_left hmem]; rfl
  have h4 : (keepDraw (p1PartGroup m j 4) d).linkPaused m.sender j = d.linkPaused m.sender j := by
    have hmem : Part.linkPaused (R := R) m.sender j ∈ p1PartGroup m j 4 := rfl
    change keepParts (p1PartGroup m j 4) (d.part (GenerativeWorld.refOrientation H))
      (.linkPaused m.sender j) = _
    unfold keepParts; rw [ite_eq_left hmem]; rfl
  have h5 : (keepDraw (p1PartGroup m j 5) d).mediumStorm m.sender = d.mediumStorm m.sender := by
    have hmem : Part.mediumStorm (R := R) m.sender ∈ p1PartGroup m j 5 := rfl
    change keepParts (p1PartGroup m j 5) (d.part (GenerativeWorld.refOrientation H))
      (.mediumStorm m.sender) = _
    unfold keepParts; rw [ite_eq_left hmem]; rfl
  have h6 : (keepDraw (p1PartGroup m j 6) d).channelStorm = d.channelStorm := by
    have hmem : Part.channelStorm (H := H) (R := R) ∈ p1PartGroup m j 6 := rfl
    change keepParts (p1PartGroup m j 6) (d.part (GenerativeWorld.refOrientation H))
      .channelStorm = _
    unfold keepParts; rw [ite_eq_left hmem]; rfl
  rcases c with ⟨c, hc⟩; rcases i with ⟨i, hi⟩
  match c, i with
  | 1, 1 =>
      have hg : (⟨1 + 2, by omega⟩ : Fin 16) = 3 := rfl
      rw [hg]; change (0 < backlogM _ _) ↔ (0 < backlogM _ _); rw [keepDraw_p1Base_readyAtM, h3]
  | 2, 0 =>
      have hg : (⟨0 + 2, by omega⟩ : Fin 16) = 2 := rfl
      rw [hg]; change (0 < backlogM _ _) ↔ (0 < backlogM _ _); rw [keepDraw_p1Base_readyAtM, h2]
  | 3, 3 =>
      have hg : (⟨3 + 2, by omega⟩ : Fin 16) = 5 := rfl
      rw [hg]; change (0 < backlogM _ _) ↔ (0 < backlogM _ _); rw [keepDraw_p1Base_readyAtM, h5]
  | 4, 4 =>
      have hg : (⟨4 + 2, by omega⟩ : Fin 16) = 6 := rfl
      rw [hg]; change (0 < backlogM _ _) ↔ (0 < backlogM _ _)
      rw [keepDraw_p1Base_readyAtM]; dsimp only [Piece1Spec.epPath]; split_ifs <;> simp [h6]
  | 5, 2 =>
      have hg : (⟨2 + 2, by omega⟩ : Fin 16) = 4 := rfl
      rw [hg]; change (p1.H_lpF_cap < backlogM _ _) ↔ (p1.H_lpF_cap < backlogM _ _)
      rw [keepDraw_p1Base_readyAtM, h4]
  | 6, 2 =>
      have hg : (⟨2 + 2, by omega⟩ : Fin 16) = 4 := rfl
      rw [hg]; change (0 < backlogM _ _) ↔ (0 < backlogM _ _); rw [keepDraw_p1Base_readyAtM, h4]
  | 6, 1 =>
      have hg : (⟨1 + 2, by omega⟩ : Fin 16) = 3 := rfl
      rw [hg]; change (0 < _ - _) ↔ (0 < _ - _); rw [keepDraw_p1Base_readyAtM, h3]
  | 0, _ => exact iff_of_true trivial trivial
  | 1, 0 | 1, _ + 2 => exact iff_of_true trivial trivial
  | 2, _ + 1 => exact iff_of_true trivial trivial
  | 3, 0 | 3, 1 | 3, 2 | 3, _ + 4 => exact iff_of_true trivial trivial
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, _ + 5 => exact iff_of_true trivial trivial
  | 5, 0 | 5, 1 | 5, _ + 3 => exact iff_of_true trivial trivial
  | 6, 0 | 6, _ + 3 => exact iff_of_true trivial trivial
  | _ + 7, _ => omega

theorem keepDraw_p1Coord_caseSlF {m : Told H R} (f : Member m) (j : H) (c : Fin 7) (b : ℕ)
    (d₀ d : Draw H R) :
    p1CaseSlF f j c b (keepDraw (p1PartGroup m j 0) d₀) (keepDraw (p1PartGroup m j 1) d)
      ↔ p1CaseSlF f j c b d₀ d := by
  have h1 : (keepDraw (p1PartGroup m j 1) d).stormLoss m.sender j = d.stormLoss m.sender j := by
    have hmem : Part.stormLoss (R := R) m.sender j ∈ p1PartGroup m j 1 := rfl
    change keepParts (p1PartGroup m j 1) (d.part (GenerativeWorld.refOrientation H))
      (.stormLoss m.sender j) = _
    unfold keepParts; rw [ite_eq_left hmem]; rfl
  rcases c with ⟨c, hc⟩
  match c with
  | 3 => change (0 < backlogM _ _) ↔ (0 < backlogM _ _); rw [keepDraw_p1Base_readyAtM, h1]
  | 4 => change (0 < backlogM _ _) ↔ (0 < backlogM _ _); rw [keepDraw_p1Base_readyAtM, h1]
  | 0 | 1 | 2 | 5 | 6 => exact iff_of_true trivial trivial
  | _ + 7 => omega

omit [DecidableEq H] in
/-- Measurability of `p1CoordZ` as a function of `(d₀, d)` on the product space. -/
theorem measurable_p1CoordZ_prod {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (a_pkt : ℝ) (L_bins : ℕ) (θ a₃ : ℝ)
    (b : ℕ) (k_lo : ℤ) (M_d : ℕ) (i : Fin 14) :
    Measurable (fun q : Draw H R × Draw H R =>
      p1CoordZ p1 a_pkt L_bins θ a₃ b k_lo M_d i q.1 q.2) := by
  classical
  have hm_epPath : ∀ k : Fin 9, Measurable (fun q : Draw H R × Draw H R => p1.epPath k q.2) := by
    intro k; fin_cases k
    · exact ((measurable_pi_apply m.sender).comp measurable_draw_hostPaused).comp measurable_snd
    · exact ((measurable_pi_apply j).comp
        ((measurable_pi_apply m.sender).comp measurable_draw_outage)).comp measurable_snd
    · exact ((measurable_pi_apply j).comp
        ((measurable_pi_apply m.sender).comp measurable_draw_linkPaused)).comp measurable_snd
    · exact ((measurable_pi_apply m.sender).comp measurable_draw_mediumStorm).comp measurable_snd
    · dsimp only [Piece1Spec.epPath]; split_ifs
      · exact measurable_pi_iff.2 fun t => measurable_const.mul
          (((measurable_pi_apply t).comp measurable_draw_channelStorm).comp measurable_snd)
      · exact measurable_const
    · exact ((measurable_pi_apply j).comp measurable_draw_hostPaused).comp measurable_snd
    · exact ((measurable_pi_apply m.sender).comp
        ((measurable_pi_apply j).comp measurable_draw_outage)).comp measurable_snd
    · dsimp only [Piece1Spec.epPath]; split_ifs
      · exact measurable_pi_iff.2 fun t => measurable_const.mul
          (((measurable_pi_apply t).comp ((measurable_pi_apply m.sender).comp
            ((measurable_pi_apply j).comp measurable_draw_linkPaused))).comp measurable_snd)
      · exact measurable_const
    · dsimp only [Piece1Spec.epPath]; split_ifs
      · exact measurable_pi_iff.2 fun t => measurable_const.mul
          (((measurable_pi_apply t).comp
            ((measurable_pi_apply j).comp measurable_draw_mediumStorm)).comp measurable_snd)
      · exact measurable_const
  have hm_ep : ∀ k : Fin 9, Measurable (fun q : Draw H R × Draw H R =>
      epCoordZM p1 k b q.1 q.2) := fun k => by
    have hm_cl : ∀ n : ℕ, MeasurableSet {q : Draw H R × Draw H R |
        Piece1Spec.cleanPastM (p1.epPath k q.2) (p1.epULo k b q.1)
          (p1.epUHi k b q.1) n} := fun n => by
      have hu_lo : Measurable fun q : Draw H R × Draw H R => p1.epULo k b q.1 n :=
        ((pl.measurable_gridTime b _).sub measurable_const).comp measurable_fst
      have hu_hi : Measurable fun q : Draw H R × Draw H R => p1.epUHi k b q.1 n :=
        ((pl.measurable_gridTime b _).add measurable_const).comp measurable_fst
      have hbl := measurable_backlogM_comp (hm_epPath k) hu_lo
      have hinc := (measurable_valueAfter_comp (hm_epPath k) hu_hi).sub
        (measurable_valueAfter_comp (hm_epPath k) hu_lo)
      exact (measurableSet_eq_fun hbl measurable_const).inter
        (measurableSet_eq_fun hinc measurable_const)
    have hm_Q : ∀ N : ℕ, Measurable fun q : Draw H R × Draw H R =>
        realLindley (p1.A_ep k) (p1.c_ep k) (p.arqBatchCap : ℝ)
          (Piece1Spec.cleanPastM (p1.epPath k q.2) (p1.epULo k b q.1) (p1.epUHi k b q.1))
          (fun n => if Piece1Spec.cleanPastM (p1.epPath k q.2) (p1.epULo k b q.1)
            (p1.epUHi k b q.1) n then 0 else p1.epStepArr k) N := by
      intro N; induction N with
      | zero => simp [realLindley, measurable_const]
      | succ n ih =>
        simp only [realLindley]
        exact ((measurable_const.max (ih.sub (Measurable.ite (hm_cl n) measurable_const
          measurable_const))).add (Measurable.ite (hm_cl n) measurable_const measurable_const)).add
          (Measurable.ite (hm_cl n) measurable_const measurable_const)
    have hm_age : ∀ (X : Draw H R × Draw H R → Time → ℝ) (hXm : Measurable X) (c_s : ℝ),
        Measurable fun q : Draw H R × Draw H R =>
          pureDelayAgeCardM pl b (X q) c_s (readyAtM f b q.1) q.1 := fun X hXm c_s => by
      have hsum : ∀ q : Draw H R × Draw H R,
          pureDelayAgeCardM pl b (X q) c_s (readyAtM f b q.1) q.1
            = ∑ s ∈ Finset.range b, if
                readyAtM f s q.1 ≤ q.1.captureAtM f ((s + 1) * m.devBlockSize none - 1) + pl.τ_can
                ∧ readyAtM f s q.1 ≤ readyAtM f b q.1
                ∧ readyAtM f b q.1 + c_s < readyAtM f s q.1 + c_s
                    + backlogM (X q) (readyAtM f s q.1 + c_s)
              then (1 : ℝ) else 0 := fun q => by
        unfold pureDelayAgeCardM; simp [Finset.sum_boole]
      simp_rw [hsum]
      refine Finset.measurable_sum _ fun s _ => Measurable.ite ?_ measurable_const measurable_const
      have hr_s : Measurable fun q : Draw H R × Draw H R => readyAtM f s q.1 :=
        (measurable_readyAtM f s).comp measurable_fst
      have hr_b : Measurable fun q : Draw H R × Draw H R => readyAtM f b q.1 :=
        (measurable_readyAtM f b).comp measurable_fst
      have hcap : Measurable fun q : Draw H R × Draw H R =>
          q.1.captureAtM f ((s + 1) * m.devBlockSize none - 1) + pl.τ_can :=
        ((measurable_captureAtM f _).add_const _).comp measurable_fst
      have hbl := measurable_backlogM_comp hXm (hr_s.add_const c_s)
      exact (measurableSet_le hr_s hcap).inter
        ((measurableSet_le hr_s hr_b).inter
          (measurableSet_lt (hr_b.add_const c_s) ((hr_s.add_const c_s).add hbl)))
    have hm_XP : Measurable fun q : Draw H R × Draw H R =>
        (p.arqBatchCap : ℝ) * (((Finset.Ico p1.K_start (p1.K_start + pl.K_L)).filter
          fun n => ¬ Piece1Spec.cleanPastM (p1.epPath k q.2) (p1.epULo k b q.1)
            (p1.epUHi k b q.1) n).card : ℝ) := by
      have hrew : ∀ q : Draw H R × Draw H R,
            (((Finset.Ico p1.K_start (p1.K_start + pl.K_L)).filter fun n =>
              ¬ Piece1Spec.cleanPastM (p1.epPath k q.2) (p1.epULo k b q.1)
                (p1.epUHi k b q.1) n).card : ℝ)
          = ∑ n ∈ Finset.Ico p1.K_start (p1.K_start + pl.K_L),
              if ¬ Piece1Spec.cleanPastM (p1.epPath k q.2) (p1.epULo k b q.1) (p1.epUHi k b q.1) n
              then (1 : ℝ) else 0 := fun q => by
        simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      simp_rw [hrew]
      exact measurable_const.mul (Finset.measurable_sum _ fun n _ =>
        Measurable.ite (hm_cl n).compl measurable_const measurable_const)
    unfold epCoordZM
    refine ((hm_Q p1.K_start).add ?_).add hm_XP
    fin_cases k <;> try exact measurable_const
    all_goals exact hm_age _ (hm_epPath _) _
  have hm_hit : ∀ (C : Draw H R × Draw H R → Time → ℝ) (L_f : Draw H R × Draw H R → ℤ → ℝ)
      (u_lo u_hi : Draw H R × Draw H R → ℕ → Time) (d_thr : ℝ),
      Measurable C → Measurable L_f → (∀ n, Measurable fun q => u_lo q n) →
      (∀ n, Measurable fun q => u_hi q n) →
      ∀ n, MeasurableSet {q | redrawnWindowHitM (C q) (L_f q) (u_lo q) (u_hi q) d_thr n} := by
    intro C L_f u_lo u_hi d_thr hC hL hlo hhi n
    let f1 : Draw H R × Draw H R → ℤ := fun q => ⌊valueAfter (C q) (u_lo q n)⌋
    let f2 : Draw H R × Draw H R → ℤ := fun q => ⌊valueAfter (C q) (u_hi q n)⌋
    have h1 : Measurable f1 := Int.measurable_floor.comp (measurable_valueAfter_comp hC (hlo n))
    have h2 : Measurable f2 := Int.measurable_floor.comp (measurable_valueAfter_comp hC (hhi n))
    have heq : {q | redrawnWindowHitM (C q) (L_f q) (u_lo q) (u_hi q) d_thr n}
        = ⋃ z : ℤ, ({q | f1 q ≤ z} ∩ {q | z ≤ f2 q} ∩ {q | d_thr < L_f q z}) := by
      ext q; simp [redrawnWindowHitM, f1, f2, and_assoc]
    rw [heq]
    exact MeasurableSet.iUnion fun z =>
      ((measurableSet_le h1 measurable_const).inter (measurableSet_le measurable_const h2)).inter
        (measurableSet_lt measurable_const ((measurable_pi_apply z).comp hL))
  have hm_jit : ∀ q' : Fin 10, Measurable fun q : Draw H R × Draw H R =>
      jitSubZM p1 q' b q.1 q.2 := fun q' => by
    have hC : Measurable fun q : Draw H R × Draw H R => p1.jitCount q' q.2 := by
      fin_cases q' <;> dsimp only [Piece1Spec.jitCount]
      · exact ((measurable_pi_apply m.sender).comp
          measurable_draw_txJitterCount).comp measurable_snd
      · exact ((measurable_pi_apply m.sender).comp
          measurable_draw_txJitterCount).comp measurable_snd
      · exact ((measurable_pi_apply j).comp
          ((measurable_pi_apply m.sender).comp measurable_draw_jitterCount)).comp measurable_snd
      · exact ((measurable_pi_apply j).comp
          ((measurable_pi_apply m.sender).comp measurable_draw_jitterCount)).comp measurable_snd
      · exact ((measurable_pi_apply j).comp measurable_draw_rxJitterCount).comp measurable_snd
      · exact ((measurable_pi_apply j).comp measurable_draw_rxJitterCount).comp measurable_snd
      · exact ((measurable_pi_apply m.sender).comp
          measurable_draw_rxJitterCount).comp measurable_snd
      · exact ((measurable_pi_apply m.sender).comp
          measurable_draw_rxJitterCount).comp measurable_snd
      · exact ((measurable_pi_apply j).comp measurable_draw_txJitterCount).comp measurable_snd
      · exact ((measurable_pi_apply m.sender).comp
          ((measurable_pi_apply j).comp measurable_draw_jitterCount)).comp measurable_snd
    have hL : Measurable fun q : Draw H R × Draw H R => p1.jitLevel q' q.2 := by
      fin_cases q' <;> dsimp only [Piece1Spec.jitLevel]
      · exact ((measurable_pi_apply m.sender).comp
          measurable_draw_txJitterLevel).comp measurable_snd
      · exact ((measurable_pi_apply m.sender).comp
          measurable_draw_txJitterLevel).comp measurable_snd
      · exact ((measurable_pi_apply j).comp
          ((measurable_pi_apply m.sender).comp measurable_draw_jitterLevel)).comp measurable_snd
      · exact ((measurable_pi_apply j).comp
          ((measurable_pi_apply m.sender).comp measurable_draw_jitterLevel)).comp measurable_snd
      · exact ((measurable_pi_apply j).comp measurable_draw_rxJitterLevel).comp measurable_snd
      · exact ((measurable_pi_apply j).comp measurable_draw_rxJitterLevel).comp measurable_snd
      · exact ((measurable_pi_apply m.sender).comp
          measurable_draw_rxJitterLevel).comp measurable_snd
      · exact ((measurable_pi_apply m.sender).comp
          measurable_draw_rxJitterLevel).comp measurable_snd
      · exact ((measurable_pi_apply j).comp measurable_draw_txJitterLevel).comp measurable_snd
      · exact ((measurable_pi_apply m.sender).comp
          ((measurable_pi_apply j).comp measurable_draw_jitterLevel)).comp measurable_snd
    have hlo : ∀ n, Measurable fun q : Draw H R × Draw H R => p1.jitULo q' b q.1 n := fun n => by
      fin_cases q' <;> dsimp only [Piece1Spec.jitULo]
      any_goals exact ((pl.measurable_gridTime b _).sub measurable_const).comp measurable_fst
      on_goal 4 => exact (pl.measurable_gridTime b _).comp measurable_fst
      all_goals
        split_ifs
        · exact ((pl.measurable_gridTime b _).sub measurable_const).comp measurable_fst
        · exact (pl.measurable_gridTime b _).comp measurable_fst
    have hhi : ∀ n, Measurable fun q : Draw H R × Draw H R => p1.jitUHi q' b q.1 n := fun n => by
      fin_cases q' <;> dsimp only [Piece1Spec.jitUHi]
      any_goals exact ((pl.measurable_gridTime b _).add measurable_const).comp measurable_fst
      all_goals exact (pl.measurable_gridTime b _).comp measurable_fst
    have hh := hm_hit _ _ _ _ (p1.jitThr q') hC hL hlo hhi
    have hm_Q : ∀ N, Measurable fun q : Draw H R × Draw H R =>
        realLindley (p1.A_jit q') (p1.c_jit q') (p1.jitPreB q')
          (fun n => ¬ redrawnWindowHitM (p1.jitCount q' q.2) (p1.jitLevel q' q.2)
            (p1.jitULo q' b q.1) (p1.jitUHi q' b q.1) (p1.jitThr q') n)
          (fun n => if ¬ redrawnWindowHitM (p1.jitCount q' q.2) (p1.jitLevel q' q.2)
            (p1.jitULo q' b q.1) (p1.jitUHi q' b q.1) (p1.jitThr q') n then 0
            else p1.jitStepArr q') N := by
      intro N; induction N with
      | zero => simp [realLindley, measurable_const]
      | succ n ih =>
        simp only [realLindley]
        exact ((measurable_const.max (ih.sub (Measurable.ite (hh n).compl measurable_const
          measurable_const))).add (Measurable.ite (hh n).compl measurable_const
          measurable_const)).add (Measurable.ite (hh n).compl measurable_const measurable_const)
    have hm_card : ∀ a c : ℕ, Measurable fun q : Draw H R × Draw H R =>
        p1.jitPostWt q' * (((Finset.Ico a c).filter fun n =>
          redrawnWindowHitM (p1.jitCount q' q.2) (p1.jitLevel q' q.2)
            (p1.jitULo q' b q.1) (p1.jitUHi q' b q.1) (p1.jitThr q') n).card : ℝ) := fun a c => by
      have hrew : ∀ q : Draw H R × Draw H R, (((Finset.Ico a c).filter fun n =>
            redrawnWindowHitM (p1.jitCount q' q.2) (p1.jitLevel q' q.2)
              (p1.jitULo q' b q.1) (p1.jitUHi q' b q.1) (p1.jitThr q') n).card : ℝ)
          = ∑ n ∈ Finset.Ico a c,
              if redrawnWindowHitM (p1.jitCount q' q.2) (p1.jitLevel q' q.2)
                (p1.jitULo q' b q.1) (p1.jitUHi q' b q.1) (p1.jitThr q') n then (1 : ℝ) else 0 :=
        fun q => by
          simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      simp_rw [hrew]
      exact measurable_const.mul (Finset.measurable_sum _ fun n _ =>
        Measurable.ite (hh n) measurable_const measurable_const)
    fin_cases q' <;> dsimp only [jitSubZM]
    any_goals exact hm_Q _
    all_goals exact (hm_Q _).add (hm_card _ _)
  fin_cases i <;> dsimp only [p1CoordZ]
  · exact hm_ep 0
  · exact hm_ep 1
  · exact hm_ep 2
  · exact hm_ep 3
  · exact hm_ep 4
  · exact hm_ep 5
  · exact hm_ep 6
  · exact hm_ep 7
  · exact hm_ep 8
  · exact (hm_jit 0).add (hm_jit 1)
  · exact (hm_jit 2).add (hm_jit 3)
  · exact (hm_jit 4).add (hm_jit 5)
  · exact (hm_jit 6).add (hm_jit 7)
  -- Coord 13 measurability
  have hm_eval : Measurable fun p' : (ℤ → ℝ) × ℤ => p'.1 p'.2 :=
    measurable_from_prod_countable_left fun z => measurable_pi_apply z
  have hm_txC : Measurable fun q : Draw H R × Draw H R => q.2.txJitterCount j :=
    ((measurable_pi_apply j).comp measurable_draw_txJitterCount).comp measurable_snd
  have hm_txL : Measurable fun q : Draw H R × Draw H R => q.2.txJitterLevel j :=
    ((measurable_pi_apply j).comp measurable_draw_txJitterLevel).comp measurable_snd
  have hm_oC : Measurable fun q : Draw H R × Draw H R => q.2.jitterCount j m.sender :=
    ((measurable_pi_apply m.sender).comp
      ((measurable_pi_apply j).comp measurable_draw_jitterCount)).comp measurable_snd
  have hm_oL : Measurable fun q : Draw H R × Draw H R => q.2.jitterLevel j m.sender :=
    ((measurable_pi_apply m.sender).comp
      ((measurable_pi_apply j).comp measurable_draw_jitterLevel)).comp measurable_snd
  have hm_cdiff : Measurable fun q : Draw H R × Draw H R =>
      p1CDiffTerm p1 a_pkt L_bins θ b k_lo M_d q.1 q.2 := by
    unfold p1CDiffTerm
    refine measurable_const.mul (Finset.measurable_sum _ fun k _ => ?_)
    have hfl1a : Measurable fun q : Draw H R × Draw H R =>
        ⌊valueAfter (q.2.txJitterCount j) (pl.gridTime b (k_lo + (k.1 : ℤ) + 1 - 1) q.1)⌋ :=
      Int.measurable_floor.comp (measurable_valueAfter_comp hm_txC
        ((pl.measurable_gridTime b _).comp measurable_fst))
    have hfl1b : Measurable fun q : Draw H R × Draw H R =>
        ⌊valueAfter (q.2.txJitterCount j) (pl.gridTime b (k_lo + (k.1 : ℤ) + 1) q.1)⌋ :=
      Int.measurable_floor.comp (measurable_valueAfter_comp hm_txC
        ((pl.measurable_gridTime b _).comp measurable_fst))
    have hfl2a : Measurable fun q : Draw H R × Draw H R =>
        ⌊valueAfter (q.2.jitterCount j m.sender) (pl.gridTime b (k_lo + (k.1 : ℤ) + 1 - 1) q.1)⌋ :=
      Int.measurable_floor.comp (measurable_valueAfter_comp hm_oC
        ((pl.measurable_gridTime b _).comp measurable_fst))
    have hfl2b : Measurable fun q : Draw H R × Draw H R =>
        ⌊valueAfter (q.2.jitterCount j m.sender) (pl.gridTime b (k_lo + (k.1 : ℤ) + 1) q.1)⌋ :=
      Int.measurable_floor.comp (measurable_valueAfter_comp hm_oC
        ((pl.measurable_gridTime b _).comp measurable_fst))
    have hab : Measurable fun q : Draw H R × Draw H R =>
        revDiffABD pl b (k_lo + (k.1 : ℤ) + 1) q.1 q.2 :=
      (Measurable.ite (measurableSet_lt hfl1a hfl1b)
        (hm_eval.comp (hm_txL.prodMk hfl1a)) measurable_const).add
      (Measurable.ite (measurableSet_lt hfl2a hfl2b)
        (hm_eval.comp (hm_oL.prodMk hfl2a)) measurable_const)
    exact Real.continuous_exp.measurable.comp (measurable_const.mul
      (measurable_const.min (measurable_const.max (measurable_const.sub hab))))
  have hm_ex : ∀ lvl : Fin 2, Measurable fun q : Draw H R × Draw H R =>
      p1CPosExcess p1 a_pkt θ a₃ b k_lo M_d lvl q.1 q.2 := fun lvl => by
    fin_cases lvl
    · unfold p1CPosExcess; dsimp only
      have hh := hm_hit _ _ (fun q n => pl.gridTime b (k_lo + (n : ℤ)) q.1)
        (fun q n => pl.gridTime b (k_lo + (n : ℤ)) q.1) p1.y1_ownR hm_oC hm_oL
        (fun n => (pl.measurable_gridTime b _).comp measurable_fst)
        (fun n => (pl.measurable_gridTime b _).comp measurable_fst)
      have hrew : ∀ q : Draw H R × Draw H R, (((Finset.Ico 0 M_d).filter fun n =>
            redrawnWindowHitM (q.2.jitterCount j m.sender) (q.2.jitterLevel j m.sender)
              (fun n => pl.gridTime b (k_lo + (n : ℤ)) q.1)
              (fun n => pl.gridTime b (k_lo + (n : ℤ)) q.1) p1.y1_ownR n).card : ℝ)
          = ∑ n ∈ Finset.Ico 0 M_d,
              if redrawnWindowHitM (q.2.jitterCount j m.sender) (q.2.jitterLevel j m.sender)
                (fun n => pl.gridTime b (k_lo + (n : ℤ)) q.1)
                (fun n => pl.gridTime b (k_lo + (n : ℤ)) q.1) p1.y1_ownR n
              then (1 : ℝ) else 0 := fun q => by
        simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      simp_rw [hrew]
      exact measurable_const.mul (Finset.measurable_sum _ fun n _ =>
        Measurable.ite (hh n) measurable_const measurable_const)
    · unfold p1CPosExcess; dsimp only
      have hh := hm_hit _ _ (fun q n => pl.gridTime b (k_lo + (n : ℤ)) q.1)
        (fun q n => pl.gridTime b (k_lo + (n : ℤ)) q.1) p1.y2_ownR hm_oC hm_oL
        (fun n => (pl.measurable_gridTime b _).comp measurable_fst)
        (fun n => (pl.measurable_gridTime b _).comp measurable_fst)
      have hrew : ∀ q : Draw H R × Draw H R, (((Finset.Ico 0 M_d).filter fun n =>
            redrawnWindowHitM (q.2.jitterCount j m.sender) (q.2.jitterLevel j m.sender)
              (fun n => pl.gridTime b (k_lo + (n : ℤ)) q.1)
              (fun n => pl.gridTime b (k_lo + (n : ℤ)) q.1) p1.y2_ownR n).card : ℝ)
          = ∑ n ∈ Finset.Ico 0 M_d,
              if redrawnWindowHitM (q.2.jitterCount j m.sender) (q.2.jitterLevel j m.sender)
                (fun n => pl.gridTime b (k_lo + (n : ℤ)) q.1)
                (fun n => pl.gridTime b (k_lo + (n : ℤ)) q.1) p1.y2_ownR n
              then (1 : ℝ) else 0 := fun q => by
        simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      simp_rw [hrew]
      exact measurable_const.mul (Finset.measurable_sum _ fun n _ =>
        Measurable.ite (hh n) measurable_const measurable_const)
  exact ((((hm_jit 8).add (hm_jit 9)).add hm_cdiff).add (hm_ex 0)).add (hm_ex 1)

omit [DecidableEq H] in
/-- Measurability of `p1CaseRestr` on `Draw × Draw`. -/
theorem measurableSet_p1CaseRestr_prod {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} {sp : WifiSlackParams pl} {cp : WifiConsParams pl}
    {esp : WifiEpSpecs m f j} {ps : Piece0Spec pl cp esp}
    (p1 : Piece1Spec sp cp esp ps) (c : Fin 7) (i : Fin 14) (b : ℕ) :
    MeasurableSet {q : Draw H R × Draw H R | p1CaseRestr p1 c i b q.1 q.2} := by
  have hr : Measurable fun q : Draw H R × Draw H R => readyAtM f b q.1 :=
    (measurable_readyAtM f b).comp measurable_fst
  rcases c with ⟨c, hc⟩; rcases i with ⟨i, hi⟩
  match c, i with
  | 1, 1 =>
      exact measurableSet_lt measurable_const (measurable_backlogM_comp
        (((measurable_pi_apply j).comp
          ((measurable_pi_apply m.sender).comp measurable_draw_outage)).comp measurable_snd) hr)
  | 2, 0 =>
      exact measurableSet_lt measurable_const (measurable_backlogM_comp
        (((measurable_pi_apply m.sender).comp measurable_draw_hostPaused).comp measurable_snd) hr)
  | 3, 3 =>
      exact measurableSet_lt measurable_const (measurable_backlogM_comp
        (((measurable_pi_apply m.sender).comp measurable_draw_mediumStorm).comp measurable_snd) hr)
  | 4, 4 =>
      refine measurableSet_lt measurable_const (measurable_backlogM_comp ?_ (hr.add_const _))
      dsimp only [Piece1Spec.epPath]; split_ifs
      · exact measurable_pi_iff.2 fun t => measurable_const.mul
          (((measurable_pi_apply t).comp measurable_draw_channelStorm).comp measurable_snd)
      · exact measurable_const
  | 5, 2 =>
      exact measurableSet_lt measurable_const (measurable_backlogM_comp
        (((measurable_pi_apply j).comp
          ((measurable_pi_apply m.sender).comp measurable_draw_linkPaused)).comp measurable_snd) hr)
  | 6, 1 =>
      have hm_o : Measurable fun q : Draw H R × Draw H R => q.2.outage m.sender j :=
        ((measurable_pi_apply j).comp
          ((measurable_pi_apply m.sender).comp measurable_draw_outage)).comp measurable_snd
      exact measurableSet_lt measurable_const
        ((measurable_valueAfter_comp hm_o (hr.add_const _)).sub
          (measurable_valueAfter_comp hm_o hr))
  | 6, 2 =>
      exact measurableSet_lt measurable_const (measurable_backlogM_comp
        (((measurable_pi_apply j).comp
          ((measurable_pi_apply m.sender).comp measurable_draw_linkPaused)).comp measurable_snd) hr)
  | 0, _ => exact MeasurableSet.univ
  | 1, 0 | 1, _ + 2 => exact MeasurableSet.univ
  | 2, _ + 1 => exact MeasurableSet.univ
  | 3, 0 | 3, 1 | 3, 2 | 3, _ + 4 => exact MeasurableSet.univ
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, _ + 5 => exact MeasurableSet.univ
  | 5, 0 | 5, 1 | 5, _ + 3 => exact MeasurableSet.univ
  | 6, 0 | 6, _ + 3 => exact MeasurableSet.univ
  | _ + 7, _ => omega

omit [DecidableEq H] in
/-- Measurability of `p1CaseSlF` on `Draw × Draw`. -/
theorem measurableSet_p1CaseSlF_prod {m : Told H R} (f : Member m) (j : H) (c : Fin 7) (b : ℕ) :
    MeasurableSet {q : Draw H R × Draw H R | p1CaseSlF f j c b q.1 q.2} := by
  have hr : Measurable fun q : Draw H R × Draw H R => readyAtM f b q.1 :=
    (measurable_readyAtM f b).comp measurable_fst
  fin_cases c <;> dsimp only [p1CaseSlF]
  any_goals exact MeasurableSet.univ
  all_goals exact measurableSet_lt measurable_const (measurable_backlogM_comp
    (((measurable_pi_apply j).comp
      ((measurable_pi_apply m.sender).comp measurable_draw_stormLoss)).comp measurable_snd) hr)

end MeasurableCoords

end Unisono.Solutions.Adaptive
