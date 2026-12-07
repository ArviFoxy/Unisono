/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunArqDrainRunPiece0Close

/-!
# Piece-0 Probabilistic Closure (`streaming_algo_wifi_piece0_uncond_le`)

Closes Piece 0 of the unconditional Wi-Fi / hybrid / clustered-Wi-Fi block-delivery theorem:

* **Section 1 — `AEMeasurable` Path Bridge, 9-Group Specs & `ae_p0Tame`:**
  - `epSubsetCapTable_sound_ae`: pushes any `AEMeasurable` `EpisodeProcess` onto the subtype of
    monotone right-continuous zero-grounded paths so `epSubsetCapTable_sound` applies without
    requiring strict measurability of `D`.
  - `p0EpSpec`, `p0EpProcess`, `ae_p0Tame`, `drawLaw_p0BadDraw_le`.
* **Section 2 — Effective Windows, Exact Gap Envelopes & Unified Branch Engine:**
  - `p0EffWinA`, `p0EffWinB`, `p0GapLo`, `p0GapHi`, `p0GapToTfLo/Hi`, `p0GapFromTfLo/Hi`.
  - `p0BranchEpBound`, `p0BranchProb`, `GoodP0CS`, `measure_p0_branch_le`.
* **Section 3 — Concrete Branches, `piece0Prob` & `streaming_algo_wifi_piece0_uncond_le`:**
  - Assembles `GoodPiece0Jit`, `B0Del`, `H_hp0_b`, `BranchA`, `BranchB0 j*`, and `BranchB1 j* k*`
    (with optional reverse-backlog `br : Fin 3`) into the unconditional Piece-0 probability bound.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology Unisono.Spec.StreamingWorld.RunMeasurable
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-! ## Section 1 — `AEMeasurable` Path Bridge, 9-Group Specs & `ae_p0Tame` -/

section Piece0ProbBridge

variable {H : Type} {R : ℕ}

/-- Canonical subtype of monotone, right-continuous, zero-grounded episode paths. -/
abbrev EpPathType : Type :=
  {x : Time → ℝ // x 0 = 0 ∧ Monotone x ∧ ∀ t, ContinuousWithinAt x (Set.Ici t) t}

private theorem iIndepFun_map_of_comp {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {φ : Ω → α} (hφ : AEMeasurable φ P)
    {ι : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {f : ∀ i, α → β i} (hf : ∀ i, Measurable (f i))
    (hind : iIndepFun (fun i ω => f i (φ ω)) P) :
    iIndepFun f (P.map φ) := by
  have _ : IsProbabilityMeasure (P.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hφ).2 inferInstance
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢
  intro S sets hsets
  have hm_i : ∀ i ∈ S, MeasurableSet (f i ⁻¹' sets i) := fun i hi => hf i (hsets i hi)
  have hm_int : MeasurableSet (⋂ i ∈ S, f i ⁻¹' sets i) := Finset.measurableSet_biInter S hm_i
  rw [Measure.map_apply_of_aemeasurable hφ hm_int]
  have hpre : φ ⁻¹' (⋂ i ∈ S, f i ⁻¹' sets i) = ⋂ i ∈ S, (fun ω => f i (φ ω)) ⁻¹' sets i := by
    ext ω; simp
  rw [hpre, hind S hsets]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Measure.map_apply_of_aemeasurable hφ (hm_i i hi)]; rfl

private theorem episodeProcess_map_path {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℝ} {law : Measure ℝ} {X : Ω → Time → ℝ}
    (hX : EpisodeProcess r law X P) (hX_ae : AEMeasurable X P) :
    let φ : Ω → EpPathType := fun ω => ⟨X ω, hX.zero ω, hX.monotone ω, hX.rightContinuous ω⟩
    EpisodeProcess r law (Subtype.val : EpPathType → Time → ℝ) (P.map φ) := by
  intro φ
  have _ := hX.prob
  have hφ : AEMeasurable φ P :=
    hX_ae.subtype_mk (s := {x : Time → ℝ | x 0 = 0 ∧ Monotone x
      ∧ ∀ t, ContinuousWithinAt x (Set.Ici t) t})
  have _ : IsProbabilityMeasure (P.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hφ).2 inferInstance
  refine ⟨inferInstance, hX.rate_nonneg, fun x => x.2.1, fun x => x.2.2.1, fun x => x.2.2.2,
    ?_, ?_⟩
  · intro n t ht
    refine iIndepFun_map_of_comp hφ (fun i =>
      ((measurable_pi_apply (t i.succ)).comp measurable_subtypeVal).sub
        ((measurable_pi_apply (t i.castSucc)).comp measurable_subtypeVal)) ?_
    exact hX.increments n t ht
  · intro a b hab
    have hlaw := hX.law a b hab
    have hm : Measurable (fun x : EpPathType => x.1 b - x.1 a) :=
      ((measurable_pi_apply b).comp measurable_subtypeVal).sub
        ((measurable_pi_apply a).comp measurable_subtypeVal)
    refine ⟨hm.aemeasurable, ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hφ]
    exact hlaw.map_eq

/-- `AEMeasurable` wrapper for `epSubsetCapTable_sound`, matching `epIntervalHit` events directly
on an arbitrary probability space `(Ω, P)`. -/
theorem epSubsetCapTable_sound_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {e : TwoPhaseEpisodes} (hv : e.Valid) {X : Ω → Time → ℝ}
    (hX : EpisodeProcess e.rate e.law X P) (hX_ae : AEMeasurable X P)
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
    {mode : EpCapMode} {Extra_set : Set (Time → ℝ)} (hEx_m : MeasurableSet Extra_set)
    (hmode_ok : match mode with
      | .none => True
      | .point t_f h_f =>
        0 ≤ h_f ∧ Extra_set ⊆ {x | h_f < backlogM x t_f}
          ∧ (∀ i ∈ preIdx, b i ≤ t_f ∧ 0 ≤ g_lo_to_tf i
              ∧ g_lo_to_tf i ≤ t_f - b i ∧ t_f - b i ≤ g_hi_to_tf i)
          ∧ (∀ i ∈ postIdx, t_f ≤ a i ∧ 0 ≤ g_lo_from_tf i
              ∧ g_lo_from_tf i ≤ a i - t_f ∧ a i - t_f ≤ g_hi_from_tf i)
      | .cap t_f p_cap =>
        0 ≤ p_cap ∧ P {ω | X ω ∈ Extra_set} ≤ ENNReal.ofReal p_cap
          ∧ PastEvent (Subtype.val : EpPathType → Time → ℝ) t_f (Subtype.val ⁻¹' Extra_set)
          ∧ (∀ i ∈ preIdx, b i ≤ t_f ∧ 0 ≤ g_lo_to_tf i
              ∧ g_lo_to_tf i ≤ t_f - b i ∧ t_f - b i ≤ g_hi_to_tf i)
          ∧ (∀ i ∈ postIdx, t_f ≤ a i ∧ 0 ≤ g_lo_from_tf i
              ∧ g_lo_from_tf i ≤ a i - t_f ∧ a i - t_f ≤ g_hi_from_tf i))
    (S : Finset (Fin k)) :
    P {ω | X ω ∈ Extra_set ∧ ∀ i ∈ S, i ∈ allowed
        ∧ (i ∈ always ∨ epIntervalHit (a i) (b i) (h i) (X ω))}
      ≤ ENNReal.ofReal (epSubsetCapTable e M N_ab kmax vs allowed always preIdx postIdx
          w_max h g_lo g_hi g_lo_to_tf g_hi_to_tf g_lo_from_tf g_hi_from_tf mode S) := by
  let φ : Ω → EpPathType := fun ω => ⟨X ω, hX.zero ω, hX.monotone ω, hX.rightContinuous ω⟩
  have hφ : AEMeasurable φ P :=
    hX_ae.subtype_mk (s := {x : Time → ℝ | x 0 = 0 ∧ Monotone x
      ∧ ∀ t, ContinuousWithinAt x (Set.Ici t) t})
  let Q := P.map φ
  have hQ_ep := episodeProcess_map_path hX hX_ae
  let E_hit : Set EpPathType :=
    (Subtype.val ⁻¹' Extra_set) ∩ {x : EpPathType | ∀ i ∈ S, i ∈ allowed
      ∧ (i ∈ always ∨ epIntervalHit (a i) (b i) (h i) x.1)}
  have hE_hit_m : MeasurableSet E_hit := by
    refine (hEx_m.preimage measurable_subtypeVal).inter ?_
    have heq : {x : EpPathType | ∀ i ∈ S, i ∈ allowed
          ∧ (i ∈ always ∨ epIntervalHit (a i) (b i) (h i) x.1)}
        = ⋂ i ∈ S, if i ∈ allowed then
            (if i ∈ always then Set.univ
              else {x : EpPathType | epIntervalHit (a i) (b i) (h i) x.1})
          else ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      refine forall₂_congr fun i _ => ?_
      by_cases ha : i ∈ allowed
      · simp only [ha, true_and, ↓reduceIte]
        by_cases hal : i ∈ always <;> simp [hal]
      · simp [ha]
    rw [heq]
    refine Finset.measurableSet_biInter S fun i _ => ?_
    split_ifs
    · exact MeasurableSet.univ
    · exact measurableSet_epIntervalHit measurable_const measurable_const measurable_const
        measurable_subtypeVal
    · exact MeasurableSet.empty
  have hpre : φ ⁻¹' E_hit = {ω | X ω ∈ Extra_set ∧ ∀ i ∈ S, i ∈ allowed
      ∧ (i ∈ always ∨ epIntervalHit (a i) (b i) (h i) (X ω))} := by
    ext ω; rfl
  rw [← hpre, ← Measure.map_apply_of_aemeasurable hφ hE_hit_m]
  have hsub : E_hit ⊆ (Subtype.val ⁻¹' Extra_set) ∩ {x : EpPathType | ∀ i ∈ S, i ∈ allowed
      ∧ (i ∈ always ∨ ∃ t ∈ Set.Icc (a i) (b i), h i < backlogM x.1 t)} := by
    rintro x ⟨hxE, hxh⟩
    refine ⟨hxE, fun i hi => ⟨(hxh i hi).1, ?_⟩⟩
    rcases (hxh i hi).2 with hal | hhit
    · exact Or.inl hal
    · exact Or.inr (epIntervalHit_imp_exists (hab i) hhit)
  refine (measure_mono hsub).trans (epSubsetCapTable_sound hv hQ_ep measurable_subtypeVal
    hN hvs0 hvs_mono allowed always preIdx postIdx a b h w_max g_lo g_hi g_lo_to_tf g_hi_to_tf
    g_lo_from_tf g_hi_from_tf hab hw_eq hg_lo hg_hi hg0 hh0 ?_ S)
  cases mode with
  | none => trivial
  | point t_f h_f =>
    rcases hmode_ok with ⟨hhf, hsubE, hpre', hpost'⟩
    exact ⟨hhf, fun x hx => hsubE hx, hpre', hpost'⟩
  | cap t_f p_cap =>
    rcases hmode_ok with ⟨hpc, hPex, hpast, hpre', hpost'⟩
    have hQex : Q (Subtype.val ⁻¹' Extra_set) ≤ ENNReal.ofReal p_cap := by
      dsimp only [Q]
      rw [Measure.map_apply_of_aemeasurable hφ (hEx_m.preimage measurable_subtypeVal)]
      exact hPex
    exact ⟨hpc, hQex, hpast, hpre', hpost'⟩

/-- Two-phase episode spec for each of the 9 independent groups in `wifiGroupPaths m j`. -/
def p0EpSpec {m : Told H R} {f : Member m} {j : H} (sp : WifiEpSpecs m f j) :
    Fin 9 → TwoPhaseEpisodes
  | ⟨0, _⟩ => sp.outF
  | ⟨1, _⟩ => sp.lpF
  | ⟨2, _⟩ => sp.ms0
  | ⟨3, _⟩ => sp.cs
  | ⟨4, _⟩ => sp.hp0
  | ⟨5, _⟩ => sp.hp1
  | ⟨6, _⟩ => sp.outR
  | ⟨7, _⟩ => sp.lpR
  | ⟨8, _⟩ => sp.ms1

theorem p0EpSpec_valid {m : Told H R} {f : Member m} {j : H} (sp : WifiEpSpecs m f j)
    (r : Fin 9) : (p0EpSpec sp r).Valid := by
  fin_cases r
  · exact sp.houtF
  · exact sp.hlpF
  · exact sp.hms0
  · exact sp.hcs
  · exact sp.hhp0
  · exact sp.hhp1
  · exact sp.houtR
  · exact sp.hlpR
  · exact sp.hms1

theorem p0EpProcess {m : Told H R} {f : Member m} {j : H} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) (sp : WifiEpSpecs m f j)
    (r : Fin 9) :
    EpisodeProcess (p0EpSpec sp r).rate (p0EpSpec sp r).law
      (fun ω => (wifiGroupPaths m j (D ω) r).1) P := by
  fin_cases r
  · dsimp only [p0EpSpec, wifiGroupPaths]; rw [sp.houtF_r, sp.houtF_l]
    exact episodeProcess_outage hD m.sender j
  · dsimp only [p0EpSpec, wifiGroupPaths]; rw [sp.hlpF_r, sp.hlpF_l]
    exact episodeProcess_linkPaused hD m.sender j
  · dsimp only [p0EpSpec, wifiGroupPaths]; rw [sp.hms0_r, sp.hms0_l]
    exact episodeProcess_mediumStorm hD m.sender
  · dsimp only [p0EpSpec, wifiGroupPaths]; rw [sp.hcs_r, sp.hcs_l]
    exact episodeProcess_channelStorm hD
  · dsimp only [p0EpSpec, wifiGroupPaths]; rw [sp.hhp0_r, sp.hhp0_l]
    exact episodeProcess_hostPaused hD m.sender
  · dsimp only [p0EpSpec, wifiGroupPaths]; rw [sp.hhp1_r, sp.hhp1_l]
    exact episodeProcess_hostPaused hD j
  · dsimp only [p0EpSpec, wifiGroupPaths]; rw [sp.houtR_r, sp.houtR_l]
    exact episodeProcess_outage hD j m.sender
  · dsimp only [p0EpSpec, wifiGroupPaths]; rw [sp.hlpR_r, sp.hlpR_l]
    exact episodeProcess_linkPaused hD j m.sender
  · dsimp only [p0EpSpec, wifiGroupPaths]; rw [sp.hms1_r, sp.hms1_l]
    exact episodeProcess_mediumStorm hD j

/-- Scaled reverse tilt for `BranchB1` branch `br : Fin 3`. -/
def p0RevTilt {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) : Fin 3 → ℝ
  | ⟨0, _⟩ => ps.tilt'_lpR
  | ⟨1, _⟩ => ps.tilt'_ms1
  | ⟨2, _⟩ => ps.tilt'_cs

/-- Almost-sure tameness of all 5 non-pause episode processes and optional scaled reverse
processes needed by `piece0_jstar_kstar_decomp`. -/
theorem ae_p0Tame {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw H R} (hD : Prior m f P D) :
    ∀ᵐ ω ∂P, P0Tame ps (D ω) := by
  have h1 : ∀ᵐ ω ∂P, GenerativeWorld.Tame ((D ω).outage m.sender j) :=
    ae_tame_of_subExp (p0EpProcess hD sp ⟨0, by omega⟩) sp.houtF.subExp
      ((div_lt_one sp.houtF.tilt_pos).1 sp.houtF.ratio_lt_one)
  have h2 : ∀ᵐ ω ∂P, GenerativeWorld.Tame ((D ω).outage j m.sender) :=
    ae_tame_of_subExp (p0EpProcess hD sp ⟨6, by omega⟩) sp.houtR.subExp
      ((div_lt_one sp.houtR.tilt_pos).1 sp.houtR.ratio_lt_one)
  have h3 : ∀ᵐ ω ∂P, GenerativeWorld.Tame ((D ω).mediumStorm m.sender) :=
    ae_tame_of_subExp (p0EpProcess hD sp ⟨2, by omega⟩) sp.hms0.subExp
      ((div_lt_one sp.hms0.tilt_pos).1 sp.hms0.ratio_lt_one)
  have h4 : ∀ᵐ ω ∂P, GenerativeWorld.Tame ((D ω).mediumStorm j) :=
    ae_tame_of_subExp (p0EpProcess hD sp ⟨8, by omega⟩) sp.hms1.subExp
      ((div_lt_one sp.hms1.tilt_pos).1 sp.hms1.ratio_lt_one)
  have h5 : ∀ᵐ ω ∂P, GenerativeWorld.Tame (D ω).channelStorm :=
    ae_tame_of_subExp (p0EpProcess hD sp ⟨3, by omega⟩) sp.hcs.subExp
      ((div_lt_one sp.hcs.tilt_pos).1 sp.hcs.ratio_lt_one)
  have h6 : ∀ᵐ ω ∂P, ps.β₁ < 1 →
      GenerativeWorld.Tame (fun u => (1 / ps.β₁) * (D ω).linkPaused j m.sender u) := by
    by_cases hlt : ps.β₁ < 1
    · have hv := ps.hvalid_lpR hlt
      have hep := episodeProcess_scale sp.hlpR (p0EpProcess hD sp ⟨7, by omega⟩)
        (div_pos zero_lt_one ps.hβ₁) ps.tilt'_lpR
      exact (ae_tame_of_subExp hep hv.subExp ((div_lt_one hv.tilt_pos).1 hv.ratio_lt_one)).mono
        fun ω ht _ => ht
    · exact ae_of_all _ fun _ h => absurd h hlt
  have h7 : ∀ᵐ ω ∂P, ps.β₂ < f.stormCoupling j m.sender →
      GenerativeWorld.Tame
        (fun u => (f.stormCoupling j m.sender / ps.β₂) * (D ω).mediumStorm j u) := by
    by_cases hlt : ps.β₂ < f.stormCoupling j m.sender
    · have hc : 0 < f.stormCoupling j m.sender := lt_of_le_of_lt ps.hβ₂ hlt
      have hv := ps.hvalid_ms1 hlt
      have hep := episodeProcess_scale sp.hms1 (p0EpProcess hD sp ⟨8, by omega⟩)
        (div_pos hc (ps.hβ₂_pos hc)) ps.tilt'_ms1
      exact (ae_tame_of_subExp hep hv.subExp ((div_lt_one hv.tilt_pos).1 hv.ratio_lt_one)).mono
        fun ω ht _ => ht
    · exact ae_of_all _ fun _ h => absurd h hlt
  have h8 : ∀ᵐ ω ∂P, ps.β₃ < f.channelCoupling j m.sender →
      GenerativeWorld.Tame
        (fun u => (f.channelCoupling j m.sender / ps.β₃) * (D ω).channelStorm u) := by
    by_cases hlt : ps.β₃ < f.channelCoupling j m.sender
    · have hc : 0 < f.channelCoupling j m.sender := lt_of_le_of_lt ps.hβ₃ hlt
      have hv := ps.hvalid_cs hlt
      have hep := episodeProcess_scale sp.hcs (p0EpProcess hD sp ⟨3, by omega⟩)
        (div_pos hc (ps.hβ₃_pos hc)) ps.tilt'_cs
      exact (ae_tame_of_subExp hep hv.subExp ((div_lt_one hv.tilt_pos).1 hv.ratio_lt_one)).mono
        fun ω ht _ => ht
    · exact ae_of_all _ fun _ h => absurd h hlt
  filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8] with ω a1 a2 a3 a4 a5 a6 a7 a8
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩

/-- Per-message bound on `drawLaw f (u, v) (p0BadDraw D)`. -/
theorem drawLaw_p0BadDraw_le {m : Told H R} {f : Member m} (u v : H)
    (ex : ExpTailSpec (f.pktJitterLaw u v)) {D : ℝ} (hD : 0 ≤ D) :
    drawLaw f (u, v) (p0BadDraw D)
      ≤ ENNReal.ofReal (f.lossProbability u v + ex.C * Real.exp (-ex.θ * D)) := by
  have _ := f.pktJitterLaw_prob u v
  have hunion : p0BadDraw D = {z : ℝ × Bool | z.2 = true} ∪ {z : ℝ × Bool | D < z.1} := by
    ext z; rfl
  rw [hunion]
  refine (measure_union_le _ _).trans ?_
  rw [drawLaw_dropped f (u, v)]
  have hpkt : drawLaw f (u, v) {z : ℝ × Bool | D < z.1}
      ≤ ENNReal.ofReal (ex.C * Real.exp (-ex.θ * D)) := by
    have hset : {z : ℝ × Bool | D < z.1} = Set.Ioi D ×ˢ (Set.univ : Set Bool) := by
      ext ⟨x, y⟩; simp
    rw [hset, drawLaw, Measure.prod_prod, measure_univ, mul_one]
    exact ex.bound D hD
  refine (add_le_add le_rfl hpkt).trans ?_
  have h1 := f.lossProbability_nonneg u v
  have h2 : 0 ≤ ex.C * Real.exp (-ex.θ * D) := mul_nonneg ex.hC (Real.exp_pos _).le
  rw [ENNReal.ofReal_add h1 h2]

private theorem p0_longer_nonneg {e : TwoPhaseEpisodes} (hv : e.Valid) (u : ℝ) :
    0 ≤ e.longer (fun z => Real.exp (-z)) u := by
  unfold TwoPhaseEpisodes.longer TwoPhaseEpisodes.load TwoPhaseEpisodes.mean
  have h1 := hv.rate_nonneg; have h2 := hv.weight_nonneg; have h3 := hv.one_sub_weight_nonneg
  have h4 := hv.rate₁_pos; have h5 := hv.rate₂_pos; have h6 := hv.ratio_nonneg
  have h7 := hv.ratio_lt_one; positivity

end Piece0ProbBridge

/-! ## Section 2 — Effective Windows, Exact Gap Envelopes & Unified Branch Engine -/

section Piece0BranchEngine

variable {H : Type} {R : ℕ}

/-- Effective lower endpoint agreeing with `p0WinA` whenever `p0Allowed r s = true`, and placing
disallowed slots monotonically on the receiver grid so `epSubsetCapTable_sound_ae` gets valid
nonnegative gaps for every pair `i < j`. -/
def p0EffWinA {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) (b : ℕ) (r : Fin 9) (s : P0Slot ps.K) (d : Draw H R) : Time :=
  if r.1 ≤ 4 then p0WinA ps b r s d
  else if r.1 = 5 then
    match s with
    | .b0 => pl.gridTime b (-1) d - pl.Δ
    | .trig i => pl.gridTime b (ps.kt i) d - pl.Δ
    | .arq i => pl.gridTime b (ps.ks i) d
  else
    match s with
    | .b0 => pl.gridTime b (-1) d
    | .trig i => pl.gridTime b (ps.kt i) d
    | .arq i => pl.gridTime b (ps.ks i) d

/-- Effective upper endpoint `p0EffWinA + p0WinW` (exact constant width `p0WinW ps r s`). -/
def p0EffWinB {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) (b : ℕ) (r : Fin 9) (s : P0Slot ps.K) (d : Draw H R) : Time :=
  p0EffWinA ps b r s d + p0WinW ps r s

theorem p0EffWinA_eq_of_allowed {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) (b : ℕ) (r : Fin 9) (s : P0Slot ps.K) (d : Draw H R)
    (hal : p0Allowed r s = true) :
    p0EffWinA ps b r s d = p0WinA ps b r s d := by
  unfold p0EffWinA p0WinA
  by_cases h1 : r.1 ≤ 4
  · simp [h1]
  · by_cases h2 : r.1 = 5
    · cases s with
      | b0 => exfalso; unfold p0Allowed at hal; rw [h2] at hal; cases hal
      | trig i => simp [h2]
      | arq i => simp [h2]
    · cases s with
      | arq i => simp [h1, h2]
      | b0 => exfalso; fin_cases r <;> simp [p0Allowed] at h1 h2 hal
      | trig i => exfalso; fin_cases r <;> simp [p0Allowed] at h1 h2 hal

theorem p0EffWinB_eq_of_allowed {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) (b : ℕ) (r : Fin 9) (s : P0Slot ps.K) (d : Draw H R)
    (hal : p0Allowed r s = true) :
    p0EffWinB ps b r s d = p0WinB ps b r s d := by
  unfold p0EffWinB p0WinB; rw [p0EffWinA_eq_of_allowed ps b r s d hal]

theorem p0EffWinA_keepDraw_clockSplit [DecidableEq H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L}
    {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j} (ps : Piece0Spec pl cp sp)
    (b : ℕ) (r : Fin 9) (s : P0Slot ps.K) (d : Draw H R) :
    p0EffWinA ps b r s (keepDraw (clockSplitParts H R) d) = p0EffWinA ps b r s d := by
  unfold p0EffWinA
  by_cases h1 : r.1 ≤ 4
  · simp only [h1, ↓reduceIte, p0WinA_keepDraw_clockSplit]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : r.1 = 5
    · simp only [h2, ↓reduceIte]
      cases s <;> simp [pl.gridTime_keepDraw_clockSplit]
    · simp only [h2, ↓reduceIte]
      cases s <;> simp [pl.gridTime_keepDraw_clockSplit]

theorem p0EffWinB_keepDraw_clockSplit [DecidableEq H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L}
    {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j} (ps : Piece0Spec pl cp sp)
    (b : ℕ) (r : Fin 9) (s : P0Slot ps.K) (d : Draw H R) :
    p0EffWinB ps b r s (keepDraw (clockSplitParts H R) d) = p0EffWinB ps b r s d := by
  unfold p0EffWinB; rw [p0EffWinA_keepDraw_clockSplit]

theorem p0EffWinA_measurable {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) (b : ℕ) (r : Fin 9) (s : P0Slot ps.K) :
    Measurable (p0EffWinA ps b r s) := by
  unfold p0EffWinA
  by_cases h1 : r.1 ≤ 4
  · simp only [h1, ↓reduceIte]; exact p0WinA_measurable ps b r s
  · simp only [h1, ↓reduceIte]
    by_cases h2 : r.1 = 5
    · simp only [h2, ↓reduceIte]
      cases s with
      | b0 => exact (pl.measurable_gridTime b (-1)).sub_const _
      | trig i => exact (pl.measurable_gridTime b (ps.kt i)).sub_const _
      | arq i => exact pl.measurable_gridTime b (ps.ks i)
    · simp only [h2, ↓reduceIte]
      cases s with
      | b0 => exact pl.measurable_gridTime b (-1)
      | trig i => exact pl.measurable_gridTime b (ps.kt i)
      | arq i => exact pl.measurable_gridTime b (ps.ks i)

theorem p0EffWinB_measurable {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) (b : ℕ) (r : Fin 9) (s : P0Slot ps.K) :
    Measurable (p0EffWinB ps b r s) :=
  (p0EffWinA_measurable ps b r s).add_const _

/-- Exact deterministic lower gap envelope `g_lo(r, s₁, s₂) ≤ a(r, s₂, d) - b(r, s₁, d)`. -/
def p0GapLo {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) (r : Fin 9) (s₁ s₂ : P0Slot ps.K) : ℝ :=
  if r.1 ≤ 4 then
    match s₁, s₂ with
    | .b0, .trig i =>
        ((ps.kt i + 1 : ℤ) : ℝ) * pl.tickLo + pl.blkLo - blkHi1 m - pl.τ_can
    | .trig i₁, .trig i₂ =>
        ((ps.kt i₂ - ps.kt i₁ : ℤ) : ℝ) * pl.tickLo - blkHi1 m - pl.τ_can
    | .b0, .arq i =>
        ((ps.ks i + 1 : ℤ) : ℝ) * pl.tickLo + pl.blkLo + pl.D_trig - W_cd m p - pl.τ_can
    | .trig i₁, .arq i₂ =>
        ((ps.ks i₂ - ps.kt i₁ : ℤ) : ℝ) * pl.tickLo + pl.D_trig - W_cd m p - pl.τ_can
    | .arq i₁, .arq i₂ =>
        ((ps.ks i₂ - ps.ks i₁ : ℤ) : ℝ) * pl.tickLo - (W_cd m p + ps.D_rev_p0)
    | _, _ => 0
  else if r.1 = 5 then
    match s₁, s₂ with
    | .b0, .trig i => ((ps.kt i + 1 : ℤ) : ℝ) * pl.tickLo
    | .b0, .arq i => ((ps.ks i + 1 : ℤ) : ℝ) * pl.tickLo + pl.Δ
    | .trig i₁, .trig i₂ => ((ps.kt i₂ - ps.kt i₁ : ℤ) : ℝ) * pl.tickLo - pl.Δ
    | .trig i₁, .arq i₂ => ((ps.ks i₂ - ps.kt i₁ : ℤ) : ℝ) * pl.tickLo
    | .arq i₁, .arq i₂ => ((ps.ks i₂ - ps.ks i₁ : ℤ) : ℝ) * pl.tickLo
    | _, _ => 0
  else
    match s₁, s₂ with
    | .b0, .trig i => ((ps.kt i + 1 : ℤ) : ℝ) * pl.tickLo
    | .b0, .arq i => ((ps.ks i + 1 : ℤ) : ℝ) * pl.tickLo
    | .trig i₁, .trig i₂ => ((ps.kt i₂ - ps.kt i₁ : ℤ) : ℝ) * pl.tickLo
    | .trig i₁, .arq i₂ => ((ps.ks i₂ - ps.kt i₁ : ℤ) : ℝ) * pl.tickLo
    | .arq i₁, .arq i₂ => ((ps.ks i₂ - ps.ks i₁ : ℤ) : ℝ) * pl.tickLo
    | _, _ => 0

/-- Exact deterministic upper gap envelope `a(r, s₂, d) - b(r, s₁, d) ≤ g_hi(r, s₁, s₂)`. -/
def p0GapHi {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) (r : Fin 9) (s₁ s₂ : P0Slot ps.K) : ℝ :=
  if r.1 ≤ 4 then
    match s₁, s₂ with
    | .b0, .trig i =>
        ((ps.kt i + 2 : ℤ) : ℝ) * pl.tickHi + blkHi1 m - pl.τ_can
    | .trig i₁, .trig i₂ =>
        ((ps.kt i₂ - ps.kt i₁ : ℤ) : ℝ) * pl.tickHi + blkHi1 m - pl.τ_can
    | .b0, .arq i =>
        ((ps.ks i + 2 : ℤ) : ℝ) * pl.tickHi + blkHi1 m + pl.D_trig - W_cd m p - pl.τ_can
    | .trig i₁, .arq i₂ =>
        ((ps.ks i₂ - ps.kt i₁ : ℤ) : ℝ) * pl.tickHi + blkHi1 m + pl.D_trig - W_cd m p - pl.τ_can
    | .arq i₁, .arq i₂ =>
        ((ps.ks i₂ - ps.ks i₁ : ℤ) : ℝ) * pl.tickHi - (W_cd m p + ps.D_rev_p0)
    | _, _ => 0
  else if r.1 = 5 then
    match s₁, s₂ with
    | .b0, .trig i => ((ps.kt i + 1 : ℤ) : ℝ) * pl.tickHi
    | .b0, .arq i => ((ps.ks i + 1 : ℤ) : ℝ) * pl.tickHi + pl.Δ
    | .trig i₁, .trig i₂ => ((ps.kt i₂ - ps.kt i₁ : ℤ) : ℝ) * pl.tickHi - pl.Δ
    | .trig i₁, .arq i₂ => ((ps.ks i₂ - ps.kt i₁ : ℤ) : ℝ) * pl.tickHi
    | .arq i₁, .arq i₂ => ((ps.ks i₂ - ps.ks i₁ : ℤ) : ℝ) * pl.tickHi
    | _, _ => 0
  else
    match s₁, s₂ with
    | .b0, .trig i => ((ps.kt i + 1 : ℤ) : ℝ) * pl.tickHi
    | .b0, .arq i => ((ps.ks i + 1 : ℤ) : ℝ) * pl.tickHi
    | .trig i₁, .trig i₂ => ((ps.kt i₂ - ps.kt i₁ : ℤ) : ℝ) * pl.tickHi
    | .trig i₁, .arq i₂ => ((ps.ks i₂ - ps.kt i₁ : ℤ) : ℝ) * pl.tickHi
    | .arq i₁, .arq i₂ => ((ps.ks i₂ - ps.ks i₁ : ℤ) : ℝ) * pl.tickHi
    | _, _ => 0

/-- Lower/upper gaps from pre-`t_f` slot `s` to `t_f` for `BranchB1 (jstar, br)`. -/
def p0GapToTfLo {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) (jstar : Fin ps.K) (br : Fin 3) (s : P0Slot ps.K) : ℝ :=
  if br.1 = 2 then
    match s with
    | .b0 =>
        (ps.kt jstar : ℝ) * pl.tickLo + pl.blkLo + pl.D_trig + ps.H_hpj
          - pl.τ_can - (1 / 2) * f.roundTrip m.sender m.sender
    | .trig i =>
        ((ps.kt jstar - 1 - ps.kt i : ℤ) : ℝ) * pl.tickLo + pl.D_trig + ps.H_hpj
          - pl.τ_can - (1 / 2) * f.roundTrip m.sender m.sender
    | .arq _ => 0
  else 0

def p0GapToTfHi {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) (jstar : Fin ps.K) (br : Fin 3) (s : P0Slot ps.K) : ℝ :=
  if br.1 = 2 then
    match s with
    | .b0 =>
        ((ps.kt jstar + 1 : ℤ) : ℝ) * pl.tickHi + blkHi1 m + pl.D_trig + ps.H_hpj
          + f.roundTrip j m.sender - pl.τ_can - (1 / 2) * f.roundTrip m.sender m.sender
    | .trig i =>
        ((ps.kt jstar - 1 - ps.kt i : ℤ) : ℝ) * pl.tickHi + blkHi1 m + pl.D_trig + ps.H_hpj
          + f.roundTrip j m.sender - pl.τ_can - (1 / 2) * f.roundTrip m.sender m.sender
    | .arq _ => 0
  else 0

/-- Lower/upper gaps from `t_f` to post-`t_f` slot `s` for `BranchB1 (jstar, br)`. -/
def p0GapFromTfLo {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) (jstar : Fin ps.K) (br : Fin 3) (s : P0Slot ps.K) : ℝ :=
  match s with
  | .arq i =>
      if br.1 = 2 then
        ((ps.ks i - (ps.kt jstar - 1) : ℤ) : ℝ) * pl.tickLo
          - (W_cd m p + ps.H_hpj + f.roundTrip j m.sender
              - (1 / 2) * f.roundTrip m.sender m.sender)
      else
        ((ps.ks i - (ps.kt jstar - 1) : ℤ) : ℝ) * pl.tickLo - ps.H_hpj
  | _ => 0

def p0GapFromTfHi {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) (jstar : Fin ps.K) (br : Fin 3) (s : P0Slot ps.K) : ℝ :=
  match s with
  | .arq i =>
      if br.1 = 2 then
        ((ps.ks i - (ps.kt jstar - 1) : ℤ) : ℝ) * pl.tickHi
          - (W_cd m p + ps.H_hpj - (1 / 2) * f.roundTrip m.sender m.sender)
      else
        ((ps.ks i - (ps.kt jstar - 1) : ℤ) : ℝ) * pl.tickHi - ps.H_hpj
  | _ => 0

theorem p0GapLo_nonneg {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) (htick : 0 < p.tick) (hcd : 0 < p.retxCooldown)
    (r : Fin 9) {s₁ s₂ : P0Slot ps.K} (hlt : P0Slot.lt s₁ s₂) :
    0 ≤ p0GapLo ps r s₁ s₂ := by
  have htk : 0 ≤ pl.tickLo := (mul_pos (Real.exp_pos _) htick).le
  have hks_str := ps_ks_strictMono ps htick hcd
  have hW_eq : W_cd m p = Real.exp m.clockTolerance * p.retxCooldown + t34 m p := by
    unfold W_cd t34; ring
  have hkt_nn : ∀ i : Fin ps.K, (0 : ℤ) ≤ ps.kt i := fun i =>
    (ps.hkt0 ps.hK_pos).trans (ps.hkt_str.monotone (Fin.le_def.2 (Nat.zero_le i.1)))
  have hks_nn : ∀ i : Fin ps.K, (0 : ℤ) ≤ ps.ks i := fun i =>
    (hkt_nn i).trans (ps.hkt_le_ks i)
  unfold p0GapLo
  by_cases h1 : r.1 ≤ 4
  · simp only [h1, ↓reduceIte]
    cases s₁ <;> cases s₂ <;> simp only [P0Slot.lt] at hlt
    · rename_i i
      have hle : ps.kt ⟨0, ps.hK_pos⟩ ≤ ps.kt i :=
        ps.hkt_str.monotone (Fin.le_def.2 (Nat.zero_le i.1))
      have hcast : ((ps.kt ⟨0, ps.hK_pos⟩ : ℤ) : ℝ) + 1 ≤ ((ps.kt i + 1 : ℤ) : ℝ) := by
        push_cast; exact_mod_cast (by omega : ps.kt ⟨0, ps.hK_pos⟩ + 1 ≤ ps.kt i + 1)
      have hmul := mul_le_mul_of_nonneg_right hcast htk
      linarith [ps.hgap_b0_tr]
    · rename_i i; rw [hW_eq]; exact ps.hgap_b0_arq i
    · rename_i i₁ i₂; exact ps.hgap_tr_tr i₁ i₂ hlt
    · rename_i i₁ i₂; rw [hW_eq]; exact ps.hgap_tr_arq i₁ i₂ hlt
    · rename_i i₁ i₂; rw [hW_eq]; exact ps.hgap_arq_arq i₁ i₂ hlt
  · simp only [h1, ↓reduceIte]
    by_cases h2 : r.1 = 5
    · simp only [h2, ↓reduceIte]
      cases s₁ <;> cases s₂ <;> simp only [P0Slot.lt] at hlt
      · rename_i i; refine mul_nonneg ?_ htk
        exact_mod_cast (by have := hkt_nn i; omega : (0 : ℤ) ≤ ps.kt i + 1)
      · rename_i i; refine add_nonneg (mul_nonneg ?_ htk) pl.hΔ_pos.le
        exact_mod_cast (by have := hks_nn i; omega : (0 : ℤ) ≤ ps.ks i + 1)
      · rename_i i₁ i₂; exact ps.hgap_hp1_tr i₁ i₂ hlt
      · rename_i i₁ i₂; refine mul_nonneg ?_ htk
        have hlt' := ps.hkt_str hlt; have hle' := ps.hkt_le_ks i₂
        exact_mod_cast (by omega : (0 : ℤ) ≤ ps.ks i₂ - ps.kt i₁)
      · rename_i i₁ i₂; refine mul_nonneg ?_ htk
        have hlt' := hks_str hlt
        exact_mod_cast (by omega : (0 : ℤ) ≤ ps.ks i₂ - ps.ks i₁)
    · simp only [h2, ↓reduceIte]
      cases s₁ <;> cases s₂ <;> simp only [P0Slot.lt] at hlt
      · rename_i i; refine mul_nonneg ?_ htk
        exact_mod_cast (by have := hkt_nn i; omega : (0 : ℤ) ≤ ps.kt i + 1)
      · rename_i i; refine mul_nonneg ?_ htk
        exact_mod_cast (by have := hks_nn i; omega : (0 : ℤ) ≤ ps.ks i + 1)
      · rename_i i₁ i₂; refine mul_nonneg ?_ htk
        have hlt' := ps.hkt_str hlt
        exact_mod_cast (by omega : (0 : ℤ) ≤ ps.kt i₂ - ps.kt i₁)
      · rename_i i₁ i₂; refine mul_nonneg ?_ htk
        have hlt' := ps.hkt_str hlt; have hle' := ps.hkt_le_ks i₂
        exact_mod_cast (by omega : (0 : ℤ) ≤ ps.ks i₂ - ps.kt i₁)
      · rename_i i₁ i₂; refine mul_nonneg ?_ htk
        have hlt' := hks_str hlt
        exact_mod_cast (by omega : (0 : ℤ) ≤ ps.ks i₂ - ps.ks i₁)

/-- Helper: capture-to-`u_{-1}` lower bound and `u_{-2}`-to-capture upper bound on regular draws. -/
private theorem capB_grid_bounds {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} (pl : WifiArqPlan m f p j L) (htick : 0 < p.tick) (b : ℕ) {d : Draw H R}
    (hd : d.Regular f) :
    pl.blkLo + pl.D_trig
      ≤ pl.gridTime b (-1) d - d.captureAtM f ((b + 1) * m.devBlockSize none - 1)
    ∧ pl.gridTime b (-2) d - d.captureAtM f ((b + 1) * m.devBlockSize none - 1)
      ≤ blkHi1 m + pl.D_trig := by
  have hsm : StrictMono (d.reading f j) := fun a c hac => by
    have := (WifiArqPlan.hostClock_diff_bounds (f := f) hd j hac.le).1
    linarith [mul_pos (Real.exp_pos (-m.clockTolerance)) (sub_pos.2 hac)]
  have hu_m1 : d.captureAt f ((b + 2) * m.devBlockSize none) + pl.D_trig
      < pl.gridTime b (-1) d := by
    unfold WifiArqPlan.gridTime; rw [Draw.timeOfM_eq hd]
    refine hsm.lt_iff_lt.1 ?_; rw [hd.reading_timeOf]; unfold WifiArqPlan.z0
    rw [Draw.captureAtM_eq hd, Draw.readingAtM_eq hd]
    set q0 := d.reading f j (d.captureAt f ((b + 2) * m.devBlockSize none) + pl.D_trig) / p.tick
    have h1 : q0 < (⌊q0⌋ : ℝ) + 1 := Int.lt_floor_add_one q0
    have h2 : (⌊q0⌋ : ℝ) + 1 = (((⌊q0⌋ + 2 + (-1 : ℤ) : ℤ) : ℝ)) := by push_cast; ring
    rw [← h2]; exact (div_lt_iff₀ htick).1 h1
  have hu_m2 : pl.gridTime b (-2) d
      ≤ d.captureAt f ((b + 2) * m.devBlockSize none) + pl.D_trig := by
    unfold WifiArqPlan.gridTime; rw [Draw.timeOfM_eq hd]
    refine hsm.le_iff_le.1 ?_; rw [hd.reading_timeOf]; unfold WifiArqPlan.z0
    rw [Draw.captureAtM_eq hd, Draw.readingAtM_eq hd]
    set q0 := d.reading f j (d.captureAt f ((b + 2) * m.devBlockSize none) + pl.D_trig) / p.tick
    have h1 : (((⌊q0⌋ + 2 + (-2 : ℤ) : ℤ) : ℝ)) = (⌊q0⌋ : ℝ) := by push_cast; ring
    rw [h1]; exact (le_div_iff₀ htick).1 (Int.floor_le q0)
  have hbs := m.devBlockSize_pos none
  have hle_n : (b + 1) * m.devBlockSize none - 1 ≤ (b + 2) * m.devBlockSize none := by
    have : (b + 2) * m.devBlockSize none
        = (b + 1) * m.devBlockSize none + m.devBlockSize none := by ring
    omega
  have hsub_eq : (b + 2) * m.devBlockSize none - ((b + 1) * m.devBlockSize none - 1)
      = m.devBlockSize none + 1 := by
    have : (b + 2) * m.devBlockSize none
        = (b + 1) * m.devBlockSize none + m.devBlockSize none := by ring
    have h1 : 1 ≤ (b + 1) * m.devBlockSize none := Nat.mul_pos (Nat.succ_pos b) hbs
    omega
  have hdev := hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
    (div_le_div_of_nonneg_right (Nat.cast_le.2 hle_n) m.rate_pos.le)
  have hdiff_eq : (((b + 2) * m.devBlockSize none : ℕ) : ℝ) / m.rate
      - (((b + 1) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate
      = ((m.devBlockSize none + 1 : ℕ) : ℝ) / m.rate := by
    rw [← sub_div, ← Nat.cast_sub hle_n, hsub_eq]
  rw [hdiff_eq] at hdev
  have hlo_blk : pl.blkLo
      ≤ Real.exp (-m.clockTolerance) * (((m.devBlockSize none + 1 : ℕ) : ℝ) / m.rate) := by
    unfold WifiArqPlan.blkLo
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ m.rate_pos.le)
      (Real.exp_pos _).le
    push_cast; linarith
  rw [Draw.captureAtM_eq hd]; unfold Draw.captureAt at hu_m1 hu_m2 ⊢; unfold blkHi1
  constructor <;> linarith [hdev.1, hdev.2, hu_m1, hu_m2, hlo_blk]

/-- Helper: trigger capture-time bounds relative to `u_{kt i} - D_trig` on regular draws. -/
private theorem trig_cap_bounds {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) (htick : 0 < p.tick) (b : ℕ) (i : Fin ps.K) {d : Draw H R}
    (hd : d.Regular f) :
    pl.gridTime b (ps.kt i) d - pl.D_trig - blkHi1 m
      ≤ d.captureAtM f ((rTrig pl b ps.kt i.1 d + 1) * m.devBlockSize none - 1)
    ∧ d.captureAtM f ((rTrig pl b ps.kt i.1 d + 1) * m.devBlockSize none - 1)
      ≤ pl.gridTime b (ps.kt i) d - pl.D_trig := by
  have hs_eq := rTrig_eq_sTrig_of_regular pl htick b ps.kt (fun h => by linarith [ps.hkt0 h])
    ps.hkt_str hd i.2
  have hkt_ge : (-1 : ℤ) ≤ ps.kt i := by
    have ha := ps.hkt0 ps.hK_pos
    have hb := ps.hkt_str.monotone (show (⟨0, ps.hK_pos⟩ : Fin ps.K) ≤ i from
      Fin.le_def.2 (Nat.zero_le i.1))
    omega
  have hbc : 1 ≤ blockCountAtM f d (pl.gridTime b (ps.kt i) d - pl.D_trig) := by
    have := (sTrig_gt_b_of_ge_neg_one pl htick (b := b) hd hkt_ge).1; omega
  have hpred := blockCountAtM_pred_bounds hd hbc
  rw [Draw.captureAtM_eq hd, hs_eq]; unfold WifiArqPlan.sTrig blkHi1
  exact ⟨by linarith [hpred.2], hpred.1⟩

/-- Every regular draw satisfies `p0GapLo ≤ p0EffWinA s₂ - p0EffWinB s₁ ≤ p0GapHi`. -/
theorem p0Gap_bounds_of_regular {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) (htick : 0 < p.tick) (hcd : 0 < p.retxCooldown)
    (b : ℕ) (r : Fin 9) {s₁ s₂ : P0Slot ps.K} (hlt : P0Slot.lt s₁ s₂) {d : Draw H R}
    (hd : d.Regular f) :
    p0GapLo ps r s₁ s₂ ≤ p0EffWinA ps b r s₂ d - p0EffWinB ps b r s₁ d
    ∧ p0EffWinA ps b r s₂ d - p0EffWinB ps b r s₁ d ≤ p0GapHi ps r s₁ s₂ := by
  have hks_str := ps_ks_strictMono ps htick hcd
  have hkt_nn : ∀ i : Fin ps.K, (0 : ℤ) ≤ ps.kt i := fun i =>
    (ps.hkt0 ps.hK_pos).trans (ps.hkt_str.monotone (Fin.le_def.2 (Nat.zero_le i.1)))
  have hks_nn : ∀ i : Fin ps.K, (0 : ℤ) ≤ ps.ks i := fun i =>
    (hkt_nn i).trans (ps.hkt_le_ks i)
  have hcb := capB_grid_bounds pl htick b hd
  unfold p0GapLo p0GapHi p0EffWinB p0EffWinA p0WinW
  by_cases h1 : r.1 ≤ 4
  · simp only [h1, ↓reduceIte]
    unfold p0WinA; simp only [h1, ↓reduceIte]
    cases s₁ <;> cases s₂ <;> simp only [P0Slot.lt] at hlt
    · rename_i i
      have htr := trig_cap_bounds ps htick b i hd
      have h1' := (pl.gridTime_diff_bounds htick hd b (k₁ := -1) (k₂ := ps.kt i)
        (by have := hkt_nn i; omega)).1
      have h2' := (pl.gridTime_diff_bounds htick hd b (k₁ := -2) (k₂ := ps.kt i)
        (by have := hkt_nn i; omega)).2
      have hc1 : ((ps.kt i - (-1 : ℤ) : ℤ) : ℝ) = ((ps.kt i + 1 : ℤ) : ℝ) := by push_cast; ring
      have hc2 : ((ps.kt i - (-2 : ℤ) : ℤ) : ℝ) = ((ps.kt i + 2 : ℤ) : ℝ) := by push_cast; ring
      rw [hc1] at h1'; rw [hc2] at h2'
      constructor <;> linarith [hcb.1, hcb.2, htr.1, htr.2, h1', h2']
    · rename_i i
      have h1' := (pl.gridTime_diff_bounds htick hd b (k₁ := -1) (k₂ := ps.ks i)
        (by have := hks_nn i; omega)).1
      have h2' := (pl.gridTime_diff_bounds htick hd b (k₁ := -2) (k₂ := ps.ks i)
        (by have := hks_nn i; omega)).2
      have hc1 : ((ps.ks i - (-1 : ℤ) : ℤ) : ℝ) = ((ps.ks i + 1 : ℤ) : ℝ) := by push_cast; ring
      have hc2 : ((ps.ks i - (-2 : ℤ) : ℤ) : ℝ) = ((ps.ks i + 2 : ℤ) : ℝ) := by push_cast; ring
      rw [hc1] at h1'; rw [hc2] at h2'
      constructor <;> linarith [hcb.1, hcb.2, h1', h2']
    · rename_i i₁ i₂
      have ht1 := trig_cap_bounds ps htick b i₁ hd
      have ht2 := trig_cap_bounds ps htick b i₂ hd
      have hg := pl.gridTime_diff_bounds htick hd b (ps.hkt_str hlt).le
      constructor <;> linarith [ht1.1, ht1.2, ht2.1, ht2.2, hg.1, hg.2]
    · rename_i i₁ i₂
      have ht1 := trig_cap_bounds ps htick b i₁ hd
      have hg := pl.gridTime_diff_bounds htick hd b ((ps.hkt_str hlt).le.trans (ps.hkt_le_ks i₂))
      constructor <;> linarith [ht1.1, ht1.2, hg.1, hg.2]
    · rename_i i₁ i₂
      have hg := pl.gridTime_diff_bounds htick hd b (hks_str hlt).le
      constructor <;> linarith [hg.1, hg.2]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : r.1 = 5
    · simp only [h2, ↓reduceIte]
      cases s₁ <;> cases s₂ <;> simp only [P0Slot.lt] at hlt
      · rename_i i
        have hg := pl.gridTime_diff_bounds htick hd b (k₁ := -1) (k₂ := ps.kt i)
          (by have := hkt_nn i; omega)
        have hc : ((ps.kt i - (-1 : ℤ) : ℤ) : ℝ) = ((ps.kt i + 1 : ℤ) : ℝ) := by push_cast; ring
        rw [hc] at hg; constructor <;> linarith [hg.1, hg.2]
      · rename_i i
        have hg := pl.gridTime_diff_bounds htick hd b (k₁ := -1) (k₂ := ps.ks i)
          (by have := hks_nn i; omega)
        have hc : ((ps.ks i - (-1 : ℤ) : ℤ) : ℝ) = ((ps.ks i + 1 : ℤ) : ℝ) := by push_cast; ring
        rw [hc] at hg; constructor <;> linarith [hg.1, hg.2]
      · rename_i i₁ i₂
        have hg := pl.gridTime_diff_bounds htick hd b (ps.hkt_str hlt).le
        constructor <;> linarith [hg.1, hg.2]
      · rename_i i₁ i₂
        have hg := pl.gridTime_diff_bounds htick hd b ((ps.hkt_str hlt).le.trans (ps.hkt_le_ks i₂))
        constructor <;> linarith [hg.1, hg.2]
      · rename_i i₁ i₂
        have hg := pl.gridTime_diff_bounds htick hd b (hks_str hlt).le
        constructor <;> linarith [hg.1, hg.2]
    · simp only [h2, ↓reduceIte]
      cases s₁ <;> cases s₂ <;> simp only [P0Slot.lt] at hlt
      · rename_i i
        have hg := pl.gridTime_diff_bounds htick hd b (k₁ := -1) (k₂ := ps.kt i)
          (by have := hkt_nn i; omega)
        have hc : ((ps.kt i - (-1 : ℤ) : ℤ) : ℝ) = ((ps.kt i + 1 : ℤ) : ℝ) := by push_cast; ring
        rw [hc] at hg; constructor <;> linarith [hg.1, hg.2]
      · rename_i i
        have hg := pl.gridTime_diff_bounds htick hd b (k₁ := -1) (k₂ := ps.ks i)
          (by have := hks_nn i; omega)
        have hc : ((ps.ks i - (-1 : ℤ) : ℤ) : ℝ) = ((ps.ks i + 1 : ℤ) : ℝ) := by push_cast; ring
        rw [hc] at hg; constructor <;> linarith [hg.1, hg.2]
      · rename_i i₁ i₂
        have hg := pl.gridTime_diff_bounds htick hd b (ps.hkt_str hlt).le
        constructor <;> linarith [hg.1, hg.2]
      · rename_i i₁ i₂
        have hg := pl.gridTime_diff_bounds htick hd b ((ps.hkt_str hlt).le.trans (ps.hkt_le_ks i₂))
        constructor <;> linarith [hg.1, hg.2]
      · rename_i i₁ i₂
        have hg := pl.gridTime_diff_bounds htick hd b (hks_str hlt).le
        constructor <;> linarith [hg.1, hg.2]

/-- Regular-draw bounds for `t_f - b(s)` when `br = 2` (`r = 3` `cs`) and `s ∈ {.b0, .trig i}`
(`i < jstar`). -/
theorem p0GapToTf_bounds_of_regular [DecidableEq H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L}
    {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j} (ps : Piece0Spec pl cp sp)
    (htick : 0 < p.tick) (hj : j ≠ m.sender) (b : ℕ) (jstar : Fin ps.K) (br : Fin 3)
    (hbr : br.1 = 2) (s : P0Slot ps.K)
    (hs : match s with | .b0 => True | .trig i => i < jstar | .arq _ => False)
    {d : Draw H R} (hd : d.Regular f) (hsh : d.Shaped f) :
    0 ≤ p0GapToTfLo ps jstar br s
    ∧ p0GapToTfLo ps jstar br s
        ≤ p0RevTf ps b jstar br d - p0EffWinB ps b (p0RevGroup br) s d
    ∧ p0RevTf ps b jstar br d - p0EffWinB ps b (p0RevGroup br) s d
        ≤ p0GapToTfHi ps jstar br s := by
  have hr3 : p0RevGroup br = ⟨3, by omega⟩ := by
    fin_cases br <;> simp at hbr; rfl
  have hsp_eq : splitPart d j m.sender = d.split j m.sender := splitPart_eq_split hsh hj
  have hcr_nn : 0 ≤ d.split j m.sender * f.roundTrip j m.sender :=
    mul_nonneg (hd.split_mem j m.sender).1.le (f.roundTrip_pos j m.sender).le
  have hcr_le : d.split j m.sender * f.roundTrip j m.sender ≤ f.roundTrip j m.sender := by
    nlinarith [(hd.split_mem j m.sender).2, (f.roundTrip_pos j m.sender).le]
  have hkt_nn : (0 : ℤ) ≤ ps.kt jstar :=
    (ps.hkt0 ps.hK_pos).trans (ps.hkt_str.monotone (Fin.le_def.2 (Nat.zero_le jstar.1)))
  rw [hr3]
  unfold p0GapToTfLo p0GapToTfHi p0RevTf p0EffWinB p0EffWinA p0WinA p0WinW
  simp only [hbr, ↓reduceIte, hsp_eq, show (3 : ℕ) ≤ 4 by omega]
  cases s with
  | b0 =>
    have hcb := capB_grid_bounds pl htick b hd
    have h1 := (pl.gridTime_diff_bounds htick hd b (k₁ := -1) (k₂ := ps.kt jstar - 1)
      (by omega)).1
    have h2 := (pl.gridTime_diff_bounds htick hd b (k₁ := -2) (k₂ := ps.kt jstar - 1)
      (by omega)).2
    have hc1 : ((ps.kt jstar - 1 - (-1 : ℤ) : ℤ) : ℝ) = (ps.kt jstar : ℝ) := by push_cast; ring
    have hc2 : ((ps.kt jstar - 1 - (-2 : ℤ) : ℤ) : ℝ) = ((ps.kt jstar + 1 : ℤ) : ℝ) := by
      push_cast; ring
    rw [hc1] at h1; rw [hc2] at h2
    refine ⟨ps.hgap_tf_b0_cs jstar, by linarith [hcb.1, h1, hcr_nn],
      by linarith [hcb.2, h2, hcr_le]⟩
  | trig i =>
    have hlt : i < jstar := hs
    have htr := trig_cap_bounds ps htick b i hd
    have hkt_lt := ps.hkt_str hlt
    have hg := pl.gridTime_diff_bounds htick hd b (k₁ := ps.kt i) (k₂ := ps.kt jstar - 1)
      (by omega)
    refine ⟨ps.hgap_tf_tr_cs i jstar hlt, by linarith [htr.2, hg.1, hcr_nn],
      by linarith [htr.1, hg.2, hcr_le]⟩
  | arq _ => exact hs.elim

/-- Regular-draw bounds for `a(.arq i) - t_f` when `jstar < i`. -/
theorem p0GapFromTf_bounds_of_regular [DecidableEq H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L}
    {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j} (ps : Piece0Spec pl cp sp)
    (htick : 0 < p.tick) (hj : j ≠ m.sender) (b : ℕ) (jstar i : Fin ps.K) (hlt : jstar < i)
    (br : Fin 3) {d : Draw H R} (hd : d.Regular f) (hsh : d.Shaped f) :
    0 ≤ p0GapFromTfLo ps jstar br (.arq i)
    ∧ p0GapFromTfLo ps jstar br (.arq i)
        ≤ p0EffWinA ps b (p0RevGroup br) (.arq i) d - p0RevTf ps b jstar br d
    ∧ p0EffWinA ps b (p0RevGroup br) (.arq i) d - p0RevTf ps b jstar br d
        ≤ p0GapFromTfHi ps jstar br (.arq i) := by
  have hkt_le : ps.kt jstar - 1 ≤ ps.ks i := by
    have h1 := ps.hkt_str hlt; have h2 := ps.hkt_le_ks i; omega
  have hg := pl.gridTime_diff_bounds htick hd b hkt_le
  have hW_eq : W_cd m p = Real.exp m.clockTolerance * p.retxCooldown + t34 m p := by
    unfold W_cd t34; ring
  fin_cases br
  · unfold p0GapFromTfLo p0GapFromTfHi p0RevGroup p0EffWinA p0RevTf
    simp only [OfNat.zero_ne_ofNat, ↓reduceIte, add_zero,
      show ¬ (7 : ℕ) ≤ 4 by omega, show ¬ (7 : ℕ) = 5 by omega]
    exact ⟨ps.hgap_tf_post_rev jstar i hlt, by linarith [hg.1], by linarith [hg.2]⟩
  · unfold p0GapFromTfLo p0GapFromTfHi p0RevGroup p0EffWinA p0RevTf
    simp only [OfNat.one_ne_ofNat, ↓reduceIte, add_zero,
      show ¬ (8 : ℕ) ≤ 4 by omega, show ¬ (8 : ℕ) = 5 by omega]
    exact ⟨ps.hgap_tf_post_rev jstar i hlt, by linarith [hg.1], by linarith [hg.2]⟩
  · have hsp_eq : splitPart d j m.sender = d.split j m.sender := splitPart_eq_split hsh hj
    have hcr_nn : 0 ≤ d.split j m.sender * f.roundTrip j m.sender :=
      mul_nonneg (hd.split_mem j m.sender).1.le (f.roundTrip_pos j m.sender).le
    have hcr_le : d.split j m.sender * f.roundTrip j m.sender ≤ f.roundTrip j m.sender := by
      nlinarith [(hd.split_mem j m.sender).2, (f.roundTrip_pos j m.sender).le]
    unfold p0GapFromTfLo p0GapFromTfHi p0RevGroup p0EffWinA p0WinA p0RevTf
    simp only [↓reduceIte, hsp_eq, show (3 : ℕ) ≤ 4 by omega]
    refine ⟨by rw [hW_eq]; exact ps.hgap_tf_post_cs jstar i hlt,
      by linarith [hg.1, hcr_le], by linarith [hg.2, hcr_nn]⟩

/-- Per-slot chosen-message drop + large-`pktJitter` upper bound. -/
def p0SlotDropProb {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) : P0Slot ps.K → ℝ
  | .b0 => f.lossProbability m.sender j + sp.pktF_exp.C * Real.exp (-sp.pktF_exp.θ * ps.D_pkt_cp)
  | .trig _ =>
      f.lossProbability m.sender j + sp.pktF_exp.C * Real.exp (-sp.pktF_exp.θ * ps.D_pkt_cp)
  | .arq _ =>
      (f.lossProbability j m.sender + sp.pktR_exp.C * Real.exp (-sp.pktR_exp.θ * ps.D_pkt_cp))
        + (ps.N_retx : ℝ)
          * (f.lossProbability m.sender j
              + sp.pktF_exp.C * Real.exp (-sp.pktF_exp.θ * ps.D_pkt_cp))

theorem p0SlotDropProb_nonneg {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) (s : P0Slot ps.K) : 0 ≤ p0SlotDropProb ps s := by
  have h1 := f.lossProbability_nonneg m.sender j
  have h2 := f.lossProbability_nonneg j m.sender
  have h3 := sp.pktF_exp.hC; have h4 := sp.pktR_exp.hC
  cases s <;> unfold p0SlotDropProb <;> positivity

/-- Optional `BranchB1` extra-event descriptor `(jstar, kstar, br)`. -/
abbrev P0ExtraOpt (K : ℕ) := Option (Fin K × Fin K × Fin 3)

/-- `EpCapMode` for group `r : Fin 9` under branch descriptor `extraOpt`. -/
def p0BranchMode {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) (extraOpt : P0ExtraOpt ps.K) (r : Fin 9) : EpCapMode :=
  match extraOpt with
  | none => .none
  | some (jstar, kstar, br) =>
      if r = p0RevGroup br then
        let (c, α, β) := p0RevParams ps br
        let H := p0HRev ps jstar kstar
        if 0 < c ∧ 0 < H then
          if c ≤ β then .point 0 (α * H / c)
          else
            let e_sc := scaleTwoPhaseEpisodes (p0EpSpec sp r) (c / β) (p0RevTilt ps br)
            .cap 0 (e_sc.longer (fun z => Real.exp (-z)) (α * H / β))
        else .none
      else .none

/-- `preIdx` finset for group `r` under `slots` and `extraOpt` (nonempty only when `br = 2`). -/
def p0BranchPreIdx {K k_act : ℕ} (slots : Fin k_act → P0Slot K) (extraOpt : P0ExtraOpt K)
    (r : Fin 9) : Finset (Fin k_act) :=
  match extraOpt with
  | none => ∅
  | some (jstar, _, br) =>
      if r = p0RevGroup br ∧ br.1 = 2 then
        Finset.univ.filter fun idx =>
          (match slots idx with
          | .b0 => true
          | .trig i => decide (i < jstar)
          | .arq _ => false) = true
      else ∅

/-- `postIdx` finset for group `r` under `slots` and `extraOpt`. -/
def p0BranchPostIdx {K k_act : ℕ} (slots : Fin k_act → P0Slot K) (extraOpt : P0ExtraOpt K)
    (r : Fin 9) : Finset (Fin k_act) :=
  match extraOpt with
  | none => ∅
  | some (jstar, _, br) =>
      if r = p0RevGroup br then
        Finset.univ.filter fun idx =>
          (match slots idx with
          | .arq i => decide (jstar < i)
          | _ => false) = true
      else ∅

/-- Single-group renewal DP table for group `r : Fin 9` in a Piece-0 branch `(slots, extraOpt)`. -/
def p0BranchGroupTable {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) {k_act : ℕ} (slots : Fin k_act → P0Slot ps.K)
    (extraOpt : P0ExtraOpt ps.K) (r : Fin 9) : Finset (Fin k_act) → ℝ :=
  epSubsetCapTable (p0EpSpec sp r) ps.M_v ps.N_ab ps.kmax (ps.vs r)
    (Finset.univ.filter fun idx : Fin k_act => p0Allowed r (slots idx) = true) ∅
    (p0BranchPreIdx slots extraOpt r) (p0BranchPostIdx slots extraOpt r)
    (fun idx => p0WinW ps r (slots idx)) (fun _ => 0)
    (fun i₁ i₂ => p0GapLo ps r (slots i₁) (slots i₂))
    (fun i₁ i₂ => p0GapHi ps r (slots i₁) (slots i₂))
    (match extraOpt with
      | none => fun _ => 0
      | some (jstar, _, br) => fun idx => p0GapToTfLo ps jstar br (slots idx))
    (match extraOpt with
      | none => fun _ => 0
      | some (jstar, _, br) => fun idx => p0GapToTfHi ps jstar br (slots idx))
    (match extraOpt with
      | none => fun _ => 0
      | some (jstar, _, br) => fun idx => p0GapFromTfLo ps jstar br (slots idx))
    (match extraOpt with
      | none => fun _ => 0
      | some (jstar, _, br) => fun idx => p0GapFromTfHi ps jstar br (slots idx))
    (p0BranchMode ps extraOpt r)

/-- 9-group episode subset-convolution bound for a Piece-0 branch `(slots, extraOpt)`. -/
def p0BranchEpBound {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) {k_act : ℕ} (slots : Fin k_act → P0Slot ps.K)
    (extraOpt : P0ExtraOpt ps.K) : Finset (Fin k_act) → ℝ :=
  subsetConvFin (p0BranchGroupTable ps slots extraOpt)

/-- Full branch probability bound (9-group episode DP convolved with chosen-message drop/pkt). -/
def p0BranchProb {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) {k_act : ℕ} (slots : Fin k_act → P0Slot ps.K)
    (extraOpt : P0ExtraOpt ps.K) : ℝ :=
  subsetConv (p0BranchEpBound ps slots extraOpt)
    (fun U => ∏ idx ∈ U, p0SlotDropProb ps (slots idx)) Finset.univ

private theorem p0BranchMode_nonneg {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl}
    {sp : WifiEpSpecs m f j} (ps : Piece0Spec pl cp sp) (extraOpt : P0ExtraOpt ps.K)
    (r : Fin 9) :
    match p0BranchMode ps extraOpt r with | .cap _ pc => 0 ≤ pc | _ => True := by
  unfold p0BranchMode
  cases extraOpt with
  | none => trivial
  | some x =>
    rcases x with ⟨jstar, kstar, br⟩
    dsimp only
    split_ifs with hr hc hcb
    · trivial
    · subst hr
      have hlt : (p0RevParams ps br).2.2 < (p0RevParams ps br).1 := not_le.1 hcb
      have hv_sc : (scaleTwoPhaseEpisodes (p0EpSpec sp (p0RevGroup br))
          ((p0RevParams ps br).1 / (p0RevParams ps br).2.2) (p0RevTilt ps br)).Valid := by
        fin_cases br
        · exact ps.hvalid_lpR hlt
        · exact ps.hvalid_ms1 hlt
        · exact ps.hvalid_cs hlt
      exact p0_longer_nonneg hv_sc _
    · trivial
    · trivial

theorem p0BranchGroupTable_nonneg {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) {k_act : ℕ} (slots : Fin k_act → P0Slot ps.K)
    (extraOpt : P0ExtraOpt ps.K) (r : Fin 9) (T : Finset (Fin k_act)) :
    0 ≤ p0BranchGroupTable ps slots extraOpt r T :=
  epSubsetCapTable_nonneg (p0EpSpec_valid sp r) ps.M_v ps.N_ab ps.kmax _ _ _ _ _ _ _ _ _ _ _ _
    (p0BranchMode_nonneg ps extraOpt r) T

theorem p0BranchEpBound_nonneg {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) {k_act : ℕ} (slots : Fin k_act → P0Slot ps.K)
    (extraOpt : P0ExtraOpt ps.K) (S : Finset (Fin k_act)) :
    0 ≤ p0BranchEpBound ps slots extraOpt S :=
  subsetConvFin_nonneg (p0BranchGroupTable_nonneg ps slots extraOpt) S

theorem p0BranchProb_nonneg {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) {k_act : ℕ} (slots : Fin k_act → P0Slot ps.K)
    (extraOpt : P0ExtraOpt ps.K) :
    0 ≤ p0BranchProb ps slots extraOpt := by
  unfold p0BranchProb subsetConv
  exact le_min zero_le_one (Finset.sum_nonneg fun S _ =>
    mul_nonneg (p0BranchEpBound_nonneg ps slots extraOpt S)
      (Finset.prod_nonneg fun idx _ => p0SlotDropProb_nonneg ps (slots idx)))

/-- Explicit measurable `clockSplitParts`-determined regularity set for a Piece-0 branch: all
inter-slot gaps and (if `extraOpt = some (jstar, kstar, br)`) `preIdx` / `postIdx` gaps against
`p0RevTf` lie inside their deterministic envelopes. -/
def GoodP0CS [DecidableEq H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) (b : ℕ) {k_act : ℕ} (slots : Fin k_act → P0Slot ps.K)
    (extraOpt : P0ExtraOpt ps.K) : Set (Draw H R) :=
  {d | (∀ (r : Fin 9) (i₁ i₂ : Fin k_act), i₁ < i₂ →
      p0GapLo ps r (slots i₁) (slots i₂)
        ≤ p0EffWinA ps b r (slots i₂) d - p0EffWinB ps b r (slots i₁) d
      ∧ p0EffWinA ps b r (slots i₂) d - p0EffWinB ps b r (slots i₁) d
        ≤ p0GapHi ps r (slots i₁) (slots i₂))
    ∧ match extraOpt with
      | none => True
      | some (jstar, _, br) =>
          (∀ idx ∈ p0BranchPreIdx slots extraOpt (p0RevGroup br),
            0 ≤ p0GapToTfLo ps jstar br (slots idx)
            ∧ p0GapToTfLo ps jstar br (slots idx)
                ≤ p0RevTf ps b jstar br d - p0EffWinB ps b (p0RevGroup br) (slots idx) d
            ∧ p0RevTf ps b jstar br d - p0EffWinB ps b (p0RevGroup br) (slots idx) d
                ≤ p0GapToTfHi ps jstar br (slots idx))
          ∧ (∀ idx ∈ p0BranchPostIdx slots extraOpt (p0RevGroup br),
            0 ≤ p0GapFromTfLo ps jstar br (slots idx)
            ∧ p0GapFromTfLo ps jstar br (slots idx)
                ≤ p0EffWinA ps b (p0RevGroup br) (slots idx) d - p0RevTf ps b jstar br d
            ∧ p0EffWinA ps b (p0RevGroup br) (slots idx) d - p0RevTf ps b jstar br d
                ≤ p0GapFromTfHi ps jstar br (slots idx))}

theorem measurableSet_goodP0CS [DecidableEq H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L}
    {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j} (ps : Piece0Spec pl cp sp) (b : ℕ)
    {k_act : ℕ} (slots : Fin k_act → P0Slot ps.K) (extraOpt : P0ExtraOpt ps.K) :
    MeasurableSet (GoodP0CS ps b slots extraOpt) := by
  have h1 : MeasurableSet {d : Draw H R | ∀ (r : Fin 9) (i₁ i₂ : Fin k_act), i₁ < i₂ →
      p0GapLo ps r (slots i₁) (slots i₂)
        ≤ p0EffWinA ps b r (slots i₂) d - p0EffWinB ps b r (slots i₁) d
      ∧ p0EffWinA ps b r (slots i₂) d - p0EffWinB ps b r (slots i₁) d
        ≤ p0GapHi ps r (slots i₁) (slots i₂)} := by
    have heq : {d : Draw H R | ∀ (r : Fin 9) (i₁ i₂ : Fin k_act), i₁ < i₂ →
          p0GapLo ps r (slots i₁) (slots i₂)
            ≤ p0EffWinA ps b r (slots i₂) d - p0EffWinB ps b r (slots i₁) d
          ∧ p0EffWinA ps b r (slots i₂) d - p0EffWinB ps b r (slots i₁) d
            ≤ p0GapHi ps r (slots i₁) (slots i₂)}
        = ⋂ r : Fin 9, ⋂ i₁ : Fin k_act, ⋂ i₂ : Fin k_act,
            if i₁ < i₂ then
              {d | p0GapLo ps r (slots i₁) (slots i₂)
                  ≤ p0EffWinA ps b r (slots i₂) d - p0EffWinB ps b r (slots i₁) d}
                ∩ {d | p0EffWinA ps b r (slots i₂) d - p0EffWinB ps b r (slots i₁) d
                  ≤ p0GapHi ps r (slots i₁) (slots i₂)}
            else Set.univ := by
      ext d; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      refine forall₃_congr fun r i₁ i₂ => ?_
      by_cases hlt : i₁ < i₂ <;> simp [hlt]
    rw [heq]
    refine MeasurableSet.iInter fun r => MeasurableSet.iInter fun i₁ =>
      MeasurableSet.iInter fun i₂ => ?_
    split_ifs
    · have hsub := (p0EffWinA_measurable ps b r (slots i₂)).sub
        (p0EffWinB_measurable ps b r (slots i₁))
      exact (measurableSet_le measurable_const hsub).inter (measurableSet_le hsub measurable_const)
    · exact MeasurableSet.univ
  have h2 : MeasurableSet {d : Draw H R | match extraOpt with
      | none => True
      | some (jstar, _, br) =>
          (∀ idx ∈ p0BranchPreIdx slots extraOpt (p0RevGroup br),
            0 ≤ p0GapToTfLo ps jstar br (slots idx)
            ∧ p0GapToTfLo ps jstar br (slots idx)
                ≤ p0RevTf ps b jstar br d - p0EffWinB ps b (p0RevGroup br) (slots idx) d
            ∧ p0RevTf ps b jstar br d - p0EffWinB ps b (p0RevGroup br) (slots idx) d
                ≤ p0GapToTfHi ps jstar br (slots idx))
          ∧ (∀ idx ∈ p0BranchPostIdx slots extraOpt (p0RevGroup br),
            0 ≤ p0GapFromTfLo ps jstar br (slots idx)
            ∧ p0GapFromTfLo ps jstar br (slots idx)
                ≤ p0EffWinA ps b (p0RevGroup br) (slots idx) d - p0RevTf ps b jstar br d
            ∧ p0EffWinA ps b (p0RevGroup br) (slots idx) d - p0RevTf ps b jstar br d
                ≤ p0GapFromTfHi ps jstar br (slots idx))} := by
    cases extraOpt with
    | none => exact MeasurableSet.univ
    | some x =>
      rcases x with ⟨jstar, kstar, br⟩
      dsimp only
      change MeasurableSet ({d : Draw H R | ∀ idx ∈ p0BranchPreIdx slots (some (jstar, kstar, br))
            (p0RevGroup br),
            0 ≤ p0GapToTfLo ps jstar br (slots idx)
            ∧ p0GapToTfLo ps jstar br (slots idx)
                ≤ p0RevTf ps b jstar br d - p0EffWinB ps b (p0RevGroup br) (slots idx) d
            ∧ p0RevTf ps b jstar br d - p0EffWinB ps b (p0RevGroup br) (slots idx) d
                ≤ p0GapToTfHi ps jstar br (slots idx)}
        ∩ {d : Draw H R | ∀ idx ∈ p0BranchPostIdx slots (some (jstar, kstar, br))
            (p0RevGroup br),
            0 ≤ p0GapFromTfLo ps jstar br (slots idx)
            ∧ p0GapFromTfLo ps jstar br (slots idx)
                ≤ p0EffWinA ps b (p0RevGroup br) (slots idx) d - p0RevTf ps b jstar br d
            ∧ p0EffWinA ps b (p0RevGroup br) (slots idx) d - p0RevTf ps b jstar br d
                ≤ p0GapFromTfHi ps jstar br (slots idx)})
      refine MeasurableSet.inter ?_ ?_
      · have heq : {d : Draw H R | ∀ idx ∈ p0BranchPreIdx slots (some (jstar, kstar, br))
              (p0RevGroup br),
              0 ≤ p0GapToTfLo ps jstar br (slots idx)
              ∧ p0GapToTfLo ps jstar br (slots idx)
                  ≤ p0RevTf ps b jstar br d - p0EffWinB ps b (p0RevGroup br) (slots idx) d
              ∧ p0RevTf ps b jstar br d - p0EffWinB ps b (p0RevGroup br) (slots idx) d
                  ≤ p0GapToTfHi ps jstar br (slots idx)}
            = ⋂ idx ∈ p0BranchPreIdx slots (some (jstar, kstar, br)) (p0RevGroup br),
                ({d | 0 ≤ p0GapToTfLo ps jstar br (slots idx)}
                  ∩ {d | p0GapToTfLo ps jstar br (slots idx)
                      ≤ p0RevTf ps b jstar br d - p0EffWinB ps b (p0RevGroup br) (slots idx) d}
                  ∩ {d | p0RevTf ps b jstar br d - p0EffWinB ps b (p0RevGroup br) (slots idx) d
                      ≤ p0GapToTfHi ps jstar br (slots idx)}) := by
          ext d; simp [and_assoc]
        rw [heq]
        refine Finset.measurableSet_biInter _ fun idx _ => ?_
        have hsub := (p0RevTf_measurable ps b jstar br).sub
          (p0EffWinB_measurable ps b (p0RevGroup br) (slots idx))
        exact ((MeasurableSet.const _).inter (measurableSet_le measurable_const hsub)).inter
          (measurableSet_le hsub measurable_const)
      · have heq : {d : Draw H R | ∀ idx ∈ p0BranchPostIdx slots (some (jstar, kstar, br))
              (p0RevGroup br),
              0 ≤ p0GapFromTfLo ps jstar br (slots idx)
              ∧ p0GapFromTfLo ps jstar br (slots idx)
                  ≤ p0EffWinA ps b (p0RevGroup br) (slots idx) d - p0RevTf ps b jstar br d
              ∧ p0EffWinA ps b (p0RevGroup br) (slots idx) d - p0RevTf ps b jstar br d
                  ≤ p0GapFromTfHi ps jstar br (slots idx)}
            = ⋂ idx ∈ p0BranchPostIdx slots (some (jstar, kstar, br)) (p0RevGroup br),
                ({d | 0 ≤ p0GapFromTfLo ps jstar br (slots idx)}
                  ∩ {d | p0GapFromTfLo ps jstar br (slots idx)
                      ≤ p0EffWinA ps b (p0RevGroup br) (slots idx) d - p0RevTf ps b jstar br d}
                  ∩ {d | p0EffWinA ps b (p0RevGroup br) (slots idx) d - p0RevTf ps b jstar br d
                      ≤ p0GapFromTfHi ps jstar br (slots idx)}) := by
          ext d; simp [and_assoc]
        rw [heq]
        refine Finset.measurableSet_biInter _ fun idx _ => ?_
        have hsub := (p0EffWinA_measurable ps b (p0RevGroup br) (slots idx)).sub
          (p0RevTf_measurable ps b jstar br)
        exact ((MeasurableSet.const _).inter (measurableSet_le measurable_const hsub)).inter
          (measurableSet_le hsub measurable_const)
  exact h1.inter h2

theorem goodP0CS_keepDraw_clockSplit [DecidableEq H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L}
    {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j} (ps : Piece0Spec pl cp sp) (b : ℕ)
    {k_act : ℕ} (slots : Fin k_act → P0Slot ps.K) (extraOpt : P0ExtraOpt ps.K) (d : Draw H R) :
    keepDraw (clockSplitParts H R) d ∈ GoodP0CS ps b slots extraOpt
      ↔ d ∈ GoodP0CS ps b slots extraOpt := by
  unfold GoodP0CS
  cases extraOpt with
  | none =>
    simp only [Set.mem_ofPred_eq, p0EffWinA_keepDraw_clockSplit, p0EffWinB_keepDraw_clockSplit]
  | some x =>
    rcases x with ⟨jstar, kstar, br⟩
    simp only [Set.mem_ofPred_eq, p0EffWinA_keepDraw_clockSplit, p0EffWinB_keepDraw_clockSplit,
      p0RevTf_keepDraw_clockSplit]

theorem ae_mem_goodP0CS [Countable H] [DecidableEq H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl}
    {sp : WifiEpSpecs m f j} (ps : Piece0Spec pl cp sp) (su : WifiRunSetup m f p j)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) (b : ℕ) {k_act : ℕ} (slots : Fin k_act → P0Slot ps.K)
    (hslots_lt : ∀ i₁ i₂ : Fin k_act, i₁ < i₂ → P0Slot.lt (slots i₁) (slots i₂))
    (extraOpt : P0ExtraOpt ps.K) :
    ∀ᵐ ω ∂P, keepDraw (clockSplitParts H R) (D ω) ∈ GoodP0CS ps b slots extraOpt := by
  filter_upwards [hD.ae_regular] with ω hd
  rw [goodP0CS_keepDraw_clockSplit]
  have hsh := hD.shaped ω
  refine ⟨fun r i₁ i₂ hlt =>
    p0Gap_bounds_of_regular ps su.htick su.hcd_pos b r (hslots_lt i₁ i₂ hlt) hd, ?_⟩
  cases extraOpt with
  | none => trivial
  | some x =>
    rcases x with ⟨jstar, kstar, br⟩
    refine ⟨fun idx hidx => ?_, fun idx hidx => ?_⟩
    · unfold p0BranchPreIdx at hidx; dsimp only at hidx
      by_cases hbr : br.1 = 2
      · rw [ite_eq_left ⟨rfl, hbr⟩] at hidx
        rw [Finset.mem_filter] at hidx
        refine p0GapToTf_bounds_of_regular ps su.htick su.hj b jstar br hbr (slots idx) ?_ hd hsh
        cases hslot : slots idx with
        | b0 => trivial
        | trig i => rw [hslot] at hidx; exact of_decide_eq_true hidx.2
        | arq i => rw [hslot] at hidx; cases hidx.2
      · rw [ite_eq_right (fun h => hbr h.2)] at hidx
        exact absurd hidx (Finset.notMem_empty _)
    · unfold p0BranchPostIdx at hidx; dsimp only at hidx
      rw [ite_eq_left rfl, Finset.mem_filter] at hidx
      cases hslot : slots idx with
      | b0 => rw [hslot] at hidx; cases hidx.2
      | trig i => rw [hslot] at hidx; cases hidx.2
      | arq i =>
        rw [hslot] at hidx
        exact p0GapFromTf_bounds_of_regular ps su.htick su.hj b jstar i
          (of_decide_eq_true hidx.2) br hd hsh

private theorem epSubsetCapTable_point_irrel {e : TwoPhaseEpisodes} {M N_ab kmax : ℕ}
    {vs : ℕ → ℝ} {k : ℕ} (allowed always preIdx postIdx : Finset (Fin k))
    (w_max h : Fin k → ℝ) (g_lo g_hi : Fin k → Fin k → ℝ)
    (g_lo_to_tf g_hi_to_tf g_lo_from_tf g_hi_from_tf : Fin k → ℝ)
    (t₁ t₂ h_f : ℝ) (S : Finset (Fin k)) :
    epSubsetCapTable e M N_ab kmax vs allowed always preIdx postIdx w_max h g_lo g_hi
      g_lo_to_tf g_hi_to_tf g_lo_from_tf g_hi_from_tf (.point t₁ h_f) S
    = epSubsetCapTable e M N_ab kmax vs allowed always preIdx postIdx w_max h g_lo g_hi
      g_lo_to_tf g_hi_to_tf g_lo_from_tf g_hi_from_tf (.point t₂ h_f) S := rfl

private theorem epSubsetCapTable_cap_irrel {e : TwoPhaseEpisodes} {M N_ab kmax : ℕ}
    {vs : ℕ → ℝ} {k : ℕ} (allowed always preIdx postIdx : Finset (Fin k))
    (w_max h : Fin k → ℝ) (g_lo g_hi : Fin k → Fin k → ℝ)
    (g_lo_to_tf g_hi_to_tf g_lo_from_tf g_hi_from_tf : Fin k → ℝ)
    (t₁ t₂ p_cap : ℝ) (S : Finset (Fin k)) :
    epSubsetCapTable e M N_ab kmax vs allowed always preIdx postIdx w_max h g_lo g_hi
      g_lo_to_tf g_hi_to_tf g_lo_from_tf g_hi_from_tf (.cap t₁ p_cap) S
    = epSubsetCapTable e M N_ab kmax vs allowed always preIdx postIdx w_max h g_lo g_hi
      g_lo_to_tf g_hi_to_tf g_lo_from_tf g_hi_from_tf (.cap t₂ p_cap) S := rfl

private def p0GroupExtra [DecidableEq H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl}
    {sp : WifiEpSpecs m f j} (ps : Piece0Spec pl cp sp) (b : ℕ) (extraOpt : P0ExtraOpt ps.K)
    (r : Fin 9) (d_cs : Draw H R) : Set ((Time → ℝ) × (Time → ℝ)) :=
  match extraOpt with
  | none => Set.univ
  | some (jstar, kstar, br) =>
      if r = p0RevGroup br then
        let (c, α, β) := p0RevParams ps br
        let H := p0HRev ps jstar kstar
        if 0 < c ∧ 0 < H then
          if c ≤ β then {y | α * H / c < backlogM y.1 (p0RevTf ps b jstar br d_cs)}
          else {y | α * H / β < backlogM (fun u => (c / β) * y.1 u) (p0RevTf ps b jstar br d_cs)}
        else ∅
      else Set.univ

private theorem measurableSet_p0GroupExtra [DecidableEq H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L}
    {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j} (ps : Piece0Spec pl cp sp) (b : ℕ)
    (extraOpt : P0ExtraOpt ps.K) (r : Fin 9) :
    MeasurableSet {q : Draw H R × ((Time → ℝ) × (Time → ℝ)) |
      q.2 ∈ p0GroupExtra ps b extraOpt r q.1} := by
  unfold p0GroupExtra
  cases extraOpt with
  | none => exact MeasurableSet.univ
  | some x =>
    rcases x with ⟨jstar, kstar, br⟩
    dsimp only; split_ifs
    · exact measurableSet_Ioi.preimage (measurable_backlogM_comp
        (measurable_fst.comp measurable_snd)
        ((p0RevTf_measurable ps b jstar br).comp measurable_fst))
    · refine measurableSet_Ioi.preimage (measurable_backlogM_comp ?_
        ((p0RevTf_measurable ps b jstar br).comp measurable_fst))
      exact measurable_pi_iff.2 fun u =>
        measurable_const.mul ((measurable_pi_apply u).comp (measurable_fst.comp measurable_snd))
    · exact MeasurableSet.empty
    · exact MeasurableSet.univ

private def p0GroupEv {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) (b : ℕ) {k_act : ℕ} (slots : Fin k_act → P0Slot ps.K)
    (r : Fin 9) (idx : Fin k_act) (d_cs : Draw H R) : Set ((Time → ℝ) × (Time → ℝ)) :=
  if p0Allowed r (slots idx) = true then
    {y | epIntervalHit (p0EffWinA ps b r (slots idx) d_cs)
      (p0EffWinB ps b r (slots idx) d_cs) 0 y.1}
  else ∅

private theorem measurableSet_p0GroupEv {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl}
    {sp : WifiEpSpecs m f j} (ps : Piece0Spec pl cp sp) (b : ℕ) {k_act : ℕ}
    (slots : Fin k_act → P0Slot ps.K) (r : Fin 9) (idx : Fin k_act) :
    MeasurableSet {q : Draw H R × ((Time → ℝ) × (Time → ℝ)) |
      q.2 ∈ p0GroupEv ps b slots r idx q.1} := by
  unfold p0GroupEv; split_ifs
  · exact measurableSet_epIntervalHit
      ((p0EffWinA_measurable ps b r (slots idx)).comp measurable_fst)
      ((p0EffWinB_measurable ps b r (slots idx)).comp measurable_fst)
      measurable_const (measurable_fst.comp measurable_snd)
  · exact MeasurableSet.empty

private def p0GroupExtra1 [DecidableEq H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl}
    {sp : WifiEpSpecs m f j} (ps : Piece0Spec pl cp sp) (b : ℕ) (extraOpt : P0ExtraOpt ps.K)
    (r : Fin 9) (d_cs : Draw H R) : Set (Time → ℝ) :=
  match extraOpt with
  | none => Set.univ
  | some (jstar, kstar, br) =>
      if r = p0RevGroup br then
        let (c, α, β) := p0RevParams ps br
        let H := p0HRev ps jstar kstar
        if 0 < c ∧ 0 < H then
          if c ≤ β then {x | α * H / c < backlogM x (p0RevTf ps b jstar br d_cs)}
          else {x | α * H / β < backlogM (fun u => (c / β) * x u) (p0RevTf ps b jstar br d_cs)}
        else ∅
      else Set.univ

private theorem measurableSet_p0GroupExtra1 [DecidableEq H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L}
    {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j} (ps : Piece0Spec pl cp sp) (b : ℕ)
    (extraOpt : P0ExtraOpt ps.K) (r : Fin 9) (d_cs : Draw H R) :
    MeasurableSet (p0GroupExtra1 ps b extraOpt r d_cs) := by
  unfold p0GroupExtra1
  cases extraOpt with
  | none => exact MeasurableSet.univ
  | some x =>
    rcases x with ⟨jstar, kstar, br⟩
    dsimp only; split_ifs
    · exact measurableSet_Ioi.preimage (measurable_backlogM_comp measurable_id measurable_const)
    · refine measurableSet_Ioi.preimage (measurable_backlogM_comp ?_ measurable_const)
      exact measurable_pi_iff.2 fun u => measurable_const.mul (measurable_pi_apply u)
    · exact MeasurableSet.empty
    · exact MeasurableSet.univ

/-- Helper: per-group soundness at fixed `d_cs ∈ GoodP0CS` via `epSubsetCapTable_sound_ae`. -/
private theorem measure_p0_group_slice_le [Countable H] [DecidableEq H]
    {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) (su : WifiRunSetup m f p j)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) (b : ℕ) {k_act : ℕ} (slots : Fin k_act → P0Slot ps.K)
    (hslots_lt : ∀ i₁ i₂ : Fin k_act, i₁ < i₂ → P0Slot.lt (slots i₁) (slots i₂))
    (extraOpt : P0ExtraOpt ps.K) {d_cs : Draw H R} (hd_cs : d_cs ∈ GoodP0CS ps b slots extraOpt)
    (r : Fin 9) (T : Finset (Fin k_act)) :
    P {ω | wifiGroupPaths m j (D ω) r ∈ p0GroupExtra ps b extraOpt r d_cs
        ∧ ∀ idx ∈ T, wifiGroupPaths m j (D ω) r ∈ p0GroupEv ps b slots r idx d_cs}
      ≤ ENNReal.ofReal (p0BranchGroupTable ps slots extraOpt r T) := by
  have hEx_set_eq : ∀ y : (Time → ℝ) × (Time → ℝ),
      y ∈ p0GroupExtra ps b extraOpt r d_cs ↔ y.1 ∈ p0GroupExtra1 ps b extraOpt r d_cs := by
    intro y; unfold p0GroupExtra p0GroupExtra1
    cases extraOpt with
    | none => exact Iff.rfl
    | some x => rcases x with ⟨jstar, kstar, br⟩; dsimp only; split_ifs <;> rfl
  have hEx_set_m : MeasurableSet (p0GroupExtra1 ps b extraOpt r d_cs) :=
    measurableSet_p0GroupExtra1 ps b extraOpt r d_cs
  have hsub_T : {ω | wifiGroupPaths m j (D ω) r ∈ p0GroupExtra ps b extraOpt r d_cs
        ∧ ∀ idx ∈ T, wifiGroupPaths m j (D ω) r ∈ p0GroupEv ps b slots r idx d_cs}
      ⊆ {ω | (wifiGroupPaths m j (D ω) r).1 ∈ p0GroupExtra1 ps b extraOpt r d_cs
          ∧ ∀ idx ∈ T, idx ∈ Finset.univ.filter (fun idx => p0Allowed r (slots idx) = true)
            ∧ (idx ∈ (∅ : Finset (Fin k_act))
                ∨ epIntervalHit (p0EffWinA ps b r (slots idx) d_cs)
                    (p0EffWinB ps b r (slots idx) d_cs) 0 (wifiGroupPaths m j (D ω) r).1)} := by
    rintro ω ⟨hE, hT⟩
    refine ⟨(hEx_set_eq _).1 hE, fun idx hidx => ?_⟩
    have h1 := hT idx hidx; unfold p0GroupEv at h1
    by_cases hal : p0Allowed r (slots idx) = true
    · rw [ite_eq_left hal] at h1
      exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hal⟩, Or.inr h1⟩
    · rw [ite_eq_right hal] at h1; exact h1.elim
  refine (measure_mono hsub_T).trans ?_
  by_cases hEx_emp : p0GroupExtra1 ps b extraOpt r d_cs = ∅
  · have hzero : {ω | (wifiGroupPaths m j (D ω) r).1 ∈ p0GroupExtra1 ps b extraOpt r d_cs
        ∧ ∀ idx ∈ T, idx ∈ Finset.univ.filter (fun idx => p0Allowed r (slots idx) = true)
          ∧ (idx ∈ (∅ : Finset (Fin k_act))
              ∨ epIntervalHit (p0EffWinA ps b r (slots idx) d_cs)
                  (p0EffWinB ps b r (slots idx) d_cs) 0 (wifiGroupPaths m j (D ω) r).1)} = ∅ := by
      ext ω; simp [hEx_emp]
    rw [hzero, measure_empty]; exact bot_le
  have hX_ep := p0EpProcess hD sp r
  have hX_ae : AEMeasurable (fun ω => (wifiGroupPaths m j (D ω) r).1) P :=
    (measurable_fst.comp (measurable_wifiGroupPaths_at m j r)).comp_aemeasurable hD.aemeasurable
  have hab : ∀ idx : Fin k_act,
      p0EffWinA ps b r (slots idx) d_cs ≤ p0EffWinB ps b r (slots idx) d_cs := fun idx => by
    unfold p0EffWinB; linarith [p0WinW_nonneg ps su.htick su.hcd_pos.le r (slots idx)]
  have hw_eq : ∀ idx : Fin k_act,
      p0EffWinB ps b r (slots idx) d_cs - p0EffWinA ps b r (slots idx) d_cs
        = p0WinW ps r (slots idx) := fun idx => by unfold p0EffWinB; ring
  have hg_lo : ∀ i₁ i₂ : Fin k_act, i₁ < i₂ →
      p0GapLo ps r (slots i₁) (slots i₂)
        ≤ p0EffWinA ps b r (slots i₂) d_cs - p0EffWinB ps b r (slots i₁) d_cs :=
    fun i₁ i₂ hlt => (hd_cs.1 r i₁ i₂ hlt).1
  have hg_hi : ∀ i₁ i₂ : Fin k_act, i₁ < i₂ →
      p0EffWinA ps b r (slots i₂) d_cs - p0EffWinB ps b r (slots i₁) d_cs
        ≤ p0GapHi ps r (slots i₁) (slots i₂) :=
    fun i₁ i₂ hlt => (hd_cs.1 r i₁ i₂ hlt).2
  have hg0 : ∀ i₁ i₂ : Fin k_act, i₁ < i₂ → 0 ≤ p0GapLo ps r (slots i₁) (slots i₂) :=
    fun i₁ i₂ hlt => p0GapLo_nonneg ps su.htick su.hcd_pos r (hslots_lt i₁ i₂ hlt)
  unfold p0BranchGroupTable
  cases extraOpt with
  | none =>
    exact epSubsetCapTable_sound_ae (p0EpSpec_valid sp r) hX_ep hX_ae ps.hN_ab (ps.hvs0 r)
      (ps.hvs_mono r) _ ∅ _ _ _ _ _ _ _ _ _ _ _ _ hab hw_eq hg_lo hg_hi hg0
      (fun _ => le_rfl) hEx_set_m trivial T
  | some x =>
    rcases x with ⟨jstar, kstar, br⟩
    by_cases hr_eq : r = p0RevGroup br
    · subst hr_eq
      set c := (p0RevParams ps br).1
      set α := (p0RevParams ps br).2.1
      set β := (p0RevParams ps br).2.2
      set H := p0HRev ps jstar kstar
      have hcH : 0 < c ∧ 0 < H := by
        by_contra hno
        exact hEx_emp (by ext x; simp [p0GroupExtra1, hno, c, H])
      have hα_nn : 0 ≤ α := by fin_cases br <;> [exact ps.hα₁; exact ps.hα₂; exact ps.hα₃]
      have hβ_pos : 0 < β := by
        fin_cases br
        · exact ps.hβ₁
        · exact ps.hβ₂_pos hcH.1
        · exact ps.hβ₃_pos hcH.1
      have hpre_ok : ∀ idx ∈ p0BranchPreIdx slots (some (jstar, kstar, br)) (p0RevGroup br),
          p0EffWinB ps b (p0RevGroup br) (slots idx) d_cs ≤ p0RevTf ps b jstar br d_cs
          ∧ 0 ≤ p0GapToTfLo ps jstar br (slots idx)
          ∧ p0GapToTfLo ps jstar br (slots idx)
              ≤ p0RevTf ps b jstar br d_cs - p0EffWinB ps b (p0RevGroup br) (slots idx) d_cs
          ∧ p0RevTf ps b jstar br d_cs - p0EffWinB ps b (p0RevGroup br) (slots idx) d_cs
              ≤ p0GapToTfHi ps jstar br (slots idx) := fun idx hidx => by
        obtain ⟨h0, h1, h2⟩ := hd_cs.2.1 idx hidx
        exact ⟨by linarith, h0, h1, h2⟩
      have hpost_ok : ∀ idx ∈ p0BranchPostIdx slots (some (jstar, kstar, br)) (p0RevGroup br),
          p0RevTf ps b jstar br d_cs ≤ p0EffWinA ps b (p0RevGroup br) (slots idx) d_cs
          ∧ 0 ≤ p0GapFromTfLo ps jstar br (slots idx)
          ∧ p0GapFromTfLo ps jstar br (slots idx)
              ≤ p0EffWinA ps b (p0RevGroup br) (slots idx) d_cs - p0RevTf ps b jstar br d_cs
          ∧ p0EffWinA ps b (p0RevGroup br) (slots idx) d_cs - p0RevTf ps b jstar br d_cs
              ≤ p0GapFromTfHi ps jstar br (slots idx) := fun idx hidx => by
        obtain ⟨h0, h1, h2⟩ := hd_cs.2.2 idx hidx
        exact ⟨by linarith, h0, h1, h2⟩
      by_cases hcb : c ≤ β
      · have hmode_eq : p0BranchMode ps (some (jstar, kstar, br)) (p0RevGroup br)
            = .point 0 (α * H / c) := by
          unfold p0BranchMode; dsimp only; rw [ite_eq_left rfl, ite_eq_left hcH, ite_eq_left hcb]
        rw [hmode_eq, ← epSubsetCapTable_point_irrel _ _ _ _ _ _ _ _ _ _ _ _
          (p0RevTf ps b jstar br d_cs) 0 (α * H / c) T]
        refine epSubsetCapTable_sound_ae (p0EpSpec_valid sp (p0RevGroup br)) hX_ep hX_ae ps.hN_ab
          (ps.hvs0 _) (ps.hvs_mono _) _ ∅ _ _ _ _ _ _ _ _ _ _ _ _ hab hw_eq hg_lo hg_hi hg0
          (fun _ => le_rfl) hEx_set_m ?_ T
        refine ⟨div_nonneg (mul_nonneg hα_nn hcH.2.le) hcH.1.le, ?_, hpre_ok, hpost_ok⟩
        intro x hx
        unfold p0GroupExtra1 at hx; dsimp only at hx
        rw [ite_eq_left rfl, ite_eq_left hcH, ite_eq_left hcb] at hx
        exact hx
      · have hlt : β < c := not_le.1 hcb
        let e_sc := scaleTwoPhaseEpisodes (p0EpSpec sp (p0RevGroup br)) (c / β) (p0RevTilt ps br)
        let p_cap := e_sc.longer (fun z => Real.exp (-z)) (α * H / β)
        have hv_sc : e_sc.Valid := by
          fin_cases br
          · exact ps.hvalid_lpR hlt
          · exact ps.hvalid_ms1 hlt
          · exact ps.hvalid_cs hlt
        have hmode_eq : p0BranchMode ps (some (jstar, kstar, br)) (p0RevGroup br)
            = .cap 0 p_cap := by
          unfold p0BranchMode; dsimp only; rw [ite_eq_left rfl, ite_eq_left hcH, ite_eq_right hcb]
        rw [hmode_eq, ← epSubsetCapTable_cap_irrel _ _ _ _ _ _ _ _ _ _ _ _
          (p0RevTf ps b jstar br d_cs) 0 p_cap T]
        refine epSubsetCapTable_sound_ae (p0EpSpec_valid sp (p0RevGroup br)) hX_ep hX_ae ps.hN_ab
          (ps.hvs0 _) (ps.hvs_mono _) _ ∅ _ _ _ _ _ _ _ _ _ _ _ _ hab hw_eq hg_lo hg_hi hg0
          (fun _ => le_rfl) hEx_set_m ?_ T
        have hEx_eq : p0GroupExtra1 ps b (some (jstar, kstar, br)) (p0RevGroup br) d_cs
            = {x : Time → ℝ |
              α * H / β < backlogM (fun u => (c / β) * x u) (p0RevTf ps b jstar br d_cs)} := by
          ext x; simp [p0GroupExtra1, hcH, hcb, c, α, β, H]
        have hPex : P {ω | (wifiGroupPaths m j (D ω) (p0RevGroup br)).1
              ∈ p0GroupExtra1 ps b (some (jstar, kstar, br)) (p0RevGroup br) d_cs}
            ≤ ENNReal.ofReal p_cap := by
          rw [hEx_eq]
          have hep_sc := episodeProcess_scale (p0EpSpec_valid sp (p0RevGroup br)) hX_ep
            (div_pos hcH.1 hβ_pos) (p0RevTilt ps br)
          exact hv_sc.measure_gt_le (fun _ _ => le_rfl) hep_sc (p0RevTf ps b jstar br d_cs)
            (div_nonneg (mul_nonneg hα_nn hcH.2.le) hβ_pos.le)
        have hpast : PastEvent (Subtype.val : EpPathType → Time → ℝ) (p0RevTf ps b jstar br d_cs)
            (Subtype.val ⁻¹'
              p0GroupExtra1 ps b (some (jstar, kstar, br)) (p0RevGroup br) d_cs) := by
          rw [hEx_eq]
          exact PastEvent.backlogM_scale_gt (fun x : EpPathType => x.2.2.2) (c / β)
            (p0RevTf ps b jstar br d_cs) (α * H / β)
        exact ⟨p0_longer_nonneg hv_sc _, hPex, hpast, hpre_ok, hpost_ok⟩
    · have hmode_none : p0BranchMode ps (some (jstar, kstar, br)) r = .none := by
        unfold p0BranchMode; dsimp only; rw [ite_eq_right hr_eq]
      rw [hmode_none]
      exact epSubsetCapTable_sound_ae (p0EpSpec_valid sp r) hX_ep hX_ae ps.hN_ab (ps.hvs0 r)
        (ps.hvs_mono r) _ ∅ _ _ _ _ _ _ _ _ _ _ _ _ hab hw_eq hg_lo hg_hi hg0
        (fun _ => le_rfl) hEx_set_m trivial T

/-- Helper: 9-group `clockSplitParts`-conditioned episode bound on a fixed subset `S` of slots. -/
private theorem measure_p0_branch_ep_le [Fintype H] [DecidableEq H]
    {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) (su : WifiRunSetup m f p j)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) (b : ℕ) {k_act : ℕ} (slots : Fin k_act → P0Slot ps.K)
    (hslots_lt : ∀ i₁ i₂ : Fin k_act, i₁ < i₂ → P0Slot.lt (slots i₁) (slots i₂))
    (extraOpt : P0ExtraOpt ps.K) (S : Finset (Fin k_act)) :
    P {ω | (keepDraw (clockSplitParts H R) (D ω) ∈ GoodP0CS ps b slots extraOpt
          ∧ D ω ∈ match extraOpt with
              | none => (Set.univ : Set (Draw H R))
              | some (jstar, kstar, br) => p0ExtraEvent ps b jstar kstar br)
        ∧ ∀ idx ∈ S, D ω ∈ p0EpFail ps b (slots idx)}
      ≤ ENNReal.ofReal (p0BranchEpBound ps slots extraOpt S) := by
  have hsub_cs : {ω | (keepDraw (clockSplitParts H R) (D ω) ∈ GoodP0CS ps b slots extraOpt
          ∧ D ω ∈ match extraOpt with
              | none => (Set.univ : Set (Draw H R))
              | some (jstar, kstar, br) => p0ExtraEvent ps b jstar kstar br)
        ∧ ∀ idx ∈ S, D ω ∈ p0EpFail ps b (slots idx)}
      ⊆ {ω | keepDraw (clockSplitParts H R) (D ω) ∈ GoodP0CS ps b slots extraOpt
          ∧ (∀ r : Fin 9, wifiGroupPaths m j (D ω) r
              ∈ p0GroupExtra ps b extraOpt r (keepDraw (clockSplitParts H R) (D ω)))
          ∧ ∀ idx ∈ S, ∃ r : Fin 9, wifiGroupPaths m j (D ω) r
              ∈ p0GroupEv ps b slots r idx (keepDraw (clockSplitParts H R) (D ω))} := by
    rintro ω ⟨⟨hcs, hex⟩, hfail⟩
    refine ⟨hcs, fun r => ?_, fun idx hidx => ?_⟩
    · unfold p0GroupExtra
      cases extraOpt with
      | none => trivial
      | some x =>
        rcases x with ⟨jstar, kstar, br⟩
        dsimp only at hex ⊢; split_ifs with hr hc hcb
        · subst hr; unfold p0ExtraEvent at hex; dsimp only at hex
          rw [ite_eq_left hc, ite_eq_left hcb] at hex
          simpa only [Set.mem_ofPred_eq, p0RevTf_keepDraw_clockSplit] using hex
        · subst hr; unfold p0ExtraEvent at hex; dsimp only at hex
          rw [ite_eq_left hc, ite_eq_right hcb] at hex
          simpa only [Set.mem_ofPred_eq, p0RevTf_keepDraw_clockSplit] using hex
        · subst hr; unfold p0ExtraEvent at hex; dsimp only at hex
          rw [ite_eq_right hc] at hex; exact hex
        · trivial
    · obtain ⟨r, hal, hhit⟩ := hfail idx hidx
      refine ⟨r, ?_⟩
      unfold p0GroupEv; rw [ite_eq_left hal]
      simp only [Set.mem_ofPred_eq, p0EffWinA_keepDraw_clockSplit, p0EffWinB_keepDraw_clockSplit,
        p0EffWinA_eq_of_allowed ps b r (slots idx) (D ω) hal,
        p0EffWinB_eq_of_allowed ps b r (slots idx) (D ω) hal]
      exact hhit
  refine (measure_mono hsub_cs).trans ?_
  exact measure_clockSplit_subsetConv_le hD su.hj (measurableSet_goodP0CS ps b slots extraOpt)
    (measurableSet_p0GroupExtra ps b extraOpt) (measurableSet_p0GroupEv ps b slots)
    (p0BranchGroupTable_nonneg ps slots extraOpt)
    (fun d_cs hd_cs r T => measure_p0_group_slice_le ps su hD b slots hslots_lt extraOpt
      hd_cs r T) S

/-- **Unified probabilistic branch engine (`measure_p0_branch_le`):**
bounds the joint probability of ANY strictly-increasing Piece-0 slot sequence `slots` with
optional `BranchB1` reverse-backlog `extraOpt` by `ENNReal.ofReal (p0BranchProb ps slots extraOpt)`.
-/
theorem measure_p0_branch_le [Fintype H] [DecidableEq H] [MeasurableSpace H]
    [DiscreteMeasurableSpace H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) (su : WifiRunSetup m f p j)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) (la : ℕ+) (b : ℕ)
    {k_act : ℕ} (slots : Fin k_act → P0Slot ps.K)
    (hslots_lt : ∀ i₁ i₂ : Fin k_act, i₁ < i₂ → P0Slot.lt (slots i₁) (slots i₂))
    (extraOpt : P0ExtraOpt ps.K) :
    P {ω | (match extraOpt with
          | none => True
          | some (jstar, kstar, br) => D ω ∈ p0ExtraEvent ps b jstar kstar br)
        ∧ ∀ idx : Fin k_act, p0SlotFail ps la b (slots idx) (D ω)}
      ≤ ENNReal.ofReal (p0BranchProb ps slots extraOpt) := by
  have _ := hD.prob
  have _ := f.pktJitterLaw_prob m.sender j
  have _ := f.pktJitterLaw_prob j m.sender
  have : Countable (ℕ ×ₗ ℕ) := inferInstanceAs (Countable (ℕ × ℕ))
  let G_good : Set (Draw H R) :=
    {d | keepDraw (clockSplitParts H R) d ∈ GoodP0CS ps b slots extraOpt}
  have hG_good_inv : MaskInvariant G_good := by
    refine ⟨(measurableSet_goodP0CS ps b slots extraOpt).preimage
      (measurable_keepDraw (clockSplitParts H R)), fun c d => ?_⟩
    simp only [G_good, Set.mem_ofPred_eq, keepDraw_clockSplit_maskDraw]
  let G_ex : Set (Draw H R) := match extraOpt with
    | none => Set.univ
    | some (jstar, kstar, br) => p0ExtraEvent ps b jstar kstar br
  have hG_ex_inv : MaskInvariant G_ex := by
    cases extraOpt with
    | none => exact ⟨MeasurableSet.univ, fun _ _ => Iff.rfl⟩
    | some x =>
      rcases x with ⟨jstar, kstar, br⟩; exact p0ExtraEvent_maskInvariant ps b jstar kstar br
  let G_all : Set (Draw H R) := G_good ∩ G_ex
  have hG_all_inv : MaskInvariant G_all :=
    ⟨hG_good_inv.1.inter hG_ex_inv.1, fun c d => and_congr (hG_good_inv.2 c d) (hG_ex_inv.2 c d)⟩
  refine (measure_mono_ae (t := {ω | D ω ∈ G_all ∧ ∀ idx : Fin k_act,
        D ω ∈ p0EpFail ps b (slots idx)
          ∨ ∃ a ∈ p0SlotMsgs (N_retx := ps.N_retx) (slots idx),
              D ω ∈ (p0ChosenMsg ps la b a).sentIn Set.univ (p0BadDraw ps.D_pkt_cp)}) ?_).trans ?_
  · filter_upwards [ae_mem_goodP0CS ps su hD b slots hslots_lt extraOpt] with ω hcs ⟨hex, hfail⟩
    refine ⟨⟨hcs, ?_⟩, hfail⟩
    cases extraOpt with
    | none => exact Set.mem_univ _
    | some x => exact hex
  let p_fwd : ℝ :=
    f.lossProbability m.sender j + sp.pktF_exp.C * Real.exp (-sp.pktF_exp.θ * ps.D_pkt_cp)
  let p_rev : ℝ :=
    f.lossProbability j m.sender + sp.pktR_exp.C * Real.exp (-sp.pktR_exp.θ * ps.D_pkt_cp)
  have hpf_nn : 0 ≤ p_fwd :=
    add_nonneg (f.lossProbability_nonneg m.sender j)
      (mul_nonneg sp.pktF_exp.hC (Real.exp_pos _).le)
  have hpr_nn : 0 ≤ p_rev :=
    add_nonneg (f.lossProbability_nonneg j m.sender)
      (mul_nonneg sp.pktR_exp.hC (Real.exp_pos _).le)
  let pm : P0MsgIdx ps.K ps.N_retx → ℝ≥0∞
    | .b0 => ENNReal.ofReal p_fwd
    | .trig _ => ENNReal.ofReal p_fwd
    | .fb _ => ENNReal.ofReal p_rev
    | .retx _ _ => ENNReal.ofReal p_fwd
  have hpm : ∀ a : P0MsgIdx ps.K ps.N_retx,
      drawLaw f (p0ChosenMsg ps la b a).link (p0BadDraw ps.D_pkt_cp) ≤ pm a := by
    intro a; cases a with
    | b0 => exact drawLaw_p0BadDraw_le m.sender j sp.pktF_exp ps.hD_pkt_cp
    | trig i => exact drawLaw_p0BadDraw_le m.sender j sp.pktF_exp ps.hD_pkt_cp
    | fb i => exact drawLaw_p0BadDraw_le j m.sender sp.pktR_exp ps.hD_pkt_cp
    | retx i sub => exact drawLaw_p0BadDraw_le m.sender j sp.pktF_exp ps.hD_pkt_cp
  have hM_dis : ∀ i₁ i₂ : Fin k_act, i₁ ≠ i₂ →
      Disjoint (p0SlotMsgs (N_retx := ps.N_retx) (slots i₁))
        (p0SlotMsgs (N_retx := ps.N_retx) (slots i₂)) := by
    intro i₁ i₂ hne
    refine p0SlotMsgs_disjoint ?_
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact P0Slot.ne_of_lt (hslots_lt i₁ i₂ hlt)
    · exact (P0Slot.ne_of_lt (hslots_lt i₂ i₁ hlt)).symm
  have hp_sum : ∀ idx : Fin k_act,
      ∑ a ∈ p0SlotMsgs (N_retx := ps.N_retx) (slots idx), pm a
        ≤ ENNReal.ofReal (p0SlotDropProb ps (slots idx)) := by
    intro idx; cases hslot : slots idx with
    | b0 => simp [p0SlotMsgs, pm, p0SlotDropProb, p_fwd]
    | trig i => simp [p0SlotMsgs, pm, p0SlotDropProb, p_fwd]
    | arq i =>
      have hni : P0MsgIdx.fb i ∉ Finset.univ.image (P0MsgIdx.retx i : Fin ps.N_retx → _) := by
        simp
      have hinj : Function.Injective (P0MsgIdx.retx i : Fin ps.N_retx → P0MsgIdx ps.K ps.N_retx) :=
        fun _ _ h => by cases h; rfl
      simp only [p0SlotMsgs, Finset.sum_insert hni, Finset.sum_image (fun _ _ _ _ h => hinj h),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pm, p0SlotDropProb]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_add hpr_nn (mul_nonneg (Nat.cast_nonneg _) hpf_nn)]
  exact measure_maskInvariant_subset_drop_extra_le hD
    (knownAt_sentBefore (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la)
    (fun t => measurable_sentBefore (m := m) (f := f) (la := la)
      (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p) t)
    (fun d => sentBefore_mono d) (p0ChosenMsg ps la b)
    (fun _ _ hne t => p0ChosenMsg_disjoint ps su la b hne t)
    (measurableSet_p0BadDraw ps.D_pkt_cp) hpm hG_all_inv
    (fun idx => p0EpFail_maskInvariant ps b (slots idx)) hM_dis
    (fun idx => p0SlotDropProb_nonneg ps (slots idx)) hp_sum
    (p0BranchEpBound_nonneg ps slots extraOpt)
    (fun S => measure_p0_branch_ep_le ps su hD b slots hslots_lt extraOpt S)

end Piece0BranchEngine

/-! ## Section 3 — Concrete Branches, `piece0Prob` & `streaming_algo_wifi_piece0_uncond_le` -/

section Piece0Main

variable {H : Type} {R : ℕ}

/-- Concrete slot sequence for `BranchA`: `b0` followed by all `K` triggers. -/
def p0BranchASlots {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) : Fin (ps.K + 1) → P0Slot ps.K
  | ⟨0, _⟩ => .b0
  | ⟨n + 1, hn⟩ => .trig ⟨n, by omega⟩

theorem p0BranchASlots_lt {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) {i₁ i₂ : Fin (ps.K + 1)} (hlt : i₁ < i₂) :
    P0Slot.lt (p0BranchASlots ps i₁) (p0BranchASlots ps i₂) := by
  rcases i₁ with ⟨v₁, hv₁⟩; rcases i₂ with ⟨v₂, hv₂⟩
  cases v₁ with
  | zero => cases v₂ with
    | zero => exact absurd hlt (lt_irrefl _)
    | succ n₂ => trivial
  | succ n₁ => cases v₂ with
    | zero => exact absurd hlt (Nat.not_lt_zero _)
    | succ n₂ => exact Fin.mk_lt_mk.2 (by exact Nat.lt_of_succ_lt_succ hlt)

/-- Concrete slot sequence for `BranchB0 jstar`: `b0`, triggers `0..jstar-1`, ARQ `jstar..K-1`. -/
def p0BranchB0Slots {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) (jstar : Fin ps.K) : Fin (ps.K + 1) → P0Slot ps.K
  | ⟨0, _⟩ => .b0
  | ⟨n + 1, hn⟩ => if n < jstar.1 then .trig ⟨n, by omega⟩ else .arq ⟨n, by omega⟩

theorem p0BranchB0Slots_lt {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) (jstar : Fin ps.K) {i₁ i₂ : Fin (ps.K + 1)} (hlt : i₁ < i₂) :
    P0Slot.lt (p0BranchB0Slots ps jstar i₁) (p0BranchB0Slots ps jstar i₂) := by
  rcases i₁ with ⟨v₁, hv₁⟩; rcases i₂ with ⟨v₂, hv₂⟩
  cases v₁ with
  | zero => cases v₂ with
    | zero => exact absurd hlt (lt_irrefl _)
    | succ n₂ => unfold p0BranchB0Slots; dsimp only; split_ifs <;> trivial
  | succ n₁ => cases v₂ with
    | zero => exact absurd hlt (Nat.not_lt_zero _)
    | succ n₂ =>
      have hn : n₁ < n₂ := Nat.lt_of_succ_lt_succ hlt
      unfold p0BranchB0Slots; dsimp only
      split_ifs with h1 h2 h3
      · exact Fin.mk_lt_mk.2 hn
      · exact Fin.mk_lt_mk.2 hn
      · omega
      · exact Fin.mk_lt_mk.2 hn

/-- Concrete slot sequence for `BranchB1 jstar kstar`: `b0`, triggers `0..jstar-1`, and
ARQ checkpoints `kstar+1..K-1`. -/
def p0BranchB1Slots {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) (jstar kstar : Fin ps.K) :
    Fin (1 + jstar.1 + (ps.K - 1 - kstar.1)) → P0Slot ps.K
  | ⟨0, _⟩ => .b0
  | ⟨n + 1, hn⟩ =>
      if h : n < jstar.1 then .trig ⟨n, lt_trans h jstar.2⟩
      else .arq ⟨kstar.1 + 1 + (n - jstar.1), by omega⟩

theorem p0BranchB1Slots_lt {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) {jstar kstar : Fin ps.K} (hjk : jstar ≤ kstar)
    {i₁ i₂ : Fin (1 + jstar.1 + (ps.K - 1 - kstar.1))} (hlt : i₁ < i₂) :
    P0Slot.lt (p0BranchB1Slots ps jstar kstar i₁) (p0BranchB1Slots ps jstar kstar i₂) := by
  rcases i₁ with ⟨v₁, hv₁⟩; rcases i₂ with ⟨v₂, hv₂⟩
  cases v₁ with
  | zero => cases v₂ with
    | zero => exact absurd hlt (lt_irrefl _)
    | succ n₂ => unfold p0BranchB1Slots; dsimp only; split_ifs <;> trivial
  | succ n₁ => cases v₂ with
    | zero => exact absurd hlt (Nat.not_lt_zero _)
    | succ n₂ =>
      have hn : n₁ < n₂ := Nat.lt_of_succ_lt_succ hlt
      have hjk' : jstar.1 ≤ kstar.1 := hjk
      unfold p0BranchB1Slots; dsimp only
      split_ifs with h1 h2 h3
      · exact Fin.mk_lt_mk.2 hn
      · exact Fin.mk_lt_mk.2 (by omega)
      · omega
      · exact Fin.mk_lt_mk.2 (by omega)

/-- Total closed-form Piece-0 probability upper bound (excluding `CaptureOrigin`, which is added
as `bud_cap.originFail`). -/
def piece0Prob {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) (H_hp0_b : ℝ) : ℝ :=
  goodPiece0JitFailProb ps
    + b0DelProb pl sp ps.D_txF ps.D_ownF ps.D_rxj ps.D_pkt_b0 ps.w₀ ps.w₁ ps.w₂ ps.w₃
    + sp.hp0.longer (fun z => Real.exp (-z)) H_hp0_b
    + p0BranchProb ps (p0BranchASlots ps) none
    + ∑ jstar : Fin ps.K, p0BranchProb ps (p0BranchB0Slots ps jstar) none
    + ∑ jstar : Fin ps.K, ∑ kstar : Fin ps.K,
        if jstar ≤ kstar then
          if 0 < p0HRev ps jstar kstar then
            ∑ br : Fin 3,
              if 0 < (p0RevParams ps br).1 then
                p0BranchProb ps (p0BranchB1Slots ps jstar kstar) (some (jstar, kstar, br))
              else 0
          else p0BranchProb ps (p0BranchB1Slots ps jstar kstar) none
        else 0

/-- **Extended unconditional Piece-0 Wi-Fi / hybrid / clustered-Wi-Fi block-delivery theorem
(`streaming_algo_wifi_piece0_ext_uncond_le`):** covers Piece 0 (`QAlive.card < B`) PLUS the shared
bad-calm / large-`hp0` / undropped-delayed-`b0` events at zero extra cost, so Piece 1 receives
`GoodPiece0Jit`, `hp0 ≤ H_hp0_b`, `d.lost b0`, and `B ≤ QAlive.card` with zero double-counting. -/
theorem streaming_algo_wifi_piece0_ext_uncond_le [Fintype H] [DecidableEq H] [MeasurableSpace H]
    [DiscreteMeasurableSpace H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) (su : WifiRunSetup m f p j) (hL_nn : 0 ≤ L)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) {world : Ω → World H R} (hB : ∀ ω, Builds m f (D ω) (world ω))
    (hκ : Real.exp m.clockTolerance - 1 < 1) {θh Mh : ℝ}
    (hsub_h : MemberSubExp f θh Mh) (hst_h : MemberStable f θh Mh)
    {h_calm : ℕ} (hh : 1 ≤ h_calm) (bud_cap : CalmBudget m none p.devWin h_calm)
    {E_cap B_cap : ℝ} (hE_cap : 0 ≤ E_cap) (hB_cap : bud_cap.backlogBound ≤ B_cap)
    (he_fit : deviceErr m f none p.devWin E_cap B_cap ≤ pl.e_orig)
    (la : ℕ+) {b : ℕ} (hb_calm : 2 * p.devWin + bud_cap.spill ≤ b)
    (hae_run : ∀ᵐ ω ∂P, RunOfDraw f (ToldConfig.ofTold m) p (world ω) la (D ω))
    {H_hp0_b : ℝ} (hH_hp0_nn : 0 ≤ H_hp0_b)
    (hH_hp0_cap : pl.τ_can + H_hp0_b < ((m.captureBuffer - 1 : ℕ) : ℝ) * pl.blkLo)
    (hH_hp0_ks0 : pl.τ_can + H_hp0_b
      < ((ps.ks ⟨0, ps.hK_pos⟩ + 1 : ℤ) : ℝ) * pl.tickLo + pl.blkLo + pl.D_trig - t34 m p) :
    P {ω | ¬ blockHeldAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) (world ω) la
          (m.devBlockSize none) j (pl.tCap b (D ω) + L) b
        ∧ ((QAlive pl (world ω) la b (D ω) (pl.z0 b (D ω))).card < p.arqBatchCap
          ∨ ¬ GoodPiece0Jit ps (world ω) la b (D ω)
          ∨ H_hp0_b < backlogM ((D ω).hostPaused m.sender)
              ((D ω).captureAtM f ((b + 1) * m.devBlockSize none - 1) + pl.τ_can)
          ∨ ¬ (D ω).lost f m.sender j ((world ω).source.handed b)
                (handoverNumber f p la j b (D ω)))}
      ≤ bud_cap.originFail f m.sender E_cap θh Mh
        + ENNReal.ofReal (piece0Prob ps H_hp0_b) := by
  have _ := hD.prob
  let E_jit : Set Ω := {ω | ¬ GoodPiece0Jit ps (world ω) la b (D ω)}
  let E_hp0 : Set Ω := {ω | H_hp0_b < backlogM ((D ω).hostPaused m.sender)
    ((D ω).captureAtM f ((b + 1) * m.devBlockSize none - 1) + pl.τ_can)}
  let E_b0 : Set Ω := {ω | CanSend (ToldConfig.ofTold m) p (world ω) la j b
    ∧ ¬ (D ω).lost f m.sender j ((world ω).source.handed b) (handoverNumber f p la j b (D ω))
    ∧ pl.tCap b (D ω) + L
        < (D ω).observed f m.sender j ((world ω).source.handed b) (handoverNumber f p la j b (D ω))
    ∧ readyAtM f b (D ω) ≤ (D ω).captureAtM f ((b + 1) * m.devBlockSize none - 1) + pl.τ_can
    ∧ (∀ t, pl.tCap b (D ω) ≤ t → t ≤ pl.tCap b (D ω) + L →
        (D ω).txJitter m.sender t ≤ ps.D_txF
        ∧ (D ω).jitter m.sender j t ≤ ps.D_ownF
        ∧ (D ω).rxJitter j t ≤ ps.D_rxj)
    ∧ backlogM ((D ω).hostPaused j) (pl.tCap b (D ω) + L - pl.D_hpj_b) ≤ pl.D_hpj_b}
  let E_A : Set Ω := {ω | True ∧ ∀ idx : Fin (ps.K + 1),
    p0SlotFail ps la b (p0BranchASlots ps idx) (D ω)}
  let E_B0 : Fin ps.K → Set Ω := fun jstar =>
    {ω | True ∧ ∀ idx : Fin (ps.K + 1),
      p0SlotFail ps la b (p0BranchB0Slots ps jstar idx) (D ω)}
  let E_B1 : Fin ps.K → Fin ps.K → Set Ω := fun jstar kstar =>
    if jstar ≤ kstar then
      if 0 < p0HRev ps jstar kstar then
        ⋃ br : Fin 3,
          if 0 < (p0RevParams ps br).1 then
            {ω | D ω ∈ p0ExtraEvent ps b jstar kstar br
              ∧ ∀ idx, p0SlotFail ps la b (p0BranchB1Slots ps jstar kstar idx) (D ω)}
          else ∅
      else
        {ω | True ∧ ∀ idx, p0SlotFail ps la b (p0BranchB1Slots ps jstar kstar idx) (D ω)}
    else ∅
  have hcov : {ω | ¬ blockHeldAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) (world ω) la
          (m.devBlockSize none) j (pl.tCap b (D ω) + L) b
        ∧ ((QAlive pl (world ω) la b (D ω) (pl.z0 b (D ω))).card < p.arqBatchCap
          ∨ ¬ GoodPiece0Jit ps (world ω) la b (D ω)
          ∨ H_hp0_b < backlogM ((D ω).hostPaused m.sender)
              ((D ω).captureAtM f ((b + 1) * m.devBlockSize none - 1) + pl.τ_can)
          ∨ ¬ (D ω).lost f m.sender j ((world ω).source.handed b)
                (handoverNumber f p la j b (D ω)))}
      ≤ᵐ[P] E_jit ∪ E_b0 ∪ E_hp0 ∪ E_A
        ∪ (⋃ jstar : Fin ps.K, E_B0 jstar)
        ∪ (⋃ jstar : Fin ps.K, ⋃ kstar : Fin ps.K, E_B1 jstar kstar) := by
    filter_upwards [hae_run, ae_p0Tame ps hD] with ω hR htame ⟨hnot_held, hcase⟩
    by_cases hgood : GoodPiece0Jit ps (world ω) la b (D ω)
    swap; · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hgood))))
    by_cases hhp0 : backlogM ((D ω).hostPaused m.sender)
        ((D ω).captureAtM f ((b + 1) * m.devBlockSize none - 1) + pl.τ_can) ≤ H_hp0_b
    swap
    · exact Or.inl (Or.inl (Or.inl (Or.inr (not_le.1 hhp0))))
    rcases hcase with hQ_lt | hng | hgt_hp0 | hnlost
    · rcases piece0_jstar_kstar_decomp ps su (hB ω) hR htame hnot_held hQ_lt hgood hhp0
        hH_hp0_cap hH_hp0_ks0 with hb0 | ⟨hf0, htr⟩ | ⟨jstar, hf0, hpre, harq⟩ |
          ⟨jstar, kstar, hjk, hf0, hpre, hpost, hex⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
          ⟨hb0.1, hb0.2.1, hb0.2.2, hgood.2.1, hgood.2.2.2.1, hgood.2.2.2.2.2.2.2.2.1⟩))))
      · refine Or.inl (Or.inl (Or.inr ⟨trivial, fun idx => ?_⟩))
        rcases idx with ⟨v, hv⟩; cases v with
        | zero => exact hf0
        | succ n => exact htr ⟨n, by omega⟩
      · refine Or.inl (Or.inr (Set.mem_iUnion.2 ⟨jstar, trivial, fun idx => ?_⟩))
        rcases idx with ⟨v, hv⟩; cases v with
        | zero => exact hf0
        | succ n =>
          unfold p0BranchB0Slots; dsimp only; split_ifs with hlt
          · exact hpre ⟨n, by omega⟩ (Fin.mk_lt_mk.2 hlt)
          · exact harq ⟨n, by omega⟩ (Fin.le_def.2 (not_lt.1 hlt))
      · refine Or.inr (Set.mem_iUnion.2 ⟨jstar, Set.mem_iUnion.2 ⟨kstar, ?_⟩⟩)
        dsimp only [E_B1]; rw [ite_eq_left hjk]
        have hslots : ∀ idx, p0SlotFail ps la b (p0BranchB1Slots ps jstar kstar idx) (D ω) := by
          rintro ⟨v, hv⟩; cases v with
          | zero => exact hf0
          | succ n =>
            unfold p0BranchB1Slots; dsimp only; split_ifs with hlt
            · exact hpre ⟨n, lt_trans hlt jstar.2⟩ (Fin.mk_lt_mk.2 hlt)
            · exact hpost ⟨kstar.1 + 1 + (n - jstar.1), by omega⟩ (Fin.mk_lt_mk.2 (by omega))
        by_cases hHp : 0 < p0HRev ps jstar kstar
        · rw [ite_eq_left hHp]
          obtain ⟨br, hbr_mem⟩ := hex hHp
          refine Set.mem_iUnion.2 ⟨br, ?_⟩
          have hc_pos : 0 < (p0RevParams ps br).1 := by
            by_contra hnc; unfold p0ExtraEvent at hbr_mem; dsimp only at hbr_mem
            have hno : ¬ (0 < (p0RevParams ps br).1 ∧ 0 < p0HRev ps jstar kstar) := fun h => hnc h.1
            rw [ite_eq_right hno] at hbr_mem; exact hbr_mem
          rw [ite_eq_left hc_pos]; exact ⟨hbr_mem, hslots⟩
        · rw [ite_eq_right hHp]; exact ⟨trivial, hslots⟩
    · exact absurd hgood hng
    · linarith
    · have hd := hR.regular
      have hsh := hR.shaped
      have hhand_ub : (world ω).source.handed b
          ≤ (D ω).captureAt f ((b + 1) * m.devBlockSize none - 1) + pl.τ_can + H_hp0_b := by
        rw [handed_eq_handedAtM (hB ω) su.hex hd hsh b]
        have hm := add_backlogM_mono (hsh.hostPaused_monotone m.sender)
          (hsh.hostPaused_right m.sender) hgood.2.1
        rw [Draw.captureAtM_eq hd] at hm hhp0
        change readyAtM f b (D ω) + backlogM ((D ω).hostPaused m.sender) (readyAtM f b (D ω)) ≤ _
        linarith
      have hkept : (world ω).source.kept b = true := by
        rw [(hB ω).toDevices.capture_kept b, (hB ω).toDevices.capture_first,
          devices_capture_eq_captureAt (hB ω).toDevices hd]
        have hcb := m.captureBuffer_pos; have hbs := m.devBlockSize_pos none
        have h1 : (b + 1) * m.devBlockSize none - 1
            < (b + m.captureBuffer) * m.devBlockSize none := by
          have : (b + 1) * m.devBlockSize none ≤ (b + m.captureBuffer) * m.devBlockSize none :=
            Nat.mul_le_mul_right _ (by omega)
          have hpos : 1 ≤ (b + 1) * m.devBlockSize none := Nat.mul_pos (Nat.succ_pos b) hbs
          omega
        have hdev_diff := (hd.deviceTime_sub_bounds none ((D ω).timeOf f m.sender f.captureStart)
          (div_le_div_of_nonneg_right (Nat.cast_le.2 h1.le) m.rate_pos.le)).1
        have hgap : (((m.captureBuffer - 1 : ℕ) : ℝ) * (m.devBlockSize none : ℝ)) / m.rate
            ≤ (((b + m.captureBuffer) * m.devBlockSize none : ℕ) : ℝ) / m.rate
              - (((b + 1) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate := by
          rw [← sub_div, ← Nat.cast_sub h1.le, ← Nat.cast_mul]
          refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) m.rate_pos.le
          have hmul : (m.captureBuffer - 1) * m.devBlockSize none
              = (b + m.captureBuffer) * m.devBlockSize none - (b + 1) * m.devBlockSize none := by
            rw [← Nat.sub_mul]; congr 1; omega
          omega
        have hsc := mul_le_mul_of_nonneg_left hgap (Real.exp_pos (-m.clockTolerance)).le
        have hmul_blk : ((m.captureBuffer - 1 : ℕ) : ℝ) * pl.blkLo
            = Real.exp (-m.clockTolerance)
              * ((((m.captureBuffer - 1 : ℕ) : ℝ) * (m.devBlockSize none : ℝ)) / m.rate) := by
          unfold WifiArqPlan.blkLo; ring
        have hlt_cap : (world ω).source.handed b
            < (D ω).captureAt f ((b + m.captureBuffer) * m.devBlockSize none) := by
          unfold Draw.captureAt at *; linarith
        exact hlt_cap
      have hcan : CanSend (ToldConfig.ofTold m) p (world ω) la j b :=
        canSend_of_kept (hB ω) su.hex hd hsh p su.hnodup la j hkept su.hmsg_fr su.hfr_fr su.hN_fr
      have hobs_gt : pl.tCap b (D ω) + L
          < (D ω).observed f m.sender j ((world ω).source.handed b)
              (handoverNumber f p la j b (D ω)) := by
        by_contra hle; push Not at hle
        obtain ⟨n_s, l_s, _, _, _, _, -, hget_s, ht_s, hnum_s⟩ :=
          handoverNumber_spec_cs hR su.hj_rem hcan
        have hdel : (world ω).network.deliver m.sender j
            ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime (world ω) la n_s)
            (((adaptiveCodedSolution (ToldConfig.ofTold m) p).states (world ω) la n_s).sentCount
                m.sender j
              + countTo (sendsAt (adaptiveCodedSolution (ToldConfig.ofTold m) p)
                  (world ω) la n_s m.sender) l_s j)
            = some ((D ω).observed f m.sender j ((world ω).source.handed b)
                (handoverNumber f p la j b (D ω))) := by
          rw [ht_s, hR.deliver]
          have : ((adaptiveCodedSolution (ToldConfig.ofTold m) p).states (world ω) la n_s).sentCount
                m.sender j
              + countTo (sendsAt (adaptiveCodedSolution (ToldConfig.ofTold m) p)
                  (world ω) la n_s m.sender) l_s j
              = handoverNumber f p la j b (D ω) := hnum_s.symm
          rw [this]; unfold Draw.delivery; simp only [hnlost, ↓reduceIte]
        let cfg := ToldConfig.ofTold m
        obtain ⟨msg_in, hmsg_in, hmsg_arr, -, hmsg_dest, hmsg_cont⟩ :=
          inFlight_of_sendsAt (adaptiveCodedSolution cfg p) (world ω) la hget_s hdel
        have hneeds : (fecGroup p.fecK cfg.capBlock (b / (p.fecK : ℕ))).needs (b % (p.fecK : ℕ))
            ⊆ ((adaptiveCodedSolution cfg p).states (world ω) la (n_s + 1)).held m.sender :=
          symbol_needs_held cfg p (world ω) la hR.sender hR.first n_s (List.mem_of_getElem? hget_s)
        have hauth : (CodedSend.fec (fecGroup p.fecK cfg.capBlock (b / (p.fecK : ℕ)))
            (b % (p.fecK : ℕ))).authorize
            (((adaptiveCodedSolution cfg p).states (world ω) la (n_s + 1)).held m.sender)
            = .fec (fecGroup p.fecK cfg.capBlock (b / (p.fecK : ℕ))) (b % (p.fecK : ℕ)) := by
          unfold CodedSend.authorize; simp only [hneeds, ↓reduceIte]
        dsimp only at hmsg_cont; rw [hauth] at hmsg_cont
        obtain ⟨n_a, q_a, -, he_a, hq_a, ht_a⟩ :=
          inFlight_handled (adaptiveCodedSolution cfg p) (world ω) la hR.passes hmsg_in
        have hsub := codedState_blockFrames_subset_held_of_arrival (adaptiveCodedSolution cfg p)
          (world ω) la p.fecK cfg.capBlock b n_a q_a msg_in (b % (p.fecK : ℕ)) he_a hq_a
          (congrArg Prod.snd hmsg_cont) (Or.inl rfl) (N := n_a + 1) le_rfl
        rw [hmsg_dest] at hsub
        exact hnot_held fun x hx =>
          ⟨n_a, by linarith, by rw [← capBlock_ofTold m] at hx; exact hsub hx⟩
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
        ⟨hcan, hnlost, hobs_gt, hgood.2.1, hgood.2.2.2.1, hgood.2.2.2.2.2.2.2.2.1⟩))))
  -- Bound each of the 6 pieces!
  have hP_jit := measure_not_goodPiece0Jit_le ps su.htick hL_nn hD (fun ω => (hB ω).toDevices)
    hκ hsub_h hst_h hh bud_cap hE_cap hB_cap he_fit la hb_calm
  have hP_b0 := measure_b0Del_le pl sp hD hB su.hex su.hj_rem la b hae_run
    ps.hD_txF ps.hD_ownF ps.hD_rxj ps.hD_pkt_b0 ps.hw₀ ps.hw₁ ps.hw₂ ps.hw₃ ps.hw_sum
    ps.hHb0_nn ps.hHrem_nn
  have hP_hp0 : P E_hp0 ≤ ENNReal.ofReal (sp.hp0.longer (fun z => Real.exp (-z)) H_hp0_b) :=
    measure_backlogM_gt_clockSplit_le hD sp.hhp0 (pt := .hostPaused m.sender)
      (by simp [clockSplitParts]) ((measurable_pi_apply m.sender).comp measurable_draw_hostPaused)
      (by rw [sp.hhp0_r, sp.hhp0_l]; exact episodeProcess_hostPaused hD m.sender)
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      ((measurable_captureAtM f _).add_const _)
      (fun d => by simp [keepDraw_clockSplit_captureAtM]) hH_hp0_nn
  have hP_A : P E_A ≤ ENNReal.ofReal (p0BranchProb ps (p0BranchASlots ps) none) :=
    measure_p0_branch_le ps su hD la b (p0BranchASlots ps)
      (fun _ _ h => p0BranchASlots_lt ps h) none
  have hP_B0 : P (⋃ jstar : Fin ps.K, E_B0 jstar)
      ≤ ENNReal.ofReal (∑ jstar : Fin ps.K, p0BranchProb ps (p0BranchB0Slots ps jstar) none) := by
    refine (measure_iUnion_fintype_le P E_B0).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun jstar _ => p0BranchProb_nonneg ps _ _)]
    exact Finset.sum_le_sum fun jstar _ =>
      measure_p0_branch_le ps su hD la b (p0BranchB0Slots ps jstar)
        (fun _ _ h => p0BranchB0Slots_lt ps jstar h) none
  have hP_B1_term : ∀ jstar kstar : Fin ps.K,
      P (E_B1 jstar kstar) ≤ ENNReal.ofReal (if jstar ≤ kstar then
          if 0 < p0HRev ps jstar kstar then
            ∑ br : Fin 3,
              if 0 < (p0RevParams ps br).1 then
                p0BranchProb ps (p0BranchB1Slots ps jstar kstar) (some (jstar, kstar, br))
              else 0
          else p0BranchProb ps (p0BranchB1Slots ps jstar kstar) none
        else 0) := fun jstar kstar => by
    dsimp only [E_B1]
    by_cases hjk : jstar ≤ kstar
    · rw [ite_eq_left hjk, ite_eq_left hjk]
      by_cases hHp : 0 < p0HRev ps jstar kstar
      · rw [ite_eq_left hHp, ite_eq_left hHp]
        refine (measure_iUnion_fintype_le P _).trans ?_
        rw [ENNReal.ofReal_sum_of_nonneg (fun br _ => by
          split_ifs; exact p0BranchProb_nonneg ps _ _; exact le_rfl)]
        refine Finset.sum_le_sum fun br _ => ?_
        by_cases hc : 0 < (p0RevParams ps br).1
        · rw [ite_eq_left hc, ite_eq_left hc]
          exact measure_p0_branch_le ps su hD la b (p0BranchB1Slots ps jstar kstar)
            (fun _ _ h => p0BranchB1Slots_lt ps hjk h) (some (jstar, kstar, br))
        · rw [ite_eq_right hc, ite_eq_right hc, measure_empty, ENNReal.ofReal_zero]
      · rw [ite_eq_right hHp, ite_eq_right hHp]
        exact measure_p0_branch_le ps su hD la b (p0BranchB1Slots ps jstar kstar)
          (fun _ _ h => p0BranchB1Slots_lt ps hjk h) none
    · rw [ite_eq_right hjk, ite_eq_right hjk, measure_empty, ENNReal.ofReal_zero]
  have hB1_nn : ∀ jstar kstar : Fin ps.K, 0 ≤ (if jstar ≤ kstar then
        if 0 < p0HRev ps jstar kstar then
          ∑ br : Fin 3,
            if 0 < (p0RevParams ps br).1 then
              p0BranchProb ps (p0BranchB1Slots ps jstar kstar) (some (jstar, kstar, br))
            else 0
        else p0BranchProb ps (p0BranchB1Slots ps jstar kstar) none
      else 0) := fun jstar kstar => by
    split_ifs
    · exact Finset.sum_nonneg fun br _ => by
        split_ifs; exact p0BranchProb_nonneg ps _ _; exact le_rfl
    · exact p0BranchProb_nonneg ps _ _
    · exact le_rfl
  have hP_B1 : P (⋃ jstar : Fin ps.K, ⋃ kstar : Fin ps.K, E_B1 jstar kstar)
      ≤ ENNReal.ofReal (∑ jstar : Fin ps.K, ∑ kstar : Fin ps.K,
          if jstar ≤ kstar then
            if 0 < p0HRev ps jstar kstar then
              ∑ br : Fin 3,
                if 0 < (p0RevParams ps br).1 then
                  p0BranchProb ps (p0BranchB1Slots ps jstar kstar) (some (jstar, kstar, br))
                else 0
            else p0BranchProb ps (p0BranchB1Slots ps jstar kstar) none
          else 0) := by
    refine (measure_iUnion_fintype_le P _).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun jstar _ => Finset.sum_nonneg fun kstar _ =>
      hB1_nn jstar kstar)]
    refine Finset.sum_le_sum fun jstar _ => (measure_iUnion_fintype_le P _).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun kstar _ => hB1_nn jstar kstar)]
    exact Finset.sum_le_sum fun kstar _ => hP_B1_term jstar kstar
  -- Assemble all 6 terms into `bud_cap.originFail + ENNReal.ofReal (piece0Prob ps H_hp0_b)`.
  have hu : P {ω | ¬ blockHeldAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) (world ω) la
          (m.devBlockSize none) j (pl.tCap b (D ω) + L) b
        ∧ ((QAlive pl (world ω) la b (D ω) (pl.z0 b (D ω))).card < p.arqBatchCap
          ∨ ¬ GoodPiece0Jit ps (world ω) la b (D ω)
          ∨ H_hp0_b < backlogM ((D ω).hostPaused m.sender)
              ((D ω).captureAtM f ((b + 1) * m.devBlockSize none - 1) + pl.τ_can)
          ∨ ¬ (D ω).lost f m.sender j ((world ω).source.handed b)
                (handoverNumber f p la j b (D ω)))}
      ≤ P E_jit + P E_b0 + P E_hp0 + P E_A + P (⋃ jstar, E_B0 jstar)
        + P (⋃ jstar, ⋃ kstar, E_B1 jstar kstar) := by
    refine (measure_mono_ae hcov).trans ?_
    exact (measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add
          ((measure_union_le _ _).trans (add_le_add
            (measure_union_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)
  refine hu.trans ?_
  have hsum_step := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    hP_jit hP_b0) hP_hp0) hP_A) hP_B0) hP_B1
  refine hsum_step.trans ?_
  have hn_jit : 0 ≤ goodPiece0JitFailProb ps := by
    have hrt_nn : 0 ≤ readyAtTail m sp.θd sp.Md pl.τ_can :=
      readyAtTail_nonneg m sp.hsubD.θ_pos (by linarith [sp.hsubD.one_le_M])
    have hL_rev_nn : 0 ≤ ((ps.K_prev : ℕ) : ℝ) * pl.tickHi + L := by
      have : 0 ≤ pl.tickHi := mul_nonneg (Real.exp_pos _).le su.htick.le
      positivity
    unfold goodPiece0JitFailProb; dsimp only
    have h2 : 0 ≤ (1 + f.txJitterRate m.sender * L) * sp.txF_exp.C
        * Real.exp (-sp.txF_exp.θ * ps.D_txF) := by
      have := f.txJitterRate_nonneg m.sender; have := sp.txF_exp.hC; positivity
    have h3 : 0 ≤ (1 + f.jitterRate m.sender j * L) * sp.ownF_exp.C
        * Real.exp (-sp.ownF_exp.θ * ps.D_ownF) := by
      have := (f.jitterRate_pos m.sender j).le; have := sp.ownF_exp.hC; positivity
    have h4 : 0 ≤ (1 + f.rxJitterRate j * L) * sp.rxj_exp.C
        * Real.exp (-sp.rxj_exp.θ * ps.D_rxj) := by
      have := f.rxJitterRate_nonneg j; have := sp.rxj_exp.hC; positivity
    have h5 : 0 ≤ (1 + f.txJitterRate j * (((ps.K_prev : ℕ) : ℝ) * pl.tickHi + L))
        * sp.txR_exp.C * Real.exp (-sp.txR_exp.θ * cp.D_tx_st) := by
      have := f.txJitterRate_nonneg j; have := sp.txR_exp.hC; positivity
    have h6 : 0 ≤ (1 + f.jitterRate j m.sender * (((ps.K_prev : ℕ) : ℝ) * pl.tickHi + L))
        * sp.ownR_exp.C * Real.exp (-sp.ownR_exp.θ * cp.D_own_st) := by
      have := (f.jitterRate_pos j m.sender).le; have := sp.ownR_exp.hC; positivity
    have h7 : 0 ≤ (1 + f.rxJitterRate m.sender * (((ps.K_prev : ℕ) : ℝ) * pl.tickHi + L))
        * sp.rx0_exp.C * Real.exp (-sp.rx0_exp.θ * cp.D_rx_st) := by
      have := f.rxJitterRate_nonneg m.sender; have := sp.rx0_exp.hC; positivity
    have h8 : 0 ≤ if ps.D_txR_cp < cp.D_tx_st then
        (ps.K : ℝ) * sp.txR_exp.C * Real.exp (-sp.txR_exp.θ * ps.D_txR_cp) else 0 := by
      split_ifs; · have := sp.txR_exp.hC; positivity
      · exact le_rfl
    have h9 : 0 ≤ if ps.D_ownR_cp < cp.D_own_st then
        (ps.K : ℝ) * sp.ownR_exp.C * Real.exp (-sp.ownR_exp.θ * ps.D_ownR_cp) else 0 := by
      split_ifs; · have := sp.ownR_exp.hC; positivity
      · exact le_rfl
    have h10 : 0 ≤ if ps.D_rx0_cp < cp.D_rx_st then
        (ps.K : ℝ) * (1 + f.rxJitterRate m.sender * ps.D_rev_p0) * sp.rx0_exp.C
          * Real.exp (-sp.rx0_exp.θ * ps.D_rx0_cp) else 0 := by
      split_ifs
      · have := f.rxJitterRate_nonneg m.sender; have := sp.rx0_exp.hC; have := ps.hD_rev_p0
        positivity
      · exact le_rfl
    have h11 : 0 ≤ ((ps.K_prev + pl.K_L : ℕ) : ℝ)
        * (2 * sp.pktR_exp.C * Real.exp (-sp.pktR_exp.θ * cp.D_pkt_st)) := by
      have := sp.pktR_exp.hC; positivity
    have h12 : 0 ≤ noAncientRevProb pl sp ps.K_prev := by
      unfold noAncientRevProb; dsimp only
      have hδ : 0 < pl.tickLo := mul_pos (Real.exp_pos _) su.htick
      set D₀ := ((ps.K_prev + 1 : ℕ) : ℝ) * pl.tickLo - t34 m p
      have hD₀ : 0 < D₀ := ps.hK_prev_pos
      have ha1 := epLongerGeomSum_nonneg sp.hhp1 (s_lin := 1 / 20) (shift := 0) (D₀ := D₀)
        (by norm_num) hδ
      have ha2 := epLongerGeomSum_nonneg sp.hlpR (s_lin := 1 / 5) (shift := 0) (D₀ := D₀)
        (by norm_num) hδ
      have ha3 : 0 ≤ if 0 < f.stormCoupling j m.sender then
          epLongerGeomSum sp.ms1 (1 / (5 * f.stormCoupling j m.sender) - 1 / 20) 0 D₀ pl.tickLo
        else 0 := by
        split_ifs with hc
        · exact epLongerGeomSum_nonneg sp.hms1 (by
            rw [sub_pos, one_div_lt_one_div (by norm_num : (0 : ℝ) < 20) (by linarith)]
            linarith [ps.hcms_lt]) hδ
        · exact le_rfl
      have ha4 : 0 ≤ if 0 < f.channelCoupling j m.sender then
          epLongerGeomSum sp.cs (1 / (5 * f.channelCoupling j m.sender) - 1 / 20)
            (f.roundTrip j m.sender) D₀ pl.tickLo
        else 0 := by
        split_ifs with hc
        · exact epLongerGeomSum_nonneg sp.hcs (by
            rw [sub_pos, one_div_lt_one_div (by norm_num : (0 : ℝ) < 20) (by linarith)]
            linarith [ps.hccs_lt]) hδ
        · exact le_rfl
      have ha5 := redrawnGeomSum_nonneg (f.txJitterRate_nonneg j) (w_lin := 1 / 20) (by norm_num)
        sp.txR_exp.hC sp.txR_exp.hθ (s_lin := 1 / 20) (by norm_num)
        (shift := f.roundTrip j m.sender / 3) hD₀.le hδ
      have hJ : 0 < 1 + f.stormJitterFactor j m.sender + f.channelJitterFactor j m.sender := by
        linarith [f.stormJitterFactor_nonneg j m.sender, f.channelJitterFactor_nonneg j m.sender]
      have ha6 := redrawnGeomSum_nonneg (f.jitterRate_pos j m.sender).le (w_lin := 13 / 20)
        (by norm_num) sp.ownR_exp.hC sp.ownR_exp.hθ
        (s_lin := 1 / (20 * (1 + f.stormJitterFactor j m.sender
          + f.channelJitterFactor j m.sender)))
        (by positivity)
        (shift := f.roundTrip j m.sender
          / (3 * (1 + f.stormJitterFactor j m.sender + f.channelJitterFactor j m.sender))) hD₀.le hδ
      have ha7 : 0 ≤ 2 * sp.pktR_exp.C * Real.exp (sp.pktR_exp.θ * f.roundTrip j m.sender / 3)
          * Real.exp (-(sp.pktR_exp.θ / 20) * D₀)
          / (1 - Real.exp (-(sp.pktR_exp.θ / 20) * pl.tickLo)) := by
        have hq : 0 < 1 - Real.exp (-(sp.pktR_exp.θ / 20) * pl.tickLo) :=
          sub_pos.2 (Real.exp_lt_one_iff.2 (by
            have : 0 < sp.pktR_exp.θ / 20 * pl.tickLo :=
              mul_pos (div_pos sp.pktR_exp.hθ (by norm_num)) hδ
            linarith))
        have := sp.pktR_exp.hC; positivity
      have ha8 := redrawnGeomSum_nonneg (f.rxJitterRate_nonneg m.sender) (w_lin := 4 / 5)
        (by norm_num) sp.rx0_exp.hC sp.rx0_exp.hθ (s_lin := 1 / 10) (by norm_num) (shift := 0)
        hD₀.le hδ
      have ha9 := epLongerGeomSum_nonneg sp.hhp0 (s_lin := 1 / 10) (shift := 0) (D₀ := D₀)
        (by norm_num) hδ
      linarith
    have h13 := p0_longer_nonneg sp.hhp1 pl.D_hpj_b
    have h14 : 0 ≤ (ps.K : ℝ) * sp.hp1.longer (fun z => Real.exp (-z)) ps.H_hpj :=
      mul_nonneg (Nat.cast_nonneg _) (p0_longer_nonneg sp.hhp1 ps.H_hpj)
    have h1' : 0 ≤ ((ps.K + 1 : ℕ) : ℝ) * readyAtTail m sp.θd sp.Md pl.τ_can :=
      mul_nonneg (Nat.cast_nonneg _) hrt_nn
    linarith
  have hn_b0 := b0DelProb_nonneg pl sp ps.D_txF ps.D_ownF ps.D_rxj ps.D_pkt_b0
    ps.w₀ ps.w₁ ps.w₂ ps.w₃
  have hn_hp0 := p0_longer_nonneg sp.hhp0 H_hp0_b
  have hn_A := p0BranchProb_nonneg ps (p0BranchASlots ps) none
  have hn_B0 : 0 ≤ ∑ jstar : Fin ps.K, p0BranchProb ps (p0BranchB0Slots ps jstar) none :=
    Finset.sum_nonneg fun jstar _ => p0BranchProb_nonneg ps _ _
  have hn_B1 : 0 ≤ ∑ jstar : Fin ps.K, ∑ kstar : Fin ps.K,
      if jstar ≤ kstar then
        if 0 < p0HRev ps jstar kstar then
          ∑ br : Fin 3,
            if 0 < (p0RevParams ps br).1 then
              p0BranchProb ps (p0BranchB1Slots ps jstar kstar) (some (jstar, kstar, br))
            else 0
        else p0BranchProb ps (p0BranchB1Slots ps jstar kstar) none
      else 0 := Finset.sum_nonneg fun jstar _ => Finset.sum_nonneg fun kstar _ => hB1_nn jstar kstar
  unfold piece0Prob
  rw [ENNReal.ofReal_add (by linarith) hn_B1,
    ENNReal.ofReal_add (by linarith) hn_B0,
    ENNReal.ofReal_add (by linarith) hn_A,
    ENNReal.ofReal_add (add_nonneg hn_jit hn_b0) hn_hp0,
    ENNReal.ofReal_add hn_jit hn_b0]
  simp only [add_assoc, le_rfl]

/-- **Unconditional Piece-0 Wi-Fi / hybrid / clustered-Wi-Fi block-delivery theorem
(`streaming_algo_wifi_piece0_uncond_le`):** bounds `P {¬ held b (tCap b + L) ∧ QAlive.card < B}`
with ZERO unproved hypotheses. -/
theorem streaming_algo_wifi_piece0_uncond_le [Fintype H] [DecidableEq H] [MeasurableSpace H]
    [DiscreteMeasurableSpace H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) (su : WifiRunSetup m f p j) (hL_nn : 0 ≤ L)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) {world : Ω → World H R} (hB : ∀ ω, Builds m f (D ω) (world ω))
    (hκ : Real.exp m.clockTolerance - 1 < 1) {θh Mh : ℝ}
    (hsub_h : MemberSubExp f θh Mh) (hst_h : MemberStable f θh Mh)
    {h_calm : ℕ} (hh : 1 ≤ h_calm) (bud_cap : CalmBudget m none p.devWin h_calm)
    {E_cap B_cap : ℝ} (hE_cap : 0 ≤ E_cap) (hB_cap : bud_cap.backlogBound ≤ B_cap)
    (he_fit : deviceErr m f none p.devWin E_cap B_cap ≤ pl.e_orig)
    (la : ℕ+) {b : ℕ} (hb_calm : 2 * p.devWin + bud_cap.spill ≤ b)
    (hae_run : ∀ᵐ ω ∂P, RunOfDraw f (ToldConfig.ofTold m) p (world ω) la (D ω))
    {H_hp0_b : ℝ} (hH_hp0_nn : 0 ≤ H_hp0_b)
    (hH_hp0_cap : pl.τ_can + H_hp0_b < ((m.captureBuffer - 1 : ℕ) : ℝ) * pl.blkLo)
    (hH_hp0_ks0 : pl.τ_can + H_hp0_b
      < ((ps.ks ⟨0, ps.hK_pos⟩ + 1 : ℤ) : ℝ) * pl.tickLo + pl.blkLo + pl.D_trig - t34 m p) :
    P {ω | ¬ blockHeldAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) (world ω) la
          (m.devBlockSize none) j (pl.tCap b (D ω) + L) b
        ∧ (QAlive pl (world ω) la b (D ω) (pl.z0 b (D ω))).card < p.arqBatchCap}
      ≤ bud_cap.originFail f m.sender E_cap θh Mh
        + ENNReal.ofReal (piece0Prob ps H_hp0_b) := by
  refine (measure_mono ?_).trans
    (streaming_algo_wifi_piece0_ext_uncond_le ps su hL_nn hD hB hκ hsub_h hst_h hh bud_cap
      hE_cap hB_cap he_fit la hb_calm hae_run hH_hp0_nn hH_hp0_cap hH_hp0_ks0)
  intro _ h; exact ⟨h.1, Or.inl h.2⟩

end Piece0Main

end Unisono.Solutions.Adaptive
