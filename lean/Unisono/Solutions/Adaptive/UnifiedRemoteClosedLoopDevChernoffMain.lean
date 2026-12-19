/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module

public import Unisono.Solutions.Adaptive.UnifiedRemoteClosedLoopDevChernoffDev

/-!
# Macro-Frozen Device Filter Helpers & `hostPaused` Chunk Bounds
(`UnifiedRemoteClosedLoopDevChernoffMain`)

Core deterministic and `hostPaused` chunk machinery connecting `UnifiedRemoteClosedLoopDevSlow`
with the fixed-`ξ_os ≤ z_os` disturbance bounds (`UnifiedRemoteClosedLoopDevChernoff`,
`UnifiedRemoteClosedLoopDevChernoffDev`):
1. **Section 1 (`DevChernoffDetHelpers`):** `deviceFilterWithSlow_noSlow_readErr` (tight
   `StaticClockOk` read error without `slowRing`), clean `devTotalReportErr` bound,
   `measurable_rightCont_comp_dcm`, and `devSlowAllPushes` / `devSlowTail` measurability and
   strided-spacing properties.
2. **Section 2 (`HostPausedChunkBounds`):** right-continuity and measurability of macro-frozen
   `hostPaused` (`hp_freeze_rc_and_meas`), fixed-`ξ_os ≤ z_os` `hostPaused` chunk slot-count
   Chernoff + Markov minimum bound (`unified_hostPaused_slot_count_at_xiOs_le`), and strided
   backlog exceedance Chernoff + Markov minimum bound (`unified_hostPaused_strided_ge_at_xiOs_le`).
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.GenerativeWorld (Cells cellsLaw pauseLaw pausedPath pausedPath_zero
  pausedPath_monotone pausedPath_rightContinuous measurable_pausedPath Tame backlog
  isBacklog_backlog handledAt handledAt_mono le_handledAt)
open Unisono.Spec.StreamingWorld (backlog_nonneg abs_tanh_le_one continuous_tanh fifoMax
  fifoMax_mono le_fifoMax)
open Unisono.Solutions.Adaptive

variable {H : Type} {R : ℕ}

/-! ## Section 1: Deterministic `noSlow` Read Error, Report-Error Core, and `devSlowTail` -/

section DevChernoffDetHelpers

private theorem dcm_ringValue_deviceRing_eq {cap b j : ℕ} {tcb rep : ℕ → ℝ} (D : ℝ)
    (pick : ℝ × ℝ → ℝ) (hj : j ∈ lastBlocks cap b) :
    ringValue D pick (deviceRing cap tcb rep b) j = pick (tcb j, rep j) := by
  unfold ringValue deviceRing
  have hsome : ((lastBlocks cap b).find? fun i => decide (i = j)) = some j := by
    cases hf : (lastBlocks cap b).find? (fun i => decide (i = j)) with
    | none => exact absurd (List.find?_eq_none.mp hf j hj) (by simp)
    | some k =>
        have hkj : k = j := decide_eq_true_eq.mp (List.find?_some (p := fun i => decide (i = j)) hf)
        subst hkj; rfl
  rw [List.find?_map, show (fun e : ℕ × ℝ × ℝ => decide (e.1 = j))
    ∘ (fun i => (i, tcb i, rep i)) = fun i => decide (i = j) from rfl, hsome]; rfl

private theorem dcm_mem_lastBlocks_iff (cap b j : ℕ) :
    j ∈ lastBlocks cap b ↔ b + 1 - cap ≤ j ∧ j ≤ b := by
  unfold lastBlocks
  rw [List.mem_range']
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨j - (b + 1 - cap), by omega, by omega⟩

private theorem dcm_deviceRing_drop_map_fst (win b : ℕ) (tcb rep : ℕ → ℝ) :
    ((deviceRing (2 * win) tcb rep b).drop
      ((deviceRing (2 * win) tcb rep b).length - win)).map Prod.fst = lastBlocks win b := by
  unfold deviceRing lastBlocks
  rw [← List.map_drop, List.map_map, List.length_map, List.length_range']
  have hid : (Prod.fst ∘ fun i => (i, tcb i, rep i)) = id := rfl
  rw [hid, List.map_id, List.drop_range']
  congr 1 <;> omega

private theorem dcm_halfWindowSlopes_abs_le (D : ℝ) (acc : List (ℕ × ℝ)) (x : ℝ)
    (hx : x ∈ halfWindowSlopes D acc) : |x| ≤ maxRelSkew := by
  unfold halfWindowSlopes at hx
  rw [List.mem_filterMap] at hx
  obtain ⟨⟨⟨b₁, r₁⟩, ⟨b₂, r₂⟩⟩, _, heq⟩ := hx
  dsimp only at heq
  split_ifs at heq with hlt
  · simp only [Option.some.injEq] at heq; subst heq
    unfold clampSkew
    rw [abs_le]
    have hnn : (0 : ℝ) ≤ maxRelSkew := by unfold maxRelSkew; norm_num
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- **Tight `StaticClockOk` `noSlow` device-filter read-error theorem:**
exact twin of `deviceFilterWithSlow_slowRing_readErr` with ZERO `slowRing` hypotheses, using
`StaticClockOk` (`|s₀| ≤ exp (2 * min κ (staticSkewCap z_sk)) - 1`) and `|e.devSlope| ≤ maxRelSkew`.
-/
theorem deviceFilterWithSlow_noSlow_readErr (dep : Deployment H R) {z_w z_sk : ℝ}
    {x : Option (Fin R)} {p : UnifiedSpace H R}
    (hh : StaticClockHostOk z_w z_sk (PathSample.devHost dep x) p)
    (hd : StaticClockDevOk z_w z_sk x p)
    {knobs : UnifiedKnobs ℝ} {stride b tailGap : ℕ} {D t₀ sOff tol ε_err : ℝ}
    (hD : 0 < D) (_hε_err : 0 ≤ ε_err)
    {tcb safeRep : ℕ → ℝ} (slowRing : List (ℕ × ℝ))
    (hmaj :
      let win := 2 * (knobs.devWinHalf : ℕ) + 1
      let trueRes : ℕ → ℝ := fun j =>
        PathSample.hostReading (extractHyper p.1) (extractDyn p.2) (PathSample.devHost dep x)
          (PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep x t₀ ((j : ℝ) * D + sOff))
        - (j : ℝ) * D
      win / 2 < ((Finset.Icc (b + 1 - win) b).filter fun j =>
        pauseGateAccepts win tol D tcb j = true
          ∧ |safeRep j - (j : ℝ) * D - trueRes j| ≤ ε_err).card)
    (htail :
      let win := 2 * (knobs.devWinHalf : ℕ) + 1
      ∃ j ∈ Finset.Icc (b + 1 - min win (tailGap + 1)) b, pauseGateAccepts win tol D tcb j = true) :
    let win := 2 * (knobs.devWinHalf : ℕ) + 1
    let ring := deviceRing (2 * win) tcb safeRep b
    let C_W := staticWanderSlopeCap z_w z_sk
    let err_s := maxRelSkew + (Real.exp (2 * min maxClockLogRate (staticSkewCap z_sk)) - 1)
    ∃ e, (deviceFilterWithSlow knobs.devSlowCap knobs.slowMinAnchors win stride tol D ring
        slowRing).1 = some e
      ∧ ∀ (nomT : ℝ), |nomT - (b : ℝ) * D| ≤ D →
          |e.origin + nomT + e.devSlope * (nomT - (e.refBlock : ℝ) * D)
            - PathSample.hostReading (extractHyper p.1) (extractDyn p.2)
                (PathSample.devHost dep x)
                (PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep x t₀ (nomT + sOff))|
          ≤ ε_err + (err_s + C_W) * (((win + tailGap : ℕ) : ℝ) * D + |nomT - (b : ℝ) * D|) := by
  intro win ring C_W err_s
  set θ := extractHyper p.1; set ω := extractDyn p.2; set h := PathSample.devHost dep x
  set ch := PathSample.hostReading θ ω h
  set s₀ := staticDevRelSlope dep p x
  set trueRes : ℕ → ℝ := fun j =>
    ch (PathSample.devTimeOf θ ω dep x t₀ ((j : ℝ) * D + sOff)) - (j : ℝ) * D
  set accBlocks := ((ring.drop (ring.length - win)).map Prod.fst).filter
    (pauseGateAccepts win tol D (ringValue D Prod.fst ring))
  set acc := accBlocks.map fun j => (j, ringValue D Prod.snd ring j - (j : ℝ) * D)
  have haccB : accBlocks = (lastBlocks win b).filter (pauseGateAccepts win tol D tcb) := by
    dsimp only [accBlocks, ring]
    rw [dcm_deviceRing_drop_map_fst win b tcb safeRep]
    exact List.filter_congr fun j hj => pauseGateAccepts_deviceRing_eq hj
  have hacc_mem_eq : ∀ j ∈ accBlocks, ringValue D Prod.snd ring j = safeRep j := fun j hj => by
    rw [haccB] at hj
    obtain ⟨h1, h2⟩ := (dcm_mem_lastBlocks_iff win b j).mp (List.mem_filter.mp hj).1
    exact dcm_ringValue_deviceRing_eq D Prod.snd
      ((dcm_mem_lastBlocks_iff (2 * win) b j).mpr ⟨by omega, h2⟩)
  obtain ⟨j_tail, hj_tail_icc, hj_tail_acc⟩ := htail
  have hj_tail_mem : j_tail ∈ accBlocks := by
    rw [haccB, List.mem_filter]
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj_tail_icc
    exact ⟨(dcm_mem_lastBlocks_iff win b j_tail).mpr ⟨by omega, h2⟩, hj_tail_acc⟩
  have hacc_ne : acc ≠ [] := List.ne_nil_of_mem (List.mem_map_of_mem hj_tail_mem)
  have hbRef_last_raw : acc.getLast? = some (acc.getLast hacc_ne) :=
    List.getLast?_eq_some_getLast hacc_ne
  rcases hpair_ref : acc.getLast hacc_ne with ⟨bRef, rRef⟩
  have hbRef_last : acc.getLast? = some (bRef, rRef) := by rw [hbRef_last_raw, hpair_ref]
  have hbRef_mem_accB : bRef ∈ accBlocks := by
    obtain ⟨j, hj, heq⟩ := List.mem_map.mp (List.mem_of_getLast? hbRef_last)
    cases heq; exact hj
  have hlast_le : ∀ j ∈ accBlocks, j ≤ bRef := fun j hj => by
    have hsorted : accBlocks.Pairwise (· < ·) := by
      rw [haccB]; exact (List.pairwise_lt_range').filter _
    have hlast_b : accBlocks.getLast? = some bRef := by
      have h1 : acc.getLast? = accBlocks.getLast?.map
          (fun j => (j, ringValue D Prod.snd ring j - (j : ℝ) * D)) := List.getLast?_map
      rw [hbRef_last] at h1
      cases hg : accBlocks.getLast? with
      | none => rw [hg] at h1; simp at h1
      | some b' => rw [hg] at h1; simp at h1; exact congrArg some h1.1.symm
    have hneB : accBlocks ≠ [] := List.ne_nil_of_mem hj
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hj
    have hbRef_eq : bRef = accBlocks[accBlocks.length - 1]'(Nat.sub_lt
        (List.length_pos_of_ne_nil hneB) Nat.zero_lt_one) := by
      rw [List.getLast?_eq_some_getLast hneB] at hlast_b
      exact (Option.some.inj hlast_b).symm.trans (List.getLast_eq_getElem hneB)
    rw [hbRef_eq]
    by_cases heq_i : i = accBlocks.length - 1
    · subst heq_i; exact le_rfl
    · exact (List.pairwise_iff_getElem.mp hsorted i (accBlocks.length - 1) hi _ (by omega)).le
  have hbRef_ge_tail : j_tail ≤ bRef := hlast_le j_tail hj_tail_mem
  have hbRef_le_b : bRef ≤ b := by
    rw [haccB] at hbRef_mem_accB
    exact ((dcm_mem_lastBlocks_iff win b bRef).mp (List.mem_filter.mp hbRef_mem_accB).1).2
  have hbRef_gap : b - bRef ≤ tailGap := by
    have h1 := (Finset.mem_Icc.mp hj_tail_icc).1; omega
  have haff_tr : ∀ i j, i ≤ j → |(trueRes j - trueRes i) - s₀ * (((j : ℝ) - (i : ℝ)) * D)|
      ≤ C_W * (((j : ℝ) - (i : ℝ)) * D) := fun i j hij => by
    have h1 := staticClockOk_devResidual_affine dep hh hd t₀
      ((i : ℝ) * D + sOff) ((j : ℝ) * D + sOff)
    have hdiff : ((j : ℝ) * D + sOff) - ((i : ℝ) * D + sOff) = ((j : ℝ) - (i : ℝ)) * D := by ring
    have hnn : 0 ≤ ((j : ℝ) - (i : ℝ)) * D :=
      mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hij)) hD.le
    rw [hdiff, abs_of_nonneg hnn] at h1
    have hsub_eq :
        (ch (PathSample.devTimeOf θ ω dep x t₀ ((j : ℝ) * D + sOff)) - ((j : ℝ) * D + sOff))
          - (ch (PathSample.devTimeOf θ ω dep x t₀ ((i : ℝ) * D + sOff)) - ((i : ℝ) * D + sOff))
        = trueRes j - trueRes i := by dsimp only [trueRes]; ring
    simpa only [ch, θ, ω, h, s₀, C_W, hsub_eq] using h1
  set nextSlow := updateSlowRing knobs.devSlowCap stride slowRing acc
  set slopeSrc := if (knobs.slowMinAnchors : ℕ) ≤ nextSlow.length then nextSlow else acc
  set slopes := halfWindowSlopes D slopeSrc
  set slope := if slopes.isEmpty then (0 : ℝ) else medianOf slopes
  have hslope_abs : |slope| ≤ maxRelSkew := by
    dsimp only [slope]
    by_cases hemp : slopes.isEmpty = true
    · rw [ite_eq_left hemp, abs_zero]; unfold maxRelSkew; norm_num
    · rw [ite_eq_right hemp]
      have hne : slopes ≠ [] := fun h => hemp (by simp [h])
      have hpos : 0 < slopes.length := List.length_pos_of_ne_nil hne
      have hfeq : slopes.filter (fun v => decide (-maxRelSkew ≤ v ∧ v ≤ maxRelSkew)) = slopes :=
        List.filter_eq_self.mpr fun v hv =>
          decide_eq_true_eq.mpr (abs_le.mp (dcm_halfWindowSlopes_abs_le D slopeSrc v hv))
      exact abs_le.mpr (medianOf_mem_Icc_of_majority hne (by rw [hfeq]; omega))
  have hslope_err : |slope - s₀| ≤ err_s := by
    calc |slope - s₀| ≤ |slope| + |s₀| := abs_sub _ _
      _ ≤ maxRelSkew + (Real.exp (2 * min maxClockLogRate (staticSkewCap z_sk)) - 1) :=
          add_le_add hslope_abs (staticDevRelSlope_abs_le dep hh hd)
  have herr_s_nn : 0 ≤ err_s := le_trans (abs_nonneg _) hslope_err
  set origs := acc.map fun (j, r) => r - slope * (((j : ℝ) - (bRef : ℝ)) * D)
  refine ⟨⟨bRef, medianOf origs, slope⟩, ?_, ?_⟩
  · unfold deviceFilterWithSlow; dsimp only
    have h1 : (List.map (fun j => (j, ringValue D Prod.snd ring j - (j : ℝ) * D))
        (List.filter (pauseGateAccepts win tol D (ringValue D Prod.fst ring))
          (List.map Prod.fst (List.drop (ring.length - win) ring)))) = acc := rfl
    rw [h1, hbRef_last]
  · have horigs_ne : origs ≠ [] := by simp [origs, hacc_ne]
    set origErr := ε_err + (err_s + C_W) * ((win : ℝ) * D)
    have hclean_orig : ∀ j ∈ accBlocks, |safeRep j - (j : ℝ) * D - trueRes j| ≤ ε_err →
        trueRes bRef - origErr
          ≤ (ringValue D Prod.snd ring j - (j : ℝ) * D) - slope * (((j : ℝ) - (bRef : ℝ)) * D)
        ∧ (ringValue D Prod.snd ring j - (j : ℝ) * D) - slope * (((j : ℝ) - (bRef : ℝ)) * D)
          ≤ trueRes bRef + origErr := fun j hj hce => by
      rw [hacc_mem_eq j hj]
      have hj_le_bRef : j ≤ bRef := hlast_le j hj
      have hj_lo : b + 1 - win ≤ j := by
        rw [haccB] at hj; exact ((dcm_mem_lastBlocks_iff win b j).mp (List.mem_filter.mp hj).1).1
      have hdist_le : ((bRef : ℝ) - (j : ℝ)) * D ≤ (win : ℝ) * D := by
        have h1 : ((bRef - j : ℕ) : ℝ) ≤ (win : ℝ) := by exact_mod_cast (show bRef - j ≤ win by
          omega)
        rw [Nat.cast_sub hj_le_bRef] at h1
        exact mul_le_mul_of_nonneg_right h1 hD.le
      have hdist_nn : 0 ≤ ((bRef : ℝ) - (j : ℝ)) * D :=
        mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hj_le_bRef)) hD.le
      have hsplit : (safeRep j - (j : ℝ) * D) - slope * (((j : ℝ) - (bRef : ℝ)) * D) - trueRes bRef
          = (safeRep j - (j : ℝ) * D - trueRes j)
            - ((trueRes bRef - trueRes j) - s₀ * (((bRef : ℝ) - (j : ℝ)) * D))
            + (slope - s₀) * (((bRef : ℝ) - (j : ℝ)) * D) := by ring
      have habs : |(safeRep j - (j : ℝ) * D) - slope * (((j : ℝ) - (bRef : ℝ)) * D) - trueRes bRef|
          ≤ origErr := by
        rw [hsplit]
        calc _ ≤ |(safeRep j - (j : ℝ) * D - trueRes j)
                - ((trueRes bRef - trueRes j) - s₀ * (((bRef : ℝ) - (j : ℝ)) * D))|
              + |(slope - s₀) * (((bRef : ℝ) - (j : ℝ)) * D)| := abs_add_le _ _
          _ ≤ (|safeRep j - (j : ℝ) * D - trueRes j|
              + |(trueRes bRef - trueRes j) - s₀ * (((bRef : ℝ) - (j : ℝ)) * D)|)
              + |slope - s₀| * (((bRef : ℝ) - (j : ℝ)) * D) := by
                rw [abs_mul, abs_of_nonneg hdist_nn]
                exact add_le_add_left (abs_sub _ _) _
          _ ≤ (ε_err + C_W * (((bRef : ℝ) - (j : ℝ)) * D))
              + err_s * (((bRef : ℝ) - (j : ℝ)) * D) :=
                add_le_add (add_le_add hce (haff_tr j bRef hj_le_bRef))
                  (mul_le_mul_of_nonneg_right hslope_err hdist_nn)
          _ = ε_err + (err_s + C_W) * (((bRef : ℝ) - (j : ℝ)) * D) := by ring
          _ ≤ ε_err + (err_s + C_W) * ((win : ℝ) * D) :=
              add_le_add_right (mul_le_mul_of_nonneg_left hdist_le
                (add_nonneg herr_s_nn (staticWanderSlopeCap_nonneg z_w z_sk))) _
      exact abs_le.mp habs |> fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩
    have horigs_maj : origs.length / 2
        < (origs.filter fun v =>
            decide (trueRes bRef - origErr ≤ v ∧ v ≤ trueRes bRef + origErr)).length := by
      have hlen_o : origs.length = accBlocks.length := by simp [origs, acc]
      have hlen_le : accBlocks.length ≤ win := by
        rw [haccB]
        calc ((lastBlocks win b).filter _).length ≤ (lastBlocks win b).length :=
              List.length_filter_le _ _
          _ = b + 1 - (b + 1 - win) := by unfold lastBlocks; exact List.length_range'
          _ ≤ win := by omega
      have hfilt_ge : ((Finset.Icc (b + 1 - win) b).filter fun j =>
            pauseGateAccepts win tol D tcb j = true
              ∧ |safeRep j - (j : ℝ) * D - trueRes j| ≤ ε_err).card
          ≤ (origs.filter fun v =>
              decide (trueRes bRef - origErr ≤ v ∧ v ≤ trueRes bRef + origErr)).length := by
        let f : ℕ → ℝ := fun j =>
          (ringValue D Prod.snd ring j - (j : ℝ) * D) - slope * (((j : ℝ) - (bRef : ℝ)) * D)
        have ho_eq : origs = accBlocks.map f := by dsimp only [origs, acc]; rw [List.map_map]; rfl
        rw [ho_eq, List.filter_map, List.length_map]
        have hnodup : accBlocks.Nodup := by rw [haccB]; exact (List.nodup_range').filter _
        rw [← List.toFinset_card_of_nodup (hnodup.filter _)]
        refine Finset.card_le_card fun j hj => ?_
        obtain ⟨hj_icc, hj_acc, hj_ce⟩ := Finset.mem_filter.mp hj
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj_icc
        have hj_in : j ∈ accBlocks := by
          rw [haccB, List.mem_filter]
          exact ⟨(dcm_mem_lastBlocks_iff win b j).mpr ⟨h1, h2⟩, hj_acc⟩
        rw [List.mem_toFinset, List.mem_filter]
        exact ⟨hj_in, decide_eq_true_eq.mpr (hclean_orig j hj_in hj_ce)⟩
      dsimp only [win] at hfilt_ge hlen_le; omega
    have horig_err : |medianOf origs - trueRes bRef| ≤ origErr := by
      have hm := medianOf_mem_Icc_of_majority horigs_ne horigs_maj
      exact abs_le.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩
    intro nomT _
    have haff_nom := staticClockOk_devResidual_affine dep hh hd t₀
      ((bRef : ℝ) * D + sOff) (nomT + sOff)
    have hdiff_nom : (nomT + sOff) - ((bRef : ℝ) * D + sOff) = nomT - (bRef : ℝ) * D := by ring
    rw [hdiff_nom] at haff_nom
    have hsplit : medianOf origs + nomT + slope * (nomT - (bRef : ℝ) * D)
          - ch (PathSample.devTimeOf θ ω dep x t₀ (nomT + sOff))
        = (medianOf origs - trueRes bRef)
          - ((ch (PathSample.devTimeOf θ ω dep x t₀ (nomT + sOff)) - (nomT + sOff))
              - (ch (PathSample.devTimeOf θ ω dep x t₀ ((bRef : ℝ) * D + sOff))
                - ((bRef : ℝ) * D + sOff))
              - s₀ * (nomT - (bRef : ℝ) * D))
          + (slope - s₀) * (nomT - (bRef : ℝ) * D) := by
      dsimp only [trueRes]; ring
    have hdist_nom : |nomT - (bRef : ℝ) * D| ≤ (tailGap : ℝ) * D + |nomT - (b : ℝ) * D| := by
      have h1 : nomT - (bRef : ℝ) * D = (nomT - (b : ℝ) * D) + ((b : ℝ) - (bRef : ℝ)) * D := by ring
      rw [h1]
      have hbg : |((b : ℝ) - (bRef : ℝ)) * D| ≤ (tailGap : ℝ) * D := by
        have hnn : 0 ≤ ((b : ℝ) - (bRef : ℝ)) * D :=
          mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hbRef_le_b)) hD.le
        rw [abs_of_nonneg hnn]
        have hle : ((b - bRef : ℕ) : ℝ) ≤ (tailGap : ℝ) := by exact_mod_cast hbRef_gap
        rw [Nat.cast_sub hbRef_le_b] at hle
        exact mul_le_mul_of_nonneg_right hle hD.le
      linarith [abs_add_le (nomT - (b : ℝ) * D) (((b : ℝ) - (bRef : ℝ)) * D)]
    rw [hsplit]
    calc _ ≤ |(medianOf origs - trueRes bRef)
              - ((ch (PathSample.devTimeOf θ ω dep x t₀ (nomT + sOff)) - (nomT + sOff))
                - (ch (PathSample.devTimeOf θ ω dep x t₀ ((bRef : ℝ) * D + sOff))
                  - ((bRef : ℝ) * D + sOff))
                - s₀ * (nomT - (bRef : ℝ) * D))|
            + |(slope - s₀) * (nomT - (bRef : ℝ) * D)| := abs_add_le _ _
      _ ≤ (|medianOf origs - trueRes bRef|
            + |(ch (PathSample.devTimeOf θ ω dep x t₀ (nomT + sOff)) - (nomT + sOff))
              - (ch (PathSample.devTimeOf θ ω dep x t₀ ((bRef : ℝ) * D + sOff))
                - ((bRef : ℝ) * D + sOff))
              - s₀ * (nomT - (bRef : ℝ) * D)|)
            + |slope - s₀| * |nomT - (bRef : ℝ) * D| := by
              rw [abs_mul]; exact add_le_add_left (abs_sub _ _) _
      _ ≤ (origErr + C_W * |nomT - (bRef : ℝ) * D|) + err_s * |nomT - (bRef : ℝ) * D| :=
          add_le_add (add_le_add horig_err haff_nom)
            (mul_le_mul_of_nonneg_right hslope_err (abs_nonneg _))
      _ = ε_err + (err_s + C_W) * ((win : ℝ) * D + |nomT - (bRef : ℝ) * D|) := by
          dsimp only [origErr]; ring
      _ ≤ ε_err + (err_s + C_W) * (((win + tailGap : ℕ) : ℝ) * D + |nomT - (b : ℝ) * D|) := by
          have hnn := add_nonneg herr_s_nn (staticWanderSlopeCap_nonneg z_w z_sk)
          have hcast : ((win + tailGap : ℕ) : ℝ) * D = (win : ℝ) * D + (tailGap : ℝ) * D := by
            push_cast; ring
          rw [hcast]
          exact add_le_add_right (mul_le_mul_of_nonneg_left (by linarith) hnn) _

/-- Fixed-`ξ_os ≤ z_os` clean report-error ceiling (`devChernoffErrCore`). -/
def devChernoffErrCore (z_os z_r z_q z_p z_g P_h : ℝ) : ℝ :=
  (1 / 10000) * Real.exp (1 + (2 / 5) * z_r) * z_g
    + (1 / 4000) * Real.exp ((1 / 2) * z_q)
    + (1 / 200) * Real.exp ((3 / 5) * z_os + (2 / 5) * z_p) * P_h

theorem devChernoffErrCore_nonneg {z_os z_r z_q z_p z_g P_h : ℝ} (hzg : 0 ≤ z_g) (hP : 0 ≤ P_h) :
    0 ≤ devChernoffErrCore z_os z_r z_q z_p z_g P_h := by
  unfold devChernoffErrCore; positivity

/-- Deterministic bound on `|devTotalReportErr|` for a clean block under `p.1 (.xiHostOs h) ≤ z_os`.
-/
theorem devTotalReportErr_abs_le_of_clean (dep : Deployment H R) (x : Option (Fin R))
    (p : UnifiedSpace H R) {j : ℕ} {t0 q : Time} {z_os z_r z_q z_o z_p z_g P_h : ℝ}
    (hxos : p.1 (.xiHostOs (PathSample.devHost dep x)) ≤ z_os)
    (hr_le : p.1 (.devRegimeParam x 2 (PathSample.hostRegime (extractHyper p.1)
      (PathSample.devHost dep x) t0)) ≤ z_r)
    (ho_le : p.1 (.devRegimeParam x 4 (PathSample.hostRegime (extractHyper p.1)
      (PathSample.devHost dep x) t0)) ≤ z_o)
    (hp_le : p.1 (.devRegimeParam x 6 (PathSample.hostRegime (extractHyper p.1)
      (PathSample.devHost dep x) t0)) ≤ z_p)
    (hq_le : p.1 (.devQuantStepG x) ≤ z_q)
    (hgp : |stationaryPath 1 1 (p.2 (.devReportGP x))
      (t0 / PathSample.logNorm (Real.log 2) (3 / 5) (p.1 (.devReportTimeG x)))| ≤ z_g)
    (hout : devOutProbAtThreshold z_os z_o ≤ p.2 (.devOutU x j))
    (hbl : backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2)
      (PathSample.devHost dep x)) q ≤ P_h)
    (hbias : ¬ 0 < backlog (PathSample.devBiasEp (extractHyper p.1) (extractDyn p.2) dep x) t0) :
    |PathSample.devTotalReportErr (extractHyper p.1) (extractDyn p.2) dep x j t0 q|
      ≤ devChernoffErrCore z_os z_r z_q z_p z_g P_h := by
  set θ := extractHyper p.1; set ω := extractDyn p.2; set h := PathSample.devHost dep x
  set m := PathSample.hostRegime θ h t0
  unfold PathSample.devTotalReportErr; dsimp only
  have hgp_bd : |PathSample.logNorm (Real.log (1 / 10000)) (2 / 5) (θ (.devRegimeParam x 2 m))
      * Real.exp (sigmoid (-1 / 2 + (1 / 2) * θ (.devRegimeParam x 3 m))
        * Real.tanh (PathSample.devGP θ x 1 t0))
      * ω (.devReportGP x) (t0 / PathSample.logNorm (Real.log 2) (3 / 5) (θ (.devReportTimeG x)))|
      ≤ (1 / 10000) * Real.exp (1 + (2 / 5) * z_r) * z_g := by
    rw [abs_mul, abs_mul, abs_of_pos (PathSample.logNorm_pos _ _ _), abs_of_pos (Real.exp_pos _)]
    have hst : sigmoid (-1 / 2 + (1 / 2) * θ (.devRegimeParam x 3 m))
        * Real.tanh (PathSample.devGP θ x 1 t0) ≤ 1 := by
      have h1 : 0 ≤ sigmoid (-1 / 2 + (1 / 2) * θ (.devRegimeParam x 3 m)) :=
        (sigmoid_pos _).le
      have h2 : sigmoid (-1 / 2 + (1 / 2) * θ (.devRegimeParam x 3 m)) ≤ 1 := by
        unfold sigmoid
        exact inv_le_one_of_one_le₀
          (by linarith [Real.exp_pos (-(-1 / 2 + (1 / 2) * θ (.devRegimeParam x 3 m)))])
      have h3 : Real.tanh (PathSample.devGP θ x 1 t0) ≤ 1 := (abs_le.mp (abs_tanh_le_one _)).2
      nlinarith
    have hcoef : PathSample.logNorm (Real.log (1 / 10000)) (2 / 5) (θ (.devRegimeParam x 2 m))
        * Real.exp (sigmoid (-1 / 2 + (1 / 2) * θ (.devRegimeParam x 3 m))
          * Real.tanh (PathSample.devGP θ x 1 t0))
        ≤ (1 / 10000) * Real.exp (1 + (2 / 5) * z_r) := by
      unfold PathSample.logNorm
      rw [Real.exp_add, Real.exp_log (by norm_num), mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      change (2 / 5) * p.1 (.devRegimeParam x 2 m) + _ ≤ _
      linarith
    exact mul_le_mul hcoef hgp (abs_nonneg _) (by positivity)
  have hq_bd : |PathSample.logNorm (Real.log (1 / 2000)) (1 / 2) (θ (.devQuantStepG x))
      * (Int.fract (t0 / PathSample.logNorm (Real.log (1 / 2000)) (1 / 2) (θ (.devQuantStepG x))
          + ω (.devQuantU x 0)) - 1 / 2)|
      ≤ (1 / 4000) * Real.exp ((1 / 2) * z_q) := by
    rw [abs_mul, abs_of_pos (PathSample.logNorm_pos _ _ _)]
    have hfr : |Int.fract (t0 / PathSample.logNorm (Real.log (1 / 2000)) (1 / 2)
          (θ (.devQuantStepG x)) + ω (.devQuantU x 0)) - 1 / 2| ≤ 1 / 2 := by
      rw [abs_le]
      exact ⟨by linarith [Int.fract_nonneg (t0 / PathSample.logNorm (Real.log (1 / 2000)) (1 / 2)
          (θ (.devQuantStepG x)) + ω (.devQuantU x 0))],
        by linarith [Int.fract_lt_one (t0 / PathSample.logNorm (Real.log (1 / 2000)) (1 / 2)
          (θ (.devQuantStepG x)) + ω (.devQuantU x 0))]⟩
    have hqs : PathSample.logNorm (Real.log (1 / 2000)) (1 / 2) (θ (.devQuantStepG x))
        ≤ (1 / 2000) * Real.exp ((1 / 2) * z_q) := by
      unfold PathSample.logNorm
      rw [Real.exp_add, Real.exp_log (by norm_num)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        change (1 / 2) * p.1 (.devQuantStepG x) ≤ _; linarith)) (by norm_num)
    calc _ ≤ ((1 / 2000) * Real.exp ((1 / 2) * z_q)) * (1 / 2) :=
          mul_le_mul hqs hfr (abs_nonneg _) (by positivity)
      _ = (1 / 4000) * Real.exp ((1 / 2) * z_q) := by ring
  have hout_eq0 : (if ω (.devOutU x j) < (1 / 2) * sigmoid ((-5
        + (2 / 5) * PathSample.xiOs θ h + (3 / 10) * θ (.devRegimeParam x 4 m))
        + (1 / 2) * Real.tanh (PathSample.devGP θ x 2 t0))
      then PathSample.logNorm (Real.log 1) (3 / 5) (θ (.devRegimeParam x 5 m))
        * ω (.devOutJumpG x j)
      else 0) = 0 := by
    refine ite_eq_right fun hlt => False.elim ?_
    have ht1 : Real.tanh (PathSample.devGP θ x 2 t0) ≤ 1 := (abs_le.mp (abs_tanh_le_one _)).2
    have hsig : ∀ {a b : ℝ}, a ≤ b → sigmoid a ≤ sigmoid b := fun {a b} hab => by
      unfold sigmoid
      exact inv_anti₀ (by positivity) (by linarith [Real.exp_le_exp.mpr (neg_le_neg hab)])
    have hprob_le : (1 / 2) * sigmoid ((-5 + (2 / 5) * PathSample.xiOs θ h
          + (3 / 10) * θ (.devRegimeParam x 4 m)) + (1 / 2) * Real.tanh (PathSample.devGP θ x 2 t0))
        ≤ devOutProbAtThreshold z_os z_o := by
      unfold devOutProbAtThreshold
      refine mul_le_mul_of_nonneg_left (hsig ?_) (by norm_num)
      change (-5 + (2 / 5) * p.1 (.xiHostOs h) + (3 / 10) * p.1 (.devRegimeParam x 4 m)) + _ ≤ _
      linarith
    change p.2 (.devOutU x j) < _ at hlt; linarith
  have hpb_bd : |(PathSample.logNorm (Real.log (1 / 200) + (3 / 5) * PathSample.xiOs θ h) (2 / 5)
        (θ (.devRegimeParam x 6 m)) * Real.tanh (θ (.devRegimeParam x 7 m)))
      * backlog (PathSample.hostPaused θ ω h) q|
      ≤ (1 / 200) * Real.exp ((3 / 5) * z_os + (2 / 5) * z_p) * P_h := by
    rw [abs_mul, abs_mul, abs_of_pos (PathSample.logNorm_pos _ _ _),
      abs_of_nonneg (backlog_nonneg _ _)]
    have hln : PathSample.logNorm (Real.log (1 / 200) + (3 / 5) * PathSample.xiOs θ h) (2 / 5)
          (θ (.devRegimeParam x 6 m))
        ≤ (1 / 200) * Real.exp ((3 / 5) * z_os + (2 / 5) * z_p) := by
      unfold PathSample.logNorm
      rw [add_assoc, Real.exp_add, Real.exp_log (by norm_num)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      change (3 / 5) * p.1 (.xiHostOs h) + (2 / 5) * p.1 (.devRegimeParam x 6 m) ≤ _
      linarith
    have hcoef : PathSample.logNorm (Real.log (1 / 200) + (3 / 5) * PathSample.xiOs θ h) (2 / 5)
          (θ (.devRegimeParam x 6 m)) * |Real.tanh (θ (.devRegimeParam x 7 m))|
        ≤ (1 / 200) * Real.exp ((3 / 5) * z_os + (2 / 5) * z_p) :=
      (mul_le_of_le_one_right (PathSample.logNorm_pos _ _ _).le (abs_tanh_le_one _)).trans hln
    exact mul_le_mul hcoef hbl (backlog_nonneg _ _) (by positivity)
  have hbias_eq0 : PathSample.devBiasStep θ ω dep x t0 = 0 := by
    unfold PathSample.devBiasStep; dsimp only; exact ite_eq_right hbias
  rw [hout_eq0, hbias_eq0, add_zero, add_zero]
  have htri : ∀ a₁ a₂ a₃ : ℝ, |a₁ + a₂ + a₃| ≤ |a₁| + |a₂| + |a₃| := fun a₁ a₂ a₃ => by
    linarith [abs_add_le (a₁ + a₂) a₃, abs_add_le a₁ a₂]
  exact (htri _ _ _).trans (by unfold devChernoffErrCore; linarith)

/-! ### `devSlowAllPushes` / `devSlowTail` measurability and spacing helpers -/

/-- Composition of a right-continuous measurable process `X` with any measurable random time `τ`. -/
theorem measurable_rightCont_comp_dcm {α : Type*} [MeasurableSpace α]
    {X : α → Time → ℝ} {τ : α → Time}
    (hrc : ∀ a u, ContinuousWithinAt (X a) (Set.Ici u) u)
    (hX_m : ∀ u, Measurable fun a => X a u) (hτ_m : Measurable τ) :
    Measurable fun a => X a (τ a) := by
  let r : ℕ → α → Time := fun n a => (((Int.floor ((2 : ℝ) ^ n * τ a) + 1 : ℤ) : ℝ) / (2 : ℝ) ^ n)
  have hr_ge : ∀ n a, τ a ≤ r n a := fun n a => by
    dsimp only [r]
    have h1 : (2 : ℝ) ^ n * τ a < (Int.floor ((2 : ℝ) ^ n * τ a) : ℝ) + 1 := Int.lt_floor_add_one _
    have hp : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [le_div_iff₀ hp]; push_cast; linarith
  have hr_lim : ∀ a, Tendsto (fun n => r n a) atTop (𝓝[Set.Ici (τ a)] (τ a)) := fun a => by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n => hr_ge n a⟩
    have hdiff : ∀ n : ℕ, |r n a - τ a| ≤ 1 / (2 : ℝ) ^ n := fun n => by
      dsimp only [r]
      have hp : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hlo := Int.floor_le ((2 : ℝ) ^ n * τ a)
      have hhi := Int.lt_floor_add_one ((2 : ℝ) ^ n * τ a)
      rw [abs_of_nonneg (sub_nonneg.mpr (hr_ge n a))]
      have h1 : (((Int.floor ((2 : ℝ) ^ n * τ a) + 1 : ℤ) : ℝ)) / (2 : ℝ) ^ n - τ a
          = ((Int.floor ((2 : ℝ) ^ n * τ a) : ℝ) + 1 - (2 : ℝ) ^ n * τ a) / (2 : ℝ) ^ n := by
        rw [Int.cast_add, Int.cast_one]; field_simp [hp.ne']
      rw [h1]
      exact div_le_div_of_nonneg_right (by linarith) hp.le
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have hpow : (1 / (2 : ℝ) ^ n) ≤ (1 / 2 : ℝ) ^ N := by
      rw [one_div_pow]
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) hn)
    linarith [hdiff n, hpow, hN]
  have hfn_m : ∀ n : ℕ, Measurable fun a => X a (r n a) := fun n => by
    let idx : α → ℤ := fun a => Int.floor ((2 : ℝ) ^ n * τ a) + 1
    have hidx_m : Measurable idx := ((measurable_const.mul hτ_m).floor).add measurable_const
    intro s hs
    have heq : (fun a => X a (r n a)) ⁻¹' s
        = ⋃ k : ℤ, ({a | idx a = k} ∩ {a | X a ((k : ℝ) / (2 : ℝ) ^ n) ∈ s}) := by
      ext a; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun h => ⟨idx a, rfl, h⟩, fun ⟨k, hk, h⟩ => by
        change X a ((idx a : ℝ) / (2 : ℝ) ^ n) ∈ s; rw [hk]; exact h⟩
    rw [heq]
    exact MeasurableSet.iUnion fun k =>
      (hidx_m (measurableSet_singleton k)).inter (hX_m ((k : ℝ) / (2 : ℝ) ^ n) hs)
  exact measurable_of_tendsto_metrizable hfn_m
    (tendsto_pi_nhds.mpr fun a => (hrc a (τ a)).tendsto.comp (hr_lim a))

/-- Measurability of `pauseGateAccepts` on a measurable callback-reading sequence. -/
theorem measurable_pauseGateAccepts_bool {α : Type*} [MeasurableSpace α]
    {win : ℕ} {tol D : ℝ} {tcb : α → ℕ → ℝ} (htcb : ∀ k, Measurable fun a => tcb a k) (k : ℕ) :
    Measurable fun a => pauseGateAccepts win tol D (tcb a) k := by
  classical
  have hm_env : Measurable fun a : α =>
      slidingMinEnv win (fun j => tcb a j - (j : ℝ) * D) k := by
    unfold slidingMinEnv
    have hinf : ∀ (s : Finset ℕ) (hs : s.Nonempty),
        Measurable fun a : α => s.inf' hs (fun j => tcb a j - (j : ℝ) * D) := by
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton j =>
          have h1 : (fun a : α => ({j} : Finset ℕ).inf' _ (fun j => tcb a j - (j : ℝ) * D))
              = fun a => tcb a j - (j : ℝ) * D :=
            funext fun a => Finset.inf'_singleton (f := fun j => tcb a j - (j : ℝ) * D)
          rw [h1]; exact (htcb j).sub measurable_const
      | cons j s hj hs ih =>
          have h1 : (fun a : α => (Finset.cons j s hj).inf' _ (fun j => tcb a j - (j : ℝ) * D))
              = fun a => min (tcb a j - (j : ℝ) * D)
                  (s.inf' hs (fun j => tcb a j - (j : ℝ) * D)) :=
            funext fun a => Finset.inf'_cons (f := fun j => tcb a j - (j : ℝ) * D) hs
          rw [h1]; exact ((htcb j).sub measurable_const).min ih
    exact hinf _ _
  have hset : MeasurableSet {a : α | pauseGateAccepts win tol D (tcb a) k = true} := by
    unfold pauseGateAccepts
    simp only [decide_eq_true_eq]
    exact measurableSet_le (((htcb k).sub measurable_const).sub hm_env) measurable_const
  intro s _
  have hpre : (fun a => pauseGateAccepts win tol D (tcb a) k) ⁻¹' s
      = (if true ∈ s then {a | pauseGateAccepts win tol D (tcb a) k = true} else ∅)
        ∪ (if false ∈ s then {a | pauseGateAccepts win tol D (tcb a) k = true}ᶜ else ∅) := by
    ext a; simp only [Set.mem_preimage, Set.mem_union]
    cases hb : pauseGateAccepts win tol D (tcb a) k <;>
      by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;> simp [ht, hf, hb]
  rw [hpre]
  have hs1 : MeasurableSet (if true ∈ s then {a | pauseGateAccepts win tol D (tcb a) k = true}
      else ∅) := by split_ifs <;> [exact hset; exact MeasurableSet.empty]
  have hs2 : MeasurableSet (if false ∈ s then {a | pauseGateAccepts win tol D (tcb a) k = true}ᶜ
      else ∅) := by split_ifs <;> [exact hset.compl; exact MeasurableSet.empty]
  exact hs1.union hs2

/-- Level-set measurability of `devSlowAllPushes` for every target list `l : List ℕ`. -/
theorem measurableSet_devSlowAllPushes_eq {α : Type*} [MeasurableSpace α]
    {stride win : ℕ} {tol D : ℝ} {tcb : α → ℕ → ℝ} (htcb : ∀ k, Measurable fun a => tcb a k)
    (M : ℕ) :
    ∀ l : List ℕ, MeasurableSet {a : α | devSlowAllPushes stride win tol D (tcb a) M = l} := by
  induction M with
  | zero =>
      intro l
      by_cases hl : ([] : List ℕ) = l
      · subst hl; simp [devSlowAllPushes]
      · have he : {a : α | devSlowAllPushes stride win tol D (tcb a) 0 = l} = ∅ := by
          ext a; simp [devSlowAllPushes, hl]
        rw [he]; exact MeasurableSet.empty
  | succ m ih =>
      intro l
      let canPush : List ℕ → Bool := fun prev =>
        match prev.getLast? with
        | none => true
        | some bLast => decide (bLast + stride ≤ m)
      have hacc_m : MeasurableSet {a : α | pauseGateAccepts win tol D (tcb a) m = true} :=
        (measurable_pauseGateAccepts_bool htcb m) (measurableSet_singleton true)
      have hstep : ∀ a : α, devSlowAllPushes stride win tol D (tcb a) (m + 1) = l ↔
          ∃ prev : List ℕ, devSlowAllPushes stride win tol D (tcb a) m = prev
            ∧ ((pauseGateAccepts win tol D (tcb a) m = true ∧ canPush prev = true ∧ prev ++ [m] = l)
              ∨ (¬ (pauseGateAccepts win tol D (tcb a) m = true ∧ canPush prev = true)
                  ∧ prev = l)) := fun a => by
        set prev0 := devSlowAllPushes stride win tol D (tcb a) m
        have hunf : devSlowAllPushes stride win tol D (tcb a) (m + 1)
            = if pauseGateAccepts win tol D (tcb a) m = true ∧ canPush prev0 = true
              then prev0 ++ [m] else prev0 := rfl
        constructor
        · intro heq
          refine ⟨prev0, rfl, ?_⟩
          rw [hunf] at heq
          by_cases hc : pauseGateAccepts win tol D (tcb a) m = true ∧ canPush prev0 = true
          · left; rw [ite_eq_left hc] at heq; exact ⟨hc.1, hc.2, heq⟩
          · right; rw [ite_eq_right hc] at heq; exact ⟨hc, heq⟩
        · rintro ⟨prev, hprev, ⟨h1, h2, h3⟩ | ⟨hnc, h3⟩⟩
          · have hp : prev = prev0 := hprev.symm; subst hp
            rw [hunf, ite_eq_left ⟨h1, h2⟩, h3]
          · have hp : prev = prev0 := hprev.symm; subst hp
            rw [hunf, ite_eq_right hnc, h3]
      have heq : {a : α | devSlowAllPushes stride win tol D (tcb a) (m + 1) = l}
          = ⋃ prev : List ℕ,
              ({a | devSlowAllPushes stride win tol D (tcb a) m = prev}
                ∩ (({a | pauseGateAccepts win tol D (tcb a) m = true}
                    ∩ {a | canPush prev = true ∧ prev ++ [m] = l})
                  ∪ ({a | ¬ (pauseGateAccepts win tol D (tcb a) m = true ∧ canPush prev = true)}
                    ∩ {a | prev = l}))) := by
        ext a; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_union]
        rw [hstep a]
      rw [heq]
      refine MeasurableSet.iUnion fun prev => ?_
      have hneg : {a : α | ¬ (pauseGateAccepts win tol D (tcb a) m = true ∧ canPush prev = true)}
          = ({a | pauseGateAccepts win tol D (tcb a) m = true}
              ∩ {a | canPush prev = true})ᶜ := by
        ext a; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_inter_iff]
      have hm_neg : MeasurableSet
          {a : α | ¬ (pauseGateAccepts win tol D (tcb a) m = true ∧ canPush prev = true)} := by
        rw [hneg]; exact (hacc_m.inter (MeasurableSet.const _)).compl
      exact (ih prev).inter ((hacc_m.inter (MeasurableSet.const _)).union
        (hm_neg.inter (MeasurableSet.const _)))

/-- **Freshness-clipped `slowRing` anchor tail (`devSlowTail`):**
the last `M` pushes of `devSlowAllPushes ... (b₀ + L_exit)` filtered to `≥ k₀`. -/
def devSlowTail (stride win : ℕ) (tol D : ℝ) (tcb : ℕ → ℝ) (b₀ L_exit k₀ M : ℕ) : List ℕ :=
  let ps := devSlowAllPushes stride win tol D tcb (b₀ + L_exit)
  (ps.drop (ps.length - M)).filter fun j => decide (k₀ ≤ j)

private theorem dcm_devSlowAllPushes_props {stride win : ℕ} {tol D : ℝ} {tcb : ℕ → ℝ} :
    ∀ k, (∀ x ∈ devSlowAllPushes stride win tol D tcb k, x < k)
      ∧ (∀ i (hi : i + 1 < (devSlowAllPushes stride win tol D tcb k).length),
          (devSlowAllPushes stride win tol D tcb k)[i] + stride
            ≤ (devSlowAllPushes stride win tol D tcb k)[i + 1]) := by
  intro k
  induction k with
  | zero => exact ⟨fun _ h => by simp [devSlowAllPushes] at h, fun _ hi => by
      simp [devSlowAllPushes] at hi⟩
  | succ m ih =>
      obtain ⟨ih_lt, ih_gap⟩ := ih
      set prev := devSlowAllPushes stride win tol D tcb m
      set canPush := match prev.getLast? with
        | none => true
        | some bLast => decide (bLast + stride ≤ m)
      by_cases hc : pauseGateAccepts win tol D tcb m = true ∧ canPush = true
      · have heq : devSlowAllPushes stride win tol D tcb (m + 1) = prev ++ [m] := by
          unfold devSlowAllPushes; exact ite_eq_left hc
        simp_rw [heq]
        refine ⟨fun x hx => ?_, fun i hi => ?_⟩
        · rcases List.mem_append.mp hx with hx' | hx'
          · exact Nat.lt_succ_of_lt (ih_lt x hx')
          · simp only [List.mem_singleton] at hx'; subst hx'; exact Nat.lt_succ_self x
        · rw [List.length_append, List.length_singleton] at hi
          by_cases hlt : i + 1 < prev.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
            exact ih_gap i hlt
          · have hi_eq : i + 1 = prev.length := by omega
            have hne : prev ≠ [] := fun h => by simp [h] at hi_eq
            have hlast : prev.getLast? = some prev[i] := by
              rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem hne]
              congr 2; omega
            have hcp : canPush = true := hc.2
            dsimp only [canPush] at hcp; rw [hlast] at hcp
            have hstep : prev[i] + stride ≤ m := decide_eq_true_eq.mp hcp
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            simp [show i + 1 - prev.length = 0 by omega, hstep]
      · have heq : devSlowAllPushes stride win tol D tcb (m + 1) = prev := by
          unfold devSlowAllPushes; exact ite_eq_right hc
        simp_rw [heq]
        exact ⟨fun x hx => Nat.lt_succ_of_lt (ih_lt x hx), ih_gap⟩

private theorem dcm_filter_stride_gap {stride : ℕ} {l : List ℕ} (p : ℕ → Bool)
    (hgap : ∀ i (hi : i + 1 < l.length), l[i] + stride ≤ l[i + 1]) :
    ∀ i (hi : i + 1 < (l.filter p).length),
      (l.filter p)[i] + stride ≤ (l.filter p)[i + 1] := by
  have hpair : l.Pairwise fun a b => a + stride ≤ b := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hrec : ∀ d (hd : i + d + 1 < l.length), l[i] + stride ≤ l[i + d + 1] := by
      intro d
      induction d with
      | zero => intro hd; exact hgap i hd
      | succ d ih =>
          intro hd
          have h1 := ih (by omega)
          have h2 := hgap (i + d + 1) (by omega)
          have hidx : l[i + (d + 1) + 1]'hd = l[i + d + 1 + 1]'(by omega) := by congr 1
          rw [hidx]; omega
    have hd : j = i + (j - i - 1) + 1 := by omega
    have h1 := hrec (j - i - 1) (by omega)
    simpa only [← hd] using h1
  have hf := hpair.filter p
  intro i hi
  exact List.pairwise_iff_getElem.mp hf i (i + 1) (by omega) hi (by omega)

/-- Structural properties of `devSlowTail`: cardinality, range, bounds, strided spacing, and
subset containment of every fresh `devSlowRingAt` anchor across `[b₀, b₀ + L_exit)`. -/
theorem devSlowTail_props (slowCap : ℕ+) {stride win b₀ L_exit k₀ : ℕ}
    (hstr : 1 ≤ stride) (hwin : 1 ≤ win) (tol D : ℝ) (tcb rep : ℕ → ℝ) :
    let M := (slowCap : ℕ) + L_exit / stride + 1
    let tl := devSlowTail stride win tol D tcb b₀ L_exit k₀ M
    tl.toFinset.card ≤ M
      ∧ tl.toFinset ⊆ Finset.range (b₀ + L_exit)
      ∧ (∀ i : Fin tl.length, k₀ ≤ tl[i] ∧ tl[i] < b₀ + L_exit)
      ∧ (∀ j (hj : j + 1 < tl.length), tl[j] + stride ≤ tl[j + 1])
      ∧ (∀ b, b₀ ≤ b → b < b₀ + L_exit →
          ∀ e ∈ devSlowRingAt slowCap stride win tol D tcb rep (b + 1),
            k₀ ≤ e.1 → e.1 ∈ tl) := by
  intro M tl
  set ps := devSlowAllPushes stride win tol D tcb (b₀ + L_exit)
  obtain ⟨hps_lt, hps_gap⟩ := dcm_devSlowAllPushes_props (stride := stride) (win := win)
    (tol := tol) (D := D) (tcb := tcb) (b₀ + L_exit)
  have hdrop_gap : ∀ i (hi : i + 1 < (ps.drop (ps.length - M)).length),
      (ps.drop (ps.length - M))[i] + stride ≤ (ps.drop (ps.length - M))[i + 1] := by
    intro i hi
    rw [List.length_drop] at hi
    rw [List.getElem_drop, List.getElem_drop]
    have hidx : ps.length - M + i + 1 < ps.length := by
      have : ∀ a b c : ℕ, c + 1 < a - (a - b) → (a - b) + c + 1 < a := fun a b c h => by omega
      exact this ps.length M i hi
    have h1 := hps_gap (ps.length - M + i) hidx
    simpa only [Nat.add_assoc] using h1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc tl.toFinset.card ≤ tl.length := List.toFinset_card_le _
      _ ≤ (ps.drop (ps.length - M)).length := List.length_filter_le _ _
      _ = ps.length - (ps.length - M) := List.length_drop
      _ ≤ M := by
          have : ∀ a b : ℕ, a - (a - b) ≤ b := fun a b => by omega
          exact this ps.length M
  · intro j hj
    rw [List.mem_toFinset] at hj
    have hm := List.mem_of_mem_drop (List.mem_filter.mp hj).1
    exact Finset.mem_range.mpr (hps_lt j hm)
  · intro i
    have hm := List.mem_filter.mp (List.getElem_mem i.isLt)
    exact ⟨decide_eq_true_eq.mp hm.2, hps_lt _ (List.mem_of_mem_drop hm.1)⟩
  · exact dcm_filter_stride_gap (fun j => decide (k₀ ≤ j)) hdrop_gap
  · intro b hb0 hb1 e he hk0
    have hsub := (devSlowRingAt_chunk_union_subset_tail slowCap hstr hwin tol D tcb rep).2
      b hb0 hb1 e he
    rw [List.mem_toFinset] at hsub
    exact List.mem_filter.mpr ⟨hsub, decide_eq_true_eq.mpr hk0⟩

/-- Measurability of `j ∈ (devSlowTail ...).toFinset`, mapped list length, and mapped `getD`. -/
theorem devSlowTail_measurable {α : Type*} [MeasurableSpace α]
    {stride win b₀ L_exit k₀ M : ℕ} {tol D : ℝ}
    {tcb : α → ℕ → ℝ} {t0 : α → ℕ → Time}
    (htcb : ∀ k, Measurable fun a => tcb a k) (ht0 : ∀ k, Measurable fun a => t0 a k) :
    let tl : α → List ℕ := fun a => devSlowTail stride win tol D (tcb a) b₀ L_exit k₀ M
    (∀ j, MeasurableSet {a : α | j ∈ (tl a).toFinset})
      ∧ (Measurable fun a => ((tl a).map (t0 a)).length)
      ∧ (∀ k, Measurable fun a => ((tl a).map (t0 a)).getD k 0) := by
  intro tl
  have hps_m := measurableSet_devSlowAllPushes_eq (stride := stride) (win := win) (tol := tol)
    (D := D) htcb (b₀ + L_exit)
  let post : List ℕ → List ℕ := fun ps => (ps.drop (ps.length - M)).filter fun j => decide (k₀ ≤ j)
  have htl_eq : ∀ a, tl a = post (devSlowAllPushes stride win tol D (tcb a) (b₀ + L_exit)) :=
    fun _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · intro j
    have heq : {a : α | j ∈ (tl a).toFinset}
        = ⋃ ps : List ℕ, ({a | devSlowAllPushes stride win tol D (tcb a) (b₀ + L_exit) = ps}
            ∩ {a | j ∈ (post ps).toFinset}) := by
      ext a; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨ps, hps, h⟩ => by rw [htl_eq, hps]; exact h⟩
    rw [heq]
    exact MeasurableSet.iUnion fun ps => (hps_m ps).inter (MeasurableSet.const _)
  · intro s _
    have heq : (fun a : α => ((tl a).map (t0 a)).length) ⁻¹' s
        = ⋃ ps : List ℕ, ({a : α | devSlowAllPushes stride win tol D (tcb a) (b₀ + L_exit) = ps}
            ∩ {a : α | (post ps).length ∈ s}) := by
      ext a; simp only [Set.mem_preimage, List.length_map, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_ofPred_eq]
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨ps, hps, h⟩ => by rw [htl_eq, hps]; exact h⟩
    rw [heq]
    exact MeasurableSet.iUnion fun ps => (hps_m ps).inter (MeasurableSet.const _)
  · intro k s hs
    have heq : (fun a : α => ((tl a).map (t0 a)).getD k 0) ⁻¹' s
        = ⋃ ps : List ℕ, ({a : α | devSlowAllPushes stride win tol D (tcb a) (b₀ + L_exit) = ps}
            ∩ {a : α | ((post ps).map (t0 a)).getD k 0 ∈ s}) := by
      ext a; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨ps, hps, h⟩ => by rw [htl_eq, hps]; exact h⟩
    rw [heq]
    refine MeasurableSet.iUnion fun ps => (hps_m ps).inter ?_
    by_cases hk : k < (post ps).length
    · have hfn : (fun a : α => ((post ps).map (t0 a)).getD k 0)
          = fun a => t0 a ((post ps)[k]'hk) := by
        funext a; simp [List.getD_eq_getElem?_getD, hk]
      have hset : {a : α | ((post ps).map (t0 a)).getD k 0 ∈ s}
          = (fun a : α => t0 a ((post ps)[k]'hk)) ⁻¹' s := by
        ext a; simp only [Set.mem_ofPred_eq, Set.mem_preimage]; rw [congrFun hfn a]
      rw [hset]; exact ht0 _ hs
    · have hfn : (fun a : α => ((post ps).map (t0 a)).getD k 0) = fun _ => (0 : ℝ) := by
        funext a
        have hnone : ((post ps).map (t0 a))[k]? = none :=
          List.getElem?_eq_none (by rw [List.length_map]; omega)
        simp [List.getD_eq_getElem?_getD, hnone]
      have hset : {a : α | ((post ps).map (t0 a)).getD k 0 ∈ s}
          = (fun _ : α => (0 : ℝ)) ⁻¹' s := by
        ext a; simp only [Set.mem_ofPred_eq, Set.mem_preimage]; rw [congrFun hfn a]
      rw [hset]; exact measurable_const hs

end DevChernoffDetHelpers

/-! ## Section 2: Fixed-`ξ_os ≤ z_os` `hostPaused` Chunk Slot-Count & Strided Bounds -/

section HostPausedChunkBounds

/-- Chernoff branch of the fixed-`ξ_os ≤ z_os` `hostPaused` chunk slot-count tail bound. -/
def hostPausedSlotChernoffBound (z_os L_ch : ℝ) (K₀ : ℕ) (z_rh : ℝ)
    (θ_hA : ℕ) (B_0 B_N : ℝ) : ℝ :=
  let Λ := hostPausedCapRate z_os z_rh * L_ch
  let ρ := hostPausedCapLoad z_os z_rh * L_ch / B_N
  if Λ < (θ_hA : ℝ) ∧ 0 < B_0 ∧ hostPausedCapLoad z_os z_rh * L_ch < B_N
      ∧ hostPausedCapLoad z_os z_rh < 1 / 2 then
    5 * komatsuTail z_rh * (1 + fpHostSwRateMean * L_ch)
      + Real.exp (Λ * ((θ_hA : ℝ) / Λ - 1) - (θ_hA : ℝ) * Real.log ((θ_hA : ℝ) / Λ))
      + Real.exp (-(B_N / hostPausedCapMean z_os z_rh) * (1 - Real.sqrt ρ) ^ 2)
      + hostPausedHybridTail z_os K₀ B_0 z_rh
  else 1

/-- Markov branch of the fixed-`ξ_os ≤ z_os` `hostPaused` chunk slot-count tail bound (used at
high `z_os` where Chernoff's load cap exceeds `1/2` or `B_N`). -/
def hostPausedSlotMarkovBound (z_os L_ch D_eff : ℝ) (K₀ : ℕ) (z_rh : ℝ)
    (B_0_mk θ_rest : ℝ) : ℝ :=
  if 0 < B_0_mk ∧ 0 < θ_rest ∧ hostPausedCapLoad z_os z_rh < 1 / 2 then
    hostPausedHybridTail z_os K₀ B_0_mk z_rh
      + (hostPausedRateAt z_os * L_ch + hostPausedLoadAt z_os * L_ch / D_eff) / θ_rest
  else 1

/-- Combined minimum `hostPaused` chunk slot-count bound (zero Chernoff-regime hypotheses!). -/
def hostPausedSlotBound (z_os L_ch D_eff : ℝ) (K₀ : ℕ) (z_rh : ℝ)
    (θ_h θ_hA : ℕ) (B_0 B_N B_0_mk θ_rest : ℝ) : ℝ :=
  min 1 (min
    (if ((θ_hA : ℝ) + (B_0 + B_N) / D_eff) + 1 < (θ_h : ℝ) then
        hostPausedSlotChernoffBound z_os L_ch K₀ z_rh θ_hA B_0 B_N
      else 1)
    (if (B_0_mk / D_eff + θ_rest) + 1 < (θ_h : ℝ) then
        hostPausedSlotMarkovBound z_os L_ch D_eff K₀ z_rh B_0_mk θ_rest
      else 1))

theorem hostPausedSlotChernoffBound_nonneg (z_os : ℝ) {L_ch : ℝ} (hL : 0 ≤ L_ch)
    (K₀ : ℕ) (z_rh : ℝ) (θ_hA : ℕ) (B_0 B_N : ℝ) :
    0 ≤ hostPausedSlotChernoffBound z_os L_ch K₀ z_rh θ_hA B_0 B_N := by
  unfold hostPausedSlotChernoffBound; dsimp only
  split_ifs with h
  · have h1 : 0 ≤ 5 * komatsuTail z_rh * (1 + fpHostSwRateMean * L_ch) :=
      mul_nonneg (mul_nonneg (by norm_num) (komatsuTail_nonneg z_rh))
        (add_nonneg zero_le_one (mul_nonneg fpHostSwRateMean_nonneg hL))
    have h2 : 0 ≤ hostPausedHybridTail z_os K₀ B_0 z_rh :=
      hostPausedHybridTail_nonneg z_os K₀ h.2.1 z_rh
    exact add_nonneg (add_nonneg (add_nonneg h1 (Real.exp_pos _).le) (Real.exp_pos _).le) h2
  · exact zero_le_one

theorem hostPausedSlotMarkovBound_nonneg (z_os : ℝ) {L_ch D_eff : ℝ} (hL : 0 ≤ L_ch)
    (hD : 0 < D_eff) (K₀ : ℕ) (z_rh B_0_mk θ_rest : ℝ) :
    0 ≤ hostPausedSlotMarkovBound z_os L_ch D_eff K₀ z_rh B_0_mk θ_rest := by
  unfold hostPausedSlotMarkovBound
  split_ifs with h
  · have h1 := hostPausedHybridTail_nonneg z_os K₀ h.1 z_rh
    have h2 := (hostPausedRateAt_pos z_os).le
    have h3 := (hostPausedLoadAt_pos z_os).le
    have h4 : 0 < θ_rest := h.2.1
    positivity
  · exact zero_le_one

theorem hostPausedSlotBound_nonneg (z_os : ℝ) {L_ch D_eff : ℝ} (hL : 0 ≤ L_ch) (hD : 0 < D_eff)
    (K₀ : ℕ) (z_rh : ℝ) (θ_h θ_hA : ℕ) (B_0 B_N B_0_mk θ_rest : ℝ) :
    0 ≤ hostPausedSlotBound z_os L_ch D_eff K₀ z_rh θ_h θ_hA B_0 B_N B_0_mk θ_rest := by
  unfold hostPausedSlotBound
  refine le_min zero_le_one (le_min ?_ ?_)
  · split_ifs
    · exact hostPausedSlotChernoffBound_nonneg z_os hL K₀ z_rh _ B_0 B_N
    · exact zero_le_one
  · split_ifs
    · exact hostPausedSlotMarkovBound_nonneg z_os hL hD K₀ z_rh B_0_mk θ_rest
    · exact zero_le_one

/-- Deterministic strided-backlog count bound with arbitrary initial backlog `backlog X (t 0)`. -/
theorem strided_backlog_pos_card_with_init_le {X : Time → ℝ} (hX : Monotone X)
    (hbl : ∀ s, GenerativeWorld.IsBacklog X s (backlog X s))
    {gap : ℝ} (hgap_pos : 0 < gap) {N : ℕ} (t : Fin (N + 1) → Time)
    (hgap : ∀ i : Fin N, gap ≤ t i.succ - t i.castSucc) :
    let njumps := (Finset.univ.filter fun i : Fin N => X (t i.castSucc) < X (t i.succ)).card
    let npos := (Finset.univ.filter fun i : Fin (N + 1) => 0 < backlog X (t i)).card
    (npos : ℝ) ≤ 1 + (njumps : ℝ)
      + (backlog X (t 0) + (X (t (Fin.last N)) - X (t 0))) / gap := by
  intro njumps npos
  let CaseB := Finset.univ.filter fun i : Fin N =>
    0 < backlog X (t i.succ) ∧ ¬ (X (t i.castSucc) < X (t i.succ))
  have hsplit : npos ≤ 1 + njumps + CaseB.card := by
    let S0 : Finset (Fin (N + 1)) := {0}
    let S1 : Finset (Fin (N + 1)) :=
      (Finset.univ.filter fun i : Fin N => X (t i.castSucc) < X (t i.succ)).map
        ⟨Fin.succ, Fin.succ_injective N⟩
    let S2 : Finset (Fin (N + 1)) := CaseB.map ⟨Fin.succ, Fin.succ_injective N⟩
    have hsub : (Finset.univ.filter fun i : Fin (N + 1) => 0 < backlog X (t i))
        ⊆ S0 ∪ (S1 ∪ S2) := by
      intro i hi
      by_cases h0 : i = 0
      · subst h0; exact Finset.mem_union_left _ (Finset.mem_singleton_self 0)
      · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr h0
        have hpos : 0 < backlog X (t j.succ) := (Finset.mem_filter.mp hi).2
        by_cases hj : X (t j.castSucc) < X (t j.succ)
        · exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, rfl⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos, hj⟩, rfl⟩))
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le S1 S2
    have hc0 : S0.card = 1 := Finset.card_singleton 0
    have hc1 : S1.card = njumps := Finset.card_map _
    have hc2 : S2.card = CaseB.card := Finset.card_map _
    omega
  have hcaseB_le : (CaseB.card : ℝ) * gap ≤ backlog X (t 0) + (X (t (Fin.last N)) - X (t 0)) := by
    have hinv : ∀ k (hk : k ≤ N),
        let cnt := (Finset.univ.filter fun i : Fin N =>
          i.val < k ∧ 0 < backlog X (t i.succ) ∧ ¬ (X (t i.castSucc) < X (t i.succ))).card
        backlog X (t ⟨k, by omega⟩) + (cnt : ℝ) * gap
          ≤ backlog X (t 0) + (X (t ⟨k, by omega⟩) - X (t 0)) := by
      intro k
      induction k with
      | zero =>
          intro _; dsimp only
          have h0 : (Finset.univ.filter fun i : Fin N =>
              i.val < 0 ∧ 0 < backlog X (t i.succ) ∧ ¬ (X (t i.castSucc) < X (t i.succ))).card
              = 0 := by simp
          rw [h0]; simp
      | succ k ih =>
          intro hk
          dsimp only
          have hprev := ih (by omega)
          dsimp only at hprev
          let j : Fin N := ⟨k, by omega⟩
          have hj_le : t j.castSucc ≤ t j.succ := by linarith [hgap j]
          have hstep := backlog_step_le_max hX hbl hj_le
          have hsub_s : backlog X (t j.succ)
              ≤ max (backlog X (t j.castSucc) + (X (t j.succ) - X (t j.castSucc)) - gap)
                (X (t j.succ) - X (t j.castSucc)) := by
            have hg := hgap j
            rcases le_max_iff.mp hstep with h1 | h2
            · exact le_max_of_le_left (by linarith)
            · exact le_max_of_le_right h2
          by_cases hB : 0 < backlog X (t j.succ) ∧ ¬ (X (t j.castSucc) < X (t j.succ))
          · have hXeq : X (t j.succ) = X (t j.castSucc) :=
              le_antisymm (not_lt.mp hB.2) (hX hj_le)
            have hbl_dec : backlog X (t j.succ) ≤ backlog X (t j.castSucc) - gap := by
              rw [hXeq, sub_self] at hsub_s
              rcases le_max_iff.mp hsub_s with h1 | h2
              · linarith
              · linarith [hB.1]
            have hcnt_eq : (Finset.univ.filter fun i : Fin N =>
                  i.val < k + 1 ∧ 0 < backlog X (t i.succ)
                    ∧ ¬ (X (t i.castSucc) < X (t i.succ))).card
                = (Finset.univ.filter fun i : Fin N =>
                  i.val < k ∧ 0 < backlog X (t i.succ)
                    ∧ ¬ (X (t i.castSucc) < X (t i.succ))).card + 1 := by
              have hins : (Finset.univ.filter fun i : Fin N =>
                    i.val < k + 1 ∧ 0 < backlog X (t i.succ)
                      ∧ ¬ (X (t i.castSucc) < X (t i.succ)))
                  = insert j (Finset.univ.filter fun i : Fin N =>
                    i.val < k ∧ 0 < backlog X (t i.succ)
                      ∧ ¬ (X (t i.castSucc) < X (t i.succ))) := by
                ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                constructor
                · intro ⟨hi, h1, h2⟩
                  by_cases hik : i.val = k
                  · left; exact Fin.ext hik
                  · right; exact ⟨by omega, h1, h2⟩
                · rintro (rfl | ⟨hi, h1, h2⟩)
                  · exact ⟨Nat.lt_succ_self k, hB.1, hB.2⟩
                  · exact ⟨by omega, h1, h2⟩
              rw [hins, Finset.card_insert_of_notMem (by simp [j])]
            rw [hcnt_eq]; push_cast
            have hjc : j.castSucc = ⟨k, by omega⟩ := rfl
            have hjs : j.succ = ⟨k + 1, by omega⟩ := rfl
            rw [hjc, hjs] at hbl_dec hXeq
            linarith
          · have hcnt_eq : (Finset.univ.filter fun i : Fin N =>
                  i.val < k + 1 ∧ 0 < backlog X (t i.succ)
                    ∧ ¬ (X (t i.castSucc) < X (t i.succ))).card
                = (Finset.univ.filter fun i : Fin N =>
                  i.val < k ∧ 0 < backlog X (t i.succ)
                    ∧ ¬ (X (t i.castSucc) < X (t i.succ))).card := by
              congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · intro ⟨hi, h1, h2⟩
                by_cases hik : i.val = k
                · have hij : i = j := Fin.ext hik; subst hij; exact absurd ⟨h1, h2⟩ hB
                · exact ⟨by omega, h1, h2⟩
              · intro ⟨hi, h1, h2⟩; exact ⟨by omega, h1, h2⟩
            rw [hcnt_eq]
            have hbl_step : backlog X (t j.succ)
                ≤ backlog X (t j.castSucc) + (X (t j.succ) - X (t j.castSucc)) := by
              rcases le_max_iff.mp hstep with h1 | h2
              · linarith
              · linarith [backlog_nonneg X (t j.castSucc)]
            have hjc : j.castSucc = ⟨k, by omega⟩ := rfl
            have hjs : j.succ = ⟨k + 1, by omega⟩ := rfl
            rw [hjc, hjs] at hbl_step
            linarith
    have hlast := hinv N le_rfl; dsimp only at hlast
    have hfilt : (Finset.univ.filter fun i : Fin N =>
          i.val < N ∧ 0 < backlog X (t i.succ) ∧ ¬ (X (t i.castSucc) < X (t i.succ))) = CaseB := by
      ext i; simp only [CaseB, Finset.mem_filter, Finset.mem_univ, true_and, i.isLt]
    rw [hfilt] at hlast
    have hlast_eq : (⟨N, by omega⟩ : Fin (N + 1)) = Fin.last N := rfl
    rw [hlast_eq] at hlast
    linarith [backlog_nonneg X (t (Fin.last N))]
  have hB_div : (CaseB.card : ℝ)
      ≤ (backlog X (t 0) + (X (t (Fin.last N)) - X (t 0))) / gap :=
    (le_div_iff₀ hgap_pos).mpr hcaseB_le
  have hsp : (npos : ℝ) ≤ 1 + (njumps : ℝ) + (CaseB.card : ℝ) := by exact_mod_cast hsplit
  linarith

private theorem dcm_ofReal_min (a b : ℝ) :
    ENNReal.ofReal (min a b) = min (ENNReal.ofReal a) (ENNReal.ofReal b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (ENNReal.ofReal_le_ofReal h)]
  · rw [min_eq_right h, min_eq_right (ENNReal.ofReal_le_ofReal h)]

private def dcmHpRaw {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val) (h : H)
    (p : UnifiedSpace H R) : Time → ℝ :=
  switchedCoxRaw (pausedPath (p.1 (.swHostCells h))) (PathSample.hostSwRate (extractHyper p.1) h)
    (hpRate₁ Ph v h p.1) (hpRate₂ Ph v h p.1) (hpMean₁ Ph v h p.1) (hpMean₂ Ph v h p.1)
    (fun m => pausedPath (p.2 (.hostPauseCells h 0 m)))
    (fun m => pausedPath (p.2 (.hostPauseCells h 1 m)))

/-- Right-continuity and point-time measurability of macro-frozen `hostPaused`. -/
theorem hp_freeze_rc_and_meas {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (hPh : ∀ c, Ph c → isMacroHyperCoord c)
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val) (h : H) :
    (∀ p : UnifiedSpace H R, ∀ u, ContinuousWithinAt
        (PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) h)
        (Set.Ici u) u)
      ∧ (∀ u, Measurable fun p : UnifiedSpace H R =>
          PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) h u) := by
  classical
  let hpBnd : HyperSpace H R → ℤ → ℝ := fun θ m =>
    1 / (4 * (PathSample.hostPauseWeight (extractHyper (hyperFreeze Ph v θ)) h m
        * hpMean₁ Ph v h θ m
      + (1 - PathSample.hostPauseWeight (extractHyper (hyperFreeze Ph v θ)) h m)
        * hpMean₂ Ph v h θ m))
  have hcont : ∀ θ m, Continuous (hpRate₁ Ph v h θ m) ∧ Continuous (hpRate₂ Ph v h θ m) := by
    intro θ m
    set θ' := hyperFreeze Ph v θ
    have hgp : ∀ idx : Fin 4, Continuous (PathSample.hostGP (extractHyper θ') h idx) := by
      intro idx
      unfold PathSample.hostGP extractHyper extractHyperCoord; dsimp only
      exact (continuous_stationaryPath 1 1 _).comp (continuous_id.div_const _)
    have hbl : Continuous fun t => PathSample.hostBlockLoad (extractHyper θ') h m t 0 := by
      unfold PathSample.hostBlockLoad
      refine continuous_const.mul (continuous_softmaxLoad_fin2 ?_ 0)
      intro l; fin_cases l
      · dsimp only
        exact continuous_const.add (continuous_const.mul (continuous_tanh.comp (hgp 0)))
      · dsimp only
        exact continuous_const.add (continuous_const.mul (continuous_tanh.comp (hgp 1)))
    exact ⟨(continuous_const.mul hbl).div_const _, (continuous_const.mul hbl).div_const _⟩
  have hr_props : ∀ θ m u, 0 ≤ hpRate₁ Ph v h θ m u ∧ 0 ≤ hpRate₂ Ph v h θ m u
      ∧ hpRate₁ Ph v h θ m u ≤ hpBnd θ m ∧ hpRate₂ Ph v h θ m u ≤ hpBnd θ m := fun θ m u => by
    set θ' := hyperFreeze Ph v θ
    set w := PathSample.hostPauseWeight (extractHyper θ') h m
    set μ := w * hpMean₁ Ph v h θ m + (1 - w) * hpMean₂ Ph v h θ m
    have hw0 : 0 < w := sigmoid_pos _
    have hw1 : 0 < 1 - w := sub_pos.mpr (sigmoid_lt_one _)
    have hm₁ : 0 < hpMean₁ Ph v h θ m := PathSample.logNorm_pos _ _ _
    have hm₂ : 0 < hpMean₂ Ph v h θ m := PathSample.logNorm_pos _ _ _
    have hμ : 0 < μ := by dsimp only [μ]; positivity
    have hbl0 : 0 ≤ PathSample.hostBlockLoad (extractHyper θ') h m u 0 := by
      unfold PathSample.hostBlockLoad; exact mul_nonneg (by norm_num) (softmaxLoad_pos _ 0).le
    have hbl_le : PathSample.hostBlockLoad (extractHyper θ') h m u 0 ≤ 1 / 4 := by
      unfold PathSample.hostBlockLoad; linarith [softmaxLoad_lt_one (fun j : Fin 2 =>
        if j = 0 then (-7 + (3 / 2) * PathSample.xiOs (extractHyper θ') h
            + (2 / 5) * (extractHyper θ') (.hostRegimeParam h 0 m))
          + sigmoid ((1 / 2) * (extractHyper θ') (.hostRegimeParam h 1 m))
            * Real.tanh (PathSample.hostGP (extractHyper θ') h 0 u)
        else (-65 / 10 + 2 * PathSample.xiNet (extractHyper θ') h
            + (2 / 5) * (extractHyper θ') (.hostRegimeParam h 2 m))
          + sigmoid ((1 / 2) * (extractHyper θ') (.hostRegimeParam h 3 m))
            * Real.tanh (PathSample.hostGP (extractHyper θ') h 1 u)) 0]
    refine ⟨div_nonneg (mul_nonneg hw0.le hbl0) hμ.le, div_nonneg (mul_nonneg hw1.le hbl0) hμ.le,
      ?_, ?_⟩
    · have hnum : w * PathSample.hostBlockLoad (extractHyper θ') h m u 0 ≤ 1 / 4 :=
        (mul_le_mul (sigmoid_lt_one _).le hbl_le hbl0 zero_le_one).trans_eq (one_mul _)
      change w * PathSample.hostBlockLoad (extractHyper θ') h m u 0 / μ ≤ 1 / (4 * μ)
      calc _ ≤ (1 / 4) / μ := div_le_div_of_nonneg_right hnum hμ.le
        _ = 1 / (4 * μ) := by field_simp [hμ.ne']
    · have hnum : (1 - w) * PathSample.hostBlockLoad (extractHyper θ') h m u 0 ≤ 1 / 4 :=
        (mul_le_mul (by linarith) hbl_le hbl0 zero_le_one).trans_eq (one_mul _)
      change (1 - w) * PathSample.hostBlockLoad (extractHyper θ') h m u 0 / μ ≤ 1 / (4 * μ)
      calc _ ≤ (1 / 4) / μ := div_le_div_of_nonneg_right hnum hμ.le
        _ = 1 / (4 * μ) := by field_simp [hμ.ne']
  have heq_sw : ∀ p : UnifiedSpace H R,
      PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) h
        = switchedCox (pausedPath (p.1 (.swHostCells h)))
            (PathSample.hostSwRate (extractHyper p.1) h)
            (hpRate₁ Ph v h p.1) (hpRate₂ Ph v h p.1) (hpMean₁ Ph v h p.1) (hpMean₂ Ph v h p.1)
            (fun m => pausedPath (p.2 (.hostPauseCells h 0 m)))
            (fun m => pausedPath (p.2 (.hostPauseCells h 1 m))) := fun p => by
    unfold PathSample.hostPaused
    have hsw : (extractHyper (hyperFreeze Ph v p.1)) (.swHostCells h)
        = pausedPath (p.1 (.swHostCells h)) := by
      unfold extractHyper extractHyperCoord; dsimp only
      rw [hyperFreeze_of_not_macro hPh v p.1 (by simp [isMacroHyperCoord])]
    rw [hsw, hyperFreeze_hostSwRate_eq hPh v p.1 h]; rfl
  have hraw_mono : ∀ p, Monotone (dcmHpRaw v h p) := fun p =>
    switchedCoxRaw_monotone (pausedPath_zero _) (pausedPath_monotone _)
      (PathSample.logNorm_pos _ _ _).le (fun m => (hcont p.1 m).1) (fun m => (hcont p.1 m).2)
      (fun m u => (hr_props p.1 m u).1) (fun m u => (hr_props p.1 m u).2.1)
      (fun m u => (hr_props p.1 m u).2.2.1) (fun m u => (hr_props p.1 m u).2.2.2)
      (fun _ => (PathSample.logNorm_pos _ _ _).le) (fun _ => (PathSample.logNorm_pos _ _ _).le)
      (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
      (fun _ => pausedPath_monotone _) (fun _ => pausedPath_monotone _)
  have hrc : ∀ p : UnifiedSpace H R, ∀ u, ContinuousWithinAt
      (PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) h)
      (Set.Ici u) u := fun p u => by
    rw [heq_sw p]
    by_cases ht : Tame (dcmHpRaw v h p)
    · rw [show switchedCox (pausedPath (p.1 (.swHostCells h)))
          (PathSample.hostSwRate (extractHyper p.1) h)
          (hpRate₁ Ph v h p.1) (hpRate₂ Ph v h p.1) (hpMean₁ Ph v h p.1) (hpMean₂ Ph v h p.1)
          (fun m => pausedPath (p.2 (.hostPauseCells h 0 m)))
          (fun m => pausedPath (p.2 (.hostPauseCells h 1 m))) = dcmHpRaw v h p from
        switchedCox_eq_raw ht (hraw_mono p)]
      exact switchedCoxRaw_rightContinuous (pausedPath_zero _) (pausedPath_monotone _)
        (PathSample.logNorm_pos _ _ _).le (fun m => (hcont p.1 m).1) (fun m => (hcont p.1 m).2)
        (fun m u => (hr_props p.1 m u).1) (fun m u => (hr_props p.1 m u).2.1)
        (fun m u => (hr_props p.1 m u).2.2.1) (fun m u => (hr_props p.1 m u).2.2.2) u
    · have h0 : switchedCox (pausedPath (p.1 (.swHostCells h)))
          (PathSample.hostSwRate (extractHyper p.1) h)
          (hpRate₁ Ph v h p.1) (hpRate₂ Ph v h p.1) (hpMean₁ Ph v h p.1) (hpMean₂ Ph v h p.1)
          (fun m => pausedPath (p.2 (.hostPauseCells h 0 m)))
          (fun m => pausedPath (p.2 (.hostPauseCells h 1 m))) = fun _ => 0 := by
        unfold switchedCox; exact ite_eq_right fun h' => ht h'.1
      rw [h0]; exact continuousWithinAt_const
  have hf := measurable_hyperFreeze Ph v
  have hm_rates : ∀ m : ℤ,
      (Measurable fun p : HyperSpace H R × Time => hpRate₁ Ph v h p.1 m p.2)
      ∧ (Measurable fun p : HyperSpace H R × Time => hpRate₂ Ph v h p.1 m p.2)
      ∧ (Measurable fun θ : HyperSpace H R => hpMean₁ Ph v h θ m)
      ∧ (Measurable fun θ : HyperSpace H R => hpMean₂ Ph v h θ m) := fun m => by
    have hm_w : Measurable fun θ : HyperSpace H R =>
        PathSample.hostPauseWeight (extractHyper (hyperFreeze Ph v θ)) h m := by
      have h1 : Measurable fun θ : HyperSpace H R =>
          hyperFreeze Ph v θ (.hostRegimeParam h 6 m) := (measurable_pi_apply _).comp hf
      unfold PathSample.hostPauseWeight extractHyper extractHyperCoord sigmoid; dsimp only; fun_prop
    have hm_m1 : Measurable fun θ : HyperSpace H R => hpMean₁ Ph v h θ m := by
      have h1 : Measurable fun θ : HyperSpace H R => hyperFreeze Ph v θ (.xiHostOs h) :=
        (measurable_pi_apply _).comp hf
      have h2 : Measurable fun θ : HyperSpace H R =>
          hyperFreeze Ph v θ (.hostRegimeParam h 4 m) := (measurable_pi_apply _).comp hf
      unfold hpMean₁ PathSample.hostPauseMean₁ PathSample.logNorm PathSample.xiOs
        extractHyper extractHyperCoord; dsimp only; fun_prop
    have hm_m2 : Measurable fun θ : HyperSpace H R => hpMean₂ Ph v h θ m := by
      have h1 : Measurable fun θ : HyperSpace H R => hyperFreeze Ph v θ (.xiHostOs h) :=
        (measurable_pi_apply _).comp hf
      have h2 : Measurable fun θ : HyperSpace H R =>
          hyperFreeze Ph v θ (.hostRegimeParam h 5 m) := (measurable_pi_apply _).comp hf
      unfold hpMean₂ PathSample.hostPauseMean₂ PathSample.logNorm PathSample.xiOs
        extractHyper extractHyperCoord; dsimp only; fun_prop
    have hm_gp : ∀ idx : Fin 4, Measurable fun p : HyperSpace H R × Time =>
        PathSample.hostGP (extractHyper (hyperFreeze Ph v p.1)) h idx p.2 := fun idx => by
      unfold PathSample.hostGP extractHyper extractHyperCoord; dsimp only
      have h1 : Measurable fun p : HyperSpace H R × Time =>
          hyperFreeze Ph v p.1 (.hostModGP h idx) :=
        ((measurable_pi_apply _).comp hf).comp measurable_fst
      have h2 : Measurable fun p : HyperSpace H R × Time =>
          hyperFreeze Ph v p.1 (.hostModTimeG h idx) :=
        ((measurable_pi_apply _).comp hf).comp measurable_fst
      have hdiv : Measurable fun p : HyperSpace H R × Time =>
          p.2 / PathSample.logNorm (Real.log 120) (3 / 5)
            (hyperFreeze Ph v p.1 (.hostModTimeG h idx)) := by
        unfold PathSample.logNorm; fun_prop
      exact (measurable_stationaryPath_uncurry 1 1).comp (h1.prodMk hdiv)
    have hm_bl : Measurable fun p : HyperSpace H R × Time =>
        PathSample.hostBlockLoad (extractHyper (hyperFreeze Ph v p.1)) h m p.2 0 := by
      unfold PathSample.hostBlockLoad softmaxLoad
      have h_a0 : Measurable fun p : HyperSpace H R × Time =>
          (-7 + (3 / 2) * PathSample.xiOs (extractHyper (hyperFreeze Ph v p.1)) h
            + (2 / 5) * hyperFreeze Ph v p.1 (.hostRegimeParam h 0 m))
          + sigmoid ((1 / 2) * hyperFreeze Ph v p.1 (.hostRegimeParam h 1 m))
            * Real.tanh (PathSample.hostGP (extractHyper (hyperFreeze Ph v p.1)) h 0 p.2) := by
        have h1 : Measurable fun p : HyperSpace H R × Time =>
            hyperFreeze Ph v p.1 (.xiHostOs h) :=
          ((measurable_pi_apply _).comp hf).comp measurable_fst
        have h2 : Measurable fun p : HyperSpace H R × Time =>
            hyperFreeze Ph v p.1 (.hostRegimeParam h 0 m) :=
          ((measurable_pi_apply _).comp hf).comp measurable_fst
        have h3 : Measurable fun p : HyperSpace H R × Time =>
            hyperFreeze Ph v p.1 (.hostRegimeParam h 1 m) :=
          ((measurable_pi_apply _).comp hf).comp measurable_fst
        have h4 : Measurable fun p : HyperSpace H R × Time =>
            Real.tanh (PathSample.hostGP (extractHyper (hyperFreeze Ph v p.1)) h 0 p.2) :=
          continuous_tanh.measurable.comp (hm_gp 0)
        unfold PathSample.xiOs extractHyper extractHyperCoord sigmoid; dsimp only; fun_prop
      have h_a1 : Measurable fun p : HyperSpace H R × Time =>
          (-65 / 10 + 2 * PathSample.xiNet (extractHyper (hyperFreeze Ph v p.1)) h
            + (2 / 5) * hyperFreeze Ph v p.1 (.hostRegimeParam h 2 m))
          + sigmoid ((1 / 2) * hyperFreeze Ph v p.1 (.hostRegimeParam h 3 m))
            * Real.tanh (PathSample.hostGP (extractHyper (hyperFreeze Ph v p.1)) h 1 p.2) := by
        have h1 : Measurable fun p : HyperSpace H R × Time =>
            hyperFreeze Ph v p.1 .xiGlobalNet :=
          ((measurable_pi_apply _).comp hf).comp measurable_fst
        have h2 : Measurable fun p : HyperSpace H R × Time =>
            hyperFreeze Ph v p.1 (.xiHostNet h) :=
          ((measurable_pi_apply _).comp hf).comp measurable_fst
        have h3 : Measurable fun p : HyperSpace H R × Time =>
            hyperFreeze Ph v p.1 (.hostRegimeParam h 2 m) :=
          ((measurable_pi_apply _).comp hf).comp measurable_fst
        have h4 : Measurable fun p : HyperSpace H R × Time =>
            hyperFreeze Ph v p.1 (.hostRegimeParam h 3 m) :=
          ((measurable_pi_apply _).comp hf).comp measurable_fst
        have h5 : Measurable fun p : HyperSpace H R × Time =>
            Real.tanh (PathSample.hostGP (extractHyper (hyperFreeze Ph v p.1)) h 1 p.2) :=
          continuous_tanh.measurable.comp (hm_gp 1)
        unfold PathSample.xiNet extractHyper extractHyperCoord sigmoid; dsimp only; fun_prop
      have hfun_eq : (fun p : HyperSpace H R × Time =>
            (1 / 4 : ℝ) * (Real.exp (if (0 : Fin 2) = 0 then
              (-7 + (3 / 2) * PathSample.xiOs (extractHyper (hyperFreeze Ph v p.1)) h
                + (2 / 5) * extractHyper (hyperFreeze Ph v p.1) (.hostRegimeParam h 0 m))
              + sigmoid ((1 / 2) * extractHyper (hyperFreeze Ph v p.1) (.hostRegimeParam h 1 m))
                * Real.tanh (PathSample.hostGP (extractHyper (hyperFreeze Ph v p.1)) h 0 p.2)
            else
              (-65 / 10 + 2 * PathSample.xiNet (extractHyper (hyperFreeze Ph v p.1)) h
                + (2 / 5) * extractHyper (hyperFreeze Ph v p.1) (.hostRegimeParam h 2 m))
              + sigmoid ((1 / 2) * extractHyper (hyperFreeze Ph v p.1) (.hostRegimeParam h 3 m))
                * Real.tanh (PathSample.hostGP (extractHyper (hyperFreeze Ph v p.1)) h 1 p.2))
            / (1 + ∑ j : Fin 2, Real.exp (if j = 0 then
              (-7 + (3 / 2) * PathSample.xiOs (extractHyper (hyperFreeze Ph v p.1)) h
                + (2 / 5) * extractHyper (hyperFreeze Ph v p.1) (.hostRegimeParam h 0 m))
              + sigmoid ((1 / 2) * extractHyper (hyperFreeze Ph v p.1) (.hostRegimeParam h 1 m))
                * Real.tanh (PathSample.hostGP (extractHyper (hyperFreeze Ph v p.1)) h 0 p.2)
            else
              (-65 / 10 + 2 * PathSample.xiNet (extractHyper (hyperFreeze Ph v p.1)) h
                + (2 / 5) * extractHyper (hyperFreeze Ph v p.1) (.hostRegimeParam h 2 m))
              + sigmoid ((1 / 2) * extractHyper (hyperFreeze Ph v p.1) (.hostRegimeParam h 3 m))
                * Real.tanh (PathSample.hostGP (extractHyper (hyperFreeze Ph v p.1)) h 1 p.2)))))
          = fun p => (1 / 4 : ℝ) * (Real.exp ((-7 + (3 / 2) * PathSample.xiOs
                (extractHyper (hyperFreeze Ph v p.1)) h
                + (2 / 5) * hyperFreeze Ph v p.1 (.hostRegimeParam h 0 m))
              + sigmoid ((1 / 2) * hyperFreeze Ph v p.1 (.hostRegimeParam h 1 m))
                * Real.tanh (PathSample.hostGP (extractHyper (hyperFreeze Ph v p.1)) h 0 p.2))
            / (1 + (Real.exp ((-7 + (3 / 2) * PathSample.xiOs
                  (extractHyper (hyperFreeze Ph v p.1)) h
                  + (2 / 5) * hyperFreeze Ph v p.1 (.hostRegimeParam h 0 m))
                + sigmoid ((1 / 2) * hyperFreeze Ph v p.1 (.hostRegimeParam h 1 m))
                  * Real.tanh (PathSample.hostGP (extractHyper (hyperFreeze Ph v p.1)) h 0 p.2))
              + Real.exp ((-65 / 10 + 2 * PathSample.xiNet (extractHyper (hyperFreeze Ph v p.1)) h
                  + (2 / 5) * hyperFreeze Ph v p.1 (.hostRegimeParam h 2 m))
                + sigmoid ((1 / 2) * hyperFreeze Ph v p.1 (.hostRegimeParam h 3 m))
                  * Real.tanh (PathSample.hostGP (extractHyper (hyperFreeze Ph v p.1)) h 1 p.2)))))
          := by funext p; simp [Fin.sum_univ_two, extractHyper, extractHyperCoord]
      rw [hfun_eq]; fun_prop
    have hm_w' : Measurable fun p : HyperSpace H R × Time =>
        PathSample.hostPauseWeight (extractHyper (hyperFreeze Ph v p.1)) h m :=
      hm_w.comp measurable_fst
    have hm_m1' : Measurable fun p : HyperSpace H R × Time => hpMean₁ Ph v h p.1 m :=
      hm_m1.comp measurable_fst
    have hm_m2' : Measurable fun p : HyperSpace H R × Time => hpMean₂ Ph v h p.1 m :=
      hm_m2.comp measurable_fst
    have hm_den : Measurable fun p : HyperSpace H R × Time =>
        PathSample.hostPauseWeight (extractHyper (hyperFreeze Ph v p.1)) h m
            * hpMean₁ Ph v h p.1 m
          + (1 - PathSample.hostPauseWeight (extractHyper (hyperFreeze Ph v p.1)) h m)
            * hpMean₂ Ph v h p.1 m :=
      (hm_w'.mul hm_m1').add ((measurable_const.sub hm_w').mul hm_m2')
    exact ⟨(hm_w'.mul hm_bl).div hm_den, ((measurable_const.sub hm_w').mul hm_bl).div hm_den,
      hm_m1, hm_m2⟩
  have hm : ∀ u, Measurable fun p : UnifiedSpace H R =>
      PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) h u := by
    intro u
    have heq : (fun p : UnifiedSpace H R =>
          PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) h u)
        = fun p => if Tame (dcmHpRaw v h p) then dcmHpRaw v h p u else 0 := by
      funext p; rw [heq_sw p]
      by_cases ht : Tame (dcmHpRaw v h p)
      · rw [ite_eq_left ht, switchedCox_eq_raw ht (hraw_mono p)]; rfl
      · rw [ite_eq_right ht]; unfold switchedCox
        rw [ite_eq_right fun h' => ht h'.1]
    rw [heq]
    have hrm : ∀ t, Measurable fun p : UnifiedSpace H R => dcmHpRaw v h p t := fun t => by
      unfold dcmHpRaw
      exact measurable_switchedCoxRaw_all (Θ := HyperSpace H R) (Ω := DynSpace H R)
        (sw := fun θ => pausedPath (θ (.swHostCells h)))
        (lamSw := fun θ => PathSample.hostSwRate (extractHyper θ) h)
        (rate₁ := hpRate₁ Ph v h) (rate₂ := hpRate₂ Ph v h)
        (mean₁ := hpMean₁ Ph v h) (mean₂ := hpMean₂ Ph v h)
        (cell₁ := fun ω m => ω (.hostPauseCells h 0 m))
        (cell₂ := fun ω m => ω (.hostPauseCells h 1 m))
        (fun s => (measurable_pausedPath s).comp (measurable_pi_apply _))
        (fun _ s => pausedPath_rightContinuous _ s)
        (by
          unfold PathSample.hostSwRate PathSample.logNorm extractHyper extractHyperCoord
          dsimp only
          exact Real.continuous_exp.measurable.comp
            (measurable_const.add (measurable_const.mul (measurable_pi_apply _))))
        (fun m => (hm_rates m).1) (fun m => (hm_rates m).2.1)
        (fun m => (hm_rates m).2.2.1) (fun m => (hm_rates m).2.2.2)
        (fun m => measurable_pi_apply _) (fun m => measurable_pi_apply _) t
    have htame_m : MeasurableSet {p : UnifiedSpace H R | Tame (dcmHpRaw v h p)} := by
      have hteq : {p : UnifiedSpace H R | Tame (dcmHpRaw v h p)}
          = ⋃ B : ℕ, ⋂ n : ℕ, {p | dcmHpRaw v h p 0 - dcmHpRaw v h p (-(n : ℝ))
              - (n : ℝ) ≤ (B : ℝ)} := by
        ext p; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, GenerativeWorld.Tame]
      rw [hteq]
      exact MeasurableSet.iUnion fun B => MeasurableSet.iInter fun n =>
        measurableSet_le (((hrm 0).sub (hrm _)).sub measurable_const) measurable_const
    exact (hrm u).ite htame_m measurable_const
  exact ⟨hrc, hm⟩

/-- **Fixed-`ξ_os ≤ z_os` `hostPaused` chunk slot-count bound:**
for ANY clock/dev-only sequence `tBase` spaced by `≥ D_eff` with step `≤ L_step` and
`((W_ch - 1 : ℕ) : ℝ) * L_step ≤ L_ch`, proves
`P(θ_h ≤ #{j ∈ [a, a + W_ch) | 0 < backlog hp_freeze (tBase j + δ)}) ≤ ofReal (...)`. -/
theorem unified_hostPaused_slot_count_at_xiOs_le
    {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (hPh : ∀ c, Ph c → isMacroHyperCoord c)
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val)
    (h : H) (hPh_os : Ph (.xiHostOs h)) {z_os : ℝ} (hv_os : v ⟨.xiHostOs h, hPh_os⟩ ≤ z_os)
    {tBase : UnifiedSpace H R → ℕ → Time} {D_eff δ L_step L_ch : ℝ}
    (hD_eff : 0 < D_eff) (hL_step : 0 ≤ L_step) (hL_ch : 0 < L_ch)
    (htBase_m : ∀ b, Measurable fun p => tBase p b)
    (htBase_step : ∀ p {i k : ℕ}, i ≤ k → D_eff * ((k : ℝ) - (i : ℝ)) ≤ tBase p k - tBase p i)
    (htBase_up : ∀ p k, tBase p (k + 1) - tBase p k ≤ L_step)
    (htBase_cd : ∀ b p₁ p₂, (∀ c, isClockDevHyperCoord c → p₁.1 c = p₂.1 c) →
      (∀ d, isClockDevDynCoord d → p₁.2 d = p₂.2 d) → tBase p₁ b = tBase p₂ b)
    {a W_ch : ℕ} (hW : 1 ≤ W_ch)
    (hspan_step : ((W_ch - 1 : ℕ) : ℝ) * L_step ≤ L_ch)
    (K₀ : ℕ) (z_rh : ℝ) (θ_h θ_hA : ℕ) (B_0 B_N B_0_mk θ_rest : ℝ) :
    open Classical in
    unifiedMeasure {p : UnifiedSpace H R |
        θ_h ≤ ((Finset.Ico a (a + W_ch)).filter fun j =>
          0 < backlog (PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1))
            (extractDyn p.2) h) (tBase p j + δ)).card}
      ≤ ENNReal.ofReal
          (hostPausedSlotBound z_os L_ch D_eff K₀ z_rh θ_h θ_hA B_0 B_N B_0_mk θ_rest) := by
  classical
  let X : UnifiedSpace H R → Time → ℝ := fun p =>
    PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) h
  let N : ℕ := W_ch - 1
  have hW_eq : N + 1 = W_ch := by omega
  let τ : UnifiedSpace H R → Fin (N + 1) → Time := fun p i => tBase p (a + i.val) + δ
  let t₀ : UnifiedSpace H R → Time := fun p => τ p 0
  let t₁ : UnifiedSpace H R → Time := fun p => τ p (Fin.last N)
  have ht0_m : Measurable t₀ := (htBase_m (a + 0)).add measurable_const
  have ht0_cd : ∀ p₁ p₂, (∀ c, isClockDevHyperCoord c → p₁.1 c = p₂.1 c) →
      (∀ d, isClockDevDynCoord d → p₁.2 d = p₂.2 d) → t₀ p₁ = t₀ p₂ := fun p₁ p₂ hH hD => by
    dsimp only [t₀, τ, Fin.val_zero]; simp only [add_zero]; rw [htBase_cd a p₁ p₂ hH hD]
  have hτ_gap : ∀ p (i : Fin N), D_eff ≤ τ p i.succ - τ p i.castSucc := fun p i => by
    dsimp only [τ, Fin.val_succ, Fin.val_castSucc]
    have hst := htBase_step p (show a + i.val ≤ a + (i.val + 1) by omega)
    have hdiff : ((a + (i.val + 1) : ℕ) : ℝ) - ((a + i.val : ℕ) : ℝ) = 1 := by push_cast; ring
    rw [hdiff, mul_one] at hst; linarith
  have hτ_mono : ∀ p, StrictMono (τ p) := fun p i j hij => by
    have hst := htBase_step p (show a + i.val ≤ a + j.val by omega)
    have hpos : (0 : ℝ) < D_eff * (((a + j.val : ℕ) : ℝ) - ((a + i.val : ℕ) : ℝ)) := by
      refine mul_pos hD_eff (sub_pos.mpr ?_); exact_mod_cast (show a + i.val < a + j.val by omega)
    dsimp only [τ]; linarith
  have ht_span : ∀ p, t₁ p - t₀ p ≤ L_ch := fun p => by
    have htel : ∀ k : ℕ, tBase p (a + k) - tBase p a ≤ (k : ℝ) * L_step := by
      intro k
      induction k with
      | zero => simp
      | succ m ih =>
          have hs := htBase_up p (a + m)
          have heq : a + (m + 1) = a + m + 1 := by omega
          rw [heq]; push_cast; linarith
    dsimp only [t₀, t₁, τ, Fin.val_zero, Fin.val_last]
    simp only [add_zero]
    linarith [htel N, hspan_step]
  have hcard_eq : ∀ p : UnifiedSpace H R,
      ((Finset.Ico a (a + W_ch)).filter fun j => 0 < backlog (X p) (tBase p j + δ)).card
      = (Finset.univ.filter fun i : Fin (N + 1) => 0 < backlog (X p) (τ p i)).card := fun p => by
    refine Finset.card_bij (fun j hj => ⟨j - a, by
      have := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1; omega⟩) ?_ ?_ ?_
    · intro j hj
      obtain ⟨hmem, hbl⟩ := Finset.mem_filter.mp hj
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hmem
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [τ]; rwa [show a + (j - a) = j by omega]
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj₁).1).1
      have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj₂).1).1
      have hv : j₁ - a = j₂ - a := congrArg Fin.val heq
      omega
    · intro i hi
      have hbl := (Finset.mem_filter.mp hi).2
      refine ⟨a + i.val, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hbl⟩, ?_⟩
      apply Fin.ext; dsimp only; omega
  have hdecomp : ∀ p : UnifiedSpace H R,
      (((Finset.Ico a (a + W_ch)).filter fun j => 0 < backlog (X p) (tBase p j + δ)).card : ℝ)
        ≤ 1 + ((Finset.univ.filter fun i : Fin N =>
            X p (τ p i.castSucc) < X p (τ p i.succ)).card : ℝ)
          + (backlog (X p) (t₀ p) + (X p (t₁ p) - X p (t₀ p))) / D_eff := fun p => by
    rw [hcard_eq p]
    exact strided_backlog_pos_card_with_init_le (switchedCox_monotone ..)
      (fun s => isBacklog_backlog (switchedCox_tame ..) (switchedCox_monotone ..) s)
      hD_eff (τ p) (hτ_gap p)
  have htriv : unifiedMeasure {p : UnifiedSpace H R |
        θ_h ≤ ((Finset.Ico a (a + W_ch)).filter fun j =>
          0 < backlog (X p) (tBase p j + δ)).card} ≤ ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_one]
    exact (measure_mono (Set.subset_univ _)).trans (by rw [measure_univ])
  unfold hostPausedSlotBound
  rw [dcm_ofReal_min, le_min_iff]
  refine ⟨htriv, ?_⟩
  rw [dcm_ofReal_min, le_min_iff]
  constructor
  · -- Branch 1: Chernoff
    split_ifs with hsp
    · unfold hostPausedSlotChernoffBound; dsimp only
      split_ifs with hcond
      · obtain ⟨hΛ, hB0, hρ, hload⟩ := hcond
        have hBN_pos : 0 < B_N := lt_trans (mul_pos (hostPausedCapLoad_pos z_os z_rh) hL_ch) hρ
        let E1 : Set (UnifiedSpace H R) := {p | (θ_hA : ℝ) ≤ ∑ i : Fin N,
          if 0 < X p (τ p i.succ) - X p (τ p i.castSucc) then (1 : ℝ) else 0}
        let E2 : Set (UnifiedSpace H R) := {p | B_0 < backlog (X p) (t₀ p)}
        let E3 : Set (UnifiedSpace H R) := {p | B_N < X p (t₁ p) - X p (t₀ p)}
        have hsub : {p : UnifiedSpace H R |
              θ_h ≤ ((Finset.Ico a (a + W_ch)).filter fun j =>
                0 < backlog (X p) (tBase p j + δ)).card} ⊆ E1 ∪ (E2 ∪ E3) := by
          intro p hge
          by_contra hnone; simp only [Set.mem_union, not_or] at hnone
          obtain ⟨h1, h2, h3⟩ := hnone
          dsimp only [E1, E2, E3, Set.mem_ofPred_eq] at h1 h2 h3
          push Not at h1 h2 h3
          have hsum_eq : (∑ i : Fin N, if 0 < X p (τ p i.succ) - X p (τ p i.castSucc)
                then (1 : ℝ) else 0)
              = ((Finset.univ.filter fun i : Fin N =>
                  X p (τ p i.castSucc) < X p (τ p i.succ)).card : ℝ) := by
            rw [Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hlt : X p (τ p i.castSucc) < X p (τ p i.succ)
            · rw [ite_eq_left (sub_pos.mpr hlt), ite_eq_left hlt]; norm_num
            · rw [ite_eq_right (fun h => hlt (sub_pos.mp h)), ite_eq_right hlt]; norm_num
          have hdec := hdecomp p
          have hgeR : (θ_h : ℝ) ≤ (((Finset.Ico a (a + W_ch)).filter fun j =>
              0 < backlog (X p) (tBase p j + δ)).card : ℝ) := by exact_mod_cast hge
          have hdiv : (backlog (X p) (t₀ p) + (X p (t₁ p) - X p (t₀ p))) / D_eff
              ≤ (B_0 + B_N) / D_eff :=
            div_le_div_of_nonneg_right (by linarith) hD_eff.le
          linarith
        have hb1 := unified_hostPaused_slot_jumps_chernoff_at_xiOs_le hPh v h hPh_os hv_os
          hL_ch ht_span ht0_m ht0_cd hτ_mono (fun _ => le_rfl) (fun _ => le_rfl) hΛ
        have hb2 := unified_hostPaused_backlog_hybrid_at_xiOs_le hPh v h hPh_os hv_os
          ht0_m ht0_cd K₀ hB0 hload
        have hb3 := unified_hostPaused_sub_chernoff_at_xiOs_le hPh v h hPh_os hv_os
          hL_ch.le ht_span ht0_m ht0_cd hBN_pos hρ
        calc unifiedMeasure _ ≤ unifiedMeasure (E1 ∪ (E2 ∪ E3)) := measure_mono hsub
          _ ≤ unifiedMeasure E1 + (unifiedMeasure E2 + unifiedMeasure E3) :=
              (measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _)
          _ ≤ ENNReal.ofReal (2 * komatsuTail z_rh * (1 + fpHostSwRateMean * L_ch)
                + Real.exp ((hostPausedCapRate z_os z_rh * L_ch)
                    * ((θ_hA : ℝ) / (hostPausedCapRate z_os z_rh * L_ch) - 1)
                  - (θ_hA : ℝ) * Real.log ((θ_hA : ℝ) / (hostPausedCapRate z_os z_rh * L_ch))))
              + (ENNReal.ofReal (hostPausedHybridTail z_os K₀ B_0 z_rh)
                + ENNReal.ofReal (3 * komatsuTail z_rh * (1 + fpHostSwRateMean * L_ch)
                  + Real.exp (-(B_N / hostPausedCapMean z_os z_rh)
                    * (1 - Real.sqrt (hostPausedCapLoad z_os z_rh * L_ch / B_N)) ^ 2))) :=
              add_le_add hb1 (add_le_add hb2 hb3)
          _ = ENNReal.ofReal _ := by
              have hnn1 : 0 ≤ 2 * komatsuTail z_rh * (1 + fpHostSwRateMean * L_ch)
                  + Real.exp ((hostPausedCapRate z_os z_rh * L_ch)
                      * ((θ_hA : ℝ) / (hostPausedCapRate z_os z_rh * L_ch) - 1)
                    - (θ_hA : ℝ) * Real.log ((θ_hA : ℝ) / (hostPausedCapRate z_os z_rh * L_ch))) :=
                add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (komatsuTail_nonneg z_rh))
                  (add_nonneg zero_le_one (mul_nonneg fpHostSwRateMean_nonneg hL_ch.le)))
                  (Real.exp_pos _).le
              have hnn2 : 0 ≤ hostPausedHybridTail z_os K₀ B_0 z_rh :=
                hostPausedHybridTail_nonneg z_os K₀ hB0 z_rh
              have hnn3 : 0 ≤ 3 * komatsuTail z_rh * (1 + fpHostSwRateMean * L_ch)
                  + Real.exp (-(B_N / hostPausedCapMean z_os z_rh)
                    * (1 - Real.sqrt (hostPausedCapLoad z_os z_rh * L_ch / B_N)) ^ 2) :=
                add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (komatsuTail_nonneg z_rh))
                  (add_nonneg zero_le_one (mul_nonneg fpHostSwRateMean_nonneg hL_ch.le)))
                  (Real.exp_pos _).le
              rw [← ENNReal.ofReal_add hnn2 hnn3, ← ENNReal.ofReal_add hnn1 (add_nonneg hnn2 hnn3)]
              congr 1; ring
      · exact htriv
    · exact htriv
  · -- Branch 2: Markov
    split_ifs with hsp
    · unfold hostPausedSlotMarkovBound
      split_ifs with hcond
      · obtain ⟨hB0, hrest, hload⟩ := hcond
        let E1 : Set (UnifiedSpace H R) := {p | B_0_mk < backlog (X p) (t₀ p)}
        let Z : UnifiedSpace H R → ℝ := fun p =>
          ((Finset.univ.filter fun i : Fin N => X p (τ p i.castSucc) < X p (τ p i.succ)).card : ℝ)
            + (X p (t₁ p) - X p (t₀ p)) / D_eff
        let E2 : Set (UnifiedSpace H R) := {p | θ_rest ≤ Z p}
        have hsub : {p : UnifiedSpace H R |
              θ_h ≤ ((Finset.Ico a (a + W_ch)).filter fun j =>
                0 < backlog (X p) (tBase p j + δ)).card} ⊆ E1 ∪ E2 := by
          intro p hge
          by_contra hnone; simp only [Set.mem_union, not_or] at hnone
          obtain ⟨h1, h2⟩ := hnone
          dsimp only [E1, E2, Z, Set.mem_ofPred_eq] at h1 h2
          push Not at h1 h2
          have hdec := hdecomp p
          have hgeR : (θ_h : ℝ) ≤ (((Finset.Ico a (a + W_ch)).filter fun j =>
              0 < backlog (X p) (tBase p j + δ)).card : ℝ) := by exact_mod_cast hge
          have hsplit_div : (backlog (X p) (t₀ p) + (X p (t₁ p) - X p (t₀ p))) / D_eff
              = backlog (X p) (t₀ p) / D_eff + (X p (t₁ p) - X p (t₀ p)) / D_eff :=
            add_div _ _ _
          have hbl_div : backlog (X p) (t₀ p) / D_eff ≤ B_0_mk / D_eff :=
            div_le_div_of_nonneg_right h1 hD_eff.le
          linarith
        have hb1 := unified_hostPaused_backlog_hybrid_at_xiOs_le hPh v h hPh_os hv_os
          ht0_m ht0_cd K₀ hB0 hload
        -- Bound `unifiedMeasure E2` via `lintegral_mono` (no measurability needed for `E2`!):
        have hE2 : unifiedMeasure E2 ≤ ENNReal.ofReal
            ((hostPausedRateAt z_os * L_ch + hostPausedLoadAt z_os * L_ch / D_eff) / θ_rest) := by
          have hsub_ind : ∀ p : UnifiedSpace H R, E2.indicator (1 : UnifiedSpace H R → ℝ≥0∞) p
              ≤ ENNReal.ofReal (1 / θ_rest) * ENNReal.ofReal (Z p) := fun p => by
            by_cases hp : p ∈ E2
            · rw [Set.indicator_of_mem hp, Pi.one_apply, ← ENNReal.ofReal_mul (by positivity)]
              have hge1 : (1 : ℝ) ≤ (1 / θ_rest) * Z p := by
                have h1 : θ_rest ≤ Z p := hp
                rw [one_div_mul_eq_div, one_le_div hrest]; exact h1
              exact (ENNReal.ofReal_one.symm).trans_le (ENNReal.ofReal_le_ofReal hge1)
            · rw [Set.indicator_of_notMem hp]; exact zero_le
          have hX_rc_m := hp_freeze_rc_and_meas hPh v h
          have hXτ_m : ∀ i : Fin (N + 1), Measurable fun p => X p (τ p i) := fun i =>
            measurable_rightCont_comp_dcm hX_rc_m.1 hX_rc_m.2 ((htBase_m _).add measurable_const)
          have hms_i : ∀ i : Fin N, MeasurableSet {p : UnifiedSpace H R |
              X p (τ p i.castSucc) < X p (τ p i.succ)} := fun i =>
            measurableSet_lt (hXτ_m i.castSucc) (hXτ_m i.succ)
          have hZ_m : Measurable Z := by
            have hcnt_eq : (fun p : UnifiedSpace H R =>
                  ((Finset.univ.filter fun i : Fin N =>
                    X p (τ p i.castSucc) < X p (τ p i.succ)).card : ℝ))
                = fun p => ∑ i : Fin N,
                    if X p (τ p i.castSucc) < X p (τ p i.succ) then (1 : ℝ) else 0 := by
              funext p; rw [Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun i _ => ?_; split_ifs <;> simp
            have hm1 : Measurable fun p : UnifiedSpace H R =>
                ((Finset.univ.filter fun i : Fin N =>
                  X p (τ p i.castSucc) < X p (τ p i.succ)).card : ℝ) := by
              rw [hcnt_eq]
              exact Finset.measurable_sum Finset.univ fun i _ =>
                measurable_const.ite (hms_i i) measurable_const
            exact hm1.add (((hXτ_m (Fin.last N)).sub (hXτ_m 0)).div_const D_eff)
          have hms2 : MeasurableSet E2 := measurableSet_le measurable_const hZ_m
          have hZ_int : ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (Z p) ∂unifiedMeasure
              ≤ ENNReal.ofReal (hostPausedRateAt z_os * L_ch
                + hostPausedLoadAt z_os * L_ch / D_eff) := by
            let S_i : Fin N → Set (UnifiedSpace H R) := fun i =>
              {p : UnifiedSpace H R | X p (τ p i.castSucc) < X p (τ p i.succ)}
            have hZ_eq : ∀ p : UnifiedSpace H R, ENNReal.ofReal (Z p)
                = (∑ i : Fin N, Set.indicator (S_i i) (1 : UnifiedSpace H R → ℝ≥0∞) p)
                  + ENNReal.ofReal (1 / D_eff) * ENNReal.ofReal (X p (t₁ p) - X p (t₀ p)) := by
              intro p; dsimp only [Z]
              have hmono : X p (t₀ p) ≤ X p (t₁ p) := switchedCox_monotone _ _ _ _ _ _ _ _
                (hτ_mono p |>.monotone (Fin.zero_le _))
              rw [ENNReal.ofReal_add (Nat.cast_nonneg _)
                (div_nonneg (sub_nonneg.mpr hmono) hD_eff.le),
                ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              · rw [Finset.card_filter, Nat.cast_sum, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by
                  split_ifs <;> norm_num)]
                refine Finset.sum_congr rfl fun i _ => ?_
                by_cases hlt : X p (τ p i.castSucc) < X p (τ p i.succ)
                · rw [ite_eq_left hlt, Set.indicator_of_mem hlt]; simp
                · rw [ite_eq_right hlt, Set.indicator_of_notMem hlt]; simp
              · congr 1; ring
            simp_rw [hZ_eq]
            have hm_sum : Measurable fun p : UnifiedSpace H R =>
                ∑ i : Fin N, Set.indicator (S_i i) (1 : UnifiedSpace H R → ℝ≥0∞) p :=
              Finset.measurable_sum Finset.univ fun i _ => measurable_const.indicator (hms_i i)
            have hsum_eq' : ∫⁻ p : UnifiedSpace H R, (∑ i : Fin N,
                  Set.indicator (S_i i) (1 : UnifiedSpace H R → ℝ≥0∞) p) ∂unifiedMeasure
                = ∑ i : Fin N, ∫⁻ p : UnifiedSpace H R,
                    Set.indicator (S_i i) (1 : UnifiedSpace H R → ℝ≥0∞) p ∂unifiedMeasure :=
              lintegral_finset_sum_tail _ _ _ fun i _ => measurable_const.indicator (hms_i i)
            rw [lintegral_add_left hm_sum, hsum_eq', lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            have hjmp_sum : ∑ i : Fin N, ∫⁻ p : UnifiedSpace H R,
                  Set.indicator (S_i i) (1 : UnifiedSpace H R → ℝ≥0∞) p ∂unifiedMeasure
                ≤ ENNReal.ofReal (hostPausedRateAt z_os * L_ch) := by
              calc _ = ∑ i : Fin N, unifiedMeasure (S_i i) :=
                    Finset.sum_congr rfl fun i _ => lintegral_indicator_one (hms_i i)
                _ ≤ ∑ _i : Fin N, ENNReal.ofReal (hostPausedRateAt z_os * L_step) :=
                    Finset.sum_le_sum fun i _ =>
                      (unified_hostPaused_inc_and_jump_at_xiOs_le hPh v h hPh_os hv_os hL_step
                        (t₀ := fun p => τ p i.castSucc) (t₁ := fun p => τ p i.succ)
                        (fun p => by
                          dsimp only [τ, Fin.val_succ, Fin.val_castSucc]
                          have heq : a + (i.val + 1) = a + i.val + 1 := by omega
                          rw [heq]; linarith [htBase_up p (a + i.val)])
                        ((htBase_m _).add measurable_const)
                        (fun p₁ p₂ hH hD => by dsimp only [τ]; rw [htBase_cd _ p₁ p₂ hH hD])).2
                _ = ENNReal.ofReal ((N : ℝ) * (hostPausedRateAt z_os * L_step)) := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                      ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
                _ ≤ ENNReal.ofReal (hostPausedRateAt z_os * L_ch) := by
                    refine ENNReal.ofReal_le_ofReal ?_
                    have : (N : ℝ) * (hostPausedRateAt z_os * L_step)
                        = hostPausedRateAt z_os * ((N : ℝ) * L_step) := by ring
                    rw [this]
                    exact mul_le_mul_of_nonneg_left hspan_step (hostPausedRateAt_pos z_os).le
            have hinc_bd : ENNReal.ofReal (1 / D_eff) * ∫⁻ p : UnifiedSpace H R,
                  ENNReal.ofReal (X p (t₁ p) - X p (t₀ p)) ∂unifiedMeasure
                ≤ ENNReal.ofReal (hostPausedLoadAt z_os * L_ch / D_eff) := by
              calc _ ≤ ENNReal.ofReal (1 / D_eff) * ENNReal.ofReal (hostPausedLoadAt z_os * L_ch) :=
                    mul_le_mul' le_rfl (unified_hostPaused_inc_and_jump_at_xiOs_le hPh v h hPh_os
                      hv_os hL_ch.le ht_span ht0_m ht0_cd).1
                _ = ENNReal.ofReal (hostPausedLoadAt z_os * L_ch / D_eff) := by
                    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
            exact (add_le_add hjmp_sum hinc_bd).trans_eq
              (ENNReal.ofReal_add (mul_nonneg (hostPausedRateAt_pos z_os).le hL_ch.le)
                (div_nonneg (mul_nonneg (hostPausedLoadAt_pos z_os).le hL_ch.le) hD_eff.le)).symm
          calc unifiedMeasure E2
              = ∫⁻ p : UnifiedSpace H R, E2.indicator 1 p ∂unifiedMeasure :=
                (lintegral_indicator_one hms2).symm
            _ ≤ ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (1 / θ_rest) * ENNReal.ofReal (Z p)
                ∂unifiedMeasure := lintegral_mono hsub_ind
            _ = ENNReal.ofReal (1 / θ_rest) * ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (Z p)
                ∂unifiedMeasure := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
            _ ≤ ENNReal.ofReal (1 / θ_rest) * ENNReal.ofReal (hostPausedRateAt z_os * L_ch
                + hostPausedLoadAt z_os * L_ch / D_eff) := mul_le_mul' le_rfl hZ_int
            _ = ENNReal.ofReal ((hostPausedRateAt z_os * L_ch
                + hostPausedLoadAt z_os * L_ch / D_eff) / θ_rest) := by
                rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        calc unifiedMeasure _ ≤ unifiedMeasure (E1 ∪ E2) := measure_mono hsub
          _ ≤ unifiedMeasure E1 + unifiedMeasure E2 := measure_union_le _ _
          _ ≤ ENNReal.ofReal (hostPausedHybridTail z_os K₀ B_0_mk z_rh)
              + ENNReal.ofReal ((hostPausedRateAt z_os * L_ch
                + hostPausedLoadAt z_os * L_ch / D_eff) / θ_rest) := add_le_add hb1 hE2
          _ = ENNReal.ofReal _ :=
              (ENNReal.ofReal_add (hostPausedHybridTail_nonneg z_os K₀ hB0 z_rh)
                (div_nonneg (add_nonneg (mul_nonneg (hostPausedRateAt_pos z_os).le hL_ch.le)
                  (div_nonneg (mul_nonneg (hostPausedLoadAt_pos z_os).le hL_ch.le) hD_eff.le))
                  hrest.le)).symm
      · exact htriv
    · exact htriv

/-- Combined minimum fixed-`ξ_os ≤ z_os` `hostPaused` strided-exceedance bound (Chernoff vs Markov)
on ANY strided random grid inside `[t₀ p, t₁ p]` with spacing `≥ P_h`. -/
def hostPausedStridedGeBound (z_os L_span : ℝ) (K₀ : ℕ) (z_rh B_0 B_N : ℝ) : ℝ :=
  min 1 (if 0 < B_0 ∧ 0 < B_N ∧ hostPausedCapLoad z_os z_rh < 1 / 2 then
    hostPausedHybridTail z_os K₀ B_0 z_rh
      + min ((hostPausedLoadAt z_os * L_span) / B_N)
          (if hostPausedCapLoad z_os z_rh * L_span < B_N then
            3 * komatsuTail z_rh * (1 + fpHostSwRateMean * L_span)
              + Real.exp (-(B_N / hostPausedCapMean z_os z_rh)
                * (1 - Real.sqrt (hostPausedCapLoad z_os z_rh * L_span / B_N)) ^ 2)
          else 1)
  else 1)

theorem hostPausedStridedGeBound_nonneg (z_os : ℝ) {L_span : ℝ} (hL : 0 ≤ L_span)
    (K₀ : ℕ) (z_rh B_0 B_N : ℝ) :
    0 ≤ hostPausedStridedGeBound z_os L_span K₀ z_rh B_0 B_N := by
  unfold hostPausedStridedGeBound
  refine le_min zero_le_one ?_
  by_cases h : 0 < B_0 ∧ 0 < B_N ∧ hostPausedCapLoad z_os z_rh < 1 / 2
  · rw [ite_eq_left h]
    refine add_nonneg (hostPausedHybridTail_nonneg z_os K₀ h.1 z_rh) (le_min ?_ ?_)
    · exact div_nonneg (mul_nonneg (hostPausedLoadAt_pos z_os).le hL) h.2.1.le
    · by_cases hρ : hostPausedCapLoad z_os z_rh * L_span < B_N
      · rw [ite_eq_left hρ]
        exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (komatsuTail_nonneg z_rh))
          (add_nonneg zero_le_one (mul_nonneg fpHostSwRateMean_nonneg hL))) (Real.exp_pos _).le
      · rw [ite_eq_right hρ]; exact zero_le_one
  · rw [ite_eq_right h]; exact zero_le_one

/-- **Fixed-`ξ_os ≤ z_os` `hostPaused` strided-exceedance bound:**
for ANY (even `hostPaused`-dependent!) random grid `ts p : List Time` in `[t₀ p, t₁ p]` with
`t₀, t₁` clock/dev-only of span `≤ L_span` and spacing `≥ P_h`, proves
`P(k_h ≤ #{i | P_h < backlog hp_freeze (ts p)[i]}) ≤ ofReal (hostPausedStridedGeBound ...)`
whenever `B_0 + B_N < k_h * P_h`. -/
theorem unified_hostPaused_strided_ge_at_xiOs_le
    {Ph : HyperCoord H R → Prop} [DecidablePred Ph]
    (hPh : ∀ c, Ph c → isMacroHyperCoord c)
    (v : (c : {c : HyperCoord H R // Ph c}) → c.1.Val)
    (h : H) (hPh_os : Ph (.xiHostOs h)) {z_os : ℝ} (hv_os : v ⟨.xiHostOs h, hPh_os⟩ ≤ z_os)
    {t₀ t₁ : UnifiedSpace H R → Time} {ts : UnifiedSpace H R → List Time} {L_span P_h : ℝ}
    (hL : 0 ≤ L_span) (hP : 0 < P_h)
    (ht_le : ∀ p, t₀ p ≤ t₁ p) (ht_span : ∀ p, t₁ p - t₀ p ≤ L_span)
    (ht0_m : Measurable t₀)
    (ht0_cd : ∀ p₁ p₂, (∀ c, isClockDevHyperCoord c → p₁.1 c = p₂.1 c) →
      (∀ d, isClockDevDynCoord d → p₁.2 d = p₂.2 d) → t₀ p₁ = t₀ p₂)
    (hts_bds : ∀ p (i : Fin (ts p).length), t₀ p ≤ (ts p)[i] ∧ (ts p)[i] ≤ t₁ p)
    (hts_gap : ∀ p (j : ℕ) (hj : j + 1 < (ts p).length), P_h ≤ (ts p)[j + 1] - (ts p)[j])
    (K₀ : ℕ) (z_rh B_0 B_N : ℝ) {k_h : ℕ} (hsplit : B_0 + B_N < (k_h : ℝ) * P_h) :
    open Classical in
    unifiedMeasure {p : UnifiedSpace H R |
        k_h ≤ (Finset.univ.filter fun i : Fin (ts p).length =>
          P_h < backlog (PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1))
            (extractDyn p.2) h) (ts p)[i]).card}
      ≤ ENNReal.ofReal (hostPausedStridedGeBound z_os L_span K₀ z_rh B_0 B_N) := by
  classical
  let X : UnifiedSpace H R → Time → ℝ := fun p =>
    PathSample.hostPaused (extractHyper (hyperFreeze Ph v p.1)) (extractDyn p.2) h
  have htriv : unifiedMeasure {p : UnifiedSpace H R |
        k_h ≤ (Finset.univ.filter fun i : Fin (ts p).length =>
          P_h < backlog (X p) (ts p)[i]).card} ≤ ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_one]
    exact (measure_mono (Set.subset_univ _)).trans (by rw [measure_univ])
  unfold hostPausedStridedGeBound
  rw [dcm_ofReal_min, le_min_iff]
  refine ⟨htriv, ?_⟩
  by_cases hcond : 0 < B_0 ∧ 0 < B_N ∧ hostPausedCapLoad z_os z_rh < 1 / 2
  · rw [ite_eq_left hcond]
    obtain ⟨hB0, hBN, hload⟩ := hcond
    let E1 : Set (UnifiedSpace H R) := {p | B_0 < backlog (X p) (t₀ p)}
    let E2 : Set (UnifiedSpace H R) := {p | B_N < X p (t₁ p) - X p (t₀ p)}
    have hsub : {p : UnifiedSpace H R |
          k_h ≤ (Finset.univ.filter fun i : Fin (ts p).length =>
            P_h < backlog (X p) (ts p)[i]).card} ⊆ E1 ∪ E2 := by
      intro p hge
      -- Extract strictly increasing indices with `P_h < backlog (X p) (ts p)[i]`:
      let badIdxs : List (Fin (ts p).length) :=
        (List.finRange (ts p).length).filter fun i => decide (P_h < backlog (X p) (ts p)[i])
      have hbad_card : badIdxs.length = (Finset.univ.filter fun i : Fin (ts p).length =>
          P_h < backlog (X p) (ts p)[i]).card := by
        have hnd : badIdxs.Nodup := (List.nodup_finRange _).filter _
        rw [← List.toFinset_card_of_nodup hnd]
        congr 1; ext i; simp [badIdxs]
      let subT : Fin badIdxs.length → Time := fun k => (ts p)[badIdxs[k]]
      have hsub_gap : ∀ j (hj : j + 1 < badIdxs.length),
          P_h ≤ subT ⟨j + 1, hj⟩ - subT ⟨j, by omega⟩ := by
        have hpair : badIdxs.Pairwise fun a b : Fin (ts p).length => a.val < b.val :=
          (List.pairwise_lt_finRange _).filter _
        have hmono_ts : ∀ a b : Fin (ts p).length, a.val < b.val → P_h ≤ (ts p)[b] - (ts p)[a] := by
          intro a b hab
          have hrec : ∀ d (hd : a.val + d + 1 < (ts p).length),
              P_h ≤ (ts p)[a.val + d + 1]'hd - (ts p)[a] := by
            intro d
            induction d with
            | zero => intro hd; exact hts_gap p a.val hd
            | succ d ih =>
                intro hd
                have h1 := ih (by omega)
                have h2 := hts_gap p (a.val + d + 1) (by omega)
                have hidx : (ts p)[a.val + (d + 1) + 1]'hd = (ts p)[a.val + d + 1 + 1]'(by omega) :=
                  by congr 1
                rw [hidx]; linarith
          have hd : b.val = a.val + (b.val - a.val - 1) + 1 := by omega
          have h1 := hrec (b.val - a.val - 1) (by omega)
          have hb_eq : (ts p)[b] = (ts p)[a.val + (b.val - a.val - 1) + 1]'(by omega) := by
            simp [← hd]
          rw [hb_eq]; exact h1
        intro j hj
        have hlt := List.pairwise_iff_getElem.mp hpair j (j + 1) (by omega) hj (by omega)
        exact hmono_ts _ _ hlt
      have hmul := strided_backlog_ge_card_mul_le (X := X p) (switchedCox_monotone ..)
        (fun s => isBacklog_backlog (switchedCox_tame ..) (switchedCox_monotone ..) s)
        hP.le (ht_le p) subT (fun k => hts_bds p badIdxs[k]) hsub_gap
        (fun k => (decide_eq_true_eq.mp (List.mem_filter.mp (List.getElem_mem k.isLt)).2).le)
      have hgeR : (k_h : ℝ) * P_h ≤ (badIdxs.length : ℝ) * P_h := by
        refine mul_le_mul_of_nonneg_right ?_ hP.le
        rw [hbad_card]; exact_mod_cast hge
      by_contra hnone; simp only [Set.mem_union, not_or] at hnone
      obtain ⟨h1, h2⟩ := hnone
      dsimp only [E1, E2, Set.mem_ofPred_eq] at h1 h2; push Not at h1 h2
      linarith
    have hb1 := unified_hostPaused_backlog_hybrid_at_xiOs_le hPh v h hPh_os hv_os
      ht0_m ht0_cd K₀ hB0 hload
    have hb2_mk : unifiedMeasure E2 ≤ ENNReal.ofReal ((hostPausedLoadAt z_os * L_span) / B_N) := by
      have hsub_t0 : E2 ⊆ {p : UnifiedSpace H R |
          B_N < X p (t₀ p + L_span) - X p (t₀ p)} := fun p hp => by
        dsimp only [E2, Set.mem_ofPred_eq] at hp ⊢
        have hmono : X p (t₁ p) ≤ X p (t₀ p + L_span) :=
          switchedCox_monotone _ _ _ _ _ _ _ _ (by linarith [ht_span p])
        linarith
      have hX_rc_m := hp_freeze_rc_and_meas hPh v h
      have hinc_m : Measurable fun p : UnifiedSpace H R => X p (t₀ p + L_span) - X p (t₀ p) :=
        (measurable_rightCont_comp_dcm hX_rc_m.1 hX_rc_m.2 (ht0_m.add measurable_const)).sub
          (measurable_rightCont_comp_dcm hX_rc_m.1 hX_rc_m.2 ht0_m)
      have hms_e : MeasurableSet {p : UnifiedSpace H R | B_N < X p (t₀ p + L_span) - X p (t₀ p)} :=
        measurableSet_lt measurable_const hinc_m
      have hinc_int := (unified_hostPaused_inc_and_jump_at_xiOs_le hPh v h hPh_os hv_os hL
        (t₀ := t₀) (t₁ := fun p => t₀ p + L_span) (fun _ => by linarith) ht0_m ht0_cd).1
      calc unifiedMeasure E2
          ≤ unifiedMeasure {p : UnifiedSpace H R | B_N < X p (t₀ p + L_span) - X p (t₀ p)} :=
            measure_mono hsub_t0
        _ = ∫⁻ p : UnifiedSpace H R, {p' | B_N < X p' (t₀ p' + L_span) - X p' (t₀ p')}.indicator
              1 p ∂unifiedMeasure := (lintegral_indicator_one hms_e).symm
        _ ≤ ∫⁻ p : UnifiedSpace H R, ENNReal.ofReal (1 / B_N)
              * ENNReal.ofReal (X p (t₀ p + L_span) - X p (t₀ p)) ∂unifiedMeasure :=
            lintegral_mono fun p => by
              by_cases hp : B_N < X p (t₀ p + L_span) - X p (t₀ p)
              · rw [Set.indicator_of_mem hp, Pi.one_apply, ← ENNReal.ofReal_mul (by positivity)]
                exact ENNReal.ofReal_one.symm.trans_le (ENNReal.ofReal_le_ofReal (by
                  rw [one_div_mul_eq_div, one_le_div hBN]; exact hp.le))
              · rw [Set.indicator_of_notMem hp]; exact zero_le
        _ = ENNReal.ofReal (1 / B_N) * ∫⁻ p : UnifiedSpace H R,
              ENNReal.ofReal (X p (t₀ p + L_span) - X p (t₀ p)) ∂unifiedMeasure :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (1 / B_N) * ENNReal.ofReal (hostPausedLoadAt z_os * L_span) :=
            mul_le_mul' le_rfl hinc_int
        _ = ENNReal.ofReal ((hostPausedLoadAt z_os * L_span) / B_N) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    have hb2_ch : unifiedMeasure E2 ≤ ENNReal.ofReal
        (if hostPausedCapLoad z_os z_rh * L_span < B_N then
          3 * komatsuTail z_rh * (1 + fpHostSwRateMean * L_span)
            + Real.exp (-(B_N / hostPausedCapMean z_os z_rh)
              * (1 - Real.sqrt (hostPausedCapLoad z_os z_rh * L_span / B_N)) ^ 2)
        else 1) := by
      by_cases hρ : hostPausedCapLoad z_os z_rh * L_span < B_N
      · rw [ite_eq_left hρ]
        exact unified_hostPaused_sub_chernoff_at_xiOs_le hPh v h hPh_os hv_os
          hL ht_span ht0_m ht0_cd hBN hρ
      · rw [ite_eq_right hρ, ENNReal.ofReal_one]
        exact (measure_mono (Set.subset_univ _)).trans (by rw [measure_univ])
    have hb2 : unifiedMeasure E2 ≤ ENNReal.ofReal
        (min ((hostPausedLoadAt z_os * L_span) / B_N)
          (if hostPausedCapLoad z_os z_rh * L_span < B_N then
            3 * komatsuTail z_rh * (1 + fpHostSwRateMean * L_span)
              + Real.exp (-(B_N / hostPausedCapMean z_os z_rh)
                * (1 - Real.sqrt (hostPausedCapLoad z_os z_rh * L_span / B_N)) ^ 2)
          else 1)) := by
      rw [dcm_ofReal_min, le_min_iff]
      exact ⟨hb2_mk, hb2_ch⟩
    have hnn2 : 0 ≤ min ((hostPausedLoadAt z_os * L_span) / B_N)
        (if hostPausedCapLoad z_os z_rh * L_span < B_N then
          3 * komatsuTail z_rh * (1 + fpHostSwRateMean * L_span)
            + Real.exp (-(B_N / hostPausedCapMean z_os z_rh)
              * (1 - Real.sqrt (hostPausedCapLoad z_os z_rh * L_span / B_N)) ^ 2)
        else 1) := le_min (div_nonneg (mul_nonneg (hostPausedLoadAt_pos z_os).le hL) hBN.le) (by
      by_cases hρ : hostPausedCapLoad z_os z_rh * L_span < B_N
      · rw [ite_eq_left hρ]
        exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (komatsuTail_nonneg z_rh))
          (add_nonneg zero_le_one (mul_nonneg fpHostSwRateMean_nonneg hL))) (Real.exp_pos _).le
      · rw [ite_eq_right hρ]; exact zero_le_one)
    calc unifiedMeasure _ ≤ unifiedMeasure (E1 ∪ E2) := measure_mono hsub
      _ ≤ unifiedMeasure E1 + unifiedMeasure E2 := measure_union_le _ _
      _ ≤ ENNReal.ofReal (hostPausedHybridTail z_os K₀ B_0 z_rh) + ENNReal.ofReal _ :=
          add_le_add hb1 hb2
      _ = ENNReal.ofReal _ :=
          (ENNReal.ofReal_add (hostPausedHybridTail_nonneg z_os K₀ hB0 z_rh) hnn2).symm
  · rw [ite_eq_right hcond]; exact htriv

end HostPausedChunkBounds

end Unisono.Solutions.Adaptive.Unified
