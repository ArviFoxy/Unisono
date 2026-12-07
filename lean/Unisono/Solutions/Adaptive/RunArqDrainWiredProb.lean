/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunArqDrainWiredArq
public import Unisono.Solutions.Adaptive.RunDeliveryBound

/-!
# Unconditional Wired-Regime ARQ Delivery Probability Bounds

Combines the deterministic draw-level `N_t`-tick wired ARQ bridge (`RunArqDrainWiredArq`) with
`RunArqDrainWired` (`eraseOutage`, `keepDraw`, `measure_redrawn_sup_gt_le`,
`measure_chosen_freshOwn_delay_wired_le`) and `ChosenMessages` to establish unconditional per-block
delivery tail bounds directly on `adaptiveCodedSolutionOfTold` for wired speaker links:

* **Section 1:** elementary episode, outage-crossover, pause-window, geometric-series, and
  heterogeneous 2-message `ChosenMessages` factoring lemmas (`backlogM_gt_of_no_jump`,
  `measure_outage_gt_inter_past_active_le`, `measure_canPause_gt_le`, `tsum_affine_exp_le`,
  `tsum_epIncTail_affine_le`, `measure_chosen_pair_hetero_le`).
* **Section 2:** uniform factoring against `F_out0_clean ∪ F_drop0` for every non-outage failure
  event of `WiredArqGood` (including the exact geometric series over all earlier reverse feedback
  ticks `m' ≥ 0` and the single-window supremum over all old blocks in `[b - (cacheCap - 1),
  b - M_abs)`).
* **Section 3:** headline unconditional 1-tier and 2-tier wired delivery theorems
  `streaming_algo_block_not_held_wired_1tier_uncond_le` and
  `streaming_algo_block_not_held_wired_2tier_uncond_le`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost
open GenerativeWorld (refOrientation)

/-! ## Section 1 — Outage Crossover, Geometric Series & Heterogeneous `ChosenMessages` Helpers -/

section WiredProbHelpers

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- If a monotone right-continuous cumulative pause path `X` has no jump on `[t₀, t₂]`
(`X t₂ = X t₀`) and its backlog is still positive at `t₂`, then its backlog at `t₀` strictly
exceeds `t₂ - t₀`. -/
theorem backlogM_gt_of_no_jump {X : Time → ℝ} (hmono : Monotone X)
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) {t₀ t₂ : Time} (hle : t₀ ≤ t₂)
    (hno : X t₂ = X t₀) (hpos : 0 < backlogM X t₂) :
    t₂ - t₀ < backlogM X t₀ := by
  have : Nonempty {q : ℚ // 0 ≤ q} := ⟨⟨0, le_rfl⟩⟩
  rw [backlogM_eq_iSup hright] at hpos ⊢
  have hbdd0 : BddAbove (Set.range fun q : {q : ℚ // 0 ≤ q} =>
      X t₀ - X (t₀ - (q : ℚ)) - (q : ℚ)) := by
    by_contra hnb
    have hnb2 : ¬ BddAbove (Set.range fun q : {q : ℚ // 0 ≤ q} =>
        X t₂ - X (t₂ - (q : ℚ)) - (q : ℚ)) := by
      rintro ⟨M, hM⟩
      apply hnb
      refine ⟨M + (t₂ - t₀) + 1, ?_⟩
      rintro _ ⟨q, rfl⟩
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show (t₂ - t₀) + ((q : ℚ) : ℝ)
        < (t₂ - t₀) + ((q : ℚ) : ℝ) + 1 by linarith)
      have hq0 : (0 : ℝ) ≤ (q : ℚ) := by exact_mod_cast q.2
      have hr0 : (0 : ℚ) ≤ r := by exact_mod_cast (by linarith : (0 : ℝ) ≤ (r : ℝ))
      have hle_M : X t₂ - X (t₂ - (r : ℝ)) - (r : ℝ) ≤ M := hM ⟨⟨r, hr0⟩, rfl⟩
      have hXm : X (t₂ - (r : ℝ)) ≤ X (t₀ - ((q : ℚ) : ℝ)) := hmono (by linarith)
      linarith
    have h0 := Real.iSup_of_not_bddAbove hnb2
    linarith
  by_contra hnot
  push Not at hnot
  have hle_zero : (⨆ q : {q : ℚ // 0 ≤ q}, X t₂ - X (t₂ - (q : ℚ)) - (q : ℚ)) ≤ 0 := by
    refine ciSup_le fun q => ?_
    by_cases hq : t₀ ≤ t₂ - ((q : ℚ) : ℝ)
    · have := hmono hq
      have hq0 : (0 : ℝ) ≤ (q : ℚ) := by exact_mod_cast q.2
      linarith
    · push Not at hq
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show t₀ - (t₂ - ((q : ℚ) : ℝ))
        < t₀ - (t₂ - ((q : ℚ) : ℝ)) + ε by linarith)
      have hr0 : (0 : ℚ) ≤ r := by exact_mod_cast (by linarith : (0 : ℝ) ≤ (r : ℝ))
      have hle_sup : X t₀ - X (t₀ - (r : ℝ)) - (r : ℝ)
          ≤ ⨆ q' : {q' : ℚ // 0 ≤ q'}, X t₀ - X (t₀ - (q' : ℚ)) - (q' : ℚ) :=
        le_ciSup hbdd0 ⟨r, hr0⟩
      have hXm : X (t₀ - (r : ℝ)) ≤ X (t₂ - ((q : ℚ) : ℝ)) := hmono (by linarith)
      linarith
  linarith

/-- **Outage threshold crossed with past activity (`measure_outage_gt_inter_past_active_le`):**
for `a ≥ 0` and `0 ≤ g_lo ≤ g_hi`, bounds
`P(a < backlogM X t₀ ∧ ∃ s ∈ [t₀ - g_hi, t₀ - g_lo], 0 < backlogM X s)` by
`e.longer E (g_lo + a) + e.load * (e.rate * g_lo)
  + (e.load + e.rate * (g_hi - g_lo)) * e.longer E a`.
-/
theorem measure_outage_gt_inter_past_active_le {e : TwoPhaseEpisodes} (hv : e.Valid) {E : ℝ → ℝ}
    (hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z) {X : Ω → Time → ℝ}
    (hX : EpisodeProcess e.rate e.law X P) (hXm : AEMeasurable X P)
    {t₀ : Ω → Time} (ht₀ : AEMeasurable t₀ P) (hind : IndepFun t₀ X P)
    {a g_lo g_hi : ℝ} (ha : 0 ≤ a) (hg_lo : 0 ≤ g_lo) (hgh : g_lo ≤ g_hi) :
    P {ω | a < backlogM (X ω) (t₀ ω)
        ∧ ∃ s ∈ Set.Icc (t₀ ω - g_hi) (t₀ ω - g_lo), 0 < backlogM (X ω) s}
      ≤ ENNReal.ofReal (e.longer E (g_lo + a))
        + ENNReal.ofReal (e.load * (e.rate * g_lo))
        + ENNReal.ofReal ((e.load + e.rate * (g_hi - g_lo)) * e.longer E a) := by
  have _ := hX.prob
  have hcov : {ω | a < backlogM (X ω) (t₀ ω)
        ∧ ∃ s ∈ Set.Icc (t₀ ω - g_hi) (t₀ ω - g_lo), 0 < backlogM (X ω) s}
      ⊆ {ω | g_lo + a < backlogM (X ω) (t₀ ω - g_lo)}
        ∪ {ω | 0 < backlogM (X ω) (t₀ ω - g_lo) ∧ 0 < X ω (t₀ ω) - X ω (t₀ ω - g_lo)}
        ∪ {ω | backlogM (X ω) (t₀ ω - g_lo) = 0 ∧ a < backlogM (X ω) (t₀ ω)
            ∧ (0 < backlogM (X ω) (t₀ ω - g_hi)
              ∨ 0 < X ω (t₀ ω - g_lo) - X ω (t₀ ω - g_hi))} := by
    intro ω ⟨ha_gt, s, ⟨hs1, hs2⟩, hspos⟩
    by_cases hmid : 0 < backlogM (X ω) (t₀ ω - g_lo)
    · by_cases hno : X ω (t₀ ω) = X ω (t₀ ω - g_lo)
      · left; left
        have h1 : a < backlogM (X ω) (t₀ ω) := ha_gt
        have hmono_x := hX.monotone ω
        have hright_x := hX.rightContinuous ω
        have : Nonempty {q : ℚ // 0 ≤ q} := ⟨⟨0, le_rfl⟩⟩
        change g_lo + a < backlogM (X ω) (t₀ ω - g_lo)
        rw [backlogM_eq_iSup hright_x] at h1 ⊢
        have hbdd0 : BddAbove (Set.range fun q : {q : ℚ // 0 ≤ q} =>
            X ω (t₀ ω - g_lo) - X ω (t₀ ω - g_lo - (q : ℚ)) - (q : ℚ)) := by
          by_contra hnb
          have hnb2 : ¬ BddAbove (Set.range fun q : {q : ℚ // 0 ≤ q} =>
              X ω (t₀ ω) - X ω (t₀ ω - (q : ℚ)) - (q : ℚ)) := by
            rintro ⟨M, hM⟩
            apply hnb
            refine ⟨M + g_lo + 1, ?_⟩
            rintro _ ⟨q, rfl⟩
            obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show g_lo + ((q : ℚ) : ℝ)
              < g_lo + ((q : ℚ) : ℝ) + 1 by linarith)
            have hq0 : (0 : ℝ) ≤ (q : ℚ) := by exact_mod_cast q.2
            have hr0 : (0 : ℚ) ≤ r := by exact_mod_cast (by linarith : (0 : ℝ) ≤ (r : ℝ))
            have hle_M : X ω (t₀ ω) - X ω (t₀ ω - (r : ℝ)) - (r : ℝ) ≤ M := hM ⟨⟨r, hr0⟩, rfl⟩
            have hXm := hmono_x (show t₀ ω - (r : ℝ) ≤ t₀ ω - g_lo - ((q : ℚ) : ℝ) by linarith)
            linarith
          have h0 := Real.iSup_of_not_bddAbove hnb2; linarith
        by_contra hnot; push Not at hnot
        have hle_a : (⨆ q : {q : ℚ // 0 ≤ q},
            X ω (t₀ ω) - X ω (t₀ ω - (q : ℚ)) - (q : ℚ)) ≤ a := by
          refine ciSup_le fun q => ?_
          by_cases hq : t₀ ω - g_lo ≤ t₀ ω - ((q : ℚ) : ℝ)
          · have := hmono_x hq
            have hq0 : (0 : ℝ) ≤ (q : ℚ) := by exact_mod_cast q.2
            linarith
          · push Not at hq
            refine le_of_forall_pos_le_add fun ε hε => ?_
            obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show (t₀ ω - g_lo) - (t₀ ω - ((q : ℚ) : ℝ))
              < (t₀ ω - g_lo) - (t₀ ω - ((q : ℚ) : ℝ)) + ε by linarith)
            have hr0 : (0 : ℚ) ≤ r := by exact_mod_cast (by linarith : (0 : ℝ) ≤ (r : ℝ))
            have hle_sup := le_ciSup hbdd0 ⟨r, hr0⟩
            have hXm := hmono_x (show t₀ ω - g_lo - (r : ℝ) ≤ t₀ ω - ((q : ℚ) : ℝ) by linarith)
            linarith
        linarith
      · left; right
        have hge := hX.monotone ω (show t₀ ω - g_lo ≤ t₀ ω by linarith)
        exact ⟨hmid, lt_of_le_of_ne (sub_nonneg.2 hge) (fun h => hno (sub_eq_zero.1 h.symm))⟩
    · right
      have hmid0 : backlogM (X ω) (t₀ ω - g_lo) = 0 :=
        le_antisymm (not_lt.1 hmid) (backlogM_nonneg (hX.rightContinuous ω) _)
      refine ⟨hmid0, ha_gt, ?_⟩
      by_contra hneither; push Not at hneither
      have hhi0 : backlogM (X ω) (t₀ ω - g_hi) = 0 :=
        le_antisymm hneither.1 (backlogM_nonneg (hX.rightContinuous ω) _)
      have heq : X ω (t₀ ω - g_lo) = X ω (t₀ ω - g_hi) :=
        le_antisymm (by linarith [hneither.2]) (hX.monotone ω (by linarith))
      have hs0 := backlog_zero_on_Icc (hX.monotone ω) (hX.rightContinuous ω) hs1 hs2
        (by rwa [backlog_eq_backlogM (hX.monotone ω) (hX.rightContinuous ω)]) heq
      rw [backlog_eq_backlogM (hX.monotone ω) (hX.rightContinuous ω)] at hs0
      linarith
  refine (measure_mono hcov).trans ((measure_union_le _ _).trans ?_)
  refine add_le_add ((measure_union_le _ _).trans (add_le_add ?_ ?_)) ?_
  · -- Term 1: `g_lo + a < backlogM X (t₀ - g_lo)`
    have hSm : MeasurableSet {q : Time × (Time → ℝ) | g_lo + a < backlogM q.2 (q.1 - g_lo)} :=
      measurableSet_Ioi.preimage (measurable_backlogM_comp measurable_snd
        (measurable_fst.sub_const g_lo))
    exact measure_mem_le_of_indepFun ht₀ hXm hind hSm fun t =>
      hv.measure_gt_le hE hX (t - g_lo) (add_nonneg hg_lo ha)
  · -- Term 2: `0 < backlogM X (t₀ - g_lo) ∧ 0 < X t₀ - X (t₀ - g_lo)`
    have hSm : MeasurableSet {q : Time × (Time → ℝ) |
        0 < backlogM q.2 (q.1 - g_lo)
        ∧ 0 < valueAfter q.2 q.1 - valueAfter q.2 (q.1 - g_lo)} :=
      (measurableSet_Ioi.preimage (measurable_backlogM_comp measurable_snd
          (measurable_fst.sub_const g_lo))).inter
        (measurableSet_Ioi.preimage ((measurable_valueAfter_comp measurable_snd measurable_fst).sub
          (measurable_valueAfter_comp measurable_snd (measurable_fst.sub_const g_lo))))
    have hsub2 : {ω | 0 < backlogM (X ω) (t₀ ω - g_lo) ∧ 0 < X ω (t₀ ω) - X ω (t₀ ω - g_lo)}
        ⊆ {ω | (t₀ ω, X ω) ∈ {q : Time × (Time → ℝ) | 0 < backlogM q.2 (q.1 - g_lo)
            ∧ 0 < valueAfter q.2 q.1 - valueAfter q.2 (q.1 - g_lo)}} := by
      intro ω ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rwa [valueAfter_eq (hX.rightContinuous ω _), valueAfter_eq (hX.rightContinuous ω _)]
    refine (measure_mono hsub2).trans (measure_mem_le_of_indepFun ht₀ hXm hind hSm fun t => ?_)
    have h_eq : {ω | 0 < backlogM (X ω) (t - g_lo)
        ∧ 0 < valueAfter (X ω) t - valueAfter (X ω) (t - g_lo)}
        = {ω | 0 < backlogM (X ω) (t - g_lo)}
          ∩ {ω | 0 < X ω ((t - g_lo) + g_lo) - X ω (t - g_lo)} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, sub_add_cancel]
      rw [valueAfter_eq (hX.rightContinuous ω _), valueAfter_eq (hX.rightContinuous ω _)]
    change P {ω | 0 < backlogM (X ω) (t - g_lo)
        ∧ 0 < valueAfter (X ω) t - valueAfter (X ω) (t - g_lo)} ≤ _
    rw [h_eq]
    have hind' := indepFun_backlogM_later_increment hX (t := t - g_lo) (u := t - g_lo) le_rfl hg_lo
    have hmul : P ({ω | 0 < backlogM (X ω) (t - g_lo)}
          ∩ {ω | 0 < X ω ((t - g_lo) + g_lo) - X ω (t - g_lo)})
        = P {ω | 0 < backlogM (X ω) (t - g_lo)}
          * P {ω | 0 < X ω ((t - g_lo) + g_lo) - X ω (t - g_lo)} :=
      hind'.measure_inter_preimage_eq_mul (Set.Ioi 0) (Set.Ioi 0)
        measurableSet_Ioi measurableSet_Ioi
    rw [hmul, ENNReal.ofReal_mul hv.load_nonneg]
    refine mul_le_mul' (hv.measure_pos_le hX (t - g_lo)) ?_
    refine (measure_increment_pos_le hX (t - g_lo) hg_lo).trans (ENNReal.ofReal_le_ofReal ?_)
    linarith [Real.add_one_le_exp (-(e.rate * g_lo))]
  · -- Term 3: `backlogM X (t₀ - g_lo) = 0 ∧ a < backlogM X t₀` and past active
    have hSm : MeasurableSet {q : Time × (Time → ℝ) |
        backlogM q.2 (q.1 - g_lo) = 0 ∧ a < backlogM q.2 q.1
        ∧ (0 < backlogM q.2 (q.1 - g_hi)
          ∨ 0 < valueAfter q.2 (q.1 - g_lo) - valueAfter q.2 (q.1 - g_hi))} := by
      have hm_lo := measurable_backlogM_comp measurable_snd (measurable_fst.sub_const g_lo)
      have hm_0 := measurable_backlogM_comp measurable_snd measurable_fst
      have hm_hi := measurable_backlogM_comp measurable_snd (measurable_fst.sub_const g_hi)
      have hm_inc := (measurable_valueAfter_comp measurable_snd (measurable_fst.sub_const g_lo)).sub
        (measurable_valueAfter_comp measurable_snd (measurable_fst.sub_const g_hi))
      exact ((measurableSet_singleton (0 : ℝ)).preimage hm_lo).inter
        ((measurableSet_Ioi.preimage hm_0).inter
          ((measurableSet_Ioi.preimage hm_hi).union (measurableSet_Ioi.preimage hm_inc)))
    have hsub3 : {ω | backlogM (X ω) (t₀ ω - g_lo) = 0 ∧ a < backlogM (X ω) (t₀ ω)
          ∧ (0 < backlogM (X ω) (t₀ ω - g_hi) ∨ 0 < X ω (t₀ ω - g_lo) - X ω (t₀ ω - g_hi))}
        ⊆ {ω | (t₀ ω, X ω) ∈ {q : Time × (Time → ℝ) |
            backlogM q.2 (q.1 - g_lo) = 0 ∧ a < backlogM q.2 q.1
            ∧ (0 < backlogM q.2 (q.1 - g_hi)
              ∨ 0 < valueAfter q.2 (q.1 - g_lo) - valueAfter q.2 (q.1 - g_hi))}} := by
      intro ω ⟨h1, h2, h3⟩
      refine ⟨h1, h2, h3.imp id fun h => ?_⟩
      rwa [valueAfter_eq (hX.rightContinuous ω _), valueAfter_eq (hX.rightContinuous ω _)]
    refine (measure_mono hsub3).trans (measure_mem_le_of_indepFun ht₀ hXm hind hSm fun t => ?_)
    set u : Time := t - g_lo
    have htame_ae : ∀ᵐ ω ∂P, GenerativeWorld.Tame (X ω) :=
      ae_tame_of_subExp hX hv.subExp hv.stable
    have hsub_t : {ω | backlogM (X ω) u = 0 ∧ a < backlogM (X ω) t
          ∧ (0 < backlogM (X ω) (t - g_hi)
            ∨ 0 < valueAfter (X ω) u - valueAfter (X ω) (t - g_hi))}
        ≤ᵐ[P] {ω | 0 < backlogM (X ω) (t - g_hi) ∨ 0 < X ω u - X ω (t - g_hi)}
            ∩ {ω | a < backlogM (postPath (X ω) u) t} := by
      filter_upwards [htame_ae] with ω htame ⟨hu0, ha0, hpast⟩
      refine ⟨hpast.imp id fun h => by
        rwa [valueAfter_eq (hX.rightContinuous ω _),
          valueAfter_eq (hX.rightContinuous ω _)] at h, ?_⟩
      change a < backlogM (postPath (X ω) u) t
      rwa [← backlogM_eq_postPath_of_zero (hX.monotone ω) (hX.rightContinuous ω) htame
        (show u ≤ t by linarith) hu0]
    change P {ω | backlogM (X ω) u = 0 ∧ a < backlogM (X ω) t
        ∧ (0 < backlogM (X ω) (t - g_hi)
          ∨ 0 < valueAfter (X ω) u - valueAfter (X ω) (t - g_hi))} ≤ _
    refine (measure_mono_ae hsub_t).trans ?_
    have hW : 0 ≤ g_hi - g_lo := sub_nonneg.2 hgh
    have hindPF := indepFun_past_future_increments hX u
      (a₁ := fun p : Option {q : ℚ // 0 ≤ q} =>
        match p with | none => t - g_hi | some q => (t - g_hi) - (q : ℚ))
      (b₁ := fun p : Option {q : ℚ // 0 ≤ q} =>
        match p with | none => u | some _ => t - g_hi)
      (a₂ := fun q : {q : ℚ // 0 ≤ q} => max (t - (q : ℚ)) u)
      (b₂ := fun _ => t)
      (fun p => by
        cases p with
        | none => exact ⟨by linarith, le_rfl⟩
        | some q =>
          have hq : (0 : ℝ) ≤ (q : ℚ) := Rat.cast_nonneg.2 q.2
          exact ⟨by linarith, by linarith⟩)
      (fun q => ⟨le_max_right _ _, max_le
        (by have hq : (0 : ℝ) ≤ (q : ℚ) := Rat.cast_nonneg.2 q.2; linarith) (by linarith)⟩)
    let φ₁ : (Option {q : ℚ // 0 ≤ q} → ℝ) → ℝ × ℝ := fun g =>
      (⨆ q : {q : ℚ // 0 ≤ q}, g (some q) - (q : ℚ), g none)
    let φ₂ : ({q : ℚ // 0 ≤ q} → ℝ) → ℝ := fun g =>
      ⨆ q : {q : ℚ // 0 ≤ q}, g q - (q : ℚ)
    have hmφ₁ : Measurable φ₁ :=
      (Measurable.iSup fun q => (measurable_pi_apply (some q)).sub measurable_const).prodMk
        (measurable_pi_apply none)
    have hmφ₂ : Measurable φ₂ :=
      Measurable.iSup fun q => (measurable_pi_apply q).sub measurable_const
    have hind_post : IndepFun (fun ω => (backlogM (X ω) (t - g_hi), X ω u - X ω (t - g_hi)))
        (fun ω => backlogM (postPath (X ω) u) t) P := by
      refine (hindPF.comp hmφ₁ hmφ₂).congr (ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
      · refine Prod.ext ?_ rfl
        exact (backlogM_eq_iSup (hX.rightContinuous ω) (t - g_hi)).symm
      · dsimp only [Function.comp_apply, φ₂]
        rw [backlogM_eq_iSup (postPath_rightContinuous (hX.rightContinuous ω) u) t]
        refine iSup_congr fun q => ?_
        dsimp only [postPath]; rw [max_eq_left (show u ≤ t by linarith)]; ring
    have hS1 : MeasurableSet {z : ℝ × ℝ | 0 < z.1 ∨ 0 < z.2} :=
      (measurableSet_Ioi.preimage measurable_fst).union (measurableSet_Ioi.preimage measurable_snd)
    have hmul : P ({ω | 0 < backlogM (X ω) (t - g_hi) ∨ 0 < X ω u - X ω (t - g_hi)}
          ∩ {ω | a < backlogM (postPath (X ω) u) t})
        = P {ω | 0 < backlogM (X ω) (t - g_hi) ∨ 0 < X ω u - X ω (t - g_hi)}
          * P {ω | a < backlogM (postPath (X ω) u) t} :=
      hind_post.measure_inter_preimage_eq_mul _ (Set.Ioi a) hS1 measurableSet_Ioi
    rw [hmul, ENNReal.ofReal_mul (add_nonneg hv.load_nonneg (mul_nonneg hv.rate_nonneg hW))]
    refine mul_le_mul' ?_ ?_
    · have h_un : {ω | 0 < backlogM (X ω) (t - g_hi) ∨ 0 < X ω u - X ω (t - g_hi)}
          = {ω | 0 < backlogM (X ω) (t - g_hi)}
            ∪ {ω | 0 < X ω ((t - g_hi) + (g_hi - g_lo)) - X ω (t - g_hi)} := by
        ext ω; simp [u]
      rw [h_un, ENNReal.ofReal_add hv.load_nonneg (mul_nonneg hv.rate_nonneg hW)]
      refine (measure_union_le _ _).trans (add_le_add (hv.measure_pos_le hX (t - g_hi)) ?_)
      refine (measure_increment_pos_le hX (t - g_hi) hW).trans (ENNReal.ofReal_le_ofReal ?_)
      linarith [Real.add_one_le_exp (-(e.rate * (g_hi - g_lo)))]
    · have hsub_ae : {ω | a < backlogM (postPath (X ω) u) t} ≤ᵐ[P] {ω | a < backlogM (X ω) t} := by
        filter_upwards [htame_ae] with ω htame ha_p
        exact lt_of_lt_of_le ha_p
          (backlogM_postPath_le (hX.monotone ω) (hX.rightContinuous ω) htame (by linarith))
      exact (measure_mono_ae hsub_ae).trans (hv.measure_gt_le hE hX t ha)

/-- 3-term load-prefactor pause-window tail used for `CanSendSoon`:
`e.longer E Bp + epIncTail e E Ep τ Bp + e.load * (e.rate * τ)`. -/
def canPauseTail (e : TwoPhaseEpisodes) (E Ep : ℝ → ℝ) (τ Bp : ℝ) : ℝ :=
  e.longer E Bp + epIncTail e E Ep τ Bp + e.load * (e.rate * τ)

theorem canPauseTail_nonneg {e : TwoPhaseEpisodes} (hv : e.Valid) {E Ep : ℝ → ℝ}
    (hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z) {τ Bp : ℝ} (hτ : 0 ≤ τ) (hBp : 0 ≤ Bp)
    (hEp : Real.exp (e.rate * τ * (e.mgf - 1)) ≤ Ep (e.rate * τ * (e.mgf - 1))) :
    0 ≤ canPauseTail e E Ep τ Bp :=
  add_nonneg (add_nonneg (hv.longer_nonneg hE hBp) (epIncTail_nonneg hv hE hτ hBp hEp))
    (mul_nonneg hv.load_nonneg (mul_nonneg hv.rate_nonneg hτ))

/-- **3-term pause-window tail bound (`measure_canPause_gt_le`):**
`P(Bp < backlogM X t₀ + (X (t₀ + τ) - X t₀)) ≤ ofReal (canPauseTail e E Ep τ Bp)`. -/
theorem measure_canPause_gt_le {e : TwoPhaseEpisodes} (hv : e.Valid) {E Ep : ℝ → ℝ}
    (hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z) {X : Ω → Time → ℝ}
    (hX : EpisodeProcess e.rate e.law X P) (hXm : AEMeasurable X P)
    {t₀ : Ω → Time} (ht₀ : AEMeasurable t₀ P) (hind : IndepFun t₀ X P)
    {τ Bp : ℝ} (hτ : 0 ≤ τ) (hBp : 0 ≤ Bp)
    (hEp : Real.exp (e.rate * τ * (e.mgf - 1)) ≤ Ep (e.rate * τ * (e.mgf - 1))) :
    P {ω | Bp < backlogM (X ω) (t₀ ω) + (X ω (t₀ ω + τ) - X ω (t₀ ω))}
      ≤ ENNReal.ofReal (canPauseTail e E Ep τ Bp) := by
  have _ := hX.prob
  have hcov : {ω | Bp < backlogM (X ω) (t₀ ω) + (X ω (t₀ ω + τ) - X ω (t₀ ω))}
      ⊆ {ω | Bp < backlogM (X ω) (t₀ ω)}
        ∪ {ω | Bp < valueAfter (X ω) (t₀ ω + τ) - valueAfter (X ω) (t₀ ω)}
        ∪ {ω | 0 < backlogM (X ω) (t₀ ω)
            ∧ 0 < valueAfter (X ω) (t₀ ω + τ) - valueAfter (X ω) (t₀ ω)} := by
    intro ω hω
    have h1 := backlogM_nonneg (hX.rightContinuous ω) (t₀ ω)
    have h2 : 0 ≤ X ω (t₀ ω + τ) - X ω (t₀ ω) := sub_nonneg.2 (hX.monotone ω (by linarith))
    have hv1 := valueAfter_eq (hX.rightContinuous ω (t₀ ω + τ))
    have hv2 := valueAfter_eq (hX.rightContinuous ω (t₀ ω))
    change Bp < backlogM (X ω) (t₀ ω) + (X ω (t₀ ω + τ) - X ω (t₀ ω)) at hω
    by_cases ha : 0 < backlogM (X ω) (t₀ ω)
    · by_cases hb : 0 < X ω (t₀ ω + τ) - X ω (t₀ ω)
      · right; change 0 < _ ∧ 0 < _; rw [hv1, hv2]; exact ⟨ha, hb⟩
      · left; left; change Bp < backlogM (X ω) (t₀ ω); linarith
    · left; right; change Bp < _; rw [hv1, hv2]; linarith
  have hSm1 : MeasurableSet {q : Time × (Time → ℝ) | Bp < backlogM q.2 q.1} :=
    measurableSet_Ioi.preimage (measurable_backlogM_comp measurable_snd measurable_fst)
  have hSm2 : MeasurableSet {q : Time × (Time → ℝ) |
      Bp < valueAfter q.2 (q.1 + τ) - valueAfter q.2 q.1} :=
    measurableSet_Ioi.preimage ((measurable_valueAfter_comp measurable_snd
      (measurable_fst.add_const τ)).sub (measurable_valueAfter_comp measurable_snd measurable_fst))
  have hSm3 : MeasurableSet {q : Time × (Time → ℝ) | 0 < backlogM q.2 q.1
      ∧ 0 < valueAfter q.2 (q.1 + τ) - valueAfter q.2 q.1} :=
    (measurableSet_Ioi.preimage (measurable_backlogM_comp measurable_snd measurable_fst)).inter
      (measurableSet_Ioi.preimage ((measurable_valueAfter_comp measurable_snd
        (measurable_fst.add_const τ)).sub
          (measurable_valueAfter_comp measurable_snd measurable_fst)))
  unfold canPauseTail
  rw [ENNReal.ofReal_add (add_nonneg (hv.longer_nonneg hE hBp) (epIncTail_nonneg hv hE hτ hBp hEp))
      (mul_nonneg hv.load_nonneg (mul_nonneg hv.rate_nonneg hτ)),
    ENNReal.ofReal_add (hv.longer_nonneg hE hBp) (epIncTail_nonneg hv hE hτ hBp hEp)]
  refine (measure_mono hcov).trans ((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add ?_ ?_)) ?_))
  · exact measure_mem_le_of_indepFun ht₀ hXm hind hSm1 fun t => hv.measure_gt_le hE hX t hBp
  · refine measure_mem_le_of_indepFun ht₀ hXm hind hSm2 fun t => ?_
    have hEq : {ω | Bp < valueAfter (X ω) (t + τ) - valueAfter (X ω) t}
        = {ω | Bp < X ω (t + τ) - X ω t} := by
      ext ω; simp only [Set.mem_ofPred_eq]
      rw [valueAfter_eq (hX.rightContinuous ω _), valueAfter_eq (hX.rightContinuous ω _)]
    change P {ω | Bp < valueAfter (X ω) (t + τ) - valueAfter (X ω) t} ≤ _
    rw [hEq]; exact measure_epInc_gt_le hv hE hX t hτ hBp hEp
  · refine measure_mem_le_of_indepFun ht₀ hXm hind hSm3 fun t => ?_
    have hEq : {ω | 0 < backlogM (X ω) t ∧ 0 < valueAfter (X ω) (t + τ) - valueAfter (X ω) t}
        = {ω | 0 < backlogM (X ω) t} ∩ {ω | 0 < X ω (t + τ) - X ω t} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      rw [valueAfter_eq (hX.rightContinuous ω _), valueAfter_eq (hX.rightContinuous ω _)]
    change P {ω | 0 < backlogM (X ω) t ∧ 0 < valueAfter (X ω) (t + τ) - valueAfter (X ω) t} ≤ _
    rw [hEq]
    have hind' := indepFun_backlogM_later_increment hX (t := t) (u := t) le_rfl hτ
    have hmul : P ({ω | 0 < backlogM (X ω) t} ∩ {ω | 0 < X ω (t + τ) - X ω t})
        = P {ω | 0 < backlogM (X ω) t} * P {ω | 0 < X ω (t + τ) - X ω t} :=
      hind'.measure_inter_preimage_eq_mul (Set.Ioi 0) (Set.Ioi 0)
        measurableSet_Ioi measurableSet_Ioi
    rw [hmul, ENNReal.ofReal_mul hv.load_nonneg]
    refine mul_le_mul' (hv.measure_pos_le hX t) ?_
    refine (measure_increment_pos_le hX t hτ).trans (ENNReal.ofReal_le_ofReal ?_)
    linarith [Real.add_one_le_exp (-(e.rate * τ))]

/-- Closed-form geometric series bound for `∑' n : ℕ, (a + b * n) * exp (-(β₀ + β * n))`. -/
theorem tsum_affine_exp_le {a b β₀ β : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hβ₀ : 0 ≤ β₀) (hβ : 0 < β)
    {E : ℝ → ℝ} (hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z) (hr_lt : E (β / 2) < 1) :
    (∑' n : ℕ, ENNReal.ofReal ((a + b * (n : ℝ)) * Real.exp (-(β₀ + β * (n : ℝ)))))
      ≤ ENNReal.ofReal ((a + 2 * b / β) * E β₀ / (1 - E (β / 2))) := by
  set r : ℝ := E (β / 2)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le.trans (hE _ (by linarith))
  have h1r : 0 < 1 - r := sub_pos.2 hr_lt
  have hE0 : 0 ≤ E β₀ := (Real.exp_pos _).le.trans (hE _ hβ₀)
  have hC0 : 0 ≤ (a + 2 * b / β) * E β₀ :=
    mul_nonneg (add_nonneg ha (div_nonneg (mul_nonneg zero_le_two hb) hβ.le)) hE0
  have hterm : ∀ n : ℕ,
      (a + b * (n : ℝ)) * Real.exp (-(β₀ + β * (n : ℝ)))
        ≤ ((a + 2 * b / β) * E β₀) * r ^ n := fun n => by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h1 : 1 ≤ Real.exp ((β / 2) * (n : ℝ)) :=
      Real.one_le_exp (mul_nonneg (by linarith) hn0)
    have h2 : (β / 2) * (n : ℝ) ≤ Real.exp ((β / 2) * (n : ℝ)) := by
      linarith [Real.add_one_le_exp ((β / 2) * (n : ℝ))]
    have hlin : a + b * (n : ℝ) ≤ (a + 2 * b / β) * Real.exp ((β / 2) * (n : ℝ)) := by
      have hbn : b * (n : ℝ) = (2 * b / β) * ((β / 2) * (n : ℝ)) := by field_simp
      rw [hbn, add_mul]
      exact add_le_add (le_mul_of_one_le_right ha h1)
        (mul_le_mul_of_nonneg_left h2 (div_nonneg (mul_nonneg zero_le_two hb) hβ.le))
    have hexp : Real.exp ((β / 2) * (n : ℝ)) * Real.exp (-(β₀ + β * (n : ℝ)))
        = Real.exp (-β₀) * (Real.exp (-(β / 2))) ^ n := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hpow : (Real.exp (-(β / 2))) ^ n ≤ r ^ n :=
      pow_le_pow_left₀ (Real.exp_pos _).le (hE _ (by linarith)) n
    calc (a + b * (n : ℝ)) * Real.exp (-(β₀ + β * (n : ℝ)))
        ≤ (a + 2 * b / β) * Real.exp ((β / 2) * (n : ℝ)) * Real.exp (-(β₀ + β * (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le
      _ = (a + 2 * b / β) * (Real.exp (-β₀) * (Real.exp (-(β / 2))) ^ n) := by
          rw [mul_assoc, hexp]
      _ ≤ (a + 2 * b / β) * (E β₀ * r ^ n) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hE _ hβ₀) hpow
            (pow_nonneg (Real.exp_pos _).le n) hE0)
            (add_nonneg ha (div_nonneg (mul_nonneg zero_le_two hb) hβ.le))
      _ = ((a + 2 * b / β) * E β₀) * r ^ n := by ring
  calc (∑' n : ℕ, ENNReal.ofReal ((a + b * (n : ℝ)) * Real.exp (-(β₀ + β * (n : ℝ)))))
      ≤ ∑' n : ℕ, ENNReal.ofReal (((a + 2 * b / β) * E β₀) * r ^ n) :=
        tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal (hterm n)
    _ = ENNReal.ofReal ((a + 2 * b / β) * E β₀) * ∑' n : ℕ, (ENNReal.ofReal r) ^ n := by
        simp_rw [ENNReal.ofReal_mul hC0, ENNReal.ofReal_pow hr0]
        exact ENNReal.tsum_mul_left
    _ = ENNReal.ofReal ((a + 2 * b / β) * E β₀) * (1 - ENNReal.ofReal r)⁻¹ := by
        rw [ENNReal.tsum_geometric]
    _ = ENNReal.ofReal ((a + 2 * b / β) * E β₀ / (1 - r)) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hr0,
          ← ENNReal.ofReal_inv_of_pos h1r, ← ENNReal.ofReal_mul hC0, ← div_eq_mul_inv]

/-- Closed-form geometric series bound for `∑' n : ℕ, (a + b * n) ^ 2 * exp (-(β₀ + β * n))`. -/
theorem tsum_affine_sq_exp_le {a b β₀ β : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hβ₀ : 0 ≤ β₀) (hβ : 0 < β)
    {E : ℝ → ℝ} (hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z) (hr_lt : E (β / 2) < 1) :
    (∑' n : ℕ, ENNReal.ofReal ((a + b * (n : ℝ)) ^ 2 * Real.exp (-(β₀ + β * (n : ℝ)))))
      ≤ ENNReal.ofReal ((a + 4 * b / β) ^ 2 * E β₀ / (1 - E (β / 2))) := by
  set r : ℝ := E (β / 2)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le.trans (hE _ (by linarith))
  have h1r : 0 < 1 - r := sub_pos.2 hr_lt
  have hE0 : 0 ≤ E β₀ := (Real.exp_pos _).le.trans (hE _ hβ₀)
  have hC0 : 0 ≤ (a + 4 * b / β) ^ 2 * E β₀ := mul_nonneg (sq_nonneg _) hE0
  have hterm : ∀ n : ℕ,
      (a + b * (n : ℝ)) ^ 2 * Real.exp (-(β₀ + β * (n : ℝ)))
        ≤ ((a + 4 * b / β) ^ 2 * E β₀) * r ^ n := fun n => by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h1 : 1 ≤ Real.exp ((β / 4) * (n : ℝ)) :=
      Real.one_le_exp (mul_nonneg (by linarith) hn0)
    have h2 : (β / 4) * (n : ℝ) ≤ Real.exp ((β / 4) * (n : ℝ)) := by
      linarith [Real.add_one_le_exp ((β / 4) * (n : ℝ))]
    have hlin : a + b * (n : ℝ) ≤ (a + 4 * b / β) * Real.exp ((β / 4) * (n : ℝ)) := by
      have hbn : b * (n : ℝ) = (4 * b / β) * ((β / 4) * (n : ℝ)) := by field_simp
      rw [hbn, add_mul]
      exact add_le_add (le_mul_of_one_le_right ha h1)
        (mul_le_mul_of_nonneg_left h2 (div_nonneg (mul_nonneg (by norm_num) hb) hβ.le))
    have hsq : (a + b * (n : ℝ)) ^ 2
        ≤ (a + 4 * b / β) ^ 2 * Real.exp ((β / 2) * (n : ℝ)) := by
      have h := pow_le_pow_left₀ (add_nonneg ha (mul_nonneg hb hn0)) hlin 2
      have hre : (Real.exp ((β / 4) * (n : ℝ))) ^ 2 = Real.exp ((β / 2) * (n : ℝ)) := by
        rw [← Real.exp_natCast_mul]; congr 1; ring
      rw [mul_pow, hre] at h; exact h
    have hexp : Real.exp ((β / 2) * (n : ℝ)) * Real.exp (-(β₀ + β * (n : ℝ)))
        = Real.exp (-β₀) * (Real.exp (-(β / 2))) ^ n := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hpow : (Real.exp (-(β / 2))) ^ n ≤ r ^ n :=
      pow_le_pow_left₀ (Real.exp_pos _).le (hE _ (by linarith)) n
    calc (a + b * (n : ℝ)) ^ 2 * Real.exp (-(β₀ + β * (n : ℝ)))
        ≤ (a + 4 * b / β) ^ 2 * Real.exp ((β / 2) * (n : ℝ))
            * Real.exp (-(β₀ + β * (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
      _ = (a + 4 * b / β) ^ 2 * (Real.exp (-β₀) * (Real.exp (-(β / 2))) ^ n) := by
          rw [mul_assoc, hexp]
      _ ≤ (a + 4 * b / β) ^ 2 * (E β₀ * r ^ n) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hE _ hβ₀) hpow
            (pow_nonneg (Real.exp_pos _).le n) hE0) (sq_nonneg _)
      _ = ((a + 4 * b / β) ^ 2 * E β₀) * r ^ n := by ring
  calc (∑' n : ℕ, ENNReal.ofReal ((a + b * (n : ℝ)) ^ 2 * Real.exp (-(β₀ + β * (n : ℝ)))))
      ≤ ∑' n : ℕ, ENNReal.ofReal (((a + 4 * b / β) ^ 2 * E β₀) * r ^ n) :=
        tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal (hterm n)
    _ = ENNReal.ofReal ((a + 4 * b / β) ^ 2 * E β₀) * ∑' n : ℕ, (ENNReal.ofReal r) ^ n := by
        simp_rw [ENNReal.ofReal_mul hC0, ENNReal.ofReal_pow hr0]
        exact ENNReal.tsum_mul_left
    _ = ENNReal.ofReal ((a + 4 * b / β) ^ 2 * E β₀) * (1 - ENNReal.ofReal r)⁻¹ := by
        rw [ENNReal.tsum_geometric]
    _ = ENNReal.ofReal ((a + 4 * b / β) ^ 2 * E β₀ / (1 - r)) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hr0,
          ← ENNReal.ofReal_inv_of_pos h1r, ← ENNReal.ofReal_mul hC0, ← div_eq_mul_inv]

/-- Closed-form geometric series bound for `∑' n : ℕ, e.longer (exp (-·)) (y₀ + y₁ * n)`. -/
def longerGeomBound (e : TwoPhaseEpisodes) (E : ℝ → ℝ) (y₀ y₁ : ℝ) : ℝ :=
  e.rate * (e.weight / e.rate₁) * E (e.rate₁ * y₀) / (1 - E (e.rate₁ * y₁))
  + e.rate * ((1 - e.weight) / e.rate₂) * E (e.rate₂ * y₀) / (1 - E (e.rate₂ * y₁))
  + (e.load / (1 - e.ratio) * e.ratio) * E (e.tilt * y₀) / (1 - E (e.tilt * y₁))

theorem tsum_longer_affine_le {e : TwoPhaseEpisodes} (hv : e.Valid) {E : ℝ → ℝ}
    (hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z) {y₀ y₁ : ℝ} (hy₀ : 0 ≤ y₀) (hy₁ : 0 < y₁)
    (h1 : E (e.rate₁ * y₁) < 1) (h2 : E (e.rate₂ * y₁) < 1) (h3 : E (e.tilt * y₁) < 1) :
    (∑' n : ℕ, ENNReal.ofReal (e.longer (fun z => Real.exp (-z)) (y₀ + y₁ * (n : ℝ))))
      ≤ ENNReal.ofReal (longerGeomBound e E y₀ y₁) := by
  have hgeom : ∀ (C α₀ α : ℝ), 0 ≤ C → 0 ≤ α₀ → 0 < α → E α < 1 →
      (∑' n : ℕ, ENNReal.ofReal (C * Real.exp (-(α₀ + α * (n : ℝ)))))
        ≤ ENNReal.ofReal (C * E α₀ / (1 - E α)) := fun C α₀ α hC hα₀ hα hlt => by
    have hE0 : 0 ≤ E α₀ := (Real.exp_pos _).le.trans (hE _ hα₀)
    have hEa : 0 ≤ E α := (Real.exp_pos _).le.trans (hE _ hα.le)
    have h1a : 0 < 1 - E α := sub_pos.2 hlt
    calc (∑' n : ℕ, ENNReal.ofReal (C * Real.exp (-(α₀ + α * (n : ℝ)))))
        ≤ ∑' n : ℕ, ENNReal.ofReal ((C * E α₀) * (E α) ^ n) := by
          refine tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal ?_
          have hsp : Real.exp (-(α₀ + α * (n : ℝ)))
              = Real.exp (-α₀) * (Real.exp (-α)) ^ n := by
            rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring
          rw [hsp, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (hE _ hα₀)
            (pow_le_pow_left₀ (Real.exp_pos _).le (hE _ hα.le) n)
            (pow_nonneg (Real.exp_pos _).le n) hE0) hC
      _ = ENNReal.ofReal (C * E α₀) * ∑' n : ℕ, (ENNReal.ofReal (E α)) ^ n := by
          simp_rw [ENNReal.ofReal_mul (mul_nonneg hC hE0), ENNReal.ofReal_pow hEa]
          exact ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (C * E α₀ / (1 - E α)) := by
          rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hEa,
            ← ENNReal.ofReal_inv_of_pos h1a, ← ENNReal.ofReal_mul (mul_nonneg hC hE0),
            ← div_eq_mul_inv]
  have hc1 : 0 ≤ e.rate * (e.weight / e.rate₁) :=
    mul_nonneg hv.rate_nonneg (div_nonneg hv.weight_nonneg hv.rate₁_pos.le)
  have hc2 : 0 ≤ e.rate * ((1 - e.weight) / e.rate₂) :=
    mul_nonneg hv.rate_nonneg (div_nonneg hv.one_sub_weight_nonneg hv.rate₂_pos.le)
  have hc3 : 0 ≤ e.load / (1 - e.ratio) * e.ratio :=
    mul_nonneg (div_nonneg hv.load_nonneg (sub_nonneg.2 hv.ratio_lt_one.le)) hv.ratio_nonneg
  have ht1 := hgeom _ (e.rate₁ * y₀) (e.rate₁ * y₁) hc1 (mul_nonneg hv.rate₁_pos.le hy₀)
    (mul_pos hv.rate₁_pos hy₁) h1
  have ht2 := hgeom _ (e.rate₂ * y₀) (e.rate₂ * y₁) hc2 (mul_nonneg hv.rate₂_pos.le hy₀)
    (mul_pos hv.rate₂_pos hy₁) h2
  have ht3 := hgeom _ (e.tilt * y₀) (e.tilt * y₁) hc3 (mul_nonneg hv.tilt_pos.le hy₀)
    (mul_pos hv.tilt_pos hy₁) h3
  have hsplit : ∀ n : ℕ,
      ENNReal.ofReal (e.longer (fun z => Real.exp (-z)) (y₀ + y₁ * (n : ℝ)))
        = ENNReal.ofReal (e.rate * (e.weight / e.rate₁)
            * Real.exp (-(e.rate₁ * y₀ + e.rate₁ * y₁ * (n : ℝ))))
          + ENNReal.ofReal (e.rate * ((1 - e.weight) / e.rate₂)
            * Real.exp (-(e.rate₂ * y₀ + e.rate₂ * y₁ * (n : ℝ))))
          + ENNReal.ofReal ((e.load / (1 - e.ratio) * e.ratio)
            * Real.exp (-(e.tilt * y₀ + e.tilt * y₁ * (n : ℝ)))) := fun n => by
    unfold TwoPhaseEpisodes.longer
    have hnn1 : 0 ≤ e.rate * (e.weight / e.rate₁)
        * Real.exp (-(e.rate₁ * y₀ + e.rate₁ * y₁ * (n : ℝ))) :=
      mul_nonneg hc1 (Real.exp_pos _).le
    have hnn2 : 0 ≤ e.rate * ((1 - e.weight) / e.rate₂)
        * Real.exp (-(e.rate₂ * y₀ + e.rate₂ * y₁ * (n : ℝ))) :=
      mul_nonneg hc2 (Real.exp_pos _).le
    have hnn3 : 0 ≤ (e.load / (1 - e.ratio) * e.ratio)
        * Real.exp (-(e.tilt * y₀ + e.tilt * y₁ * (n : ℝ))) :=
      mul_nonneg hc3 (Real.exp_pos _).le
    rw [← ENNReal.ofReal_add hnn1 hnn2, ← ENNReal.ofReal_add (add_nonneg hnn1 hnn2) hnn3]
    congr 1; ring_nf
  simp_rw [hsplit]
  rw [tsum_add, tsum_add]
  have hnn_b1 : 0 ≤ e.rate * (e.weight / e.rate₁) * E (e.rate₁ * y₀) / (1 - E (e.rate₁ * y₁)) :=
    div_nonneg (mul_nonneg hc1 ((Real.exp_pos _).le.trans (hE _ (mul_nonneg hv.rate₁_pos.le hy₀))))
      (sub_pos.2 h1).le
  have hnn_b2 : 0 ≤ e.rate * ((1 - e.weight) / e.rate₂) * E (e.rate₂ * y₀)
      / (1 - E (e.rate₂ * y₁)) :=
    div_nonneg (mul_nonneg hc2 ((Real.exp_pos _).le.trans (hE _ (mul_nonneg hv.rate₂_pos.le hy₀))))
      (sub_pos.2 h2).le
  have hnn_b3 : 0 ≤ (e.load / (1 - e.ratio) * e.ratio) * E (e.tilt * y₀) / (1 - E (e.tilt * y₁)) :=
    div_nonneg (mul_nonneg hc3 ((Real.exp_pos _).le.trans (hE _ (mul_nonneg hv.tilt_pos.le hy₀))))
      (sub_pos.2 h3).le
  unfold longerGeomBound
  rw [ENNReal.ofReal_add (add_nonneg hnn_b1 hnn_b2) hnn_b3, ENNReal.ofReal_add hnn_b1 hnn_b2]
  exact add_le_add (add_le_add ht1 ht2) ht3

/-- Closed-form geometric series bound for
`∑' n : ℕ, epIncTail e (exp (-·)) exp (w₀ + w₁ * n) (y₀ + y₁ * n)`. -/
def epIncGeomBound (e : TwoPhaseEpisodes) (E : ℝ → ℝ) (w₀ w₁ y₀ y₁ : ℝ) : ℝ :=
  let β₁ := e.rate₁ * y₁
  let β₂ := e.rate₂ * y₁
  let β₃ := e.tilt * y₁ - e.rate * w₁ * (e.mgf - 1)
  let γ₀ := e.tilt * y₀ - e.rate * w₀ * (e.mgf - 1)
  (e.rate * e.weight * (w₀ + 2 * w₁ / β₁)) * E (e.rate₁ * y₀) / (1 - E (β₁ / 2))
  + (e.rate * (1 - e.weight) * (w₀ + 2 * w₁ / β₂)) * E (e.rate₂ * y₀) / (1 - E (β₂ / 2))
  + ((e.rate * e.mgf * w₀ + 4 * (e.rate * e.mgf * w₁) / β₃) ^ 2 / 2)
      * E γ₀ / (1 - E (β₃ / 2))

theorem tsum_epIncTail_affine_le {e : TwoPhaseEpisodes} (hv : e.Valid) {E : ℝ → ℝ}
    (hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z) {w₀ w₁ y₀ y₁ : ℝ}
    (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hy₀ : 0 ≤ y₀) (hy₁ : 0 < y₁)
    (hγ₀ : 0 ≤ e.tilt * y₀ - e.rate * w₀ * (e.mgf - 1))
    (hβ₃ : 0 < e.tilt * y₁ - e.rate * w₁ * (e.mgf - 1))
    (h1 : E (e.rate₁ * y₁ / 2) < 1) (h2 : E (e.rate₂ * y₁ / 2) < 1)
    (h3 : E ((e.tilt * y₁ - e.rate * w₁ * (e.mgf - 1)) / 2) < 1) :
    (∑' n : ℕ, ENNReal.ofReal
        (epIncTail e (fun z => Real.exp (-z)) Real.exp (w₀ + w₁ * (n : ℝ)) (y₀ + y₁ * (n : ℝ))))
      ≤ ENNReal.ofReal (epIncGeomBound e E w₀ w₁ y₀ y₁) := by
  set β₁ := e.rate₁ * y₁
  set β₂ := e.rate₂ * y₁
  set β₃ := e.tilt * y₁ - e.rate * w₁ * (e.mgf - 1)
  set γ₀ := e.tilt * y₀ - e.rate * w₀ * (e.mgf - 1)
  have hβ₁ : 0 < β₁ := mul_pos hv.rate₁_pos hy₁
  have hβ₂ : 0 < β₂ := mul_pos hv.rate₂_pos hy₁
  have hmgf0 : 0 ≤ e.mgf := by linarith [hv.subExp.one_le_M]
  have hterm : ∀ n : ℕ,
      epIncTail e (fun z => Real.exp (-z)) Real.exp (w₀ + w₁ * (n : ℝ)) (y₀ + y₁ * (n : ℝ))
        ≤ (e.rate * e.weight * w₀ + e.rate * e.weight * w₁ * (n : ℝ))
            * Real.exp (-(e.rate₁ * y₀ + β₁ * (n : ℝ)))
          + (e.rate * (1 - e.weight) * w₀ + e.rate * (1 - e.weight) * w₁ * (n : ℝ))
            * Real.exp (-(e.rate₂ * y₀ + β₂ * (n : ℝ)))
          + (1 / 2) * ((e.rate * e.mgf * w₀ + e.rate * e.mgf * w₁ * (n : ℝ)) ^ 2
            * Real.exp (-(γ₀ + β₃ * (n : ℝ)))) := fun n => by
    unfold epIncTail
    refine (min_le_right _ _).trans_eq ?_
    have he1 : Real.exp (-(e.rate₁ * (y₀ + y₁ * (n : ℝ))))
        = Real.exp (-(e.rate₁ * y₀ + β₁ * (n : ℝ))) := by congr 1; dsimp only [β₁]; ring
    have he2 : Real.exp (-(e.rate₂ * (y₀ + y₁ * (n : ℝ))))
        = Real.exp (-(e.rate₂ * y₀ + β₂ * (n : ℝ))) := by congr 1; dsimp only [β₂]; ring
    have he3 : Real.exp (e.rate * (w₀ + w₁ * (n : ℝ)) * (e.mgf - 1))
        * Real.exp (-(e.tilt * (y₀ + y₁ * (n : ℝ))))
        = Real.exp (-(γ₀ + β₃ * (n : ℝ))) := by
      rw [← Real.exp_add]; congr 1; dsimp only [γ₀, β₃]; ring
    dsimp only
    rw [he1, he2, mul_assoc ((e.rate * (w₀ + w₁ * (n : ℝ)) * e.mgf) ^ 2 / 2), he3]
    ring
  have h1s := tsum_affine_exp_le (a := e.rate * e.weight * w₀) (b := e.rate * e.weight * w₁)
    (β₀ := e.rate₁ * y₀) (β := β₁)
    (mul_nonneg (mul_nonneg hv.rate_nonneg hv.weight_nonneg) hw₀)
    (mul_nonneg (mul_nonneg hv.rate_nonneg hv.weight_nonneg) hw₁)
    (mul_nonneg hv.rate₁_pos.le hy₀) hβ₁ hE h1
  have h2s := tsum_affine_exp_le (a := e.rate * (1 - e.weight) * w₀)
    (b := e.rate * (1 - e.weight) * w₁) (β₀ := e.rate₂ * y₀) (β := β₂)
    (mul_nonneg (mul_nonneg hv.rate_nonneg hv.one_sub_weight_nonneg) hw₀)
    (mul_nonneg (mul_nonneg hv.rate_nonneg hv.one_sub_weight_nonneg) hw₁)
    (mul_nonneg hv.rate₂_pos.le hy₀) hβ₂ hE h2
  have h3s := tsum_affine_sq_exp_le (a := e.rate * e.mgf * w₀) (b := e.rate * e.mgf * w₁)
    (β₀ := γ₀) (β := β₃)
    (mul_nonneg (mul_nonneg hv.rate_nonneg hmgf0) hw₀)
    (mul_nonneg (mul_nonneg hv.rate_nonneg hmgf0) hw₁)
    hγ₀ hβ₃ hE h3
  have h3s' : (∑' n : ℕ, ENNReal.ofReal ((1 / 2)
        * ((e.rate * e.mgf * w₀ + e.rate * e.mgf * w₁ * (n : ℝ)) ^ 2
          * Real.exp (-(γ₀ + β₃ * (n : ℝ))))))
      ≤ ENNReal.ofReal (((e.rate * e.mgf * w₀ + 4 * (e.rate * e.mgf * w₁) / β₃) ^ 2 / 2)
          * E γ₀ / (1 - E (β₃ / 2))) := by
    simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    rw [ENNReal.tsum_mul_left]
    refine (mul_le_mul' le_rfl h3s).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    congr 1; ring
  have hsplit : ∀ n : ℕ,
      ENNReal.ofReal ((e.rate * e.weight * w₀ + e.rate * e.weight * w₁ * (n : ℝ))
            * Real.exp (-(e.rate₁ * y₀ + β₁ * (n : ℝ)))
          + (e.rate * (1 - e.weight) * w₀ + e.rate * (1 - e.weight) * w₁ * (n : ℝ))
            * Real.exp (-(e.rate₂ * y₀ + β₂ * (n : ℝ)))
          + (1 / 2) * ((e.rate * e.mgf * w₀ + e.rate * e.mgf * w₁ * (n : ℝ)) ^ 2
            * Real.exp (-(γ₀ + β₃ * (n : ℝ)))))
        = ENNReal.ofReal ((e.rate * e.weight * w₀ + e.rate * e.weight * w₁ * (n : ℝ))
            * Real.exp (-(e.rate₁ * y₀ + β₁ * (n : ℝ))))
          + ENNReal.ofReal ((e.rate * (1 - e.weight) * w₀
              + e.rate * (1 - e.weight) * w₁ * (n : ℝ))
            * Real.exp (-(e.rate₂ * y₀ + β₂ * (n : ℝ))))
          + ENNReal.ofReal ((1 / 2)
            * ((e.rate * e.mgf * w₀ + e.rate * e.mgf * w₁ * (n : ℝ)) ^ 2
              * Real.exp (-(γ₀ + β₃ * (n : ℝ))))) := fun n => by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have ha1 : 0 ≤ (e.rate * e.weight * w₀ + e.rate * e.weight * w₁ * (n : ℝ))
        * Real.exp (-(e.rate₁ * y₀ + β₁ * (n : ℝ))) :=
      mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg hv.rate_nonneg hv.weight_nonneg) hw₀)
        (mul_nonneg (mul_nonneg (mul_nonneg hv.rate_nonneg hv.weight_nonneg) hw₁) hn0))
        (Real.exp_pos _).le
    have ha2 : 0 ≤ (e.rate * (1 - e.weight) * w₀ + e.rate * (1 - e.weight) * w₁ * (n : ℝ))
        * Real.exp (-(e.rate₂ * y₀ + β₂ * (n : ℝ))) :=
      mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg hv.rate_nonneg hv.one_sub_weight_nonneg) hw₀)
        (mul_nonneg (mul_nonneg (mul_nonneg hv.rate_nonneg hv.one_sub_weight_nonneg) hw₁) hn0))
        (Real.exp_pos _).le
    have ha3 : 0 ≤ (1 / 2) * ((e.rate * e.mgf * w₀ + e.rate * e.mgf * w₁ * (n : ℝ)) ^ 2
        * Real.exp (-(γ₀ + β₃ * (n : ℝ)))) :=
      mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    rw [ENNReal.ofReal_add (add_nonneg ha1 ha2) ha3, ENNReal.ofReal_add ha1 ha2]
  refine (tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal (hterm n)).trans ?_
  simp_rw [hsplit]
  rw [tsum_add, tsum_add]
  refine (add_le_add (add_le_add h1s h2s) h3s').trans_eq ?_
  have hb1_eq : (e.rate * e.weight * w₀ + 2 * (e.rate * e.weight * w₁) / β₁)
      = e.rate * e.weight * (w₀ + 2 * w₁ / β₁) := by ring
  have hb2_eq : (e.rate * (1 - e.weight) * w₀ + 2 * (e.rate * (1 - e.weight) * w₁) / β₂)
      = e.rate * (1 - e.weight) * (w₀ + 2 * w₁ / β₂) := by ring
  rw [hb1_eq, hb2_eq]
  have hn1 : 0 ≤ e.rate * e.weight * (w₀ + 2 * w₁ / β₁) * E (e.rate₁ * y₀)
      / (1 - E (β₁ / 2)) :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hv.rate_nonneg hv.weight_nonneg)
      (add_nonneg hw₀ (div_nonneg (mul_nonneg zero_le_two hw₁) hβ₁.le)))
      ((Real.exp_pos _).le.trans (hE _ (mul_nonneg hv.rate₁_pos.le hy₀)))) (sub_pos.2 h1).le
  have hn2 : 0 ≤ e.rate * (1 - e.weight) * (w₀ + 2 * w₁ / β₂) * E (e.rate₂ * y₀)
      / (1 - E (β₂ / 2)) :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hv.rate_nonneg hv.one_sub_weight_nonneg)
      (add_nonneg hw₀ (div_nonneg (mul_nonneg zero_le_two hw₁) hβ₂.le)))
      ((Real.exp_pos _).le.trans (hE _ (mul_nonneg hv.rate₂_pos.le hy₀)))) (sub_pos.2 h2).le
  have hn3 : 0 ≤ ((e.rate * e.mgf * w₀ + 4 * (e.rate * e.mgf * w₁) / β₃) ^ 2 / 2)
      * E γ₀ / (1 - E (β₃ / 2)) :=
    div_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) zero_le_two)
      ((Real.exp_pos _).le.trans (hE _ hγ₀))) (sub_pos.2 h3).le
  unfold epIncGeomBound
  rw [ENNReal.ofReal_add (add_nonneg hn1 hn2) hn3, ENNReal.ofReal_add hn1 hn2]

open Classical in
/-- Single-message upper-set `ChosenMessages` bound for a `KnownAt`-adapted event `F`. -/
theorem measure_chosen_one_upper_le {H : Type} {R : ℕ} {T : Type} [LinearOrder T]
    [Finite H] [DecidableEq H] [Countable T] {m : Told H R} {f : Member m}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R}
    {q : T → Draw H R → H × H → ℕ} (hD : Prior m f P D) (hq : ∀ t, KnownAt (q t) Set.univ)
    (hqm : ∀ t, Measurable (q t)) (x : ChosenMessage q)
    {S : Set T} {A : Set (ℝ × Bool)} (hA : MeasurableSet A)
    {p : ℝ≥0∞} (hp : drawLaw f x.link A ≤ p)
    {F : Set (Draw H R)} (_hFm : MeasurableSet F) (hF : ∀ t ∈ S, KnownAt (q t) F) :
    P {ω | D ω ∈ F ∧ D ω ∈ x.sentIn S A} ≤ P {ω | D ω ∈ F} * p := by
  have _ := hD.prob
  set G : T → Set (Draw H R) := fun t => if t ∈ S then F ∩ x.isAt t else ∅
  have hGknown : ∀ t, KnownAt (q t) (G t) := fun t => by
    dsimp only [G]; split_ifs with ht
    · exact KnownAt.inter (hq t) (hF t ht) (x.known t)
    · exact KnownAt.of_mem_iff (hq t) MeasurableSet.empty (fun _ _ _ => Iff.rfl)
  have hdisj : Pairwise fun t₁ t₂ => Disjoint (G t₁) (G t₂) := fun t₁ t₂ hne => by
    refine Set.disjoint_left.2 fun d h₁ h₂ => ?_
    dsimp only [G] at h₁ h₂
    split_ifs at h₁ with ht₁ <;> split_ifs at h₂ with ht₂
    · exact Set.disjoint_left.1 (x.unique _ _ hne) h₁.2 h₂.2
    · exact h₂
    · exact h₁
    · exact h₁
  have hcov : {ω | D ω ∈ F ∧ D ω ∈ x.sentIn S A}
      ⊆ ⋃ t : T, {ω | D ω ∈ G t ∧ drawOf x.link (q t (D ω) x.link) (D ω) ∈ A} := by
    rintro ω ⟨hωF, t, htS, htat, htA⟩
    refine Set.mem_iUnion.2 ⟨t, ?_, htA⟩
    dsimp only [G]; rw [ite_eq_left_iff.2 fun h => absurd htS h]; exact ⟨hωF, htat⟩
  have hnull : ∀ t : T, NullMeasurableSet {ω | D ω ∈ G t} P := fun t =>
    hD.aemeasurable.nullMeasurable (hGknown t).measurable
  calc P {ω | D ω ∈ F ∧ D ω ∈ x.sentIn S A}
      ≤ ∑' t : T, P {ω | D ω ∈ G t ∧ drawOf x.link (q t (D ω) x.link) (D ω) ∈ A} :=
        (measure_mono hcov).trans (measure_iUnion_le _)
    _ = ∑' t : T, P {ω | D ω ∈ G t} * drawLaw f x.link A :=
        tsum_congr fun t => measure_known_inter_draw_eq hD (hGknown t) (hqm t) x.link hA
    _ ≤ ∑' t : T, P {ω | D ω ∈ G t} * p :=
        tsum_le_tsum fun t => mul_le_mul' le_rfl hp
    _ = (∑' t : T, P {ω | D ω ∈ G t}) * p := ENNReal.tsum_mul_right
    _ ≤ P {ω | D ω ∈ F} * p := by
        refine mul_le_mul' ?_ le_rfl
        refine (tsum_meas_le_meas_iUnion_of_disjoint₀ P hnull fun i j hij =>
          ((hdisj hij).preimage D).aedisjoint).trans (measure_mono ?_)
        refine Set.iUnion_subset fun t ω hω => ?_
        dsimp only [G] at hω; split_ifs at hω with ht
        · exact hω.1
        · exact absurd hω id

/-- **Heterogeneous 2-message `ChosenMessages` bound (`measure_chosen_pair_hetero_le`):**
for two disjoint chosen messages `x₁, x₂` with DIFFERENT target sets `A₁, A₂` and a
`MaskInvariant` event `F`,
`P(F ∧ x₁ ∈ sentIn A₁ ∧ x₂ ∈ sentIn A₂) ≤ P(F) * (p₁ * p₂)`. -/
theorem measure_chosen_pair_hetero_le {H : Type} {R : ℕ} {T : Type} [LinearOrder T]
    [Finite H] [DecidableEq H] [Countable T] {m : Told H R} {f : Member m}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R}
    {q : T → Draw H R → H × H → ℕ} (hD : Prior m f P D) (hq : ∀ t, KnownAt (q t) Set.univ)
    (hqm : ∀ t, Measurable (q t)) (hmono : ∀ d, Monotone fun t => q t d)
    (x₁ x₂ : ChosenMessage q) (hdis : ∀ t, Disjoint (x₁.isAt t) (x₂.isAt t))
    {A₁ A₂ : Set (ℝ × Bool)} (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂)
    {p₁ p₂ : ℝ≥0∞} (hp₁ : drawLaw f x₁.link A₁ ≤ p₁) (hp₂ : drawLaw f x₂.link A₂ ≤ p₂)
    {F : Set (Draw H R)} (hF : MaskInvariant F) :
    P {ω | D ω ∈ F ∧ D ω ∈ x₁.sentIn Set.univ A₁ ∧ D ω ∈ x₂.sentIn Set.univ A₂}
      ≤ P {ω | D ω ∈ F} * (p₁ * p₂) := by
  have _ := hD.prob
  set G : Bool × T → Set (Draw H R) := fun i =>
    if i.1 = false then F ∩ x₁.isAt i.2 ∩ ⋂ t' : {t' // t' ≤ i.2}, (x₂.isAt t'.1)ᶜ
    else F ∩ x₂.isAt i.2 ∩ ⋂ t' : {t' // t' ≤ i.2}, (x₁.isAt t'.1)ᶜ
  have hGknown : ∀ i : Bool × T, KnownAt (q i.2) (G i) := fun ⟨b, t⟩ => by
    have : Countable {t' : T // t' ≤ t} := inferInstance
    dsimp only [G]
    cases b
    · simp only [↓reduceIte]
      exact KnownAt.inter (hq t) (KnownAt.inter (hq t) (hF.knownAt (hq t)) (x₁.known t))
        (KnownAt.iInter (hq t) fun t' =>
          KnownAt.compl (hq t) (KnownAt.mono (fun d => hmono d t'.2) (hq t'.1) (hq t)
            (x₂.known t'.1)))
    · simp only [Bool.true_eq_false, ↓reduceIte]
      exact KnownAt.inter (hq t) (KnownAt.inter (hq t) (hF.knownAt (hq t)) (x₂.known t))
        (KnownAt.iInter (hq t) fun t' =>
          KnownAt.compl (hq t) (KnownAt.mono (fun d => hmono d t'.2) (hq t'.1) (hq t)
            (x₁.known t'.1)))
  have hdisj : Pairwise fun i₁ i₂ => Disjoint (G i₁) (G i₂) := fun ⟨b₁, t₁⟩ ⟨b₂, t₂⟩ hne => by
    refine Set.disjoint_left.2 fun d h₁ h₂ => ?_
    dsimp only [G] at h₁ h₂
    cases b₁ <;> cases b₂
    · simp only [↓reduceIte] at h₁ h₂
      have htne : t₁ ≠ t₂ := fun h => hne (by rw [h])
      exact Set.disjoint_left.1 (x₁.unique _ _ htne) h₁.1.2 h₂.1.2
    · simp only [Bool.true_eq_false, ↓reduceIte] at h₁ h₂
      rcases le_total t₁ t₂ with hle | hle
      · exact Set.mem_iInter.1 h₂.2 ⟨t₁, hle⟩ h₁.1.2
      · exact Set.mem_iInter.1 h₁.2 ⟨t₂, hle⟩ h₂.1.2
    · simp only [Bool.true_eq_false, ↓reduceIte] at h₁ h₂
      rcases le_total t₁ t₂ with hle | hle
      · exact Set.mem_iInter.1 h₂.2 ⟨t₁, hle⟩ h₁.1.2
      · exact Set.mem_iInter.1 h₁.2 ⟨t₂, hle⟩ h₂.1.2
    · simp only [Bool.true_eq_false, ↓reduceIte] at h₁ h₂
      have htne : t₁ ≠ t₂ := fun h => hne (by rw [h])
      exact Set.disjoint_left.1 (x₂.unique _ _ htne) h₁.1.2 h₂.1.2
  have hcov : {ω | D ω ∈ F ∧ D ω ∈ x₁.sentIn Set.univ A₁ ∧ D ω ∈ x₂.sentIn Set.univ A₂}
      ⊆ ⋃ i : Bool × T,
          if i.1 = false then
            {ω | D ω ∈ (G i ∩ {d | drawOf x₁.link (q i.2 d x₁.link) d ∈ A₁})
              ∧ D ω ∈ x₂.sentIn (Set.Ioi i.2) A₂}
          else
            {ω | D ω ∈ (G i ∩ {d | drawOf x₂.link (q i.2 d x₂.link) d ∈ A₂})
              ∧ D ω ∈ x₁.sentIn (Set.Ioi i.2) A₁} := by
    rintro ω ⟨hωF, ⟨t₁, -, ht₁, hA₁'⟩, ⟨t₂, -, ht₂, hA₂'⟩⟩
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · refine Set.mem_iUnion.2 ⟨(false, t₁), ?_⟩
      simp only [↓reduceIte]
      refine ⟨⟨⟨⟨hωF, ht₁⟩, Set.mem_iInter.2 fun t' ht' =>
        absurd (Set.disjoint_left.1 (x₂.unique _ _ (ne_of_lt (lt_of_le_of_lt t'.2 hlt))) ht' ht₂)
          id⟩, hA₁'⟩, ⟨t₂, hlt, ht₂, hA₂'⟩⟩
    · exact absurd ht₂ (Set.disjoint_left.1 (hdis t₁) ht₁)
    · refine Set.mem_iUnion.2 ⟨(true, t₂), ?_⟩
      simp only [Bool.true_eq_false, ↓reduceIte]
      refine ⟨⟨⟨⟨hωF, ht₂⟩, Set.mem_iInter.2 fun t' ht' =>
        absurd (Set.disjoint_left.1 (x₁.unique _ _ (ne_of_lt (lt_of_le_of_lt t'.2 hgt))) ht' ht₁)
          id⟩, hA₂'⟩, ⟨t₁, hgt, ht₁, hA₁'⟩⟩
  have hone : ∀ i : Bool × T,
      P (if i.1 = false then
          {ω | D ω ∈ (G i ∩ {d | drawOf x₁.link (q i.2 d x₁.link) d ∈ A₁})
            ∧ D ω ∈ x₂.sentIn (Set.Ioi i.2) A₂}
        else
          {ω | D ω ∈ (G i ∩ {d | drawOf x₂.link (q i.2 d x₂.link) d ∈ A₂})
            ∧ D ω ∈ x₁.sentIn (Set.Ioi i.2) A₁})
      ≤ P {ω | D ω ∈ G i} * (p₁ * p₂) := fun ⟨b, t⟩ => by
    cases b
    · simp only [↓reduceIte]
      set B := G (false, t) ∩ {d | drawOf x₁.link (q t d x₁.link) d ∈ A₁}
      have hBm : MeasurableSet B := (hGknown (false, t)).measurable.inter
        (((measurable_from_prod_countable_left (f := fun p : Draw H R × ℕ =>
            drawOf x₁.link p.2 p.1) fun n => measurable_drawOf x₁.link n).comp
          (measurable_id.prodMk ((measurable_pi_apply x₁.link).comp (hqm t)))) hA₁)
      have hGsub : G (false, t) ⊆ x₁.isAt t := fun d hd => by
        dsimp only [G] at hd; simp only [↓reduceIte] at hd; exact hd.1.2
      have h1 := measure_chosen_one_upper_le (S := Set.Ioi t) hD hq hqm x₂ hA₂ hp₂ hBm
        (fun t' ht' => x₁.knownAt_after hq hqm hmono ht' (hGknown (false, t)) hGsub hA₁)
      have h2 : P {ω | D ω ∈ B} ≤ P {ω | D ω ∈ G (false, t)} * p₁ :=
        (measure_known_inter_draw_eq hD (hGknown (false, t)) (hqm t) x₁.link hA₁).le.trans
          (mul_le_mul' le_rfl hp₁)
      exact h1.trans ((mul_le_mul' h2 le_rfl).trans_eq (mul_assoc _ _ _))
    · simp only [Bool.true_eq_false, ↓reduceIte]
      set B := G (true, t) ∩ {d | drawOf x₂.link (q t d x₂.link) d ∈ A₂}
      have hBm : MeasurableSet B := (hGknown (true, t)).measurable.inter
        (((measurable_from_prod_countable_left (f := fun p : Draw H R × ℕ =>
            drawOf x₂.link p.2 p.1) fun n => measurable_drawOf x₂.link n).comp
          (measurable_id.prodMk ((measurable_pi_apply x₂.link).comp (hqm t)))) hA₂)
      have hGsub : G (true, t) ⊆ x₂.isAt t := fun d hd => by
        dsimp only [G] at hd; simp only [Bool.true_eq_false, ↓reduceIte] at hd; exact hd.1.2
      have h1 := measure_chosen_one_upper_le (S := Set.Ioi t) hD hq hqm x₁ hA₁ hp₁ hBm
        (fun t' ht' => x₂.knownAt_after hq hqm hmono ht' (hGknown (true, t)) hGsub hA₂)
      have h2 : P {ω | D ω ∈ B} ≤ P {ω | D ω ∈ G (true, t)} * p₂ :=
        (measure_known_inter_draw_eq hD (hGknown (true, t)) (hqm t) x₂.link hA₂).le.trans
          (mul_le_mul' le_rfl hp₂)
      exact h1.trans ((mul_le_mul' h2 le_rfl).trans_eq (by rw [mul_assoc, mul_comm p₂ p₁]))
  have hnull : ∀ i : Bool × T, NullMeasurableSet {ω | D ω ∈ G i} P := fun i =>
    hD.aemeasurable.nullMeasurable (hGknown i).measurable
  calc P {ω | D ω ∈ F ∧ D ω ∈ x₁.sentIn Set.univ A₁ ∧ D ω ∈ x₂.sentIn Set.univ A₂}
      ≤ _ := (measure_mono hcov).trans (measure_iUnion_le _)
    _ ≤ ∑' i : Bool × T, P {ω | D ω ∈ G i} * (p₁ * p₂) :=
        tsum_le_tsum hone
    _ = (∑' i : Bool × T, P {ω | D ω ∈ G i}) * (p₁ * p₂) := ENNReal.tsum_mul_right
    _ ≤ P {ω | D ω ∈ F} * (p₁ * p₂) := by
        refine mul_le_mul' ?_ le_rfl
        refine (tsum_meas_le_meas_iUnion_of_disjoint₀ P hnull fun i j hij =>
          ((hdisj hij).preimage D).aedisjoint).trans (measure_mono ?_)
        refine Set.iUnion_subset fun ⟨b, t⟩ ω hω => ?_
        dsimp only [G] at hω; cases b <;> simp only [Bool.true_eq_false, ↓reduceIte] at hω <;>
          exact hω.1.1

end WiredProbHelpers

/-! ## Section 2 — Uniform Factoring Against `F_out0_clean ∪ F_drop0` -/

section WiredFactoring

variable {H : Type} {R : ℕ} [Fintype H] [DecidableEq H]
  {m : Told H R} {f : Member m} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R}

/-- Exponential tail witness `μ (Ioi x) ≤ ofReal (C * exp (-θ * x))` for all `x ≥ 0`. -/
structure ExpTailSpec (μ : Measure ℝ) where
  C : ℝ
  hC : 0 ≤ C
  θ : ℝ
  hθ : 0 < θ
  bound : ∀ x, 0 ≤ x → μ (Set.Ioi x) ≤ ENNReal.ofReal (C * Real.exp (-θ * x))

omit [Fintype H] [DecidableEq H] in
theorem maskDraw_hostPaused (c : H × H → ℕ) (d : Draw H R) (h : H) :
    (maskDraw c d).hostPaused h = d.hostPaused h := rfl

omit [Fintype H] [DecidableEq H] in
theorem maskDraw_linkPaused (c : H × H → ℕ) (d : Draw H R) (i j : H) :
    (maskDraw c d).linkPaused i j = d.linkPaused i j := rfl

omit [Fintype H] [DecidableEq H] in
theorem maskDraw_outage (c : H × H → ℕ) (d : Draw H R) (i j : H) :
    (maskDraw c d).outage i j = d.outage i j := rfl

omit [Fintype H] [DecidableEq H] in
theorem maskDraw_jitterCount (c : H × H → ℕ) (d : Draw H R) (i j : H) :
    (maskDraw c d).jitterCount i j = d.jitterCount i j := rfl

omit [Fintype H] [DecidableEq H] in
theorem maskDraw_jitterLevel (c : H × H → ℕ) (d : Draw H R) (i j : H) :
    (maskDraw c d).jitterLevel i j = d.jitterLevel i j := rfl

omit [Fintype H] [DecidableEq H] in
theorem maskDraw_txJitterCount (c : H × H → ℕ) (d : Draw H R) (h : H) :
    (maskDraw c d).txJitterCount h = d.txJitterCount h := rfl

omit [Fintype H] [DecidableEq H] in
theorem maskDraw_txJitterLevel (c : H × H → ℕ) (d : Draw H R) (h : H) :
    (maskDraw c d).txJitterLevel h = d.txJitterLevel h := rfl

omit [Fintype H] [DecidableEq H] in
theorem maskDraw_rxJitterCount (c : H × H → ℕ) (d : Draw H R) (h : H) :
    (maskDraw c d).rxJitterCount h = d.rxJitterCount h := rfl

omit [Fintype H] [DecidableEq H] in
theorem maskDraw_rxJitterLevel (c : H × H → ℕ) (d : Draw H R) (h : H) :
    (maskDraw c d).rxJitterLevel h = d.rxJitterLevel h := rfl

omit [Fintype H] in
theorem keepDraw_clockDev_eraseOutage (i j : H) (d : Draw H R) :
    keepDraw (clockDevParts H R) (eraseOutage i j d) = keepDraw (clockDevParts H R) d := by
  classical
  unfold keepDraw eraseOutage; congr 1; funext pt
  by_cases hpt : pt ∈ clockDevParts H R
  · cases pt <;> simp [clockDevParts] at hpt
    all_goals simp [keepParts, clockDevParts, eraseOutagePart, Draw.ofParts, Draw.part]
  · simp [keepParts, hpt]

omit [Fintype H] in
theorem eraseOutage_hostPaused (i j h : H) (d : Draw H R) :
    (eraseOutage i j d).hostPaused h = d.hostPaused h := by
  classical simp [eraseOutage, eraseOutagePart, Draw.ofParts, Draw.part]

omit [Fintype H] in
theorem eraseOutage_linkPaused (i j i₀ j₀ : H) (d : Draw H R) :
    (eraseOutage i j d).linkPaused i₀ j₀ = d.linkPaused i₀ j₀ := by
  classical simp [eraseOutage, eraseOutagePart, Draw.ofParts, Draw.part]

omit [Fintype H] in
theorem eraseOutage_outage_ne (i j i₀ j₀ : H) (hne : i₀ ≠ i ∨ j₀ ≠ j) (d : Draw H R) :
    (eraseOutage i j d).outage i₀ j₀ = d.outage i₀ j₀ := by
  classical
  have hp : Part.outage (R := R) i₀ j₀ ≠ Part.outage i j := by
    intro h; injection h with h1 h2; rcases hne with h | h <;> exact h (by assumption)
  simp [eraseOutage, eraseOutagePart, Draw.ofParts, Draw.part, hp]

omit [Fintype H] in
theorem eraseOutage_jitterCount (i j i₀ j₀ : H) (d : Draw H R) :
    (eraseOutage i j d).jitterCount i₀ j₀ = d.jitterCount i₀ j₀ := by
  classical simp [eraseOutage, eraseOutagePart, Draw.ofParts, Draw.part]

omit [Fintype H] in
theorem eraseOutage_jitterLevel (i j i₀ j₀ : H) (d : Draw H R) :
    (eraseOutage i j d).jitterLevel i₀ j₀ = d.jitterLevel i₀ j₀ := by
  classical simp [eraseOutage, eraseOutagePart, Draw.ofParts, Draw.part]

omit [Fintype H] in
theorem eraseOutage_txJitterCount (i j h : H) (d : Draw H R) :
    (eraseOutage i j d).txJitterCount h = d.txJitterCount h := by
  classical simp [eraseOutage, eraseOutagePart, Draw.ofParts, Draw.part]

omit [Fintype H] in
theorem eraseOutage_txJitterLevel (i j h : H) (d : Draw H R) :
    (eraseOutage i j d).txJitterLevel h = d.txJitterLevel h := by
  classical simp [eraseOutage, eraseOutagePart, Draw.ofParts, Draw.part]

omit [Fintype H] in
theorem eraseOutage_rxJitterCount (i j h : H) (d : Draw H R) :
    (eraseOutage i j d).rxJitterCount h = d.rxJitterCount h := by
  classical simp [eraseOutage, eraseOutagePart, Draw.ofParts, Draw.part]

omit [Fintype H] in
theorem eraseOutage_rxJitterLevel (i j h : H) (d : Draw H R) :
    (eraseOutage i j d).rxJitterLevel h = d.rxJitterLevel h := by
  classical simp [eraseOutage, eraseOutagePart, Draw.ofParts, Draw.part]

/-- Clean active-outage trigger event at block `b`: `hp_0(t₀) = 0`, `lp_{0j}(t₀) = 0`, and
`0 < out_{0j}(t₀)`. -/
def wiredOut0Clean (f : Member m) (j : H) (b : ℕ) : Set (Draw H R) :=
  {d | backlogM (d.hostPaused m.sender) (readyAtM f b d) = 0
    ∧ backlogM (d.linkPaused m.sender j) (readyAtM f b d) = 0
    ∧ 0 < backlogM (d.outage m.sender j) (readyAtM f b d)}

omit [Fintype H] in
theorem wiredOut0Clean_maskInvariant (f : Member m) (j : H) (b : ℕ) :
    MaskInvariant (wiredOut0Clean f j b) := by
  have hm_hp : Measurable fun d : Draw H R => backlogM (d.hostPaused m.sender) (readyAtM f b d) :=
    measurable_backlogM_comp ((measurable_pi_apply m.sender).comp measurable_draw_hostPaused)
      (measurable_readyAtM f b)
  have hm_lp : Measurable fun d : Draw H R => backlogM (d.linkPaused m.sender j) (readyAtM f b d) :=
    measurable_backlogM_comp ((measurable_pi_apply j).comp
      ((measurable_pi_apply m.sender).comp measurable_draw_linkPaused)) (measurable_readyAtM f b)
  have hm_out : Measurable fun d : Draw H R => backlogM (d.outage m.sender j) (readyAtM f b d) :=
    measurable_backlogM_comp ((measurable_pi_apply j).comp
      ((measurable_pi_apply m.sender).comp measurable_draw_outage)) (measurable_readyAtM f b)
  refine ⟨((measurableSet_singleton (0 : ℝ)).preimage hm_hp).inter
      (((measurableSet_singleton (0 : ℝ)).preimage hm_lp).inter
        (measurableSet_Ioi.preimage hm_out)),
    fun c d => ?_⟩
  have hr : readyAtM f b (maskDraw c d) = readyAtM f b d := by
    rw [← keepDraw_clockDev_readyAtM f b (maskDraw c d),
      keepDraw_maskDraw (fun _ _ h => h) (fun _ _ _ h => h), keepDraw_clockDev_readyAtM]
  simp only [wiredOut0Clean, Set.mem_ofPred_eq, hr, maskDraw_hostPaused, maskDraw_linkPaused,
    maskDraw_outage]

/-- Fresh-symbol drop trigger event at block `b` via `handoverRule`. -/
def wiredDrop0 [MeasurableSpace H] [DiscreteMeasurableSpace H] (f : Member m)
    (p : ProtocolParams ℝ) (la : ℕ+) (j : H) (b : ℕ) : Set (Draw H R) :=
  ((handoverRule f p j b).message (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p)
    m f la (handoverRule_decided f p j b)).sentIn Set.univ {z : ℝ × Bool | z.2 = true}

/-- Combined ARQ trigger event `F_out0_clean ∪ F_drop0`. -/
def wiredArqTrig [MeasurableSpace H] [DiscreteMeasurableSpace H] (f : Member m)
    (p : ProtocolParams ℝ) (la : ℕ+) (j : H) (b : ℕ) : Set (Draw H R) :=
  wiredOut0Clean f j b ∪ wiredDrop0 f p la j b

/-- **Uniform factoring for `MaskInvariant` + `eraseOutage`-invariant events:**
`P (D ω ∈ wiredArqTrig ∧ D ω ∈ E) ≤ (ofReal outF.load + ofReal loss) * P E`. -/
theorem measure_wiredArqTrig_inter_inv_le [MeasurableSpace H] [DiscreteMeasurableSpace H]
    (hD : Prior m f P D) (p : ProtocolParams ℝ) (la : ℕ+)
    (j : H) (b : ℕ) {outF : TwoPhaseEpisodes} (hout : outF.Valid)
    (hout_r : outF.rate = f.outageRate m.sender j) (hout_l : outF.law = f.outageLength m.sender j)
    {E : Set (Draw H R)} (hE_m : MaskInvariant E)
    (hE_er : ∀ d, eraseOutage m.sender j d ∈ E ↔ d ∈ E) :
    P {ω | D ω ∈ wiredArqTrig f p la j b ∧ D ω ∈ E}
      ≤ (ENNReal.ofReal outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
        * P {ω | D ω ∈ E} := by
  have hcov : {ω | D ω ∈ wiredArqTrig f p la j b ∧ D ω ∈ E}
      ⊆ {ω | D ω ∈ E ∧ 0 < backlogM ((D ω).outage m.sender j) (readyAtM f b (D ω))}
        ∪ {ω | D ω ∈ E ∧ D ω ∈ wiredDrop0 f p la j b} := by
    rintro ω ⟨h1 | h1, h2⟩
    · exact Or.inl ⟨h2, h1.2.2⟩
    · exact Or.inr ⟨h2, h1⟩
  refine (measure_mono hcov).trans ((measure_union_le _ _).trans ?_)
  rw [add_mul]
  refine add_le_add ?_ ?_
  · have hτ_inv : ∀ d, readyAtM f b (eraseOutage m.sender j d) = readyAtM f b d := fun d => by
      rw [← keepDraw_clockDev_readyAtM f b (eraseOutage m.sender j d),
        keepDraw_clockDev_eraseOutage, keepDraw_clockDev_readyAtM]
    rw [measure_inter_outage_pos_eq_mul hD m.sender j (measurable_readyAtM f b) hτ_inv hE_m.1 hE_er,
      mul_comm]
    refine mul_le_mul' ?_ le_rfl
    have hX := episodeProcess_outage hD m.sender j
    rw [← hout_r, ← hout_l] at hX
    exact hout.measure_pos_le hX 0
  · have _ : Countable (Lex (ℕ × ℕ)) := inferInstanceAs (Countable (ℕ × ℕ))
    let hσ := adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p
    let x₀ := (handoverRule f p j b).message hσ m f la (handoverRule_decided f p j b)
    have hA : MeasurableSet {z : ℝ × Bool | z.2 = true} :=
      (measurableSet_singleton true).preimage measurable_snd
    have hp : drawLaw f x₀.link {z : ℝ × Bool | z.2 = true}
        ≤ ENNReal.ofReal (f.lossProbability m.sender j) :=
      (drawLaw_dropped f x₀.link).le
    have h1 := measure_chosen_one_upper_le (S := Set.univ) hD (knownAt_sentBefore _ m f la)
      (measurable_sentBefore hσ) x₀ hA hp hE_m.1
      (fun t _ => hE_m.knownAt (knownAt_sentBefore _ m f la t))
    simpa only [mul_comm, wiredDrop0] using h1

/-- **Uniform factoring for a `SendRule` disjoint from `handoverRule b` (with optional
`MaskInvariant` + `eraseOutage`-invariant side event `E`):**
`P (D ω ∈ wiredArqTrig ∧ D ω ∈ E ∧ D ω ∈ r'.sentIn A) ≤ (ofReal outF.load + ofReal loss) * P E * q`.
-/
theorem measure_wiredArqTrig_inter_rule_le [MeasurableSpace H] [DiscreteMeasurableSpace H]
    (hD : Prior m f P D) (p : ProtocolParams ℝ) (la : ℕ+)
    (j : H) (b : ℕ) {outF : TwoPhaseEpisodes} (hout : outF.Valid)
    (hout_r : outF.rate = f.outageRate m.sender j) (hout_l : outF.law = f.outageLength m.sender j)
    {E : Set (Draw H R)} (hE_m : MaskInvariant E)
    (hE_er : ∀ d, eraseOutage m.sender j d ∈ E ↔ d ∈ E)
    (r' : SendRule H R (Msg H R ℝ)) (hr'_dec : r'.Decided)
    (hdis : (handoverRule f p j b).host ≠ r'.host ∨ (handoverRule f p j b).dest ≠ r'.dest
      ∨ Disjoint (handoverRule f p j b).content r'.content)
    {A : Set (ℝ × Bool)} (hA : MeasurableSet A)
    {q : ℝ≥0∞} (hq : drawLaw f (r'.host, r'.dest) A ≤ q) :
    P {ω | D ω ∈ wiredArqTrig f p la j b ∧ D ω ∈ E
        ∧ D ω ∈ (r'.message (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p)
            m f la hr'_dec).sentIn Set.univ A}
      ≤ (ENNReal.ofReal outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
        * (P {ω | D ω ∈ E} * q) := by
  let hσ := adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p
  let x₀ := (handoverRule f p j b).message hσ m f la (handoverRule_decided f p j b)
  let x₁ := r'.message hσ m f la hr'_dec
  have hcov : {ω | D ω ∈ wiredArqTrig f p la j b ∧ D ω ∈ E ∧ D ω ∈ x₁.sentIn Set.univ A}
      ⊆ {ω | D ω ∈ (wiredOut0Clean f j b ∩ E) ∧ D ω ∈ x₁.sentIn Set.univ A}
        ∪ {ω | D ω ∈ E ∧ D ω ∈ x₀.sentIn Set.univ {z : ℝ × Bool | z.2 = true}
            ∧ D ω ∈ x₁.sentIn Set.univ A} := by
    rintro ω ⟨h1 | h1, h2, h3⟩
    · exact Or.inl ⟨⟨h1, h2⟩, h3⟩
    · exact Or.inr ⟨h2, h1, h3⟩
  refine (measure_mono hcov).trans ((measure_union_le _ _).trans ?_)
  rw [add_mul]
  refine add_le_add ?_ ?_
  · have _ : Countable (Lex (ℕ × ℕ)) := inferInstanceAs (Countable (ℕ × ℕ))
    have hFE : MaskInvariant (wiredOut0Clean f j b ∩ E) := by
      have h1 := wiredOut0Clean_maskInvariant f j b
      exact ⟨h1.1.inter hE_m.1, fun c d => by
        simp only [Set.mem_inter_iff, h1.2 c d, hE_m.2 c d]⟩
    have hstep1 := measure_chosen_one_upper_le (S := Set.univ) hD (knownAt_sentBefore _ m f la)
      (measurable_sentBefore hσ) x₁ hA hq hFE.1
      (fun t _ => hFE.knownAt (knownAt_sentBefore _ m f la t))
    have hτ_inv : ∀ d, readyAtM f b (eraseOutage m.sender j d) = readyAtM f b d := fun d => by
      rw [← keepDraw_clockDev_readyAtM f b (eraseOutage m.sender j d),
        keepDraw_clockDev_eraseOutage, keepDraw_clockDev_readyAtM]
    have hstep2 : P {ω | D ω ∈ wiredOut0Clean f j b ∩ E}
        ≤ ENNReal.ofReal outF.load * P {ω | D ω ∈ E} := by
      have hsub_o : {ω | D ω ∈ wiredOut0Clean f j b ∩ E}
          ⊆ {ω | D ω ∈ E ∧ 0 < backlogM ((D ω).outage m.sender j) (readyAtM f b (D ω))} :=
        fun ω hω => ⟨hω.2, hω.1.2.2⟩
      refine (measure_mono hsub_o).trans ?_
      rw [measure_inter_outage_pos_eq_mul hD m.sender j (measurable_readyAtM f b) hτ_inv hE_m.1
        hE_er, mul_comm]
      refine mul_le_mul' ?_ le_rfl
      have hX := episodeProcess_outage hD m.sender j
      rw [← hout_r, ← hout_l] at hX
      exact hout.measure_pos_le hX 0
    exact hstep1.trans ((mul_le_mul' hstep2 le_rfl).trans_eq (mul_assoc _ _ _))
  · have _ : Countable (Lex (ℕ × ℕ)) := inferInstanceAs (Countable (ℕ × ℕ))
    have hA0 : MeasurableSet {z : ℝ × Bool | z.2 = true} :=
      (measurableSet_singleton true).preimage measurable_snd
    have hp0 : drawLaw f x₀.link {z : ℝ × Bool | z.2 = true}
        ≤ ENNReal.ofReal (f.lossProbability m.sender j) :=
      (drawLaw_dropped f x₀.link).le
    have hdis_m : ∀ t, Disjoint (x₀.isAt t) (x₁.isAt t) := fun t =>
      SendRule.disjoint_message hσ (handoverRule_decided f p j b) hr'_dec
        (by rcases hdis with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))) t
    have hpair := measure_chosen_pair_hetero_le hD (knownAt_sentBefore _ m f la)
      (measurable_sentBefore hσ) (sentBefore_mono (τ := adaptiveCodedSolution _ p) (m := m) (f := f)
        (la := la)) x₀ x₁ hdis_m hA0 hA hp0 hq hE_m
    exact hpair.trans_eq (by ring)

/-- **Uniform factoring for a 2-variable `own(τ) + pkt(r') > B_op` staircase against
`wiredArqTrig`:**
`P (D ω ∈ wiredArqTrig ∧ B_op < own(τ) + pkt(r') ∧ r' hit) ≤ (load_out + loss) * staircaseStep`. -/
theorem measure_wiredArqTrig_inter_own_pkt_staircase_le [MeasurableSpace H]
    [DiscreteMeasurableSpace H] (hD : Prior m f P D) (p : ProtocolParams ℝ)
    (la : ℕ+) (j : H) (b : ℕ) {outF : TwoPhaseEpisodes} (hout : outF.Valid)
    (hout_r : outF.rate = f.outageRate m.sender j) (hout_l : outF.law = f.outageLength m.sender j)
    {i₀ j₀ : H} {τ : Draw H R → Time} (hτ : Measurable τ)
    (hτ_cd : ∀ d, τ (keepDraw (clockDevParts H R) d) = τ d)
    (r' : SendRule H R (Msg H R ℝ)) (hr'_link : r'.host = i₀ ∧ r'.dest = j₀)
    (hr'_dec : r'.Decided)
    (hdis : (handoverRule f p j b).host ≠ r'.host ∨ (handoverRule f p j b).dest ≠ r'.dest
      ∨ Disjoint (handoverRule f p j b).content r'.content)
    (jb : JitterTailBounds m f i₀ j₀) {m_op : ℕ} (hm_op : 0 < m_op) {B_op : ℝ} (hB_op : 0 ≤ B_op) :
    P {ω | D ω ∈ wiredArqTrig f p la j b
        ∧ (∃ t, D ω ∈ r'.firstAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la t)
        ∧ B_op < (D ω).jitter i₀ j₀ (τ (D ω))
            + (D ω).pktJitter i₀ j₀
                (r'.number (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la (D ω))}
      ≤ (ENNReal.ofReal outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
        * ENNReal.ofReal (staircaseStep m_op jb.ownTail jb.pktTail B_op) := by
  let hσ := adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p
  let x₁ := r'.message hσ m f la hr'_dec
  let a : Fin (m_op + 1) → ℝ := uniformGridPts m_op B_op
  let ownM : Draw H R → ℝ := fun d => redrawnM (d.jitterCount i₀ j₀) (d.jitterLevel i₀ j₀) (τ d)
  have ha_nn : ∀ k, 0 ≤ a k := fun k => by unfold a uniformGridPts; positivity
  have hcov : {ω | D ω ∈ wiredArqTrig f p la j b
        ∧ (∃ t, D ω ∈ r'.firstAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la t)
        ∧ B_op < (D ω).jitter i₀ j₀ (τ (D ω))
            + (D ω).pktJitter i₀ j₀
                (r'.number (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la (D ω))}
      ⊆ {ω | D ω ∈ wiredArqTrig f p la j b ∧ B_op < ownM (D ω)}
        ∪ {ω | D ω ∈ wiredArqTrig f p la j b
            ∧ D ω ∈ x₁.sentIn Set.univ {z : ℝ × Bool | B_op < z.1}}
        ∪ ⋃ k : Fin m_op,
            {ω | D ω ∈ wiredArqTrig f p la j b
              ∧ a k.castSucc < ownM (D ω)
              ∧ D ω ∈ x₁.sentIn Set.univ {z : ℝ × Bool | B_op - a k.succ < z.1}} := by
    intro ω ⟨htrig, ⟨t, hfat⟩, hgt⟩
    have hj_eq : (D ω).jitter i₀ j₀ (τ (D ω)) = ownM (D ω) := by
      unfold ownM Draw.jitter redrawnM redrawn
      rw [valueAfter_eq ((hD.shaped ω).jitterCount_right i₀ j₀ _)]
    rw [hj_eq] at hgt
    by_cases htop : B_op < ownM (D ω)
    · exact Or.inl (Or.inl ⟨htrig, htop⟩)
    · push Not at htop
      by_cases hpos_j : 0 < ownM (D ω)
      · right
        let S := Finset.univ.filter fun k : Fin m_op => a k.castSucc < ownM (D ω)
        have hSne : S.Nonempty := ⟨⟨0, hm_op⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          simpa [a, uniformGridPts] using hpos_j⟩⟩
        let k := S.max' hSne
        have hk_gt : a k.castSucc < ownM (D ω) :=
          (Finset.mem_filter.1 (Finset.max'_mem S hSne)).2
        have hk_le : ownM (D ω) ≤ a k.succ := by
          by_contra hgt_s; push Not at hgt_s
          by_cases hlast : k.val + 1 < m_op
          · let k' : Fin m_op := ⟨k.val + 1, hlast⟩
            have hk'_mem : k' ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt_s⟩
            have := Finset.le_max' S k' hk'_mem
            exact absurd (show k.val < k'.val from Nat.lt_succ_self _) (not_lt.2 this)
          · have hkeq : k.succ = Fin.last m_op :=
              Fin.ext (by dsimp only [Fin.val_succ, Fin.val_last]; have := k.isLt; omega)
            rw [hkeq, show a (Fin.last m_op) = B_op from uniformGridPts_last hm_op B_op] at hgt_s
            linarith
        refine Set.mem_iUnion.2 ⟨k, htrig, hk_gt, t, Set.mem_univ _, hfat, ?_⟩
        change B_op - a k.succ < (D ω).pktJitter r'.host r'.dest
          (sentBefore (adaptiveCodedSolution _ p) m f la t (D ω) (r'.host, r'.dest))
        rw [← SendRule.number_eq hfat, hr'_link.1, hr'_link.2]
        linarith
      · left; right
        refine ⟨htrig, t, Set.mem_univ _, hfat, ?_⟩
        change B_op < (D ω).pktJitter r'.host r'.dest
          (sentBefore (adaptiveCodedSolution _ p) m f la t (D ω) (r'.host, r'.dest))
        rw [← SendRule.number_eq hfat, hr'_link.1, hr'_link.2]
        linarith
  have hown_inv : ∀ x : ℝ, MaskInvariant {d : Draw H R | x < ownM d}
      ∧ ∀ d, eraseOutage m.sender j d ∈ {d' : Draw H R | x < ownM d'}
          ↔ d ∈ {d' : Draw H R | x < ownM d'} := fun x => by
    have hm_j : Measurable ownM :=
      measurable_redrawnM_comp ((measurable_pi_apply j₀).comp
        ((measurable_pi_apply i₀).comp measurable_draw_jitterCount))
        ((measurable_pi_apply j₀).comp ((measurable_pi_apply i₀).comp measurable_draw_jitterLevel))
        hτ
    have hτ_mask : ∀ c d, τ (maskDraw c d) = τ d := fun c d => by
      rw [← hτ_cd (maskDraw c d), keepDraw_maskDraw (fun _ _ h => h) (fun _ _ _ h => h), hτ_cd]
    have hτ_er : ∀ d, τ (eraseOutage m.sender j d) = τ d := fun d => by
      rw [← hτ_cd (eraseOutage m.sender j d), keepDraw_clockDev_eraseOutage, hτ_cd]
    refine ⟨⟨measurableSet_Ioi.preimage hm_j, fun c d => ?_⟩, fun d => ?_⟩
    · simp only [Set.mem_ofPred_eq, ownM, hτ_mask, maskDraw_jitterCount, maskDraw_jitterLevel]
    · simp only [Set.mem_ofPred_eq, ownM, hτ_er, eraseOutage_jitterCount, eraseOutage_jitterLevel]
  have hown_le : ∀ x, 0 ≤ x →
      P {ω | x < ownM (D ω)} ≤ ENNReal.ofReal (jb.ownTail x) := fun x hx => by
    have _ := hD.prob
    have _ := f.jitterLaw_prob i₀ j₀
    have hsub : {ω | x < ownM (D ω)}
        ⊆ {ω | ∃ t ∈ Set.Icc (τ (D ω)) (τ (D ω) + 0),
            x < redrawn ((D ω).jitterCount i₀ j₀) ((D ω).jitterLevel i₀ j₀) t} := by
      intro ω hω
      refine ⟨τ (D ω), ⟨le_rfl, by linarith⟩, ?_⟩
      change x < redrawnM _ _ _ at hω
      unfold redrawnM at hω
      rwa [valueAfter_eq ((hD.shaped ω).jitterCount_right i₀ j₀ _)] at hω
    refine (measure_mono hsub).trans ?_
    have hC := episodeProcess_of_isEpisodePath (f.jitterRate_pos i₀ j₀).le
      (hD.jitterCount_law i₀ j₀)
    have hCm : AEMeasurable (fun ω => (D ω).jitterCount i₀ j₀) P :=
      ((measurable_pi_apply j₀).comp
        ((measurable_pi_apply i₀).comp measurable_draw_jitterCount)).comp_aemeasurable
          hD.aemeasurable
    have hindCL : IndepFun (fun ω => (D ω).jitterCount i₀ j₀)
        (fun ω => (D ω).jitterLevel i₀ j₀) P := by
      have h1 := indepFun_keepDraw_of_disjoint hD (S := {Part.jitterCount i₀ j₀})
        (T := {Part.jitterLevel i₀ j₀}) (Set.disjoint_singleton.2 (by simp))
      refine (h1.comp ((measurable_pi_apply j₀).comp
          ((measurable_pi_apply i₀).comp measurable_draw_jitterCount))
        ((measurable_pi_apply j₀).comp
          ((measurable_pi_apply i₀).comp measurable_draw_jitterLevel))).congr
        (ae_of_all _ fun ω => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
        (ae_of_all _ fun ω => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
    have hindτ : IndepFun (fun ω => τ (D ω))
        (fun ω => ((D ω).jitterCount i₀ j₀, (D ω).jitterLevel i₀ j₀)) P := by
      have hdis_cd : Disjoint (clockDevParts H R)
          ({Part.jitterCount i₀ j₀, Part.jitterLevel i₀ j₀} : Set (Part H R)) := by
        rw [Set.disjoint_left]; intro pt hpt h2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h2
        rcases h2 with rfl | rfl <;> simp [clockDevParts] at hpt
      have h1 := indepFun_keepDraw_of_disjoint hD hdis_cd
      refine (h1.comp hτ (((measurable_pi_apply j₀).comp
          ((measurable_pi_apply i₀).comp measurable_draw_jitterCount)).prodMk
        ((measurable_pi_apply j₀).comp
          ((measurable_pi_apply i₀).comp measurable_draw_jitterLevel)))).congr
        (ae_of_all _ fun ω => hτ_cd (D ω))
        (ae_of_all _ fun ω => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
    have hsup := measure_redrawn_sup_gt_le (W := 0) le_rfl hC hCm (hD.jitterLevel_law i₀ j₀)
      hindCL (hτ.comp_aemeasurable hD.aemeasurable) hindτ x
    simp only [mul_zero, ENNReal.ofReal_zero, add_zero, one_mul, Function.comp_apply] at hsup
    simpa only [add_zero] using hsup.trans (jb.own_le x hx)
  have hpkt_law : ∀ y, 0 ≤ y →
      drawLaw f (r'.host, r'.dest) {z : ℝ × Bool | y < z.1} ≤ ENNReal.ofReal (jb.pktTail y) := by
    intro y hy
    have hset : {z : ℝ × Bool | y < z.1} = Set.Ioi y ×ˢ Set.univ := by ext z; simp
    have _ := dropLaw_prob (f.lossProbability_nonneg r'.host r'.dest)
      (f.lossProbability_lt_one r'.host r'.dest).le
    rw [hset, drawLaw, Measure.prod_prod, measure_univ, mul_one, hr'_link.1, hr'_link.2]
    exact jb.pkt_le y hy
  have ht1 : P {ω | D ω ∈ wiredArqTrig f p la j b ∧ B_op < ownM (D ω)}
      ≤ (ENNReal.ofReal outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
        * ENNReal.ofReal (jb.ownTail B_op) :=
    (measure_wiredArqTrig_inter_inv_le hD p la j b hout hout_r hout_l (hown_inv B_op).1
      (hown_inv B_op).2).trans (mul_le_mul' le_rfl (hown_le B_op hB_op))
  have ht2 : P {ω | D ω ∈ wiredArqTrig f p la j b
        ∧ D ω ∈ x₁.sentIn Set.univ {z : ℝ × Bool | B_op < z.1}}
      ≤ (ENNReal.ofReal outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
        * ENNReal.ofReal (jb.pktTail B_op) := by
    have h := measure_wiredArqTrig_inter_rule_le hD p la j b hout hout_r hout_l
      (E := Set.univ) ⟨MeasurableSet.univ, fun _ _ => Iff.rfl⟩ (fun _ => Iff.rfl)
      r' hr'_dec hdis (measurableSet_Ioi.preimage measurable_fst) (hpkt_law B_op hB_op)
    have _ := hD.prob
    simp only [Set.mem_univ, true_and, Set.ofPred_true, measure_univ, one_mul] at h
    exact h
  have ht3 : ∀ k : Fin m_op,
      P {ω | D ω ∈ wiredArqTrig f p la j b
          ∧ a k.castSucc < ownM (D ω)
          ∧ D ω ∈ x₁.sentIn Set.univ {z : ℝ × Bool | B_op - a k.succ < z.1}}
        ≤ (ENNReal.ofReal outF.load + ENNReal.ofReal (f.lossProbability m.sender j))
          * ENNReal.ofReal (jb.ownTail (a k.castSucc) * jb.pktTail (B_op - a k.succ)) := fun k => by
    have hrem : 0 ≤ B_op - a k.succ := by
      have := uniformGridPts_mono hB_op (Fin.le_last k.succ)
      rw [uniformGridPts_last hm_op B_op] at this; linarith
    have h := measure_wiredArqTrig_inter_rule_le hD p la j b hout hout_r hout_l
      (hown_inv (a k.castSucc)).1 (hown_inv (a k.castSucc)).2 r' hr'_dec hdis
      (measurableSet_Ioi.preimage measurable_fst) (hpkt_law _ hrem)
    refine h.trans (mul_le_mul' le_rfl ?_)
    rw [ENNReal.ofReal_mul (jb.own_nonneg _ (ha_nn _))]
    exact mul_le_mul' (hown_le _ (ha_nn _)) le_rfl
  refine (measure_mono hcov).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add ((measure_union_le _ _).trans (add_le_add ht1 ht2))
    ((measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun k _ => ht3 k))).trans ?_
  rw [← Finset.mul_sum, ← mul_add, ← mul_add]
  refine mul_le_mul' le_rfl ?_
  unfold staircaseStep staircaseSumBound
  have hlast : uniformGridPts m_op B_op (Fin.last m_op) = B_op := uniformGridPts_last hm_op B_op
  rw [hlast]
  have hsum_nn : ∀ k : Fin m_op, 0 ≤ jb.ownTail (a k.castSucc) * jb.pktTail (B_op - a k.succ) :=
    fun k => mul_nonneg (jb.own_nonneg _ (ha_nn _)) (jb.pkt_nonneg _ (by
      have := uniformGridPts_mono hB_op (Fin.le_last k.succ)
      rw [uniformGridPts_last hm_op B_op] at this; linarith))
  rw [ENNReal.ofReal_add (add_nonneg (jb.own_nonneg _ hB_op) (jb.pkt_nonneg _ hB_op))
      (Finset.sum_nonneg fun k _ => hsum_nn k),
    ENNReal.ofReal_add (jb.own_nonneg _ hB_op) (jb.pkt_nonneg _ hB_op),
    ENNReal.ofReal_sum_of_nonneg fun k _ => hsum_nn k]

/-- Measurable rational-sample supremum event for a redrawn jitter process over `[τ d, τ d + W]`.
Coincides identically with `{d | ∃ t ∈ Set.Icc (τ d) (τ d + W), B < redrawn (C d) (L d) t}` on
every monotone right-continuous counting path `C d`. -/
def redrawnSupSet (C : Draw H R → Time → ℝ) (L : Draw H R → ℤ → ℝ) (τ : Draw H R → Time)
    (W B : ℝ) : Set (Draw H R) :=
  {d | B < redrawnM (C d) (L d) (τ d + W)
    ∨ ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) ≤ W ∧ B < redrawnM (C d) (L d) (τ d + (q : ℝ))}

omit [Fintype H] [DecidableEq H] in
theorem measurableSet_redrawnSupSet {C : Draw H R → Time → ℝ} {L : Draw H R → ℤ → ℝ}
    {τ : Draw H R → Time} (hC : Measurable C) (hL : Measurable L) (hτ : Measurable τ) (W B : ℝ) :
    MeasurableSet (redrawnSupSet C L τ W B) := by
  have h1 : MeasurableSet {d : Draw H R | B < redrawnM (C d) (L d) (τ d + W)} :=
    measurableSet_Ioi.preimage (measurable_redrawnM_comp hC hL (hτ.add_const W))
  have h2 : MeasurableSet {d : Draw H R |
      ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) ≤ W ∧ B < redrawnM (C d) (L d) (τ d + (q : ℝ))} := by
    have heq : {d : Draw H R |
          ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) ≤ W ∧ B < redrawnM (C d) (L d) (τ d + (q : ℝ))}
        = ⋃ q : ℚ, if 0 ≤ q ∧ (q : ℝ) ≤ W then
            {d : Draw H R | B < redrawnM (C d) (L d) (τ d + (q : ℝ))} else ∅ := by
      ext d; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨q, hq1, hq2, hlt⟩
        exact ⟨q, by rw [ite_eq_left_iff.2 fun h => absurd ⟨hq1, hq2⟩ h]; exact hlt⟩
      · rintro ⟨q, hq⟩
        by_cases hc : 0 ≤ q ∧ (q : ℝ) ≤ W
        · rw [ite_eq_left_iff.2 fun h => absurd hc h] at hq; exact ⟨q, hc.1, hc.2, hq⟩
        · rw [ite_eq_right_iff.2 fun h => absurd h hc] at hq; exact absurd hq id
    rw [heq]
    refine MeasurableSet.iUnion fun q => ?_
    split_ifs
    · exact measurableSet_Ioi.preimage (measurable_redrawnM_comp hC hL (hτ.add_const (q : ℝ)))
    · exact MeasurableSet.empty
  exact h1.union h2

omit [Fintype H] [DecidableEq H] in
theorem mem_redrawnSupSet_iff {C : Draw H R → Time → ℝ} {L : Draw H R → ℤ → ℝ}
    {τ : Draw H R → Time} {W B : ℝ} {d : Draw H R} (hW : 0 ≤ W)
    (hmono : Monotone (C d)) (hright : ∀ t, ContinuousWithinAt (C d) (Set.Ici t) t) :
    d ∈ redrawnSupSet C L τ W B
      ↔ ∃ t ∈ Set.Icc (τ d) (τ d + W), B < redrawn (C d) (L d) t := by
  have hred : ∀ s, redrawnM (C d) (L d) s = redrawn (C d) (L d) s := fun s => by
    unfold redrawnM redrawn; rw [valueAfter_eq (hright s)]
  constructor
  · rintro (h | ⟨q, hq1, hq2, hlt⟩)
    · exact ⟨τ d + W, ⟨by linarith, le_rfl⟩, by rwa [← hred]⟩
    · have hq0 : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      exact ⟨τ d + (q : ℝ), ⟨by linarith, by linarith⟩, by rwa [← hred]⟩
  · rintro ⟨t, ⟨ht1, ht2⟩, hlt⟩
    rcases eq_or_lt_of_le ht2 with rfl | hlt_W
    · exact Or.inl (by rwa [hred])
    · right
      have hfloor_lt : C d t < ((⌊C d t⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one (C d t)
      have hnhds : {s | C d s < ((⌊C d t⌋ : ℤ) : ℝ) + 1} ∈ nhdsWithin t (Set.Ici t) :=
        (hright t).eventually (Iio_mem_nhds hfloor_lt)
      rw [Metric.mem_nhdsWithin_iff] at hnhds
      obtain ⟨δ, hδ, hδ_prop⟩ := hnhds
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t - τ d < min (t + δ - τ d) W by
        exact lt_min (by linarith) (by linarith))
      have hq_nn : (0 : ℚ) ≤ q := by exact_mod_cast (by linarith : (0 : ℝ) ≤ (q : ℝ))
      have hq_leW : (q : ℝ) ≤ W := (lt_min_iff.1 hq2).2.le
      have hdist : dist (τ d + (q : ℝ)) t < δ := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        linarith [(lt_min_iff.1 hq2).1]
      have hC_lt : C d (τ d + (q : ℝ)) < ((⌊C d t⌋ : ℤ) : ℝ) + 1 :=
        hδ_prop ⟨Metric.mem_ball.2 hdist, show t ≤ τ d + (q : ℝ) by linarith⟩
      have hC_ge : ((⌊C d t⌋ : ℤ) : ℝ) ≤ C d (τ d + (q : ℝ)) :=
        (Int.floor_le (C d t)).trans (hmono (by linarith))
      have hfl_eq : ⌊C d (τ d + (q : ℝ))⌋ = ⌊C d t⌋ :=
        Int.floor_eq_iff.2 ⟨hC_ge, hC_lt⟩
      refine ⟨q, hq_nn, hq_leW, ?_⟩
      rw [hred]; unfold redrawn; rwa [hfl_eq]

end WiredFactoring

end Unisono.Solutions.Adaptive

