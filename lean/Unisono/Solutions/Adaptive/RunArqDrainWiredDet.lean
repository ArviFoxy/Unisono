/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunArqDrainCons
public import Unisono.Solutions.Adaptive.LoadPrefactorTails

/-!
# Deterministic Wired `N_t`-Tick ARQ Closure & Elementary Multi-Time Outage Survival

Provides the deterministic and elementary episode-survival foundations for the unconditional
wired-regime ARQ delivery bounds in `RunArqDrainWired`:

* **Section 1 — Backlog Monotonicity, Leaves Idempotence & Elementary 2- and 3-Time Outage:**
  - `leaves_mono`, `released_mono`: `t ↦ t + backlog x t` is monotone for every monotone process
    `x`, so episode delays for any retransmission at `t_prev ≤ t_hi` are bounded at the single
    endpoint `t_hi` (zero episode stretch).
  - `backlogM_leaves_le_inc`, `leaves_leaves_eq_of_no_jump`: whenever `backlog (hostPaused i) t ≤ B`
    and `hostPaused i` has no jump in `(t, t + B]`, `d.leaves i (d.leaves i t) = d.leaves i t`,
    eliminating double-counting of sender host pauses between handover and transmission.
  - `backlog_zero_on_Icc`: once `backlog x u = 0` and `x` has no jump in `(u, v]`, `backlog x t = 0`
    for every `t ∈ [u, v]`.
  - `measure_two_backlogM_pos_elem_le`, `measure_three_backlogM_pos_elem_le`: elementary sharp
    2-time and 3-time survival bounds keeping `0 < backlogM (X ω) t₀` (avoiding the unmultiplied
    increment term of `epBusyStaircase` on rare wired outages).
* **Section 2 — Cache `capRead` Freshness & Automatic Zero-Outage Retransmission:**
  - `cache_capRead_of_captureOrigin`: ties any cache entry `e` of block `b` to `CaptureOrigin`,
    discharging `now - e.2.2.1 ≤ p.maxLat` unconditionally.
  - `retx_audio_after_outage_clear`: any retransmission of `b` at step `n_prev` (`≤ tDead`) when
    `outage m.sender j` has no new jump in `(t₀, tDead]` automatically sees zero forward outage at
    release, because `b ∈ missing` requires some block `M ≥ b` to have already survived the outage.
* **Section 3 — Unified Deterministic `N_t`-Tick Paced-ARQ Closure (`wired_Nt_tick_arq_det`):**
  - Handles any `N_t ≥ 1` (`N_t = 1` Tier 1, `N_t = 2` Tier 2, `N_t = 4` low-latency wired) via
    `exists_paced_bursts_of_clean_feedbacks`, `retx_sent_or_older_batch`,
    `onRetxCooldown_preserved_of_paced` (`k₂ = k₁ + 1`), and `receiver_not_missing_of_brought`
    (`k₂ ≥ k₁ + 2`). -/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-! ## Section 1 — Backlog Monotonicity, Leaves Idempotence & Elementary Outage Survival -/

section BacklogElem

/-- On a shaped draw, `d.leaves i` is monotone. -/
theorem leaves_mono {H : Type} {R : ℕ} {m : Told H R} {f : Member m} {d : Draw H R}
    (hsh : d.Shaped f) (i : H) {s₁ s₂ : Time} (hle : s₁ ≤ s₂) :
    d.leaves i s₁ ≤ d.leaves i s₂ :=
  add_backlog_mono (hsh.hostPaused_monotone i) hle

/-- On a shaped draw, `d.released i j` is monotone. -/
theorem released_mono {H : Type} {R : ℕ} {m : Told H R} {f : Member m} {d : Draw H R}
    (hsh : d.Shaped f) (i j : H) {s₁ s₂ : Time} (hle : s₁ ≤ s₂) :
    d.released i j s₁ ≤ d.released i j s₂ :=
  add_backlog_mono (hsh.linkPaused_monotone i j) (leaves_mono hsh i hle)

/-- **Idempotence bound (`backlogM_leaves_le_inc`):** at `s = t + backlogM x t`, the remaining
backlog is at most the increment `x s - x t`. -/
theorem backlogM_leaves_le_inc {x : Time → ℝ} (hmono : Monotone x)
    (hright : ∀ t, ContinuousWithinAt x (Set.Ici t) t) (t : Time) :
    backlogM x (t + backlogM x t) ≤ x (t + backlogM x t) - x t := by
  have hB0 : 0 ≤ backlogM x t := backlogM_nonneg hright t
  have h1 := backlogM_add_le hmono hright t hB0
  rw [sub_self, max_self, add_zero] at h1
  exact h1

/-- If `backlog (d.hostPaused i) t ≤ B` and `d.hostPaused i (t + B) = d.hostPaused i t`, then
`d.leaves i (d.leaves i t) = d.leaves i t`. -/
theorem leaves_leaves_eq_of_no_jump {H : Type} {R : ℕ} {m : Told H R} {f : Member m} {d : Draw H R}
    (hsh : d.Shaped f) (i : H) {t B : ℝ}
    (hB : GenerativeWorld.backlog (d.hostPaused i) t ≤ B)
    (hno : d.hostPaused i (t + B) = d.hostPaused i t) :
    d.leaves i (d.leaves i t) = d.leaves i t := by
  have hm := hsh.hostPaused_monotone i
  have hr := hsh.hostPaused_right i
  have hbm_t : GenerativeWorld.backlog (d.hostPaused i) t = backlogM (d.hostPaused i) t :=
    backlog_eq_backlogM hm hr t
  have h0 : 0 ≤ backlogM (d.hostPaused i) t := backlogM_nonneg hr t
  have hinc : d.hostPaused i (t + backlogM (d.hostPaused i) t) - d.hostPaused i t = 0 := by
    have hle1 : d.hostPaused i t ≤ d.hostPaused i (t + backlogM (d.hostPaused i) t) :=
      hm (by linarith)
    have hle2 : d.hostPaused i (t + backlogM (d.hostPaused i) t) ≤ d.hostPaused i (t + B) :=
      hm (by linarith)
    linarith
  have hbl0 : backlogM (d.hostPaused i) (t + backlogM (d.hostPaused i) t) = 0 :=
    le_antisymm ((backlogM_leaves_le_inc hm hr t).trans hinc.le) (backlogM_nonneg hr _)
  unfold Draw.leaves
  rw [hbm_t, backlog_eq_backlogM hm hr, hbl0, add_zero]

/-- If `d.leaves i s' = d.leaves i s`, then `d.released`, `d.lost`, and `d.observed` agree at `s'`
and `s`. -/
theorem draw_delivery_congr_leaves {H : Type} {R : ℕ} {m : Told H R} (f : Member m) (d : Draw H R)
    (i j : H) {s' s : Time} (hlv : d.leaves i s' = d.leaves i s) (q : ℕ) :
    d.released i j s' = d.released i j s
      ∧ d.lost f i j s' q = d.lost f i j s q
      ∧ d.observed f i j s' q = d.observed f i j s q := by
  have hrel : d.released i j s' = d.released i j s := by unfold Draw.released; rw [hlv]
  have hct : d.channelTime f i s' = d.channelTime f i s := by unfold Draw.channelTime; rw [hlv]
  have hlost : d.lost f i j s' q = d.lost f i j s q := by unfold Draw.lost; rw [hlv, hrel, hct]
  have harr : d.arrivesAtRx f i j s' q = d.arrivesAtRx f i j s q := by
    unfold Draw.arrivesAtRx; rw [hlv, hrel, hct]
  have hreach : d.reaches f i j s' q = d.reaches f i j s q := by
    unfold Draw.reaches; rw [harr]
  have hobs : d.observed f i j s' q = d.observed f i j s q := by
    unfold Draw.observed; rw [hreach]
  exact ⟨hrel, hlost, hobs⟩

/-- Once `backlog x u = 0` and `x v = x u`, `backlog x t = 0` for every `t ∈ [u, v]`. -/
theorem backlog_zero_on_Icc {x : Time → ℝ} (hmono : Monotone x)
    (hright : ∀ t, ContinuousWithinAt x (Set.Ici t) t) {u t v : Time}
    (hut : u ≤ t) (htv : t ≤ v) (hu0 : GenerativeWorld.backlog x u = 0) (hno : x v = x u) :
    GenerativeWorld.backlog x t = 0 := by
  rw [backlog_eq_backlogM hmono hright] at hu0 ⊢
  have h1 := backlogM_add_le hmono hright u (sub_nonneg.2 hut)
  rw [show u + (t - u) = t by ring, hu0] at h1
  have hmax : max (0 : ℝ) (0 - (t - u)) = 0 := max_eq_left (by linarith)
  have hxt : x t = x u := le_antisymm ((hmono htv).trans hno.le) (hmono hut)
  rw [hmax, hxt, sub_self, add_zero] at h1
  exact le_antisymm h1 (backlogM_nonneg hright t)

section ElementarySurvival

variable {Ω : Type*} [MeasurableSpace Ω] {rate : ℝ} {μ : Measure ℝ}
  {X : Ω → Time → ℝ} {P : Measure Ω}

/-- **Elementary sharp 2-time backlog survival bound (`measure_two_backlogM_pos_elem_le`):**
for any `EpisodeProcess` and `t₀ + s ≤ t₁` (`s ≥ 0`), keeping `0 < backlogM (X ω) t₀` yields
`P(0 < V t₀ ∧ 0 < V t₁) ≤ P(s < V 0) + P(0 < V 0) ^ 2 + P(0 < V 0) * ofReal (rate * s)`. -/
theorem measure_two_backlogM_pos_elem_le (hX : EpisodeProcess rate μ X P)
    (htame_ae : ∀ᵐ ω ∂P, Tame (X ω)) {t₀ t₁ s : Time} (hs : 0 ≤ s) (ht : t₀ + s ≤ t₁) :
    P {ω | 0 < backlogM (X ω) t₀ ∧ 0 < backlogM (X ω) t₁}
      ≤ P {ω | s < backlogM (X ω) 0}
        + P {ω | 0 < backlogM (X ω) 0} ^ 2
        + P {ω | 0 < backlogM (X ω) 0} * ENNReal.ofReal (rate * s) := by
  have _ := hX.prob
  have hcov : {ω | 0 < backlogM (X ω) t₀ ∧ 0 < backlogM (X ω) t₁}
      ≤ᵐ[P] {ω | s < backlogM (X ω) t₀}
        ∪ ({ω | 0 < backlogM (X ω) t₀} ∩ {ω | 0 < backlogM (postPath (X ω) (t₀ + s)) t₁})
        ∪ ({ω | 0 < backlogM (X ω) t₀} ∩ {ω | 0 < X ω (t₀ + s) - X ω t₀}) := by
    filter_upwards [htame_ae] with ω htame ⟨h0, h1⟩
    by_cases hj : 0 < X ω (t₀ + s) - X ω t₀
    · exact Or.inr ⟨h0, hj⟩
    · by_cases hbig : s < backlogM (X ω) t₀
      · exact Or.inl (Or.inl hbig)
      · refine Or.inl (Or.inr ⟨h0, ?_⟩)
        have hinc0 : X ω (t₀ + s) - X ω t₀ = 0 :=
          le_antisymm (not_lt.1 hj) (sub_nonneg.2 (hX.monotone ω (by linarith)))
        have hstep := backlogM_add_le (hX.monotone ω) (hX.rightContinuous ω) t₀ hs
        rw [hinc0, zero_add, max_eq_left (sub_nonpos.2 (not_lt.1 hbig))] at hstep
        have hz : backlogM (X ω) (t₀ + s) = 0 :=
          le_antisymm hstep (backlogM_nonneg (hX.rightContinuous ω) _)
        change 0 < backlogM (postPath (X ω) (t₀ + s)) t₁
        rwa [← backlogM_eq_postPath_of_zero (hX.monotone ω) (hX.rightContinuous ω) htame ht hz]
  have h1 : P {ω | s < backlogM (X ω) t₀} = P {ω | s < backlogM (X ω) 0} :=
    (identDistrib_backlogM hX t₀ 0).measure_mem_eq measurableSet_Ioi
  have h2 : P ({ω | 0 < backlogM (X ω) t₀} ∩ {ω | 0 < backlogM (postPath (X ω) (t₀ + s)) t₁})
      ≤ P {ω | 0 < backlogM (X ω) 0} ^ 2 := by
    have hind := indepFun_past_future_increments hX (t₀ + s)
      (a₁ := fun q : {q : ℚ // 0 ≤ q} => t₀ - (q : ℚ)) (b₁ := fun _ => t₀)
      (a₂ := fun q : {q : ℚ // 0 ≤ q} => max (t₁ - (q : ℚ)) (t₀ + s)) (b₂ := fun _ => t₁)
      (fun q => ⟨by have hq : (0 : ℝ) ≤ (q : ℚ) := Rat.cast_nonneg.2 q.2; linarith, by linarith⟩)
      (fun q => ⟨le_max_right _ _, max_le
        (by have hq : (0 : ℝ) ≤ (q : ℚ) := Rat.cast_nonneg.2 q.2; linarith) ht⟩)
    let φ : ({q : ℚ // 0 ≤ q} → ℝ) → ℝ := fun g => ⨆ q : {q : ℚ // 0 ≤ q}, g q - (q : ℚ)
    have hmφ : Measurable φ :=
      Measurable.iSup fun q => (measurable_pi_apply q).sub measurable_const
    have hindB : IndepFun (fun ω => backlogM (X ω) t₀)
        (fun ω => backlogM (postPath (X ω) (t₀ + s)) t₁) P := by
      refine (hind.comp hmφ hmφ).congr (ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
      · exact (backlogM_eq_iSup (hX.rightContinuous ω) t₀).symm
      · dsimp only [Function.comp_apply, φ]
        rw [backlogM_eq_iSup (postPath_rightContinuous (hX.rightContinuous ω) (t₀ + s)) t₁]
        refine iSup_congr fun q => ?_
        dsimp only [postPath]; rw [max_eq_left ht]; ring
    rw [show {ω | 0 < backlogM (X ω) t₀} = (fun ω => backlogM (X ω) t₀) ⁻¹' Set.Ioi 0 from rfl,
      show {ω | 0 < backlogM (postPath (X ω) (t₀ + s)) t₁}
        = (fun ω => backlogM (postPath (X ω) (t₀ + s)) t₁) ⁻¹' Set.Ioi 0 from rfl,
      hindB.measure_inter_preimage_eq_mul _ _ measurableSet_Ioi measurableSet_Ioi,
      (identDistrib_backlogM hX t₀ 0).measure_mem_eq measurableSet_Ioi, sq]
    refine mul_le_mul' le_rfl ?_
    refine (measure_mono_ae ?_).trans
      ((identDistrib_backlogM hX t₁ 0).measure_mem_eq measurableSet_Ioi).le
    filter_upwards [htame_ae] with ω htame hlt
    exact lt_of_lt_of_le hlt (backlogM_postPath_le (hX.monotone ω) (hX.rightContinuous ω) htame ht)
  have h3 : P ({ω | 0 < backlogM (X ω) t₀} ∩ {ω | 0 < X ω (t₀ + s) - X ω t₀})
      ≤ P {ω | 0 < backlogM (X ω) 0} * ENNReal.ofReal (rate * s) := by
    have hind := indepFun_backlogM_later_increment hX (t := t₀) (u := t₀) le_rfl hs
    rw [show {ω | 0 < backlogM (X ω) t₀} = (fun ω => backlogM (X ω) t₀) ⁻¹' Set.Ioi 0 from rfl,
      show {ω | 0 < X ω (t₀ + s) - X ω t₀}
        = (fun ω => X ω (t₀ + s) - X ω t₀) ⁻¹' Set.Ioi 0 from rfl,
      hind.measure_inter_preimage_eq_mul _ _ measurableSet_Ioi measurableSet_Ioi,
      (identDistrib_backlogM hX t₀ 0).measure_mem_eq measurableSet_Ioi]
    refine mul_le_mul' le_rfl ((measure_increment_pos_le hX t₀ hs).trans
      (ENNReal.ofReal_le_ofReal ?_))
    linarith [Real.add_one_le_exp (-(rate * s))]
  refine (measure_mono_ae hcov).trans ?_
  calc P _ ≤ P {ω | s < backlogM (X ω) t₀}
          + P ({ω | 0 < backlogM (X ω) t₀} ∩ {ω | 0 < backlogM (postPath (X ω) (t₀ + s)) t₁})
          + P ({ω | 0 < backlogM (X ω) t₀} ∩ {ω | 0 < X ω (t₀ + s) - X ω t₀}) :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ _ := by rw [h1]; exact add_le_add (add_le_add le_rfl h2) h3

/-- **Elementary sharp 3-time backlog survival bound (`measure_three_backlogM_pos_elem_le`):**
for `t₀ + s₁ ≤ t₁` and `t₁ + s₂ ≤ t₂` (`s₁, s₂ ≥ 0`). -/
theorem measure_three_backlogM_pos_elem_le (hX : EpisodeProcess rate μ X P)
    (htame_ae : ∀ᵐ ω ∂P, Tame (X ω)) {t₀ t₁ t₂ s₁ s₂ : Time} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (ht₁ : t₀ + s₁ ≤ t₁) (ht₂ : t₁ + s₂ ≤ t₂) :
    P {ω | 0 < backlogM (X ω) t₀ ∧ 0 < backlogM (X ω) t₁ ∧ 0 < backlogM (X ω) t₂}
      ≤ P {ω | s₁ + s₂ < backlogM (X ω) 0}
        + P {ω | s₁ < backlogM (X ω) 0} * P {ω | 0 < backlogM (X ω) 0}
        + P {ω | s₁ < backlogM (X ω) 0} * ENNReal.ofReal (rate * s₂)
        + P {ω | 0 < backlogM (X ω) 0} * (P {ω | s₂ < backlogM (X ω) 0}
            + P {ω | 0 < backlogM (X ω) 0} ^ 2
            + P {ω | 0 < backlogM (X ω) 0} * ENNReal.ofReal (rate * s₂))
        + P {ω | 0 < backlogM (X ω) 0} * ENNReal.ofReal (rate * s₁) := by
  have _ := hX.prob
  have ht12 : t₀ + (s₁ + s₂) ≤ t₂ := by linarith
  have ht1_2 : t₀ + s₁ ≤ t₂ := by linarith
  have hcov : {ω | 0 < backlogM (X ω) t₀ ∧ 0 < backlogM (X ω) t₁ ∧ 0 < backlogM (X ω) t₂}
      ≤ᵐ[P] {ω | s₁ + s₂ < backlogM (X ω) t₀}
        ∪ ({ω | s₁ < backlogM (X ω) t₀}
            ∩ {ω | 0 < backlogM (postPath (X ω) (t₀ + (s₁ + s₂))) t₂})
        ∪ ({ω | s₁ < backlogM (X ω) t₀}
            ∩ {ω | 0 < X ω (t₀ + (s₁ + s₂)) - X ω (t₀ + s₁)})
        ∪ ({ω | 0 < backlogM (X ω) t₀}
            ∩ {ω | 0 < backlogM (postPath (X ω) (t₀ + s₁)) t₁
                ∧ 0 < backlogM (postPath (X ω) (t₀ + s₁)) t₂})
        ∪ ({ω | 0 < backlogM (X ω) t₀} ∩ {ω | 0 < X ω (t₀ + s₁) - X ω t₀}) := by
    filter_upwards [htame_ae] with ω htame ⟨h0, h1, h2⟩
    by_cases hj1 : 0 < X ω (t₀ + s₁) - X ω t₀
    · exact Or.inr ⟨h0, hj1⟩
    · have hinc1 : X ω (t₀ + s₁) - X ω t₀ = 0 :=
        le_antisymm (not_lt.1 hj1) (sub_nonneg.2 (hX.monotone ω (by linarith)))
      by_cases hb1 : s₁ < backlogM (X ω) t₀
      · by_cases hj2 : 0 < X ω (t₀ + (s₁ + s₂)) - X ω (t₀ + s₁)
        · exact Or.inl (Or.inl (Or.inr ⟨hb1, hj2⟩))
        · have hinc2 : X ω (t₀ + (s₁ + s₂)) - X ω (t₀ + s₁) = 0 :=
            le_antisymm (not_lt.1 hj2) (sub_nonneg.2 (hX.monotone ω (by linarith)))
          by_cases hb12 : s₁ + s₂ < backlogM (X ω) t₀
          · exact Or.inl (Or.inl (Or.inl (Or.inl hb12)))
          · refine Or.inl (Or.inl (Or.inl (Or.inr ⟨hb1, ?_⟩)))
            have hinc12 : X ω (t₀ + (s₁ + s₂)) - X ω t₀ = 0 := by linarith
            have hstep := backlogM_add_le (hX.monotone ω) (hX.rightContinuous ω) t₀
              (add_nonneg hs₁ hs₂)
            rw [hinc12, zero_add, max_eq_left (sub_nonpos.2 (not_lt.1 hb12))] at hstep
            have hz : backlogM (X ω) (t₀ + (s₁ + s₂)) = 0 :=
              le_antisymm hstep (backlogM_nonneg (hX.rightContinuous ω) _)
            change 0 < backlogM (postPath (X ω) (t₀ + (s₁ + s₂))) t₂
            rwa [← backlogM_eq_postPath_of_zero (hX.monotone ω) (hX.rightContinuous ω) htame
              ht12 hz]
      · refine Or.inl (Or.inr ⟨h0, ?_, ?_⟩)
        · have hstep := backlogM_add_le (hX.monotone ω) (hX.rightContinuous ω) t₀ hs₁
          rw [hinc1, zero_add, max_eq_left (sub_nonpos.2 (not_lt.1 hb1))] at hstep
          have hz : backlogM (X ω) (t₀ + s₁) = 0 :=
            le_antisymm hstep (backlogM_nonneg (hX.rightContinuous ω) _)
          change 0 < backlogM (postPath (X ω) (t₀ + s₁)) t₁
          rwa [← backlogM_eq_postPath_of_zero (hX.monotone ω) (hX.rightContinuous ω) htame ht₁ hz]
        · have hstep := backlogM_add_le (hX.monotone ω) (hX.rightContinuous ω) t₀ hs₁
          rw [hinc1, zero_add, max_eq_left (sub_nonpos.2 (not_lt.1 hb1))] at hstep
          have hz : backlogM (X ω) (t₀ + s₁) = 0 :=
            le_antisymm hstep (backlogM_nonneg (hX.rightContinuous ω) _)
          change 0 < backlogM (postPath (X ω) (t₀ + s₁)) t₂
          rwa [← backlogM_eq_postPath_of_zero (hX.monotone ω) (hX.rightContinuous ω) htame
            ht1_2 hz]
  have hp1 : P {ω | s₁ + s₂ < backlogM (X ω) t₀} = P {ω | s₁ + s₂ < backlogM (X ω) 0} :=
    (identDistrib_backlogM hX t₀ 0).measure_mem_eq measurableSet_Ioi
  have hp2 : P ({ω | s₁ < backlogM (X ω) t₀}
        ∩ {ω | 0 < backlogM (postPath (X ω) (t₀ + (s₁ + s₂))) t₂})
      ≤ P {ω | s₁ < backlogM (X ω) 0} * P {ω | 0 < backlogM (X ω) 0} := by
    have hind := indepFun_past_future_increments hX (t₀ + (s₁ + s₂))
      (a₁ := fun q : {q : ℚ // 0 ≤ q} => t₀ - (q : ℚ)) (b₁ := fun _ => t₀)
      (a₂ := fun q : {q : ℚ // 0 ≤ q} => max (t₂ - (q : ℚ)) (t₀ + (s₁ + s₂))) (b₂ := fun _ => t₂)
      (fun q => ⟨by have hq : (0 : ℝ) ≤ (q : ℚ) := Rat.cast_nonneg.2 q.2; linarith, by linarith⟩)
      (fun q => ⟨le_max_right _ _, max_le
        (by have hq : (0 : ℝ) ≤ (q : ℚ) := Rat.cast_nonneg.2 q.2; linarith) ht12⟩)
    let φ : ({q : ℚ // 0 ≤ q} → ℝ) → ℝ := fun g => ⨆ q : {q : ℚ // 0 ≤ q}, g q - (q : ℚ)
    have hmφ : Measurable φ :=
      Measurable.iSup fun q => (measurable_pi_apply q).sub measurable_const
    have hindB : IndepFun (fun ω => backlogM (X ω) t₀)
        (fun ω => backlogM (postPath (X ω) (t₀ + (s₁ + s₂))) t₂) P := by
      refine (hind.comp hmφ hmφ).congr (ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
      · exact (backlogM_eq_iSup (hX.rightContinuous ω) t₀).symm
      · dsimp only [Function.comp_apply, φ]
        rw [backlogM_eq_iSup (postPath_rightContinuous (hX.rightContinuous ω) (t₀ + (s₁ + s₂))) t₂]
        refine iSup_congr fun q => ?_
        dsimp only [postPath]; rw [max_eq_left ht12]; ring
    rw [show {ω | s₁ < backlogM (X ω) t₀} = (fun ω => backlogM (X ω) t₀) ⁻¹' Set.Ioi s₁ from rfl,
      show {ω | 0 < backlogM (postPath (X ω) (t₀ + (s₁ + s₂))) t₂}
        = (fun ω => backlogM (postPath (X ω) (t₀ + (s₁ + s₂))) t₂) ⁻¹' Set.Ioi 0 from rfl,
      hindB.measure_inter_preimage_eq_mul _ _ measurableSet_Ioi measurableSet_Ioi,
      (identDistrib_backlogM hX t₀ 0).measure_mem_eq measurableSet_Ioi]
    refine mul_le_mul' le_rfl ((measure_mono_ae ?_).trans
      ((identDistrib_backlogM hX t₂ 0).measure_mem_eq measurableSet_Ioi).le)
    filter_upwards [htame_ae] with ω htame hlt
    exact lt_of_lt_of_le hlt
      (backlogM_postPath_le (hX.monotone ω) (hX.rightContinuous ω) htame ht12)
  have hp3 : P ({ω | s₁ < backlogM (X ω) t₀}
        ∩ {ω | 0 < X ω (t₀ + (s₁ + s₂)) - X ω (t₀ + s₁)})
      ≤ P {ω | s₁ < backlogM (X ω) 0} * ENNReal.ofReal (rate * s₂) := by
    have hind := indepFun_backlogM_later_increment hX (t := t₀) (u := t₀ + s₁) (by linarith) hs₂
    have heq : t₀ + (s₁ + s₂) = t₀ + s₁ + s₂ := by ring
    rw [heq,
      show {ω | s₁ < backlogM (X ω) t₀} = (fun ω => backlogM (X ω) t₀) ⁻¹' Set.Ioi s₁ from rfl,
      show {ω | 0 < X ω (t₀ + s₁ + s₂) - X ω (t₀ + s₁)}
        = (fun ω => X ω (t₀ + s₁ + s₂) - X ω (t₀ + s₁)) ⁻¹' Set.Ioi 0 from rfl,
      hind.measure_inter_preimage_eq_mul _ _ measurableSet_Ioi measurableSet_Ioi,
      (identDistrib_backlogM hX t₀ 0).measure_mem_eq measurableSet_Ioi]
    refine mul_le_mul' le_rfl ((measure_increment_pos_le hX (t₀ + s₁) hs₂).trans
      (ENNReal.ofReal_le_ofReal ?_))
    linarith [Real.add_one_le_exp (-(rate * s₂))]
  have hp4 : P ({ω | 0 < backlogM (X ω) t₀}
        ∩ {ω | 0 < backlogM (postPath (X ω) (t₀ + s₁)) t₁
            ∧ 0 < backlogM (postPath (X ω) (t₀ + s₁)) t₂})
      ≤ P {ω | 0 < backlogM (X ω) 0} * (P {ω | s₂ < backlogM (X ω) 0}
          + P {ω | 0 < backlogM (X ω) 0} ^ 2
          + P {ω | 0 < backlogM (X ω) 0} * ENNReal.ofReal (rate * s₂)) := by
    have hind := indepFun_past_future_increments hX (t₀ + s₁)
      (a₁ := fun q : {q : ℚ // 0 ≤ q} => t₀ - (q : ℚ)) (b₁ := fun _ => t₀)
      (a₂ := fun p : Fin 2 × {q : ℚ // 0 ≤ q} =>
        max ((![t₁, t₂] p.1) - (p.2 : ℚ)) (t₀ + s₁))
      (b₂ := fun p : Fin 2 × {q : ℚ // 0 ≤ q} => ![t₁, t₂] p.1)
      (fun q => ⟨by have hq : (0 : ℝ) ≤ (q : ℚ) := Rat.cast_nonneg.2 q.2; linarith, by linarith⟩)
      (fun p => ⟨le_max_right _ _, max_le
        (by have hp : (0 : ℝ) ≤ (p.2 : ℚ) := Rat.cast_nonneg.2 p.2.2; linarith)
        (by
          rcases p with ⟨i, q⟩
          fin_cases i <;> dsimp <;> linarith)⟩)
    let φ₁ : ({q : ℚ // 0 ≤ q} → ℝ) → ℝ := fun g => ⨆ q : {q : ℚ // 0 ≤ q}, g q - (q : ℚ)
    let φ₂ : (Fin 2 × {q : ℚ // 0 ≤ q} → ℝ) → ℝ × ℝ := fun g =>
      (⨆ q : {q : ℚ // 0 ≤ q}, g (0, q) - (q : ℚ),
       ⨆ q : {q : ℚ // 0 ≤ q}, g (1, q) - (q : ℚ))
    have hmφ₁ : Measurable φ₁ :=
      Measurable.iSup fun q => (measurable_pi_apply q).sub measurable_const
    have hmφ₂ : Measurable φ₂ :=
      (Measurable.iSup fun q => (measurable_pi_apply (0, q)).sub measurable_const).prodMk
        (Measurable.iSup fun q => (measurable_pi_apply (1, q)).sub measurable_const)
    have hindB : IndepFun (fun ω => backlogM (X ω) t₀)
        (fun ω => (backlogM (postPath (X ω) (t₀ + s₁)) t₁,
          backlogM (postPath (X ω) (t₀ + s₁)) t₂)) P := by
      refine (hind.comp hmφ₁ hmφ₂).congr (ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
      · exact (backlogM_eq_iSup (hX.rightContinuous ω) t₀).symm
      · refine Prod.ext ?_ ?_
        · dsimp only [Function.comp_apply, φ₂]
          rw [backlogM_eq_iSup (postPath_rightContinuous (hX.rightContinuous ω) (t₀ + s₁)) t₁]
          refine iSup_congr fun q => ?_; dsimp only [postPath]
          simp only [Matrix.cons_val_zero, max_eq_left ht₁]; ring
        · dsimp only [Function.comp_apply, φ₂]
          rw [backlogM_eq_iSup (postPath_rightContinuous (hX.rightContinuous ω) (t₀ + s₁)) t₂]
          refine iSup_congr fun q => ?_; dsimp only [postPath]
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero, max_eq_left ht1_2]; ring
    have hS2 : MeasurableSet (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
      measurableSet_Ioi.prod measurableSet_Ioi
    rw [show {ω | 0 < backlogM (X ω) t₀} = (fun ω => backlogM (X ω) t₀) ⁻¹' Set.Ioi 0 from rfl,
      show {ω | 0 < backlogM (postPath (X ω) (t₀ + s₁)) t₁
          ∧ 0 < backlogM (postPath (X ω) (t₀ + s₁)) t₂}
        = (fun ω => (backlogM (postPath (X ω) (t₀ + s₁)) t₁,
            backlogM (postPath (X ω) (t₀ + s₁)) t₂)) ⁻¹' (Set.Ioi 0 ×ˢ Set.Ioi 0) from rfl,
      hindB.measure_inter_preimage_eq_mul _ _ measurableSet_Ioi hS2,
      (identDistrib_backlogM hX t₀ 0).measure_mem_eq measurableSet_Ioi]
    refine mul_le_mul' le_rfl ((measure_mono_ae ?_).trans
      (measure_two_backlogM_pos_elem_le hX htame_ae hs₂ ht₂))
    filter_upwards [htame_ae] with ω htame ⟨ha, hb⟩
    exact ⟨lt_of_lt_of_le ha (backlogM_postPath_le (hX.monotone ω)
        (hX.rightContinuous ω) htame ht₁),
      lt_of_lt_of_le hb (backlogM_postPath_le (hX.monotone ω)
        (hX.rightContinuous ω) htame ht1_2)⟩
  have hp5 : P ({ω | 0 < backlogM (X ω) t₀} ∩ {ω | 0 < X ω (t₀ + s₁) - X ω t₀})
      ≤ P {ω | 0 < backlogM (X ω) 0} * ENNReal.ofReal (rate * s₁) := by
    have hind := indepFun_backlogM_later_increment hX (t := t₀) (u := t₀) le_rfl hs₁
    rw [show {ω | 0 < backlogM (X ω) t₀} = (fun ω => backlogM (X ω) t₀) ⁻¹' Set.Ioi 0 from rfl,
      show {ω | 0 < X ω (t₀ + s₁) - X ω t₀}
        = (fun ω => X ω (t₀ + s₁) - X ω t₀) ⁻¹' Set.Ioi 0 from rfl,
      hind.measure_inter_preimage_eq_mul _ _ measurableSet_Ioi measurableSet_Ioi,
      (identDistrib_backlogM hX t₀ 0).measure_mem_eq measurableSet_Ioi]
    refine mul_le_mul' le_rfl ((measure_increment_pos_le hX t₀ hs₁).trans
      (ENNReal.ofReal_le_ofReal ?_))
    linarith [Real.add_one_le_exp (-(rate * s₁))]
  refine (measure_mono_ae hcov).trans ?_
  calc P _ ≤ P {ω | s₁ + s₂ < backlogM (X ω) t₀}
          + P ({ω | s₁ < backlogM (X ω) t₀}
              ∩ {ω | 0 < backlogM (postPath (X ω) (t₀ + (s₁ + s₂))) t₂})
          + P ({ω | s₁ < backlogM (X ω) t₀}
              ∩ {ω | 0 < X ω (t₀ + (s₁ + s₂)) - X ω (t₀ + s₁)})
          + P ({ω | 0 < backlogM (X ω) t₀}
              ∩ {ω | 0 < backlogM (postPath (X ω) (t₀ + s₁)) t₁
                  ∧ 0 < backlogM (postPath (X ω) (t₀ + s₁)) t₂})
          + P ({ω | 0 < backlogM (X ω) t₀} ∩ {ω | 0 < X ω (t₀ + s₁) - X ω t₀}) := by
        refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        exact measure_union_le _ _
    _ ≤ _ := by
        rw [hp1]
        exact add_le_add (add_le_add (add_le_add (add_le_add le_rfl hp2) hp3) hp4) hp5

/-- Closed-form elementary 2-time outage survival bound for `TwoPhaseEpisodes`. -/
def epTwiceElem (e : TwoPhaseEpisodes) (E : ℝ → ℝ) (s : ℝ) : ℝ :=
  min e.load (e.longer E s + e.load ^ 2 + e.load * (e.rate * s))

/-- Closed-form elementary 3-time outage survival bound for `TwoPhaseEpisodes`. -/
def epThreeElem (e : TwoPhaseEpisodes) (E : ℝ → ℝ) (s₁ s₂ : ℝ) : ℝ :=
  min (epTwiceElem e E (s₁ + s₂))
    (e.longer E (s₁ + s₂)
      + e.longer E s₁ * e.load
      + e.longer E s₁ * (e.rate * s₂)
      + e.load * (e.longer E s₂ + e.load ^ 2 + e.load * (e.rate * s₂))
      + e.load * (e.rate * s₁))

theorem epTwiceElem_nonneg {e : TwoPhaseEpisodes} (hv : e.Valid) {E : ℝ → ℝ}
    (hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ epTwiceElem e E s := by
  have h1 := hv.load_nonneg
  have h2 := hv.longer_nonneg hE hs
  have h3 := hv.rate_nonneg
  exact le_min h1 (by positivity)

theorem epThreeElem_nonneg {e : TwoPhaseEpisodes} (hv : e.Valid) {E : ℝ → ℝ}
    (hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) :
    0 ≤ epThreeElem e E s₁ s₂ := by
  have h1 := hv.load_nonneg
  have h2 := hv.longer_nonneg hE (add_nonneg hs₁ hs₂)
  have h3 := hv.longer_nonneg hE hs₁
  have h4 := hv.longer_nonneg hE hs₂
  have h5 := epTwiceElem_nonneg hv hE (add_nonneg hs₁ hs₂)
  have h6 := hv.rate_nonneg
  exact le_min h5 (by positivity)

/-- `TwoPhaseEpisodes` specialization of `measure_two_backlogM_pos_elem_le`. -/
theorem measure_epTwo_elem_le {e : TwoPhaseEpisodes} (hv : e.Valid) {E : ℝ → ℝ}
    (hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z) (hX : EpisodeProcess e.rate e.law X P)
    {t₀ t₁ s : Time} (hs : 0 ≤ s) (ht : t₀ + s ≤ t₁) :
    P {ω | 0 < backlogM (X ω) t₀ ∧ 0 < backlogM (X ω) t₁}
      ≤ ENNReal.ofReal (epTwiceElem e E s) := by
  rw [epTwiceElem, ENNReal.ofReal_min]
  have hsub0 : {ω | 0 < backlogM (X ω) t₀ ∧ 0 < backlogM (X ω) t₁}
      ⊆ {ω | 0 < backlogM (X ω) t₀} := fun _ h => h.1
  refine le_min ((measure_mono hsub0).trans (hv.measure_pos_le hX t₀)) ?_
  have h1 := hv.load_nonneg
  have h2 := hv.longer_nonneg hE hs
  have h3 := hv.rate_nonneg
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add h2 (sq_nonneg _), ENNReal.ofReal_pow h1, ENNReal.ofReal_mul h1]
  refine (measure_two_backlogM_pos_elem_le hX
      (ae_tame_of_subExp hX hv.subExp hv.stable) hs ht).trans ?_
  exact add_le_add (add_le_add (hv.measure_gt_le hE hX 0 hs)
    (pow_le_pow_left' (hv.measure_pos_le hX 0) 2))
    (mul_le_mul' (hv.measure_pos_le hX 0) le_rfl)

/-- `TwoPhaseEpisodes` specialization of `measure_three_backlogM_pos_elem_le`. -/
theorem measure_epThree_elem_le {e : TwoPhaseEpisodes} (hv : e.Valid) {E : ℝ → ℝ}
    (hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z) (hX : EpisodeProcess e.rate e.law X P)
    {t₀ t₁ t₂ s₁ s₂ : Time} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (ht₁ : t₀ + s₁ ≤ t₁)
    (ht₂ : t₁ + s₂ ≤ t₂) :
    P {ω | 0 < backlogM (X ω) t₀ ∧ 0 < backlogM (X ω) t₁ ∧ 0 < backlogM (X ω) t₂}
      ≤ ENNReal.ofReal (epThreeElem e E s₁ s₂) := by
  rw [epThreeElem, ENNReal.ofReal_min]
  have hsub02 : {ω | 0 < backlogM (X ω) t₀ ∧ 0 < backlogM (X ω) t₁ ∧ 0 < backlogM (X ω) t₂}
      ⊆ {ω | 0 < backlogM (X ω) t₀ ∧ 0 < backlogM (X ω) t₂} := fun _ h => ⟨h.1, h.2.2⟩
  refine le_min ((measure_mono hsub02).trans
    (measure_epTwo_elem_le hv hE hX (add_nonneg hs₁ hs₂) (by linarith))) ?_
  have h1 := hv.load_nonneg
  have h2 := hv.longer_nonneg hE (add_nonneg hs₁ hs₂)
  have h3 := hv.longer_nonneg hE hs₁
  have h4 := hv.longer_nonneg hE hs₂
  have h5 := hv.rate_nonneg
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add h2 (by positivity),
    ENNReal.ofReal_mul h3, ENNReal.ofReal_mul h3, ENNReal.ofReal_mul h1, ENNReal.ofReal_mul h1,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add h4 (sq_nonneg _),
    ENNReal.ofReal_pow h1, ENNReal.ofReal_mul h1]
  refine (measure_three_backlogM_pos_elem_le hX
      (ae_tame_of_subExp hX hv.subExp hv.stable) hs₁ hs₂ ht₁ ht₂).trans ?_
  have hp0 := hv.measure_pos_le hX 0
  have hgt12 := hv.measure_gt_le hE hX 0 (add_nonneg hs₁ hs₂)
  have hgt1 := hv.measure_gt_le hE hX 0 hs₁
  have hgt2 := hv.measure_gt_le hE hX 0 hs₂
  exact add_le_add (add_le_add (add_le_add (add_le_add hgt12 (mul_le_mul' hgt1 hp0))
    (mul_le_mul' hgt1 le_rfl))
    (mul_le_mul' hp0 (add_le_add (add_le_add hgt2 (pow_le_pow_left' hp0 2))
      (mul_le_mul' hp0 le_rfl))))
    (mul_le_mul' hp0 le_rfl)

/-- Random-time Tonelli lift of `measure_epTwo_elem_le` for any `tM` independent of `X`. -/
theorem measure_epTwo_elem_at_le {e : TwoPhaseEpisodes} (hv : e.Valid) {E : ℝ → ℝ}
    (hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z) (hX : EpisodeProcess e.rate e.law X P)
    (hXm : AEMeasurable X P) {tM : Ω → Time} (htM : AEMeasurable tM P)
    (hind : IndepFun tM X P) {d₁ d₂ : ℝ} (hd : d₁ ≤ d₂) :
    P {ω | 0 < backlogM (X ω) (tM ω + d₁) ∧ 0 < backlogM (X ω) (tM ω + d₂)}
      ≤ ENNReal.ofReal (epTwiceElem e E (d₂ - d₁)) := by
  have _ := hX.prob
  have hm1 : Measurable fun q : Time × (Time → ℝ) => backlogM q.2 (q.1 + d₁) :=
    measurable_backlogM_comp measurable_snd (measurable_fst.add_const d₁)
  have hm2 : Measurable fun q : Time × (Time → ℝ) => backlogM q.2 (q.1 + d₂) :=
    measurable_backlogM_comp measurable_snd (measurable_fst.add_const d₂)
  have hSm : MeasurableSet {q : Time × (Time → ℝ) |
      0 < backlogM q.2 (q.1 + d₁) ∧ 0 < backlogM q.2 (q.1 + d₂)} :=
    (measurableSet_Ioi (a := (0 : ℝ)).preimage hm1).inter
      (measurableSet_Ioi (a := (0 : ℝ)).preimage hm2)
  refine measure_mem_le_of_indepFun htM hXm hind hSm fun t => ?_
  exact measure_epTwo_elem_le hv hE hX (t₀ := t + d₁) (t₁ := t + d₂) (s := d₂ - d₁)
    (sub_nonneg.2 hd) (by linarith)

/-- Random-time Tonelli lift of `measure_epThree_elem_le` for any `tM` independent of `X`. -/
theorem measure_epThree_elem_at_le {e : TwoPhaseEpisodes} (hv : e.Valid) {E : ℝ → ℝ}
    (hE : ∀ z, 0 ≤ z → Real.exp (-z) ≤ E z) (hX : EpisodeProcess e.rate e.law X P)
    (hXm : AEMeasurable X P) {tM : Ω → Time} (htM : AEMeasurable tM P)
    (hind : IndepFun tM X P) {d₁ d₂ d₃ : ℝ} (hd₁ : d₁ ≤ d₂) (hd₂ : d₂ ≤ d₃) :
    P {ω | 0 < backlogM (X ω) (tM ω + d₁) ∧ 0 < backlogM (X ω) (tM ω + d₂)
        ∧ 0 < backlogM (X ω) (tM ω + d₃)}
      ≤ ENNReal.ofReal (epThreeElem e E (d₂ - d₁) (d₃ - d₂)) := by
  have _ := hX.prob
  have hm1 : Measurable fun q : Time × (Time → ℝ) => backlogM q.2 (q.1 + d₁) :=
    measurable_backlogM_comp measurable_snd (measurable_fst.add_const d₁)
  have hm2 : Measurable fun q : Time × (Time → ℝ) => backlogM q.2 (q.1 + d₂) :=
    measurable_backlogM_comp measurable_snd (measurable_fst.add_const d₂)
  have hm3 : Measurable fun q : Time × (Time → ℝ) => backlogM q.2 (q.1 + d₃) :=
    measurable_backlogM_comp measurable_snd (measurable_fst.add_const d₃)
  have hSm : MeasurableSet {q : Time × (Time → ℝ) |
      0 < backlogM q.2 (q.1 + d₁) ∧ 0 < backlogM q.2 (q.1 + d₂) ∧ 0 < backlogM q.2 (q.1 + d₃)} :=
    (measurableSet_Ioi (a := (0 : ℝ)).preimage hm1).inter
      ((measurableSet_Ioi (a := (0 : ℝ)).preimage hm2).inter
        (measurableSet_Ioi (a := (0 : ℝ)).preimage hm3))
  refine measure_mem_le_of_indepFun htM hXm hind hSm fun t => ?_
  exact measure_epThree_elem_le hv hE hX (t₀ := t + d₁) (t₁ := t + d₂) (t₂ := t + d₃)
    (s₁ := d₂ - d₁) (s₂ := d₃ - d₂) (sub_nonneg.2 hd₁) (sub_nonneg.2 hd₂)
    (by linarith) (by linarith)

end ElementarySurvival

end BacklogElem

/-! ## Section 2 — Cache `capRead` Freshness & Automatic Zero-Outage Retransmission -/

section CacheAndPostOutage

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- Every entry `e ∈ st.cache` created by a handover of block `b` carries `e.2.2.1 = capRead`
matching `CaptureOrigin m w p.devWin e_cap b`. -/
theorem cache_capRead_of_captureOrigin {m : Told H R} {f : Member m} {d : Draw H R}
    {w : World H R} (hB : Builds m f d w) (p : ProtocolParams ℝ) (la : ℕ+) {b : ℕ} {e_cap : ℝ}
    (horig : CaptureOrigin m w p.devWin e_cap b) (n : ℕ) :
    ∀ e ∈ (hostAt (ToldConfig.ofTold m) p w la n m.sender).cache, e.1 = b →
      |e.2.2.1 - (w.clock m.sender).read (w.source.capture (w.source.first b))| ≤ e_cap := by
  let cfg := ToldConfig.ofTold m
  have hcb_eq : cfg.capBlock = m.devBlockSize none :=
    Nat.max_eq_right (m.devBlockSize_pos none)
  have hsd_eq : cfg.sender = m.sender := rfl
  change ∀ e ∈ (hostAt cfg p w la n cfg.sender).cache, e.1 = b →
    |e.2.2.1 - (w.clock m.sender).read (w.source.capture (w.source.first b))| ≤ e_cap
  have hs : w.sender = cfg.sender := hB.sender_eq
  have hfirst : ∀ k, w.source.first k = k * cfg.capBlock := fun k => by
    rw [hcb_eq]; exact hB.toDevices.capture_first k
  induction n with
  | zero => intro e he; exact absurd he List.not_mem_nil
  | succ n ih =>
    obtain ⟨h, obs, st', hv, -, -, -, -, hv', -, -, -, -, hhand, hnext, -⟩ :=
      coded_step (adaptiveCodedSolution cfg p) w la n
    have hviews : ((adaptiveCodedSolution cfg p).states w la (n + 1)).views
        = Function.update ((adaptiveCodedSolution cfg p).states w la n).views h
          (((adaptiveCodedSolution cfg p).states w la n).views h
            ++ [⟨(w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la n), obs⟩]) := by
      rw [hv', handle_views_eq, hv]
    by_cases hh : h = cfg.sender
    · subst hh
      have hat : HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender obs := by
        unfold HandlesAt; rw [hviews, Function.update_self]
      rw [hostAt_succ cfg p w la hat]
      rcases hnext with ⟨b', hb', hb1, hb0⟩ | ⟨-, hobs⟩
      · obtain ⟨-, rfl, -⟩ := hhand b' hb'
        set st := hostAt cfg p w la n cfg.sender with hst_def
        set now := (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
        set frames := (w.source.brings b').map fun k => (k, w.target k)
        set rep := w.source.reported b'
        set f0 := (frames.head?.map Prod.fst).getD (st.capCount * cfg.capBlock)
        intro e he heb
        have hstep_mem : e ∈ st.cache ∨ (e.1 = st.capCount ∧ frames ≠ []
            ∧ e.2.2.1 = ((deviceOrigin? p.devWin
                  (gateTol cfg.rateBound p.devWin cfg.blockDur) cfg.blockDur
                  (pushBounded (2 * p.devWin)
                    (st.capCount, now,
                      rep - ((f0 : ℝ) - ((st.capCount * cfg.capBlock : ℕ) : ℝ)) / cfg.rate)
                    st.capRing)).or
                st.lastCapOrigin).getD 0
              + (f0 : ℝ) / cfg.rate) := by
          set st0 := if st.ticking then st else { st with epochStart := now }
          have hst0_c : st0.cache = st.cache := by dsimp only [st0]; split_ifs <;> rfl
          have hst0_cc : st0.capCount = st.capCount := by dsimp only [st0]; split_ifs <;> rfl
          have hst0_r : st0.capRing = st.capRing := by dsimp only [st0]; split_ifs <;> rfl
          have hst0_o : st0.lastCapOrigin = st.lastCapOrigin := by
            dsimp only [st0]; split_ifs <;> rfl
          have he' : e ∈ (if frames.isEmpty then st0.cache
              else pushBounded p.cacheCap
                (st0.capCount,
                  (frames.head?.map Prod.fst).getD (st0.capCount * cfg.capBlock),
                  ((deviceOrigin? p.devWin (gateTol cfg.rateBound p.devWin cfg.blockDur)
                    cfg.blockDur (pushBounded (2 * p.devWin)
                      (st0.capCount, now,
                        rep - ((((frames.head?.map Prod.fst).getD
                            (st0.capCount * cfg.capBlock) : ℕ) : ℝ)
                          - ((st0.capCount * cfg.capBlock : ℕ) : ℝ)) / cfg.rate) st0.capRing)).or
                    st0.lastCapOrigin).getD 0
                  + (((frames.head?.map Prod.fst).getD
                      (st0.capCount * cfg.capBlock) : ℕ) : ℝ) / cfg.rate,
                  (frames.head?.map Prod.snd).getD cfg.targetLatency) st0.cache) := by
            simpa [stepHost, handlerOutcome, stepHanded, toObs, st0] using he
          cases hf : frames with
          | nil =>
            rw [hf] at he'; simp only [List.isEmpty_nil, ↓reduceIte] at he'
            exact Or.inl (hst0_c ▸ he')
          | cons y ys =>
            rw [hf] at he'; simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at he'
            rcases List.mem_append.1 (List.mem_of_mem_drop he') with h1 | h1
            · exact Or.inl (hst0_c ▸ h1)
            · rw [List.mem_singleton.1 h1, hst0_cc, hst0_r, hst0_o]
              exact Or.inr ⟨rfl, List.cons_ne_nil _ _, by simp [f0, hf]⟩
        rcases hstep_mem with hold | ⟨he1, hne, he2⟩
        · exact ih e hold heb
        · have hb'eq : b' = b := by
            have hsc := (hostAt_sender cfg p w la hs n).1
            rw [← hst_def] at hsc
            omega
          subst b'
          have hring : (hostAt cfg p w la (n + 1) cfg.sender).capRing
              = deviceRing (2 * p.devWin)
                  (fun k => (w.clock m.sender).read (w.source.handed k))
                  w.source.reported b := by
            have h1 := (algo_capRing (p := p) (lookahead := la) hB.toDevices (n + 1) hb1).2
            rw [hs, hb'eq] at h1
            exact h1
          have hring_step : pushBounded (2 * p.devWin)
                (st.capCount, now,
                  rep - ((f0 : ℝ) - ((st.capCount * cfg.capBlock : ℕ) : ℝ)) / cfg.rate)
                st.capRing
              = (hostAt cfg p w la (n + 1) cfg.sender).capRing := by
            rw [hostAt_succ cfg p w la hat]
            dsimp only [st, now, frames, rep, f0, stepHost, handlerOutcome, stepHanded, toObs]
            split_ifs <;> rfl
          obtain ⟨o, ho_eq, ho_err⟩ := horig
          rw [hring_step, hring, ho_eq] at he2
          simp only [Option.or, Option.getD_some] at he2
          have hfirst_eq : f0 = w.source.first b := by
            have hbr_ne : w.source.brings b ≠ [] := fun h0 =>
              hne (by simp [frames, hb'eq, h0])
            have hkept : w.source.kept b = true := kept_of_brings_ne_nil hbr_ne
            have hbr_eq : w.source.brings b = w.source.block b := by
              simp [CaptureDevice.brings, hkept]
            have hpos : 0 < cfg.capBlock := by rw [hcb_eq]; exact m.devBlockSize_pos none
            have hlen : 0 < (w.source.block b).length := by
              rw [CaptureDevice.block, List.length_range', hfirst, hfirst, Nat.succ_mul]; omega
            cases hbl : w.source.block b with
            | nil => rw [hbl] at hlen; simp at hlen
            | cons x xs =>
              have hx : x = w.source.first b := by
                have hget : (w.source.block b)[0] = w.source.first b := by
                  simp [CaptureDevice.block]
                simpa [hbl] using hget
              simp [f0, frames, hb'eq, hbr_eq, hbl, hx]
          rw [he2, hfirst_eq]
          exact capRead_error_le hB.toDevices ho_err
      · have hkeep := stepHost_senderFields cfg p cfg.sender (hostAt cfg p w la n cfg.sender)
          ⟨(w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n), toObs obs⟩
          (fun fr rep hcon => by
            cases obs with
            | handed fr' rep' => exact hobs fr' rep' rfl
            | _ => exact absurd hcon nofun)
        rw [(Prod.mk.inj hkeep).2]
        exact ih
    · have hsame : hostAt cfg p w la (n + 1) cfg.sender = hostAt cfg p w la n cfg.sender := by
        unfold hostAt; rw [hviews, Function.update_of_ne (Ne.symm hh)]
      rw [hsame]
      exact ih

/-- Every missing block on a non-sender host `j` is at most `rxMax`. -/
theorem mem_missing_imp_rxMax_ge (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R)
    (la : ℕ+) {j : H} (hj : j ≠ cfg.sender) (n : ℕ) :
    ∀ b ∈ (hostAt cfg p w la n j).missing,
      ∃ M, (hostAt cfg p w la n j).rxMax = some M ∧ b ≤ M := by
  induction n with
  | zero => intro b hb; exact absurd hb List.not_mem_nil
  | succ n ih =>
    by_cases hat : ∃ obs, HandlesAt (adaptiveCodedSolution cfg p) w la n j obs
    · obtain ⟨obs, hat⟩ := hat
      rw [hostAt_succ cfg p w la hat]
      set st := hostAt cfg p w la n j
      set now := (w.clock j).read ((adaptiveCodedSolution cfg p).eventTime w la n)
      by_cases haud : ∃ origin seq first capRead tgt fresh info cs brought stamp,
          obs = .received origin (.audio seq first capRead tgt fresh info, cs) brought stamp
      · obtain ⟨origin, seq, first, capRead, tgt, fresh, info, cs, brought, stamp, rfl⟩ := haud
        obtain ⟨st1, hb1, -, hb2⟩ := stepHost_audio_blockFields cfg p hj st now origin seq first
          capRead tgt fresh info (brought.sort (· ≤ ·)) stamp
        obtain ⟨k1, k2⟩ := Prod.mk.inj hb1
        obtain ⟨-, k3⟩ := Prod.mk.inj k2
        obtain ⟨f1, f2⟩ := Prod.mk.inj hb2
        obtain ⟨-, f3⟩ := Prod.mk.inj f2
        obtain ⟨g1, -, g3, -⟩ := receiveAudio_fields cfg p j st1 now seq first capRead tgt
          (brought.sort (· ≤ ·))
        intro b hb
        simp only [toObs] at hb ⊢
        rw [f1, g1]
        rw [f3] at hb
        obtain ⟨hor, -, -⟩ := mem_receiveAudio_missing.1 hb
        refine ⟨topAfter cfg st1 seq (brought.sort (· ≤ ·)), rfl, ?_⟩
        rcases hor with hmiss | ⟨-, hle⟩
        · obtain ⟨M, hM, hbM⟩ := ih b (k3 ▸ hmiss)
          have h1 : st1.rxMax = some M := k1.trans hM
          have htop : M ≤ topAfter cfg st1 seq (brought.sort (· ≤ ·)) := by
            simp only [topAfter, h1, Option.getD_some]; exact le_max_right _ _
          exact hbM.trans htop
        · exact hle
      · have hkeep := stepHost_blockFields cfg p j st ⟨now, toObs obs⟩
          (Or.inr fun origin seq first capRead tgt fresh info brought stamp hobs => by
            cases obs with
            | received o ct fr stp =>
              obtain ⟨c, cs⟩ := ct
              simp only [toObs, Obs.received.injEq] at hobs
              exact haud ⟨o, seq, first, capRead, tgt, fresh, info, cs, fr, stp, by rw [hobs.2.1]⟩
            | _ => exact absurd hobs nofun)
        obtain ⟨h1, h2⟩ := Prod.mk.inj hkeep
        obtain ⟨-, h3⟩ := Prod.mk.inj h2
        rw [h1, h3]
        exact ih
    · rw [hostAt_succ_of_not cfg p w la n j hat]
      exact ih

/-- Every non-sender host in `adaptiveCodedSolution` emits only `.raw ∅` coded sends. -/
private theorem nonSender_sends_raw_empty (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (w : World H R) (la : ℕ+) {h : H} (hh : h ≠ cfg.sender) (n : ℕ)
    {s : H × Msg H R ℝ × CodedSend} (hs : s ∈ sendsAt (adaptiveCodedSolution cfg p) w la n h) :
    s.2.2 = .raw ∅ := by
  obtain ⟨obs, hat⟩ := handlesAt_of_sendsAt (List.ne_nil_of_mem hs)
  rw [sendsAt_adaptive cfg p w la hat] at hs
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hs
  have hcand := mem_handlerCands_of_mem_sends hc
  unfold handlerCands at hcand
  rw [ite_eq_right hh, List.map_nil, List.nil_append] at hcand
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hcand
  rfl

/-- If `cs.authorize H = .fec g i`, then `cs = .fec g i`. -/
private theorem codedSend_eq_fec_of_authorize {H_set : Finset ℕ} {cs : CodedSend} {g : FecGroup}
    {i : ℕ} (h : cs.authorize H_set = .fec g i) : cs = .fec g i := by
  cases cs with
  | raw F => simp [CodedSend.authorize] at h
  | fec g' i' =>
    by_cases hsub : g'.needs i' ⊆ H_set <;> simp [CodedSend.authorize, hsub] at h
    rw [h.1, h.2]

/-- Strengthened `inFlight_origin_step` preserving `s.2.2.authorize ... = msg.contents.2` (hence
`msg.contents.2 = .fec g i → s.2.2 = .fec g i`). -/
private theorem inFlight_origin_step_full {Msg : Type} (σ : CodedSolution H R Msg) (w : World H R)
    (la : ℕ+) (n : ℕ) :
    ∀ msg ∈ (σ.states w la n).inFlight,
      ∃ n' < n, ∃ l s,
        (sendsAt σ w la n' msg.origin)[l]? = some s
        ∧ s.1 = msg.destination
        ∧ s.2.1 = msg.contents.1
        ∧ (∀ g i, msg.contents.2 = .fec g i → s.2.2 = .fec g i)
        ∧ w.network.deliver msg.origin msg.destination (σ.eventTime w la n')
            (numberAt σ w la msg.origin msg.destination n' l) = some msg.arrival := by
  induction n with
  | zero => exact fun _ h => absurd h List.not_mem_nil
  | succ n ih =>
    obtain ⟨h, obs, st', hv, hsc, -, -, -, hv', -, -, -, hf, -, -, hsub, -⟩ :=
      coded_step σ w la n
    intro msg hmsg
    rw [hf] at hmsg
    have hviews : (σ.states w la (n + 1)).views = Function.update (σ.states w la n).views h
        ((σ.states w la n).views h ++ [⟨(w.clock h).read (σ.eventTime w la n), obs⟩]) := by
      rw [hv', handle_views_eq, hv]
    have hsends_eq : sendsAt σ w la n h
        = (σ h ((σ.states w la n).views h
            ++ [⟨(w.clock h).read (σ.eventTime w la n), obs⟩])).sends := by
      simp only [sendsAt, hviews, Function.update_self, List.length_append, List.length_singleton,
        Nat.add_eq_left, one_ne_zero, ↓reduceIte]
    have haux : ∀ (sends : List (H × Msg × CodedSend)) (st : CodedState H R Msg)
        (heldH : Finset ℕ),
        msg ∈ (st.sendAll w h (σ.eventTime w la n) heldH sends).inFlight →
        msg ∈ st.inFlight
          ∨ ∃ l s, sends[l]? = some s ∧ msg.origin = h ∧ s.1 = msg.destination
              ∧ s.2.1 = msg.contents.1
              ∧ (∀ g i, msg.contents.2 = .fec g i → s.2.2 = .fec g i)
              ∧ w.network.deliver h s.1 (σ.eventTime w la n)
                  (st.sentCount h s.1 + countTo sends l s.1) = some msg.arrival := by
      intro sends
      induction sends with
      | nil => intro _ _ hm; exact Or.inl hm
      | cons x xs ihs =>
        intro st heldH hm
        rcases ihs (st.send w h (σ.eventTime w la n) x.1 x.2.1 (x.2.2.authorize heldH)) heldH hm
          with h1 | ⟨l, s, hget, horig, hdst, hc1, hc2, hdel⟩
        · simp only [CodedState.send] at h1
          split at h1
          · rename_i a ha
            rcases List.mem_append.1 h1 with hold | hnew
            · exact Or.inl hold
            · rw [List.mem_singleton.1 hnew]
              right
              refine ⟨0, x, rfl, rfl, rfl, rfl, fun g i hg => codedSend_eq_fec_of_authorize hg, ?_⟩
              simp [countTo, ha]
          · exact Or.inl h1
        · right
          refine ⟨l + 1, s, by simpa using hget, horig, hdst, hc1, hc2, ?_⟩
          have hcnt : (st.send w h (σ.eventTime w la n) x.1 x.2.1
                (x.2.2.authorize heldH)).sentCount h s.1 + countTo xs l s.1
              = st.sentCount h s.1 + countTo (x :: xs) (l + 1) s.1 := by
            rw [countTo_eq_countP, countTo_eq_countP, List.take_succ_cons, List.countP_cons]
            by_cases hx : x.1 = s.1
            · simp only [CodedState.send, hx, Function.update_self, decide_true, ↓reduceIte]; omega
            · simp only [CodedState.send, Function.update_self,
                Function.update_of_ne (Ne.symm hx), hx, decide_false, Bool.false_eq_true,
                ↓reduceIte]; omega
          rwa [hcnt] at hdel
    have hobs_held : (st'.observe w h (σ.eventTime w la n) obs).held h
        = st'.held h ∪ obs.frames := by simp [CodedState.observe]
    have hmsg' : msg ∈ ((st'.observe w h (σ.eventTime w la n) obs).sendAll w h
        (σ.eventTime w la n) ((st'.observe w h (σ.eventTime w la n) obs).held h)
        (σ h (st'.views h ++ [⟨(w.clock h).read (σ.eventTime w la n), obs⟩])).sends).inFlight := by
      rw [hobs_held]; exact hmsg
    rcases haux _ (st'.observe w h (σ.eventTime w la n) obs) _ hmsg' with
      h1 | ⟨l, s, hget, horig, hdst, hc1, hc2, hdel⟩
    · obtain ⟨n', hn', rest⟩ := ih msg (hsub msg h1)
      exact ⟨n', hn'.trans (Nat.lt_succ_self n), rest⟩
    · refine ⟨n, Nat.lt_succ_self n, l, s, ?_, hdst, hc1, hc2, ?_⟩
      · rw [horig, hsends_eq]; rwa [hv] at hget
      · rw [horig, ← hdst]; unfold numberAt; rw [hsends_eq, ← hsc]
        simpa [hv, CodedState.observe] using hdel

/-- Every symbol `i' ∈ (states n).symbols j g` on `j ≠ cfg.sender` was delivered directly from
`cfg.sender` to `j` at steps `n_s < n_a < n`. -/
private theorem symbols_delivered_from_sender (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (w : World H R) (la : ℕ+) {j : H} (n : ℕ) :
    ∀ g i', i' ∈ ((adaptiveCodedSolution cfg p).states w la n).symbols j g →
      ∃ n_s n_a l s, n_s < n_a ∧ n_a < n
        ∧ (sendsAt (adaptiveCodedSolution cfg p) w la n_s cfg.sender)[l]? = some s
        ∧ s.1 = j ∧ s.2.2 = .fec g i'
        ∧ w.network.deliver cfg.sender j ((adaptiveCodedSolution cfg p).eventTime w la n_s)
            (numberAt (adaptiveCodedSolution cfg p) w la cfg.sender j n_s l)
            = some ((adaptiveCodedSolution cfg p).eventTime w la n_a) := by
  classical
  induction n with
  | zero => intro g i' hi; simp [CodedSolution.states, CodedState.start] at hi
  | succ n ih =>
    intro g i' hi
    obtain ⟨h, obs, st', hv, -, -, hsym', -, hv', -, -, hsym, -⟩ :=
      coded_step (adaptiveCodedSolution cfg p) w la n
    have hviews : ((adaptiveCodedSolution cfg p).states w la (n + 1)).views
        = Function.update ((adaptiveCodedSolution cfg p).states w la n).views h
          (((adaptiveCodedSolution cfg p).states w la n).views h
            ++ [⟨(w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la n), obs⟩]) := by
      rw [hv', handle_views_eq, hv]
    have hsym_eq : ((adaptiveCodedSolution cfg p).states w la (n + 1)).symbols j g
        = (st'.observe w h ((adaptiveCodedSolution cfg p).eventTime w la n) obs).symbols j g := by
      rw [hsym]; unfold CodedState.handle; dsimp only
      exact congrFun (congrFun (CodedState.sendAll_fields ..).2.1 j) g
    rw [hsym_eq] at hi
    cases obs with
    | handed _ _ | asked _ _ _ | timer =>
      simp only [CodedState.observe, CodedState.symbolsAfter, Function.update_eq_self] at hi
      rw [hsym'] at hi
      obtain ⟨n_s, n_a, l, s, h1, h2, rest⟩ := ih g i' hi
      exact ⟨n_s, n_a, l, s, h1, h2.trans (Nat.lt_succ_self n), rest⟩
    | received orig cont br stp =>
      rcases cont with ⟨msg, cs⟩
      cases cs with
      | raw _ =>
        simp only [CodedState.observe, CodedState.symbolsAfter, Function.update_eq_self] at hi
        rw [hsym'] at hi
        obtain ⟨n_s, n_a, l, s, h1, h2, rest⟩ := ih g i' hi
        exact ⟨n_s, n_a, l, s, h1, h2.trans (Nat.lt_succ_self n), rest⟩
      | fec g' i'' =>
        by_cases hcond : h = j ∧ g' = g
        · obtain ⟨rfl, rfl⟩ := hcond
          have hi' : i' ∈ insert i'' (st'.symbols h g') := by
            simpa [CodedState.observe, CodedState.symbolsAfter] using hi
          rcases Finset.mem_insert.1 hi' with rfl | hold
          · have hat : HandlesAt (adaptiveCodedSolution cfg p) w la n h
                (.received orig (msg, .fec g' i') br stp) := by
              unfold HandlesAt; rw [hviews, Function.update_self]
            obtain ⟨mf, hmf, horig, hdst, hc, harr⟩ := inFlight_full_of_handlesAt hat
            obtain ⟨n_s, hn_s, l, s, hget, hs1, -, hs2, hdel⟩ :=
              inFlight_origin_step_full (adaptiveCodedSolution cfg p) w la n mf hmf
            have hfecs : s.2.2 = .fec g' i' := hs2 g' i' (congrArg Prod.snd hc)
            have hmf_orig : mf.origin = cfg.sender := by
              by_contra hne
              have hraw := nonSender_sends_raw_empty cfg p w la hne n_s (List.mem_of_getElem? hget)
              rw [hraw] at hfecs; exact CodedSend.noConfusion hfecs
            refine ⟨n_s, n, l, s, hn_s, Nat.lt_succ_self n, ?_, ?_, hfecs, ?_⟩
            · rwa [← hmf_orig]
            · rw [hs1, hdst]
            · rw [← hmf_orig, ← hdst, ← harr]; exact hdel
          · rw [hsym'] at hold
            obtain ⟨n_s, n_a, l, s, h1, h2, rest⟩ := ih g' i' hold
            exact ⟨n_s, n_a, l, s, h1, h2.trans (Nat.lt_succ_self n), rest⟩
        · have hi' : i' ∈ st'.symbols j g := by
            simp only [CodedState.observe, CodedState.symbolsAfter] at hi
            by_cases hhj : h = j
            · subst hhj
              have hgg : g' ≠ g := fun he => hcond ⟨rfl, he⟩
              simpa [Function.update_of_ne (Ne.symm hgg)] using hi
            · simpa [Function.update_of_ne (Ne.symm hhj)] using hi
          rw [hsym'] at hi'
          obtain ⟨n_s, n_a, l, s, h1, h2, rest⟩ := ih g i' hi'
          exact ⟨n_s, n_a, l, s, h1, h2.trans (Nat.lt_succ_self n), rest⟩

/-- **Direct sender delivery for `rxMax` (`rxMax_imp_delivered_from_sender_ge`):**
whenever a non-sender host `j` has `rxMax = some M` at step `n`, some message was sent directly
from `cfg.sender` to `j` at a step `n_s < n_a < n` with `w.source.handed M ≤ eventTime n_s` and
delivered at `eventTime n_a`. -/
theorem rxMax_imp_delivered_from_sender_ge (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (w : World H R) (la : ℕ+) (hs : w.sender = cfg.sender)
    (hpass : ∀ T : Time, ∃ n, T < (adaptiveCodedSolution cfg p).eventTime w la n)
    {j : H} (hj : j ≠ cfg.sender) (n : ℕ) :
    ∀ M, (hostAt cfg p w la n j).rxMax = some M →
      ∃ n_s n_a l s, n_s < n_a ∧ n_a < n
        ∧ w.source.handed M ≤ (adaptiveCodedSolution cfg p).eventTime w la n_s
        ∧ (sendsAt (adaptiveCodedSolution cfg p) w la n_s cfg.sender)[l]? = some s
        ∧ s.1 = j
        ∧ w.network.deliver cfg.sender j ((adaptiveCodedSolution cfg p).eventTime w la n_s)
            (numberAt (adaptiveCodedSolution cfg p) w la cfg.sender j n_s l)
            = some ((adaptiveCodedSolution cfg p).eventTime w la n_a) := by
  induction n with
  | zero =>
    intro M hM
    exact absurd hM (by simp [hostAt, CodedSolution.states, CodedState.start, State.start,
      runHost, runHostStep, HostState.init])
  | succ n ih =>
    intro M hM
    rcases rxMax_succ_cases (cfg := cfg) (p := p) (w := w) (la := la) hj n with
      ⟨orig, seq, first, capRead, tgt, fresh, info, cs, fr, stp, hat, hmax⟩ | hmax
    · obtain rfl := Option.some.inj (hmax.symm.trans hM)
      -- `topAfter` is either `rxMax n`, `seq`, or `x / cfg.capBlock` for some `x ∈ fr`.
      have hfold_mem : ∀ (l : List ℕ) (a : ℕ), l.foldl max a = a ∨ l.foldl max a ∈ l := by
        intro l; induction l with
        | nil => intro a; exact Or.inl rfl
        | cons x xs ihx =>
          intro a
          rcases ihx (max a x) with h1 | h1
          · rcases max_choice a x with hm | hm
            · left; rw [List.foldl_cons, h1, hm]
            · right; rw [List.foldl_cons, h1, hm]; exact List.mem_cons_self
          · right; rw [List.foldl_cons]; exact List.mem_cons_of_mem x h1
      set bb := ((fr.sort (· ≤ ·)).map fun x => x / cfg.capBlock).dedup with hbb
      set mb := bb.foldl max seq with hmb
      have htop_cases : topAfter cfg (hostAt cfg p w la n j) seq (fr.sort (· ≤ ·)) = mb
          ∨ ∃ M', (hostAt cfg p w la n j).rxMax = some M'
              ∧ topAfter cfg (hostAt cfg p w la n j) seq (fr.sort (· ≤ ·)) = M' := by
        unfold topAfter; dsimp only
        cases hold : (hostAt cfg p w la n j).rxMax with
        | none => left; simp [mb, bb]
        | some M' =>
          simp only [Option.getD_some]
          rcases max_choice mb M' with h | h
          · exact Or.inl h
          · exact Or.inr ⟨M', rfl, h⟩
      rcases htop_cases with htop_mb | ⟨M', hM', htop_M'⟩
      · rw [htop_mb]
        rcases hfold_mem bb seq with hseq | hmem_bb
        · rw [hmb, hseq]
          obtain ⟨mf, hmf, horig, hdst, hc, harr⟩ := inFlight_full_of_handlesAt hat
          obtain ⟨n_s, hn_s, l, s, hget, hs1, hsc1, -, hdel⟩ :=
            inFlight_origin_step_full (adaptiveCodedSolution cfg p) w la n mf hmf
          have hsc_aud : s.2.1 = .audio seq first capRead tgt fresh info :=
            hsc1.trans (congrArg Prod.fst hc)
          have hsent := audio_of_sendsAt (cfg := cfg) (p := p) (w := w) (la := la) hs
            (List.mem_of_getElem? hget)
          have hmf_orig : mf.origin = cfg.sender := by
            by_contra hne
            have hmem := List.mem_of_getElem? hget
            obtain ⟨obs_s, hat_s⟩ := handlesAt_of_sendsAt (List.ne_nil_of_mem hmem)
            rw [sendsAt_adaptive cfg p w la hat_s] at hmem
            obtain ⟨c, hc_m, rfl⟩ := List.mem_map.1 hmem
            have hcand := mem_handlerCands_of_mem_sends hc_m
            unfold handlerCands at hcand
            rw [ite_eq_right hne, List.map_nil, List.nil_append] at hcand
            obtain ⟨a, ha_ctrl, rfl⟩ := List.mem_map.1 hcand
            have hne_aud := ctrl_ne_audio cfg p mf.origin _ _ a ha_ctrl
            dsimp only at hsc_aud
            by_cases hfr_b : fresh <;> simp [hsc_aud, Msg.lane, hfr_b] at hne_aud
          rw [hmf_orig] at hget hdel
          have hlt := (audio_of_sendsAt (cfg := cfg) (p := p) (w := w) (la := la) hs
            (List.mem_of_getElem? hget)).2 seq first capRead tgt fresh info hsc_aud
          refine ⟨n_s, n, l, s, hn_s, Nat.lt_succ_self n, handed_le_eventTime hs hpass hlt,
            hget, hs1.trans hdst, ?_⟩
          rw [hdst, harr] at hdel; exact hdel
        · -- `mb ∈ bb`: some frame `x ∈ fr` has `x / cfg.capBlock = mb`.
          obtain ⟨x, hx_s, hdiv⟩ := List.mem_map.1 (List.mem_dedup.1 hmem_bb)
          have hx_fr : x ∈ fr := (Finset.mem_sort _).1 hx_s
          -- Prove `∃ g i', i' ∈ (states (n + 1)).symbols j g ∧ x ∈ g.needs i'` from `x ∈ fr`.
          have hx_sym : ∃ g i',
              i' ∈ ((adaptiveCodedSolution cfg p).states w la (n + 1)).symbols j g
              ∧ x ∈ g.needs i' := by
            set st := (adaptiveCodedSolution cfg p).states w la n with hst
            obtain ⟨e, he⟩ := earliest_exists (st.toState.key w) st.toState.due_ne_nil
            have hcase_v : ∀ (h' : H) (t : Time) (o : Observation H R (Msg H R ℝ × CodedSend)),
                ((adaptiveCodedSolution cfg p).states w la (n + 1)).views
                  = Function.update st.views h' (st.views h' ++ [⟨(w.clock h').read t, o⟩]) →
                j = h' ∧ o = .received orig (.audio seq first capRead tgt fresh info, cs) fr stp :=
              fun h' t o hv => by
                unfold HandlesAt at hat; rw [hv, ← hst] at hat
                by_cases hhj : j = h'
                · subst hhj; rw [Function.update_self] at hat
                  exact ⟨rfl,
                    (Event.mk.inj (List.singleton_injective (List.append_cancel_left hat))).2⟩
                · rw [Function.update_of_ne hhj] at hat
                  exact absurd (congrArg List.length hat) (by simp)
            have hstep_eq : (adaptiveCodedSolution cfg p).states w la (n + 1)
                = st.step (adaptiveCodedSolution cfg p) w la := rfl
            rcases st.toState.mem_due (earliest_spec _ _ _ he).1 with rfl | ⟨r, rfl⟩
              | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
            · have h1 := hcase_v w.sender (w.source.handed st.handedNext) _ (by
                rw [hstep_eq]; unfold CodedState.step; rw [he]; dsimp only
                exact handle_views_eq (la := la) ..)
              exact absurd h1.2 nofun
            · have h1 := hcase_v (w.host r) ((w.speaker r).asked (st.askedNext r)) _ (by
                rw [hstep_eq]; unfold CodedState.step; rw [he]; dsimp only
                exact handle_views_eq (la := la) ..)
              exact absurd h1.2 nofun
            · have hm := List.getElem?_eq_getElem hq
              obtain ⟨rfl, hobs⟩ := hcase_v st.inFlight[q].destination st.inFlight[q].arrival _ (by
                rw [hstep_eq]; unfold CodedState.step; rw [he]; simp only [hm]
                exact handle_views_eq (la := la) ..)
              obtain ⟨_, hcont, hfr_eq, -⟩ := Observation.received.inj hobs
              have hbr_x : x ∈ st.brought st.inFlight[q] := hfr_eq ▸ hx_fr
              rcases hcs : st.inFlight[q].contents.2 with F | ⟨g, i⟩
              · -- `.raw F` is always `.raw ∅` in `adaptiveCodedSolution`!
                exfalso
                obtain ⟨n_s, -, l, s, hget, -, -, -, -⟩ :=
                  inFlight_origin_step_full (adaptiveCodedSolution cfg p) w la n st.inFlight[q]
                    (List.getElem_mem hq)
                -- `s.2.2` is either `.raw ∅` or `.fec` (which authorizes to `.raw ∅` if unauth).
                have hF_empty : F = ∅ := by
                  have hraw_all : ∀ k,
                      ∀ m' ∈ ((adaptiveCodedSolution cfg p).states w la k).inFlight,
                      ∀ F', m'.contents.2 = .raw F' → F' = ∅ := by
                    intro k; induction k with
                    | zero => intro _ hm'; exact absurd hm' List.not_mem_nil
                    | succ k ihk =>
                      obtain ⟨h0, o0, st0, hv0, -, -, -, -, hv0', -, -, -, hf0, -, -, hsub0, -⟩ :=
                        coded_step (adaptiveCodedSolution cfg p) w la k
                      intro m' hm' F' hF'
                      rw [hf0] at hm'
                      set tk := (adaptiveCodedSolution cfg p).eventTime w la k
                      have hviews0 : ((adaptiveCodedSolution cfg p).states w la (k + 1)).views
                          = Function.update ((adaptiveCodedSolution cfg p).states w la k).views h0
                            (((adaptiveCodedSolution cfg p).states w la k).views h0
                              ++ [⟨(w.clock h0).read tk, o0⟩]) := by
                        rw [hv0', handle_views_eq, hv0]
                      have hsends0 : sendsAt (adaptiveCodedSolution cfg p) w la k h0
                          = (adaptiveCodedSolution cfg p h0
                              (((adaptiveCodedSolution cfg p).states w la k).views h0
                                ++ [⟨(w.clock h0).read tk, o0⟩])).sends := by
                        simp only [sendsAt, hviews0, Function.update_self, List.length_append,
                          List.length_singleton, Nat.add_eq_left, one_ne_zero, ↓reduceIte]
                      have haux0 : ∀ (sends : List (H × Msg H R ℝ × CodedSend))
                          (stA : CodedState H R (Msg H R ℝ)) (heldH : Finset ℕ),
                          (∀ s ∈ sends, s.2.2 = .raw ∅ ∨ ∃ g' i', s.2.2 = .fec g' i') →
                          (∀ m'' ∈ stA.inFlight, ∀ F'', m''.contents.2 = .raw F'' → F'' = ∅) →
                          ∀ m'' ∈ (stA.sendAll w h0 tk heldH sends).inFlight,
                          ∀ F'', m''.contents.2 = .raw F'' → F'' = ∅ := by
                        intro sends; induction sends with
                        | nil => intro _ _ _ hA _ hm''; exact hA _ hm''
                        | cons y ys ihys =>
                          intro stA heldH hall hA
                          refine ihys _ heldH (fun s hs => hall s (List.mem_cons_of_mem _ hs))
                            (fun m'' hm'' F'' hF'' => ?_)
                          simp only [CodedState.send] at hm''
                          split at hm''
                          · rcases List.mem_append.1 hm'' with hold | hnew
                            · exact hA m'' hold F'' hF''
                            · rw [List.mem_singleton.1 hnew] at hF''
                              dsimp only at hF''
                              rcases hall y List.mem_cons_self with hy0 | ⟨g', i', hyf⟩
                              · rw [hy0] at hF''
                                simp [CodedSend.authorize] at hF''
                                exact hF''.symm
                              · rw [hyf] at hF''
                                by_cases hsub : g'.needs i' ⊆ heldH <;>
                                  simp [CodedSend.authorize, hsub] at hF''
                                exact hF''.symm
                          · exact hA m'' hm'' F'' hF''
                      have hall0 : ∀ s ∈ sendsAt (adaptiveCodedSolution cfg p) w la k h0,
                          s.2.2 = .raw ∅ ∨ ∃ g' i', s.2.2 = .fec g' i' := fun s hs0 => by
                        by_cases hh0 : h0 = cfg.sender
                        · subst hh0
                          rcases symbolBefore_of_sendsAt cfg p w la hs k hs0 with
                            h0r | ⟨g', i', h0f, -⟩
                          · exact Or.inl h0r
                          · exact Or.inr ⟨_, i', h0f⟩
                        · exact Or.inl (nonSender_sends_raw_empty cfg p w la hh0 k hs0)
                      unfold CodedState.handle at hm'; dsimp only at hm'
                      refine haux0 _ (st0.observe w h0 tk o0)
                        _ (by rw [hv0, ← hsends0]; exact hall0)
                        (fun m'' hm'' => ihk m'' (hsub0 m'' hm'')) m' hm' F' hF'
                  exact hraw_all n st.inFlight[q] (List.getElem_mem hq) F hcs
                unfold CodedState.brought at hbr_x
                rw [hcs, hF_empty] at hbr_x
                exact absurd hbr_x (Finset.notMem_empty x)
              · unfold CodedState.brought at hbr_x
                rw [hcs] at hbr_x
                obtain ⟨i', hi', hx_need⟩ := FecGroup.exists_needs_of_mem_recovered hbr_x
                refine ⟨g, i', ?_, hx_need⟩
                rw [hstep_eq]; unfold CodedState.step; rw [he]; simp only [hm]
                unfold CodedState.handle; dsimp only
                rw [congrFun (congrFun (CodedState.sendAll_fields (Msg := Msg H R ℝ) w
                  st.inFlight[q].destination st.inFlight[q].arrival _ _ _).2.1
                  st.inFlight[q].destination) g]
                dsimp only [CodedState.observe, CodedState.symbolsAfter]
                rcases hct : st.inFlight[q].contents with ⟨m0, cs0⟩
                have hcs0 : cs0 = .fec g i := by rw [hct] at hcs; exact hcs
                rw [hcs0]; simp [hi']
            · have hm := List.getElem?_eq_getElem hq
              have h1 := hcase_v st.timers[q].host st.timers[q].time .timer (by
                rw [hstep_eq]; unfold CodedState.step; rw [he]; simp only [hm]
                exact handle_views_eq (la := la) ..)
              exact absurd h1.2 nofun
          obtain ⟨g, i', hi', hx_need⟩ := hx_sym
          obtain ⟨n_s, n_a, l, s, h1, h2, hget, hs1, hs2, hdel⟩ :=
            symbols_delivered_from_sender cfg p w la (n + 1) g i' hi'
          rcases symbolBefore_of_sendsAt cfg p w la hs n_s (List.mem_of_getElem? hget) with
            hraw | ⟨g₀, i₀, hf0, hsb⟩
          · rw [hs2] at hraw; exact CodedSend.noConfusion hraw
          · rw [hs2] at hf0
            injection hf0 with hg_eq hi_eq
            subst hg_eq hi_eq
            have hmb_lt :
                mb < ((adaptiveCodedSolution cfg p).states w la (n_s + 1)).handedNext := by
              rw [hmb, ← hdiv]
              unfold FecGroup.needs fecGroup at hx_need
              split_ifs at hx_need with hik
              · simp only [Finset.mem_Ico] at hx_need
                have hdiv_eq : x / cfg.capBlock = g₀ * (p.fecK : ℕ) + i' :=
                  Nat.div_eq_of_lt_le hx_need.1 hx_need.2
                rw [hdiv_eq]
                unfold SymbolBefore at hsb
                rcases hsb with ⟨-, hlt⟩ | hge
                · exact hlt
                · have hmul : (g₀ + 1) * (p.fecK : ℕ) = g₀ * (p.fecK : ℕ) + (p.fecK : ℕ) := by
                    ring
                  dsimp only at hik
                  omega
              · simp only [FecGroup.frames, Finset.mem_biUnion, Finset.mem_univ, true_and,
                  Finset.mem_Ico] at hx_need
                obtain ⟨idx, hx1, hx2⟩ := hx_need
                have hdiv_eq : x / cfg.capBlock = g₀ * (p.fecK : ℕ) + idx.val :=
                  Nat.div_eq_of_lt_le hx1 hx2
                rw [hdiv_eq]
                unfold SymbolBefore at hsb
                dsimp only at hik
                have hge_sb : (g₀ + 1) * (p.fecK : ℕ)
                    ≤ ((adaptiveCodedSolution cfg p).states w la (n_s + 1)).handedNext :=
                  hsb.resolve_left (fun h => hik h.1)
                have hmul : (g₀ + 1) * (p.fecK : ℕ) = g₀ * (p.fecK : ℕ) + (p.fecK : ℕ) := by ring
                have hlt_idx : idx.val < (p.fecK : ℕ) := idx.isLt
                omega
            exact ⟨n_s, n_a, l, s, h1, h2, handed_le_eventTime hs hpass hmb_lt, hget, hs1, hdel⟩
      · rw [htop_M']
        obtain ⟨n_s, n_a, l, s, h1, h2, rest⟩ := ih M' hM'
        exact ⟨n_s, n_a, l, s, h1, h2.trans (Nat.lt_succ_self n), rest⟩
    · obtain ⟨n_s, n_a, l, s, h1, h2, rest⟩ := ih M (hmax.symm.trans hM)
      exact ⟨n_s, n_a, l, s, h1, h2.trans (Nat.lt_succ_self n), rest⟩

/-- **Automatic zero-outage retransmission (`retx_audio_after_outage_clear`):**
if `cfg.sender` retransmits block `b` to `j ≠ cfg.sender` at step `n_prev` (so it handled a
feedback from `j` with `b ∈ miss`), `w.source.handed b = t₀`, `d.outage m.sender j` has no jump
in `(t₀, tDead]`, and `d.released m.sender j (eventTime n_prev) ≤ tDead`, then
`GenerativeWorld.backlog (d.outage m.sender j) (d.released m.sender j (eventTime n_prev)) = 0`. -/
theorem retx_audio_after_outage_clear {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}
    (hB : Builds m f d w) (hsh : d.Shaped f) (p : ProtocolParams ℝ) (la : ℕ+)
    (hpass : ∀ T : Time, ∃ n, T < (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n)
    {j : H} (hj : j ≠ m.sender) {b n_prev : ℕ} {ep : ℕ} {miss : List ℕ}
    {stats : List (Fin R × SpeakerStats)} {cs : CodedSend} {br : Finset ℕ} {stp : ℝ}
    (hat : HandlesAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la n_prev m.sender
      (.received j (.feedback ep miss stats, cs) br stp))
    (hb_miss : b ∈ miss) {t₀ tDead : Time}
    (hhand_b : w.source.handed b = t₀)
    (hno_out : d.outage m.sender j tDead = d.outage m.sender j t₀)
    (hrel_le : d.released m.sender j
      ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n_prev) ≤ tDead) :
    GenerativeWorld.backlog (d.outage m.sender j)
      (d.released m.sender j
        ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n_prev)) = 0 := by
  let cfg := ToldConfig.ofTold m
  have hsd_eq : cfg.sender = m.sender := rfl
  have hs : w.sender = cfg.sender := hB.sender_eq
  obtain ⟨n_fb, hn_fb, -, -, -, hmiss_eq, -⟩ :=
    feedback_received_imp_timer_sent cfg p w la hj hat
  rw [hmiss_eq] at hb_miss
  obtain ⟨M, hM, hbM⟩ := mem_missing_imp_rxMax_ge cfg p w la hj n_fb b hb_miss
  obtain ⟨n_s, n_a, l, s, hns_na, hna_fb, hhand_M, -, -, hdel⟩ :=
    rxMax_imp_delivered_from_sender_ge cfg p w la hs hpass hj n_fb M hM
  rw [hsd_eq] at hdel
  have hdel_eq : w.network.deliver m.sender j
      ((adaptiveCodedSolution cfg p).eventTime w la n_s)
      (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n_s l)
      = d.delivery f m.sender j ((adaptiveCodedSolution cfg p).eventTime w la n_s)
          (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n_s l) := hB.deliver _ _ _ _
  rw [hdel_eq] at hdel
  have hnlost : ¬ d.lost f m.sender j ((adaptiveCodedSolution cfg p).eventTime w la n_s)
      (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n_s l) := by
    unfold Draw.delivery at hdel
    by_contra hl; simp [hl] at hdel
  have hout_s0 : GenerativeWorld.backlog (d.outage m.sender j)
      (d.released m.sender j ((adaptiveCodedSolution cfg p).eventTime w la n_s)) = 0 := by
    have hnot : ¬ 0 < GenerativeWorld.backlog (d.outage m.sender j)
        (d.released m.sender j ((adaptiveCodedSolution cfg p).eventTime w la n_s)) := fun hp =>
      hnlost (Or.inl hp)
    have hnn : 0 ≤ GenerativeWorld.backlog (d.outage m.sender j)
        (d.released m.sender j ((adaptiveCodedSolution cfg p).eventTime w la n_s)) := by
      rw [backlog_eq_backlogM (hsh.outage_monotone m.sender j) (hsh.outage_right m.sender j)]
      exact backlogM_nonneg (hsh.outage_right m.sender j) _
    exact le_antisymm (not_lt.1 hnot) hnn
  have ht0_le_s : t₀ ≤ (adaptiveCodedSolution cfg p).eventTime w la n_s := by
    rw [← hhand_b]; exact (w.source.handed_mono hbM).trans hhand_M
  have hs_le_prev : (adaptiveCodedSolution cfg p).eventTime w la n_s
      ≤ (adaptiveCodedSolution cfg p).eventTime w la n_prev :=
    CodedSolution.eventTime_mono _ w la (hns_na.trans (hna_fb.trans hn_fb)).le
  have hrel_s_ge_t0 : t₀ ≤ d.released m.sender j
      ((adaptiveCodedSolution cfg p).eventTime w la n_s) := by
    have h1 : (adaptiveCodedSolution cfg p).eventTime w la n_s
        ≤ d.leaves m.sender ((adaptiveCodedSolution cfg p).eventTime w la n_s) := by
      unfold Draw.leaves
      rw [backlog_eq_backlogM (hsh.hostPaused_monotone m.sender) (hsh.hostPaused_right m.sender)]
      linarith [backlogM_nonneg (hsh.hostPaused_right m.sender)
        ((adaptiveCodedSolution cfg p).eventTime w la n_s)]
    have h2 : d.leaves m.sender ((adaptiveCodedSolution cfg p).eventTime w la n_s)
        ≤ d.released m.sender j ((adaptiveCodedSolution cfg p).eventTime w la n_s) := by
      unfold Draw.released
      rw [backlog_eq_backlogM (hsh.linkPaused_monotone m.sender j)
        (hsh.linkPaused_right m.sender j)]
      linarith [backlogM_nonneg (hsh.linkPaused_right m.sender j)
        (d.leaves m.sender ((adaptiveCodedSolution cfg p).eventTime w la n_s))]
    linarith
  have hrel_mono := released_mono hsh m.sender j hs_le_prev
  have hno_from_s : d.outage m.sender j tDead
      = d.outage m.sender j (d.released m.sender j
          ((adaptiveCodedSolution cfg p).eventTime w la n_s)) := by
    have h1 := hsh.outage_monotone m.sender j hrel_s_ge_t0
    have h2 := hsh.outage_monotone m.sender j (hrel_mono.trans hrel_le)
    linarith
  exact backlog_zero_on_Icc (hsh.outage_monotone m.sender j) (hsh.outage_right m.sender j)
    hrel_mono hrel_le hout_s0 hno_from_s

end CacheAndPostOutage

/-! ## Section 3 — Unified Deterministic `N_t`-Tick Wired ARQ Closure -/

section WiredDetClosure

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- Every `.audioRetx` send of block `b` from `cfg.sender` to `j` at step `n` occurs during a
`.received j (.feedback ...)` step with `b ∈ miss` and `eventTime n ≥ w.source.handed b`. -/
theorem retx_send_imp_feedback (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (w : World H R) (la : ℕ+) (hs : w.sender = cfg.sender)
    (hpass : ∀ T : Time, ∃ n, T < (adaptiveCodedSolution cfg p).eventTime w la n)
    {j : H} {b n : ℕ} {msg : Msg H R ℝ}
    (hsend : (j, msg, codedSendOf p.fecK cfg.capBlock (some (b / (p.fecK : ℕ), b % (p.fecK : ℕ))))
      ∈ sendsAt (adaptiveCodedSolution cfg p) w la n cfg.sender)
    (hlane : msg.lane = .audioRetx) :
    (∃ ep miss stats cs br stp,
      HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender
        (.received j (.feedback ep miss stats, cs) br stp) ∧ b ∈ miss)
      ∧ w.source.handed b ≤ (adaptiveCodedSolution cfg p).eventTime w la n
      ∧ (msg, codedSendOf p.fecK cfg.capBlock (some (b / (p.fecK : ℕ), b % (p.fecK : ℕ))))
          ∈ retxBlockContent p cfg.capBlock b := by
  obtain ⟨obs, hat⟩ := handlesAt_of_sendsAt (List.ne_nil_of_mem hsend)
  have hsend' := hsend
  rw [sendsAt_adaptive cfg p w la hat] at hsend'
  obtain ⟨c, hc_mem, hc_eq⟩ := List.mem_map.1 hsend'
  have hcand := mem_handlerCands_of_mem_sends hc_mem
  set st := hostAt cfg p w la n cfg.sender
  set now := (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
  set o := handlerOutcome cfg p cfg.sender st ⟨now, toObs obs⟩
  have hnot_ctrl : c ∉ o.ctrl.map fun a => (a.1, a.2, (none : Option (ℕ × ℕ))) := by
    intro hcm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hcm
    have hmsg_eq : a.2 = msg := congrArg (fun z => z.2.1) hc_eq
    exact (ctrl_ne_audio cfg p cfg.sender st ⟨now, toObs obs⟩ a ha).2 (hmsg_eq ▸ hlane)
  have haud_c : c ∈ o.audio.map fun a => (a.1, a.2.1, some a.2.2) := by
    unfold handlerCands at hcand
    rw [ite_eq_left rfl] at hcand
    exact (List.mem_append.1 hcand).resolve_right hnot_ctrl
  obtain ⟨a, ha_aud, rfl⟩ := List.mem_map.1 haud_c
  have ha1 : a.1 = j := congrArg Prod.fst hc_eq
  have ha21 : a.2.1 = msg := congrArg (fun z => z.2.1) hc_eq
  have ha22 : codedSendOf p.fecK cfg.capBlock (some a.2.2)
      = codedSendOf p.fecK cfg.capBlock (some (b / (p.fecK : ℕ), b % (p.fecK : ℕ))) :=
    congrArg (fun z => z.2.2) hc_eq
  cases obs with
  | handed frames rep =>
    exfalso
    set st0 := if st.ticking then st else { st with epochStart := now }
    have ha_aud' : a ∈ (stepHanded cfg p cfg.sender st0 now frames rep).audio := by
      simpa [o, handlerOutcome, toObs, st0] using ha_aud
    dsimp only [stepHanded] at ha_aud'
    obtain ⟨dst, -, ha_s⟩ := List.mem_flatMap.1 ha_aud'
    split_ifs at ha_s
    · exact absurd ha_s List.not_mem_nil
    · rcases List.mem_cons.1 ha_s with rfl | h1
      · rw [← ha21] at hlane; exact Lane.noConfusion hlane
      · obtain ⟨idx, -, rfl⟩ := List.mem_map.1 h1
        rw [← ha21] at hlane; exact Lane.noConfusion hlane
    · rcases List.mem_cons.1 ha_s with rfl | h1
      · rw [← ha21] at hlane; exact Lane.noConfusion hlane
      · exact absurd h1 List.not_mem_nil
  | asked _ _ _ => exact absurd ha_aud List.not_mem_nil
  | timer =>
    exfalso; unfold o handlerOutcome stepTimer at ha_aud; dsimp only at ha_aud
    split_ifs at ha_aud <;> exact absurd ha_aud List.not_mem_nil
  | received orig cont br stp =>
    rcases cont with ⟨m', cs'⟩
    cases m' with
    | ping _ | pong _ _ _ | sync _ | audio _ _ _ _ _ _ =>
      exfalso
      dsimp only [o, handlerOutcome, toObs, stepReceived, receivePong] at ha_aud
      try rw [ite_eq_left rfl] at ha_aud
      exact absurd ha_aud List.not_mem_nil
    | edgeReport _ _ =>
      exfalso
      dsimp only [o, handlerOutcome, toObs, stepReceived] at ha_aud
      split_ifs at ha_aud <;> exact absurd ha_aud List.not_mem_nil
    | feedback ep miss stats =>
      set st0 := if st.ticking then st else { st with epochStart := now }
      set st1 : HostState H R ℝ :=
        { st0 with held := addHeld p.cacheCap st0.held (br.sort (· ≤ ·)) }
      have haud_eq : o.audio = if arqPaced p st1 orig now then
          ((retransmissionQueue st1 orig miss).foldl
            (retransmissionStep cfg p st1 orig now) ([], st1.lastRetx orig)).1 else [] := by
        dsimp only [o, handlerOutcome, toObs, stepReceived]; rw [ite_eq_left rfl]
        exact receiveFeedback_audio cfg p orig st1 now ep miss stats
      rw [haud_eq] at ha_aud
      split_ifs at ha_aud with hpaced
      · have hfold_prop : ∀ (q : List ℕ) (acc : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)),
            (∀ x ∈ acc.1, x.1 = orig ∧ ∃ seq first cr tl info,
              x.2.1 = .audio seq first cr tl false info
              ∧ seq ∈ miss ∧ x.2.2 = (seq / (p.fecK : ℕ), seq % (p.fecK : ℕ))) →
            (∀ u ∈ q, u ∈ miss) →
            ∀ x ∈ (q.foldl (retransmissionStep cfg p st1 orig now) acc).1,
              x.1 = orig ∧ ∃ seq first cr tl info,
                x.2.1 = .audio seq first cr tl false info
                ∧ seq ∈ miss ∧ x.2.2 = (seq / (p.fecK : ℕ), seq % (p.fecK : ℕ)) := by
          intro q; induction q with
          | nil => intro _ hacc _; exact hacc
          | cons u q ihq =>
            intro acc hacc hqm x hx; rw [List.foldl_cons] at hx
            refine ihq _ (fun y hy => ?_) (fun v hv => hqm v (List.mem_cons_of_mem _ hv)) x hx
            unfold retransmissionStep at hy; split_ifs at hy
            · cases hfind : st1.cache.find?
                  (fun e => decide (e.1 = u ∧ now - e.2.2.1 ≤ p.maxLat)) with
              | none => rw [hfind] at hy; exact hacc y hy
              | some e =>
                rw [hfind] at hy
                rcases List.mem_append.1 hy with h1 | h1
                · exact hacc y h1
                · rw [List.mem_singleton.1 h1]
                  have he1 : e.1 = u := by
                    have h := List.find?_some hfind
                    simp only [decide_eq_true_eq] at h
                    exact h.1
                  exact ⟨rfl, e.1, e.2.1, e.2.2.1, e.2.2.2, syncFor cfg p st1 orig, rfl,
                    he1 ▸ hqm u List.mem_cons_self, rfl⟩
            · exact hacc y hy
        have hq_miss : ∀ u ∈ retransmissionQueue st1 orig miss, u ∈ miss := fun u hu => by
          rw [retransmissionQueue, mem_sortNat, List.mem_dedup] at hu; exact hu
        obtain ⟨ha_orig, seq, first, cr, tl, info, ha_msg, hseq_miss, ha_sym⟩ :=
          hfold_prop _ ([], st1.lastRetx orig)
            (fun _ h => absurd h List.not_mem_nil) hq_miss a ha_aud
        have horig_j : orig = j := ha_orig.symm.trans ha1
        subst horig_j
        -- Show `seq = b` from `ha22` via `fecGroup_injective`.
        have hseq_b : seq = b := by
          rw [ha_sym] at ha22
          unfold codedSendOf at ha22
          injection ha22 with hg_eq hm_eq
          have hdiv_eq : seq / (p.fecK : ℕ) = b / (p.fecK : ℕ) :=
            fecGroup_injective p.fecK cfg.capBlock hg_eq
          have h1 := Nat.div_add_mod seq (p.fecK : ℕ)
          have h2 := Nat.div_add_mod b (p.fecK : ℕ)
          rw [← h1, ← h2, hdiv_eq, hm_eq]
        subst hseq_b
        have hlt := (audio_of_sendsAt (cfg := cfg) (p := p) (w := w) (la := la) hs hsend).2
          seq first cr tl false info (ha21 ▸ ha_msg)
        refine ⟨⟨ep, miss, stats, cs', br, stp, hat, hseq_miss⟩,
          handed_le_eventTime hs hpass hlt, ⟨first, cr, tl, info, ha21 ▸ ha_msg⟩, rfl⟩
      · exact absurd ha_aud List.not_mem_nil

/-- **Unified deterministic `N_t`-tick wired ARQ closure (`wired_Nt_tick_arq_det`):**
for any `N_t ≥ 1` (`M_abs := N_t * p.arqBatchCap - 1`) on `adaptiveCodedSolution`, suppose:
1. Block `b` is fresh in `cfg.sender`'s cache throughout `[t₀, t_retx_hi]`, with
   `w.source.handed b = t₀`.
2. `N_t` receiver timer ticks `u_1 < ... < u_{N_t}` arrive cleanly at `cfg.sender` as steps
   `m_1 < ... < m_{N_t}` separated by `> 3 * p.tick / 4` on `cfg.sender`'s clock (vacuous when
   `N_t = 1`), with `eventTime (m_k) ≤ t_retx_hi`, and EVERY paced feedback `φ m_k` traces back to
   a receiver timer tick `n_fb` at which `b ∈ miss` (when `b` is not held at `tDead`) and no old
   block `s < b - M_abs` in `cfg.sender`'s cache is in `miss`.
3. If `N_t ≥ 3`: whenever `k₁ + 2 ≤ k₂` and `φ m_{k₁}` emits a retransmission of some block `s < b`,
   that retransmission arrives at `j` before the timer tick `n_fb` of `φ m_{k₂}` (so `S_{k₁}` and
   `S_{k₂}` are disjoint via `receiver_not_missing_of_brought`, while `k₂ = k₁ + 1` is disjoint via
   `onRetxCooldown_preserved_of_paced`!).
4. If `b` is retransmitted on `.audioRetx` at any step `n_prev` with `eventTime n_prev ≤ t_retx_hi`,
   then block `b` is held by `j` at `tDead`.

Then block `b` IS held by `j` at `tDead`. -/
theorem wired_Nt_tick_arq_det (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (htick : 0 < p.tick) (hpace_win : 3 * p.tick / 4 ≤ cfg.rateBound)
    (hcb : 0 < cfg.capBlock) (w : World H R) (la : ℕ+)
    {j : H} (hj : j ≠ cfg.sender)
    (hmsg : (Nat.floor (cfg.rateBound / (3 * p.tick / 4)) + 1) * p.arqBatchCap ≤ p.retxMsgs)
    (hfr : (Nat.floor (cfg.rateBound / (3 * p.tick / 4)) + 1) * p.arqBatchCap * cfg.capBlock
      ≤ p.retxFrames)
    (hcap_big : (Nat.floor (p.retxCooldown / (3 * p.tick / 4)) + 2) * p.arqBatchCap ≤ p.cacheCap)
    (hbatch_pos : 0 < p.arqBatchCap)
    {N_t : ℕ} (hNt : 0 < N_t) {b : ℕ} {t_retx_hi tDead : Time}
    {m_step : Fin N_t → ℕ} (hm_mono : StrictMono m_step)
    (hm_fb : ∀ k : Fin N_t, ∃ ep miss stats cs br stp,
      HandlesAt (adaptiveCodedSolution cfg p) w la (m_step k) cfg.sender
        (.received j (.feedback ep miss stats, cs) br stp))
    (hm_sep : ∀ k₁ k₂ : Fin N_t, k₁ < k₂ →
      3 * p.tick / 4
        < (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la (m_step k₂))
          - (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la (m_step k₁)))
    (hm_hi : ∀ k : Fin N_t, (adaptiveCodedSolution cfg p).eventTime w la (m_step k) ≤ t_retx_hi)
    (hcd_step : ∀ k₁ k₂ : Fin N_t, k₁.val + 1 = k₂.val →
      (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la (m_step k₂))
        - (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la (m_step k₁))
        + 3 * p.tick / 4 ≤ p.retxCooldown)
    (hcache_b : ∀ n, (adaptiveCodedSolution cfg p).eventTime w la n ≤ t_retx_hi →
      (∃ ep miss stats cs br stp,
        HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender
          (.received j (.feedback ep miss stats, cs) br stp)) →
      (∃ k : Fin N_t, n ≤ m_step k ∧
        (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la (m_step k))
          - 3 * p.tick / 4
          < (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)) →
      ∃ e ∈ (hostAt cfg p w la n cfg.sender).cache, e.1 = b
        ∧ (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n) - e.2.2.1
            ≤ p.maxLat)
    (hpaced_miss : ¬ (Finset.Ico (b * cfg.capBlock) ((b + 1) * cfg.capBlock) : Set ℕ)
        ⊆ heldAt (adaptiveCodedSolution cfg p) w la j tDead →
      ∀ k : Fin N_t, ∀ n ≤ m_step k,
        (∃ ep miss stats cs br stp,
          HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender
            (.received j (.feedback ep miss stats, cs) br stp)) →
        (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la (m_step k))
          - 3 * p.tick / 4
          < (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n) →
        ∃ ep miss stats cs br stp n_fb,
          HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender
            (.received j (.feedback ep miss stats, cs) br stp)
          ∧ miss = (hostAt cfg p w la n_fb j).missing
          ∧ b ∈ miss
          ∧ (∀ s ∈ miss, s < b → b - (N_t * p.arqBatchCap - 1) ≤ s))
    (hmid_deliv : ∀ k₁ k₂ : Fin N_t, k₁.val + 2 ≤ k₂.val →
      ∀ n₁ ≤ m_step k₁, ∀ n₂ ≤ m_step k₂,
        (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la (m_step k₁))
          - 3 * p.tick / 4
          < (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n₁) →
        (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la (m_step k₂))
          - 3 * p.tick / 4
          < (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n₂) →
        ∀ n_fb₂ l_fb₂ ep₂ miss₂ stats₂ cs₂ br₂ stp₂,
          HandlesAt (adaptiveCodedSolution cfg p) w la n₂ cfg.sender
            (.received j (.feedback ep₂ miss₂ stats₂, cs₂) br₂ stp₂) →
          HandlesAt (adaptiveCodedSolution cfg p) w la n_fb₂ j .timer →
          (sendsAt (adaptiveCodedSolution cfg p) w la n_fb₂ j)[l_fb₂]?
            = some (cfg.sender, .feedback ep₂ miss₂ stats₂, .raw ∅) →
          w.network.deliver j cfg.sender
              ((adaptiveCodedSolution cfg p).eventTime w la n_fb₂)
              (numberAt (adaptiveCodedSolution cfg p) w la j cfg.sender n_fb₂ l_fb₂)
            = some ((adaptiveCodedSolution cfg p).eventTime w la n₂) →
          miss₂ = (hostAt cfg p w la n_fb₂ j).missing →
          ∀ s < b, b - (N_t * p.arqBatchCap - 1) ≤ s →
          (∃ ep₁ miss₁ stats₁ cs₁ br₁ stp₁,
            HandlesAt (adaptiveCodedSolution cfg p) w la n₁ cfg.sender
              (.received j (.feedback ep₁ miss₁ stats₁, cs₁) br₁ stp₁)) →
          (∃ msg, msg.lane = .audioRetx ∧
            (j, msg, codedSendOf p.fecK cfg.capBlock
              (some (s / (p.fecK : ℕ), s % (p.fecK : ℕ))))
            ∈ sendsAt (adaptiveCodedSolution cfg p) w la n₁ cfg.sender) →
          ∃ n_arr orig seq first cr tl fr inf cs_a br_a stp_a,
            n_arr < n_fb₂
            ∧ HandlesAt (adaptiveCodedSolution cfg p) w la n_arr j
                (.received orig (.audio seq first cr tl fr inf, cs_a) br_a stp_a)
            ∧ s * cfg.capBlock ∈ br_a)
    (hretx_b_deliv : ∀ n_prev,
      (adaptiveCodedSolution cfg p).eventTime w la n_prev ≤ t_retx_hi →
      (∃ msg, msg.lane = .audioRetx ∧
        (j, msg, codedSendOf p.fecK cfg.capBlock (some (b / (p.fecK : ℕ), b % (p.fecK : ℕ))))
          ∈ sendsAt (adaptiveCodedSolution cfg p) w la n_prev cfg.sender) →
      (Finset.Ico (b * cfg.capBlock) ((b + 1) * cfg.capBlock) : Set ℕ)
        ⊆ heldAt (adaptiveCodedSolution cfg p) w la j tDead) :
    (Finset.Ico (b * cfg.capBlock) ((b + 1) * cfg.capBlock) : Set ℕ)
      ⊆ heldAt (adaptiveCodedSolution cfg p) w la j tDead := by
  classical
  by_contra hnot_held
  have hwin : 0 ≤ cfg.rateBound := by linarith
  set C_clean : Finset ℕ := Finset.univ.image m_step with hC_def
  have hC_fb : ∀ m ∈ C_clean, ∃ ep miss stats cs br stp,
      HandlesAt (adaptiveCodedSolution cfg p) w la m cfg.sender
        (.received j (.feedback ep miss stats, cs) br stp) := by
    intro m hm; obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hm; exact hm_fb k
  have hC_sep : ∀ m₁ ∈ C_clean, ∀ m₂ ∈ C_clean, m₁ < m₂ →
      3 * p.tick / 4 < (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la m₂)
        - (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la m₁) := by
    intro m₁ hm₁ m₂ hm₂ hlt
    obtain ⟨k₁, -, rfl⟩ := Finset.mem_image.1 hm₁
    obtain ⟨k₂, -, rfl⟩ := Finset.mem_image.1 hm₂
    exact hm_sep k₁ k₂ (hm_mono.lt_iff_lt.1 hlt)
  obtain ⟨φ, hφ_inj, hφ_spec⟩ :=
    exists_paced_bursts_of_clean_feedbacks cfg p htick w la j hC_fb hC_sep
  set M_abs : ℕ := N_t * p.arqBatchCap - 1 with hMabs
  set U : Finset ℕ := Finset.Ico (b - M_abs) b with hU_def
  -- Show no step `φ (m_step k)` has `b` on cooldown or emits `b`.
  have hno_b : ∀ k : Fin N_t,
      onRetxCooldown p.retxCooldown ((hostAt cfg p w la (φ (m_step k)) cfg.sender).lastRetx j)
          ((w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la (φ (m_step k))))
          b = false
      ∧ ¬ ∃ msg, (j, msg, codedSendOf p.fecK cfg.capBlock
            (some (b / (p.fecK : ℕ), b % (p.fecK : ℕ))))
          ∈ sendsAt (adaptiveCodedSolution cfg p) w la (φ (m_step k)) cfg.sender := by
    intro k
    have hmk : m_step k ∈ C_clean := Finset.mem_image.2 ⟨k, Finset.mem_univ k, rfl⟩
    have hsp := hφ_spec (m_step k) hmk
    have hφ_le_hi : (adaptiveCodedSolution cfg p).eventTime w la (φ (m_step k)) ≤ t_retx_hi :=
      (CodedSolution.eventTime_mono _ w la hsp.1).trans (hm_hi k)
    constructor
    · refine Bool.eq_false_iff.2 fun hcd => ?_
      obtain ⟨e, he_mem, he_dec⟩ := List.any_eq_true.1 hcd
      obtain ⟨he1, -⟩ := of_decide_eq_true he_dec
      rcases e with ⟨eb, et⟩; dsimp only at he1; subst eb
      obtain ⟨n', hn', ep', miss', stats', cs', br', stp', hat', ht', -, A, msg, L, haud, hlen,
        hlane⟩ := mem_lastRetx_imp j b et (φ (m_step k)) he_mem
      -- Show `msg` was emitted in `sendsAt n'`; wait: `lastRetx` only records items emitted in
      -- `audio` at a paced feedback step, and `always_hasRoom_audioRetx` guarantees every item in
      -- `audio` passes `gateStep` into `sendsAt`!
      have hcd_hi : (adaptiveCodedSolution cfg p).eventTime w la n' ≤ t_retx_hi :=
        (CodedSolution.eventTime_mono _ w la hn'.le).trans hφ_le_hi
      -- Since `audio` at `n'` is nonempty, `arqPaced` was `true` at `n'`.
      have hpaced' : arqPaced p (hostAt cfg p w la n' cfg.sender) j et = true := by
        by_contra hnp
        have hpf : arqPaced p (hostAt cfg p w la n' cfg.sender) j et = false :=
          Bool.eq_false_iff.2 hnp
        have hnil : (handlerOutcome cfg p cfg.sender (hostAt cfg p w la n' cfg.sender)
            ⟨et, .received j (.feedback ep' miss' stats') (br'.sort (· ≤ ·)) stp'⟩).audio = [] := by
          unfold handlerOutcome stepReceived; dsimp only; rw [ite_eq_left rfl]
          set st0 := if (hostAt cfg p w la n' cfg.sender).ticking
            then hostAt cfg p w la n' cfg.sender
            else { hostAt cfg p w la n' cfg.sender with epochStart := et }
          set st1 : HostState H R ℝ :=
            { st0 with held := addHeld p.cacheCap st0.held (br'.sort (· ≤ ·)) }
          have hp1 : arqPaced p st1 j et = false := by
            have : st1.log .audioRetx j = (hostAt cfg p w la n' cfg.sender).log .audioRetx j := by
              dsimp only [st1, st0]; split_ifs <;> rfl
            unfold arqPaced; rw [this]; exact hpf
          rw [receiveFeedback_audio, hp1]; rfl
        rw [hnil] at haud
        exact absurd (congrArg List.length haud) (by simp)
      have hlen_lt : A.length + 1 ≤ p.arqBatchCap := by
        have hspec := foldl_retransmissionStep_spec cfg p (hostAt cfg p w la n' cfg.sender) j et
          (retransmissionQueue (hostAt cfg p w la n' cfg.sender) j miss')
          ([], (hostAt cfg p w la n' cfg.sender).lastRetx j) (Nat.zero_le _)
          (fun _ h => absurd h List.not_mem_nil)
        have haud_len : (handlerOutcome cfg p cfg.sender (hostAt cfg p w la n' cfg.sender)
            ⟨et, .received j (.feedback ep' miss' stats') (br'.sort (· ≤ ·)) stp'⟩).audio.length
            ≤ p.arqBatchCap := by
          set st0 := if (hostAt cfg p w la n' cfg.sender).ticking
            then hostAt cfg p w la n' cfg.sender
            else { hostAt cfg p w la n' cfg.sender with epochStart := et }
          set st1 : HostState H R ℝ :=
            { st0 with held := addHeld p.cacheCap st0.held (br'.sort (· ≤ ·)) }
          have hp1 : arqPaced p st1 j et = true := by
            dsimp only [st1, st0]; split_ifs <;> exact hpaced'
          have hlr1 : st1.lastRetx j = (hostAt cfg p w la n' cfg.sender).lastRetx j := by
            dsimp only [st1, st0]; split_ifs <;> rfl
          have hstep1 : retransmissionStep cfg p st1 j et
              = retransmissionStep cfg p (hostAt cfg p w la n' cfg.sender) j et := by
            dsimp only [st1, st0]; split_ifs <;> rfl
          have hq1 : retransmissionQueue st1 j miss'
              = retransmissionQueue (hostAt cfg p w la n' cfg.sender) j miss' := by
            dsimp only [st1, st0]; split_ifs <;> rfl
          have heq_a : (handlerOutcome cfg p cfg.sender (hostAt cfg p w la n' cfg.sender)
              ⟨et, .received j (.feedback ep' miss' stats') (br'.sort (· ≤ ·)) stp'⟩).audio
              = ((retransmissionQueue (hostAt cfg p w la n' cfg.sender) j miss').foldl
                  (retransmissionStep cfg p (hostAt cfg p w la n' cfg.sender) j et)
                  ([], (hostAt cfg p w la n' cfg.sender).lastRetx j)).1 := by
            unfold handlerOutcome stepReceived; dsimp only; rw [ite_eq_left rfl]
            rw [receiveFeedback_audio, hp1, ite_eq_left rfl, hq1, hstep1, hlr1]
          rw [heq_a]; exact hspec.1
        rw [haud] at haud_len; simp only [List.length_append, List.length_singleton] at haud_len
        omega
      have hroom_sub : HasRoom cfg p (hostAt cfg p w la n' cfg.sender).log et .audioRetx j
          (answersBefore cfg p (hostAt cfg p w la n' cfg.sender) j et miss' b + 1)
          ((answersBefore cfg p (hostAt cfg p w la n' cfg.sender) j et miss' b + 1)
            * cfg.capBlock) := by
        rw [← hlen]
        exact always_hasRoom_audioRetx cfg p htick hwin w la j n' et hpaced' hlen_lt hmsg hfr
      obtain ⟨msg', hsend_step⟩ := retransmission_sent_of_answer_audio haud hlen hlane hroom_sub
      have hsend_n' : (j, msg', codedSendOf p.fecK cfg.capBlock
            (some (b / (p.fecK : ℕ), b % (p.fecK : ℕ))))
          ∈ sendsAt (adaptiveCodedSolution cfg p) w la n' cfg.sender := by
        rw [sendsAt_adaptive cfg p w la hat', ht']
        exact List.mem_map.2 ⟨_, hsend_step, rfl⟩
      have hlane' : msg'.lane = .audioRetx := by
        have hcand' := mem_handlerCands_of_mem_sends hsend_step
        set st' := hostAt cfg p w la n' cfg.sender
        have hctrl' : (handlerOutcome cfg p cfg.sender st'
            ⟨et, .received j (.feedback ep' miss' stats') (br'.sort (· ≤ ·)) stp'⟩).ctrl = [] := by
          unfold handlerOutcome stepReceived; dsimp only; rw [ite_eq_left rfl]
        unfold handlerCands at hcand'
        rw [ite_eq_left rfl, hctrl', List.map_nil, List.append_nil] at hcand'
        obtain ⟨a', ha'_aud, ha'_eq⟩ := List.mem_map.1 hcand'
        have hm'_eq : a'.2.1 = msg' := congrArg (fun z => z.2.1) ha'_eq
        set st0 := if st'.ticking then st' else { st' with epochStart := et }
        set st1 : HostState H R ℝ :=
          { st0 with held := addHeld p.cacheCap st0.held (br'.sort (· ≤ ·)) }
        have hp1 : arqPaced p st1 j et = true := by
          dsimp only [st1, st0]; split_ifs <;> exact hpaced'
        have haud_eq' : (handlerOutcome cfg p cfg.sender st'
            ⟨et, .received j (.feedback ep' miss' stats') (br'.sort (· ≤ ·)) stp'⟩).audio
            = ((retransmissionQueue st1 j miss').foldl
                (retransmissionStep cfg p st1 j et) ([], st1.lastRetx j)).1 := by
          unfold handlerOutcome stepReceived; dsimp only; rw [ite_eq_left rfl]
          rw [receiveFeedback_audio, hp1]; rfl
        rw [haud_eq'] at ha'_aud
        have hspec := foldl_retransmissionStep_spec cfg p st1 j et
          (retransmissionQueue st1 j miss') ([], st1.lastRetx j) (Nat.zero_le _)
          (fun _ h => absurd h List.not_mem_nil)
        exact hm'_eq ▸ (hspec.2.1 a' ha'_aud).2
      exact hnot_held (hretx_b_deliv n' hcd_hi ⟨msg', hlane', hsend_n'⟩)
    · rintro ⟨msg, hsend_φ⟩
      -- Show `msg.lane = .audioRetx` because `φ (m_step k)` handles a `.feedback`!
      obtain ⟨ep, miss, stats, cs, br, stp, hat⟩ := hsp.2.1
      have hsend' := hsend_φ
      rw [sendsAt_adaptive cfg p w la hat] at hsend'
      obtain ⟨c, hc_mem, hc_eq⟩ := List.mem_map.1 hsend'
      have hcand := mem_handlerCands_of_mem_sends hc_mem
      set st := hostAt cfg p w la (φ (m_step k)) cfg.sender
      set now := (w.clock cfg.sender).read
        ((adaptiveCodedSolution cfg p).eventTime w la (φ (m_step k)))
      have hctrl : (handlerOutcome cfg p cfg.sender st
          ⟨now, toObs (.received j (.feedback ep miss stats, cs) br stp)⟩).ctrl = [] := by
        dsimp only [toObs]; unfold handlerOutcome stepReceived; dsimp only; rw [ite_eq_left rfl]
      unfold handlerCands at hcand
      rw [ite_eq_left rfl, hctrl, List.map_nil, List.append_nil] at hcand
      obtain ⟨a, ha_aud, rfl⟩ := List.mem_map.1 hcand
      have hmsg_eq : a.2.1 = msg := congrArg (fun z => z.2.1) hc_eq
      set st0 := if st.ticking then st else { st with epochStart := now }
      set st1 : HostState H R ℝ :=
        { st0 with held := addHeld p.cacheCap st0.held (br.sort (· ≤ ·)) }
      have hp1 : arqPaced p st1 j now = true := by
        dsimp only [st1, st0]; split_ifs <;> exact hsp.2.2.1
      have haud_eq : (handlerOutcome cfg p cfg.sender st
          ⟨now, toObs (.received j (.feedback ep miss stats, cs) br stp)⟩).audio
          = ((retransmissionQueue st1 j miss).foldl
              (retransmissionStep cfg p st1 j now) ([], st1.lastRetx j)).1 := by
        dsimp only [toObs]; unfold handlerOutcome stepReceived; dsimp only; rw [ite_eq_left rfl]
        rw [receiveFeedback_audio, hp1]; rfl
      rw [haud_eq] at ha_aud
      have hspec := foldl_retransmissionStep_spec cfg p st1 j now (retransmissionQueue st1 j miss)
        ([], st1.lastRetx j) (Nat.zero_le _) (fun _ h => absurd h List.not_mem_nil)
      have hlane : msg.lane = .audioRetx := hmsg_eq ▸ (hspec.2.1 a ha_aud).2
      exact hnot_held (hretx_b_deliv (φ (m_step k)) hφ_le_hi ⟨msg, hlane, hsend_φ⟩)
  -- For each `k : Fin N_t`, extract a full batch `S k ⊆ U` of size `p.arqBatchCap`.
  have hbatch_ex : ∀ k : Fin N_t, ∃ S : Finset ℕ, S.card = p.arqBatchCap ∧ S ⊆ U ∧
      ∃ ep miss stats cs br stp n_fb l_fb,
        HandlesAt (adaptiveCodedSolution cfg p) w la (φ (m_step k)) cfg.sender
          (.received j (.feedback ep miss stats, cs) br stp)
        ∧ HandlesAt (adaptiveCodedSolution cfg p) w la n_fb j .timer
        ∧ (sendsAt (adaptiveCodedSolution cfg p) w la n_fb j)[l_fb]?
            = some (cfg.sender, .feedback ep miss stats, .raw ∅)
        ∧ w.network.deliver j cfg.sender
              ((adaptiveCodedSolution cfg p).eventTime w la n_fb)
              (numberAt (adaptiveCodedSolution cfg p) w la j cfg.sender n_fb l_fb)
            = some ((adaptiveCodedSolution cfg p).eventTime w la (φ (m_step k)))
        ∧ miss = (hostAt cfg p w la n_fb j).missing
        ∧ ∀ s ∈ S,
            s ∈ (handlerOutcome cfg p cfg.sender (hostAt cfg p w la (φ (m_step k)) cfg.sender)
              ⟨(w.clock cfg.sender).read
                  ((adaptiveCodedSolution cfg p).eventTime w la (φ (m_step k))),
                .received j (.feedback ep miss stats) (br.sort (· ≤ ·)) stp⟩).audio.map retxSeqOf
            ∧ s ∈ miss
            ∧ onRetxCooldown p.retxCooldown
                ((hostAt cfg p w la (φ (m_step k)) cfg.sender).lastRetx j)
                ((w.clock cfg.sender).read
                  ((adaptiveCodedSolution cfg p).eventTime w la (φ (m_step k))))
                s = false
            ∧ ∃ msg, msg.lane = .audioRetx ∧
                (j, msg, codedSendOf p.fecK cfg.capBlock
                  (some (s / (p.fecK : ℕ), s % (p.fecK : ℕ))))
                ∈ sendsAt (adaptiveCodedSolution cfg p) w la (φ (m_step k)) cfg.sender := by
    intro k
    have hmk : m_step k ∈ C_clean := Finset.mem_image.2 ⟨k, Finset.mem_univ k, rfl⟩
    have hsp := hφ_spec (m_step k) hmk
    obtain ⟨ep, miss, stats, cs, br, stp, n_fb, hat, hmiss_eq, hb_miss, hmiss_ge⟩ :=
      hpaced_miss hnot_held k (φ (m_step k)) hsp.1 hsp.2.1 hsp.2.2.2.1
    obtain ⟨n_fb', -, l_fb', hat_fb', hget_fb', hmiss_eq', hdel_fb'⟩ :=
      feedback_received_imp_timer_sent cfg p w la hj hat
    set st := hostAt cfg p w la (φ (m_step k)) cfg.sender
    set now := (w.clock cfg.sender).read
      ((adaptiveCodedSolution cfg p).eventTime w la (φ (m_step k)))
    have hcache := hcache_b (φ (m_step k))
      ((CodedSolution.eventTime_mono _ w la hsp.1).trans (hm_hi k))
      ⟨ep, miss, stats, cs, br, stp, hat⟩
      ⟨k, hsp.1, hsp.2.2.2.1⟩
    have hroom := always_hasRoom_audioRetx cfg p htick hwin w la j (φ (m_step k)) now
      hsp.2.2.1 le_rfl hmsg hfr
    rcases retx_sent_or_older_batch hb_miss hcache (hno_b k).1 hsp.2.2.1 hroom with
      ⟨msg, hmsg_b⟩ | ⟨S, hSc, hS⟩
    · exfalso
      apply (hno_b k).2
      refine ⟨msg, ?_⟩
      rw [sendsAt_adaptive cfg p w la hat]
      exact List.mem_map.2 ⟨_, hmsg_b, rfl⟩
    · -- Extract `s ∈ audio.map retxSeqOf` and `onRetxCooldown ... s = false` via `lastRetx`.
      have hinv := hostAt_lastRetx_inv cfg p htick hpace_win w la j hmsg hfr (φ (m_step k))
      obtain ⟨ts, -, hts_mem, hts_log, -⟩ := hinv.exists_ts
      have hle_now : ∀ x ∈ st.lastRetx j, x.2 + 3 * p.tick / 4 ≤ now := fun x hx => by
        rcases hts_log x.2 (hts_mem x hx) with ⟨y, hy, hy1⟩ | hold
        · have h1 := of_decide_eq_true (List.all_eq_true.1 hsp.2.2.1 y hy); linarith
        · linarith
      have hzero_now : ((st.lastRetx j).filter fun x => decide (x.2 = now)).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro x hx hdec; have := hle_now x hx; have : x.2 = now := of_decide_eq_true hdec; linarith
      have hcool_st := card_onCooldown_le_of_paced htick hinv
        (fun x hx => by have := hle_now x hx; linarith)
      set st0 := if st.ticking then st else { st with epochStart := now }
      set st1 : HostState H R ℝ :=
        { st0 with held := addHeld p.cacheCap st0.held (br.sort (· ≤ ·)) }
      have hp1 : arqPaced p st1 j now = true := by
        dsimp only [st1, st0]; split_ifs <;> exact hsp.2.2.1
      have hlr1 : st1.lastRetx j = st.lastRetx j := by dsimp only [st1, st0]; split_ifs <;> rfl
      have hstep1 : retransmissionStep cfg p st1 j now = retransmissionStep cfg p st j now := by
        dsimp only [st1, st0]; split_ifs <;> rfl
      have haud_eq : (handlerOutcome cfg p cfg.sender st
          ⟨now, .received j (.feedback ep miss stats) (br.sort (· ≤ ·)) stp⟩).audio
          = ((retransmissionQueue st j miss).foldl
              (retransmissionStep cfg p st j now) ([], st.lastRetx j)).1 := by
        unfold handlerOutcome stepReceived; dsimp only; rw [ite_eq_left rfl]
        rw [receiveFeedback_audio, hp1, ite_eq_left rfl, hlr1, hstep1]; rfl
      have haud_props := foldl_retransmissionStep_audio_props cfg p st j now hcap_big hcool_st
        (retransmissionQueue st j miss) ([], st.lastRetx j)
        (nodup_sortNat (List.nodup_dedup _)) (Nat.zero_le _)
        hinv.nodup_keys hinv.mono_time (fun x hx => by linarith [hle_now x hx])
        (fun _ h => Or.inl h) (by rw [hzero_now]; exact Nat.zero_le _)
        (fun _ h => absurd h List.not_mem_nil) (fun _ h => h)
      refine ⟨S, hSc,
        fun s hs => Finset.mem_Ico.2 ⟨hmiss_ge s (hS s hs).2.1 (hS s hs).1, (hS s hs).1⟩,
        ep, miss, stats, cs, br, stp, n_fb', l_fb', hat, hat_fb', hget_fb', hdel_fb',
        hmiss_eq', fun s hs => ?_⟩
      obtain ⟨hs_lt, hs_miss, msg, hmsg_s⟩ := hS s hs
      have hsend_s : (j, msg, codedSendOf p.fecK cfg.capBlock
            (some (s / (p.fecK : ℕ), s % (p.fecK : ℕ))))
          ∈ sendsAt (adaptiveCodedSolution cfg p) w la (φ (m_step k)) cfg.sender := by
        rw [sendsAt_adaptive cfg p w la hat]; exact List.mem_map.2 ⟨_, hmsg_s, rfl⟩
      have hcands_mem := mem_handlerCands_of_mem_sends hmsg_s
      have hctrl : (handlerOutcome cfg p cfg.sender st
          ⟨now, .received j (.feedback ep miss stats) (br.sort (· ≤ ·)) stp⟩).ctrl = [] := by
        unfold handlerOutcome stepReceived; dsimp only; rw [ite_eq_left rfl]
      have haud_mem : (j, msg, some (s / (p.fecK : ℕ), s % (p.fecK : ℕ)))
          ∈ (handlerOutcome cfg p cfg.sender st
              ⟨now, .received j (.feedback ep miss stats) (br.sort (· ≤ ·)) stp⟩).audio.map
              fun a => (a.1, a.2.1, some a.2.2) := by
        unfold handlerCands at hcands_mem
        rw [ite_eq_left rfl, hctrl, List.map_nil, List.append_nil] at hcands_mem
        exact hcands_mem
      obtain ⟨a, ha_aud, ha_eq⟩ := List.mem_map.1 haud_mem
      rw [haud_eq] at ha_aud
      obtain ⟨ha_cool, ha_dm⟩ := haud_props a ha_aud
      have ha22 : a.2.2 = (s / (p.fecK : ℕ), s % (p.fecK : ℕ)) :=
        Option.some.inj (congrArg (fun z => z.2.2) ha_eq)
      have hseq_eq : retxSeqOf a = s := by
        have h1 : retxSeqOf a / (p.fecK : ℕ) = s / (p.fecK : ℕ) :=
          congrArg Prod.fst (ha_dm.symm.trans ha22)
        have h2 : retxSeqOf a % (p.fecK : ℕ) = s % (p.fecK : ℕ) :=
          congrArg Prod.snd (ha_dm.symm.trans ha22)
        have h3 := Nat.div_add_mod (retxSeqOf a) (p.fecK : ℕ)
        have h4 := Nat.div_add_mod s (p.fecK : ℕ)
        rw [← h3, ← h4, h1, h2]
      rw [hseq_eq] at ha_cool
      have hlane_msg : msg.lane = .audioRetx := by
        have ha21 : a.2.1 = msg := congrArg (fun z => z.2.1) ha_eq
        have hfl : ∀ (q : List ℕ) (acc : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)),
            (∀ x ∈ acc.1, x.2.1.lane = .audioRetx) →
            ∀ x ∈ (q.foldl (retransmissionStep cfg p st j now) acc).1,
              x.2.1.lane = .audioRetx := by
          intro q; induction q with
          | nil => intro _ hacc; exact hacc
          | cons u q ihq =>
            intro acc hacc x hx; rw [List.foldl_cons] at hx
            refine ihq _ (fun y hy => ?_) x hx
            unfold retransmissionStep at hy; split_ifs at hy
            · cases hfind : st.cache.find?
                  (fun e => decide (e.1 = u ∧ now - e.2.2.1 ≤ p.maxLat)) with
              | none => rw [hfind] at hy; exact hacc y hy
              | some e =>
                rw [hfind] at hy
                rcases List.mem_append.1 hy with h1 | h1
                · exact hacc y h1
                · rw [List.mem_singleton.1 h1]; rfl
            · exact hacc y hy
        rw [← ha21]
        exact hfl _ ([], st.lastRetx j) (fun _ h => absurd h List.not_mem_nil) a ha_aud
      refine ⟨by rw [haud_eq]; exact List.mem_map.2 ⟨a, ha_aud, hseq_eq⟩, hs_miss, ha_cool,
        msg, hlane_msg, hsend_s⟩
  let S : Fin N_t → Finset ℕ := fun k => (hbatch_ex k).choose
  -- Prove pairwise disjointness of `S k₁` and `S k₂` (`k₁ < k₂`):
  -- * `k₂ = k₁ + 1`: by `onRetxCooldown_preserved_of_paced`!
  -- * `k₂ ≥ k₁ + 2`: by `hmid_deliv` + `receiver_not_missing_of_brought`!
  have hdisj : Pairwise fun k₁ k₂ : Fin N_t => Disjoint (S k₁) (S k₂) := by
    intro k₁ k₂ hne
    wlog hlt : k₁ < k₂ generalizing k₁ k₂
    · exact (this (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))).symm
    refine Finset.disjoint_left.2 fun s hs₁ hs₂ => ?_
    have hsp1 := hφ_spec (m_step k₁) (Finset.mem_image.2 ⟨k₁, Finset.mem_univ k₁, rfl⟩)
    have hsp2 := hφ_spec (m_step k₂) (Finset.mem_image.2 ⟨k₂, Finset.mem_univ k₂, rfl⟩)
    have hφ_lt : φ (m_step k₁) < φ (m_step k₂) := by
      have hread_lt : (w.clock cfg.sender).read
            ((adaptiveCodedSolution cfg p).eventTime w la (φ (m_step k₁)))
          < (w.clock cfg.sender).read
            ((adaptiveCodedSolution cfg p).eventTime w la (φ (m_step k₂))) := by
        have hsep := hm_sep k₁ k₂ hlt
        linarith [hsp1.2.2.2.2, hsp2.2.2.2.1]
      by_contra hge
      have hle := (w.clock cfg.sender).strictMono.monotone
        (CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la (not_lt.1 hge))
      linarith
    obtain ⟨-, hS1U, ep₁, miss₁, stats₁, cs₁, br₁, stp₁, n_fb₁, -, hat₁, -, -, -, -, hall₁⟩ :=
      (hbatch_ex k₁).choose_spec
    obtain ⟨-, -, ep₂, miss₂, stats₂, cs₂, br₂, stp₂, n_fb₂, l_fb₂, hat₂, hat_fb₂, hget_fb₂,
      hdel_fb₂, hmiss₂, hall₂⟩ :=
      (hbatch_ex k₂).choose_spec
    obtain ⟨h1_aud, -, -, h1_send⟩ := hall₁ s hs₁
    obtain ⟨-, h2_miss, h2_cool, -⟩ := hall₂ s hs₂
    have hsU := Finset.mem_Ico.1 (hS1U hs₁)
    by_cases hadj : k₁.val + 1 = k₂.val
    · have hdt : (w.clock cfg.sender).read
            ((adaptiveCodedSolution cfg p).eventTime w la (φ (m_step k₂)))
          - (w.clock cfg.sender).read
            ((adaptiveCodedSolution cfg p).eventTime w la (φ (m_step k₁)))
          ≤ p.retxCooldown := by
        have hcd := hcd_step k₁ k₂ hadj
        linarith [hsp1.2.2.2.1, hsp2.2.2.2.2]
      have hcool_t := onRetxCooldown_preserved_of_paced cfg p htick hpace_win w la j hmsg hfr
        hcap_big hφ_lt hat₁ hsp1.2.2.1 h1_aud hdt
      rw [h2_cool] at hcool_t
      exact Bool.noConfusion hcool_t
    · have hgap : k₁.val + 2 ≤ k₂.val := by
        have : k₁.val < k₂.val := hlt; omega
      obtain ⟨n_arr, orig, seq, first, cr, tl, fr, inf, cs_a, br_a, stp_a, harr_lt, hat_a, hs_br⟩ :=
        hmid_deliv k₁ k₂ hgap (φ (m_step k₁)) hsp1.1 (φ (m_step k₂)) hsp2.1
          hsp1.2.2.2.1 hsp2.2.2.2.1 n_fb₂ l_fb₂ ep₂ miss₂ stats₂ cs₂ br₂ stp₂ hat₂ hat_fb₂
          hget_fb₂ hdel_fb₂ hmiss₂
          s hsU.2 hsU.1 ⟨ep₁, miss₁, stats₁, cs₁, br₁, stp₁, hat₁⟩ h1_send
      have hnot_miss := (receiver_not_missing_of_brought cfg p w la hj hcb hat_a hs_br n_fb₂
        harr_lt).2
      rw [← hmiss₂] at hnot_miss
      exact hnot_miss h2_miss
  have hcard_ge : p.arqBatchCap * N_t ≤ U.card :=
    card_ge_mul_of_disjoint_batches (fun k => (hbatch_ex k).choose_spec.1)
      (fun k => (hbatch_ex k).choose_spec.2.1) hdisj
  have hU_le : U.card ≤ M_abs := by
    rw [hU_def, Nat.card_Ico]; omega
  have hprod : p.arqBatchCap * N_t = N_t * p.arqBatchCap := Nat.mul_comm _ _
  have hpos : 0 < N_t * p.arqBatchCap := Nat.mul_pos hNt hbatch_pos
  omega

end WiredDetClosure

end Unisono.Solutions.Adaptive


