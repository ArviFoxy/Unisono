/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.StreamingLevelLower

/-!
# Measurable Stage-1 observables and additive horizon bounds in `StreamingWorld`

Provides the exact building blocks for the **true additive** end-to-end lower
bound combining Stage 1 (peer-graph Bayes asymmetry floor on `c.sync`), Stage 2
(remote joint level-disturbance floor), and Stage 3 (local receiver-xrun floor)
at the **same deterministic horizon `T n`** before passing to `limsup`:

* `syncWeights`, `maxSyncFrameCost`, `syncMissCoeff`, `syncMissWeight`,
  `e2eLevelCap`, `effMissedWeightE2E`, `localMissedWeightE2E`,
  `endToEndLowerFloor`, `endToEndLowerFloorUncapped`: exact definitions of the
  additive lower bound and its `O(1 / m.rate)` effective-weight adjustments.
* `captureAt_lt_outAt_any`: unconditional causality `captureAt ⌊x⌋₊ < outAt r k`
  for **every** speaker `r` (local or remote).
* `levelThreshold`, `local_tail_level_bound`, `remote_tail_level_bound`:
  deterministic-horizon accounting showing that unplayed frames `n < F_cap(T)`
  are paid at the exact same horizon `T` by `excessLvlSumSG` / `localFrameLvlSG`
  plus `syncMissWeight * missedBefore`, with **zero** `exists_time_paid_rates`
  subsequence and only `O(1 / m.rate)` missed-sample reservation.
* `StallSet`, `asymHorizonObs`, `measurable_asymHorizonObs`: measurable,
  uniformly `O(T)`-bounded Stage-1 horizon observable that is **completely
  disjoint** from `remoteHorizonObs` + `localHorizonObs` in `World.cost`.
* `asym_horizon_liminf_ge`: `interiorProb * bayesAsymRisk(syncWeights c)
  ≤ liminf_n ∫⁻ ω, asymHorizonObs n (D ω) / T n ∂P` via `lintegral_gaugeFiber_le`
  and ordinary Fatou.
-/

@[expose] public noncomputable section

namespace Unisono.Spec.StreamingWorld

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open GenerativeWorld (Orientation refOrientation pairOf refOrientation_pairOf Tame)

variable {H : Type} {R : ℕ}

/-! ## 1. Sync-only weights and additive end-to-end floor definitions -/

/-- Sync-only restriction of `c : Weights` (zeroing `latency`, `tracking`,
`roughness`, `discontinuities` so Stage 1 does not overlap Stage 2's
`latency`/`tracking` terms). -/
def syncWeights (c : Weights) : Weights where
  sync := c.sync
  latency := 0
  tracking := 0
  roughness := 0
  missed := c.missed
  discontinuities := 0

/-- Maximum sync-only asymmetry frame cost `4 * c.sync * (maxHostRtt m f)^2`. -/
def maxSyncFrameCost [Fintype H] (m : Told H R) (f : Member m) (c : Weights) : ℝ :=
  maxAsymFrameCost m f (syncWeights c)

theorem maxSyncFrameCost_nonneg [Fintype H] (m : Told H R) (f : Member m) (c : Weights) :
    0 ≤ maxSyncFrameCost m f c :=
  maxAsymFrameCost_nonneg m f (syncWeights c)

/-- Dimensionless multiplier on `R * maxSyncFrameCost * exp η / m.rate` reserved
from `c.missed` to pay for unplayed frames, local new-ground tails, and stalled
runs in Stage 1. -/
def syncMissCoeff (u : ℝ) : ℝ :=
  max 12 (4 + ((1 + 2 * (1 - u)) / (1 - u)) * (2 + 1 / (1 - u)))

theorem syncMissCoeff_ge_12 (u : ℝ) : 12 ≤ syncMissCoeff u := le_max_left _ _

theorem syncMissCoeff_pos (u : ℝ) : 0 < syncMissCoeff u :=
  lt_of_lt_of_le (by norm_num) (syncMissCoeff_ge_12 u)

/-- `O(1 / m.rate)` missed-sample weight reserved from `c.missed` for Stage 1's
unplayed-frame and stall accounting (vanishes as `m.rate → ∞`). -/
def syncMissWeight [Fintype H] (m : Told H R) (f : Member m) (c : Weights) (u : ℝ) : ℝ :=
  2 * syncMissCoeff u * (R : ℝ) * maxSyncFrameCost m f c * Real.exp m.clockTolerance / m.rate

theorem syncMissWeight_nonneg [Fintype H] (m : Told H R) (f : Member m) (c : Weights) (u : ℝ) :
    0 ≤ syncMissWeight m f c u := by
  unfold syncMissWeight
  have h1 : 0 ≤ syncMissCoeff u := (syncMissCoeff_pos u).le
  have h2 : 0 ≤ maxSyncFrameCost m f c := maxSyncFrameCost_nonneg m f c
  have h3 : 0 < m.rate := m.rate_pos
  positivity

/-- Total remote level cap `C_lvl + 2 * R * maxSyncFrameCost`: the slice `[0, C_lvl]`
feeds Stage 2 identically, and `(C_lvl, C_lvl + 2 * R * C_sync]` feeds Stage 1's
excess-buffer tail bound with zero overlap. -/
def e2eLevelCap [Fintype H] (m : Told H R) (f : Member m) (c : Weights) (C_lvl : ℝ) : ℝ :=
  C_lvl + 2 * (R : ℝ) * maxSyncFrameCost m f c

theorem e2eLevelCap_ge [Fintype H] (m : Told H R) (f : Member m) (c : Weights) (C_lvl : ℝ) :
    C_lvl ≤ e2eLevelCap m f c C_lvl := by
  unfold e2eLevelCap
  have h1 : 0 ≤ (R : ℝ) * maxSyncFrameCost m f c :=
    mul_nonneg (Nat.cast_nonneg R) (maxSyncFrameCost_nonneg m f c)
  linarith

/-- Remaining remote missed-sample weight for Stage 2 after deducting both the
`O(1 / m.rate)` bridge overhead (at `e2eLevelCap`) and `syncMissWeight`. -/
def effMissedWeightE2E [Fintype H] (m : Told H R) (f : Member m) (c : Weights)
    (C_lvl u : ℝ) : ℝ :=
  effMissedWeight m c (e2eLevelCap m f c C_lvl) u - syncMissWeight m f c u

/-- Remaining local missed-sample weight for Stage 3 after deducting the
`O(1 / m.rate)` Stage-1 reservation `syncMissWeight`. -/
def localMissedWeightE2E [Fintype H] (m : Told H R) (f : Member m) (c : Weights) (u : ℝ) : ℝ :=
  (c.missed : ℝ) - syncMissWeight m f c u

theorem effMissedWeightE2E_le_local [Fintype H] (m : Told H R) (f : Member m) (c : Weights)
    {C_lvl u : ℝ} (hC : 0 ≤ C_lvl) (hu1 : u < 1) :
    effMissedWeightE2E m f c C_lvl u ≤ localMissedWeightE2E m f c u := by
  unfold effMissedWeightE2E localMissedWeightE2E effMissedWeight
  have hCtot : 0 ≤ e2eLevelCap m f c C_lvl := hC.trans (e2eLevelCap_ge m f c C_lvl)
  have hbr : 0 ≤ (bridgeMissCoeff m.clockTolerance u + Real.exp m.clockTolerance)
      * e2eLevelCap m f c C_lvl / m.rate :=
    div_nonneg (mul_nonneg (add_nonneg (bridgeMissCoeff_nonneg _ hu1) (Real.exp_pos _).le) hCtot)
      m.rate_pos.le
  linarith

/-- **True additive end-to-end lower bound floor** in `StreamingWorld`:
exact sum of the peer-graph Bayes sync-asymmetry floor and the speaker-averaged
joint level-disturbance + local receiver-xrun floor (zero double-counting). -/
def endToEndLowerFloor [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c : Weights) (u C_lvl : ℝ) : ℝ≥0∞ :=
  interiorProb m f * bayesAsymRisk m f (syncWeights c)
    + jointLevelAndRxFloor m f c (effMissedWeightE2E m f c C_lvl u)
        (localMissedWeightE2E m f c u) u C_lvl

/-- Uncapped version of `endToEndLowerFloor`. -/
def endToEndLowerFloorUncapped [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c : Weights) (u C_lvl : ℝ) : ℝ≥0∞ :=
  interiorProb m f * bayesAsymRisk m f (syncWeights c)
    + jointLevelAndRxFloorUncapped m f c (effMissedWeightE2E m f c C_lvl u)
        (localMissedWeightE2E m f c u) u

/-! ## 2. Unconditional causality, level threshold, and deterministic-horizon tail bounds -/

/-- **Unconditional causality for every speaker (local or remote):**
whenever output sample `k` of speaker `r` plays source position `x`,
`captureAt ⌊x⌋₊ < outAt r k`. -/
theorem captureAt_lt_outAt_any [DecidableEq H] {m : Told H R} {f : Member m}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) {d : Draw H R} (hd : d.Regular f)
    {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+)
    (hframes : σ.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender)
    {r : Fin R} {k : ℕ} {x : ℝ}
    (hplay : σ.plays (drawWorld m f hex d hd) lookahead r k = some x) :
    d.captureAt f ⌊x⌋₊ < d.outAt f r k := by
  set w := drawWorld m f hex d hd
  have hx0 : 0 ≤ x := σ.nonneg_of_plays w lookahead hplay
  obtain ⟨b, step, hkb, hasked_le, hearly, hheld⟩ :=
    exists_asked_of_plays_some σ w lookahead hplay
  have hout_gt : (w.speaker r).asked b < (w.speaker r).out k := by
    by_contra hle
    have hnone := σ.plays_eq_none_of_out_le w lookahead hkb (not_lt.mp hle)
    rw [hplay] at hnone; exact absurd hnone (by simp)
  -- Frame `⌊x⌋₊` is within `lookahead` of `x`, so `w.host r` holds it at step `step`.
  have hmem_held : ⌊x⌋₊ ∈ (σ.states w lookahead step).held (w.host r) := by
    have hp := σ.plays_of_asked_step_of_lt w lookahead hasked_le hearly hkb hout_gt
    rw [hplay, hheld] at hp
    unfold playable at hp
    simp only at hp
    split_ifs at hp with hok
    have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
    have hlt1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have hla : (1 : ℝ) ≤ ((lookahead : ℕ) : ℝ) := by exact_mod_cast lookahead.pos
    exact hok.2 ⌊x⌋₊ (by rw [abs_lt]; constructor <;> linarith)
  -- Obtain the earlier step `i < step` when `w.host r` received/was handed frame `⌊x⌋₊`.
  obtain ⟨e, he, hne⟩ := (σ.mem_held_iff w lookahead step (w.host r) ⌊x⌋₊).mp hmem_held
  obtain ⟨i, hi, t, obs, hi', rfl⟩ := σ.handled_of_mem_views w lookahead he
  set c := ⌊x⌋₊ / m.devBlockSize none
  have hmem_blk : ⌊x⌋₊ ∈ w.source.block c := by
    unfold CaptureDevice.block
    rw [List.mem_range'_1]
    have h1 : w.source.first c = c * m.devBlockSize none := rfl
    have h2 : w.source.first (c + 1) = (c + 1) * m.devBlockSize none := rfl
    rw [h1, h2]
    have hdiv : c * m.devBlockSize none ≤ ⌊x⌋₊ := Nat.div_mul_le_self ⌊x⌋₊ (m.devBlockSize none)
    have hlt : ⌊x⌋₊ < c * m.devBlockSize none + m.devBlockSize none :=
      Nat.lt_div_mul_add (m.devBlockSize_pos none)
    have hmul : (c + 1) * m.devBlockSize none = c * m.devBlockSize none + m.devBlockSize none := by ring
    omega
  have hinv := (σ.frame_times_of_earliest w lookahead (E := fun _ T => T)
    (fun _ _ _ _ ha _ hT => hT.trans (w.network.after _ _ _ _ _ ha).le)
    (fun _ _ => le_rfl) hframes hmem_blk step).1 i hi (w.host r) t obs hi' hne
  have hhanded_le_t : w.source.handed c ≤ t := by
    by_cases hh : w.host r = w.sender
    · simpa [hh] using hinv
    · simpa [hh] using hinv
  have ht_le_asked : t ≤ (w.speaker r).asked b := by
    have h1 := σ.eventTime_mono w lookahead hi.le
    rw [σ.handled_time w lookahead hi'] at h1
    have h2 : σ.eventTime w lookahead step = (w.speaker r).asked b := by
      unfold Solution.eventTime; rw [hearly]; rfl
    linarith
  have hcap_le_handed : d.captureAt f ⌊x⌋₊ ≤ w.source.handed c := by
    have hc_last : ⌊x⌋₊ ≤ (c + 1) * m.devBlockSize none - 1 := by
      have hlt : ⌊x⌋₊ < c * m.devBlockSize none + m.devBlockSize none :=
        Nat.lt_div_mul_add (m.devBlockSize_pos none)
      have hmul : (c + 1) * m.devBlockSize none = c * m.devBlockSize none + m.devBlockSize none := by ring
      omega
    have h1 : d.captureAt f ⌊x⌋₊ ≤ d.captureAt f ((c + 1) * m.devBlockSize none - 1) :=
      (hd.deviceTime_strict none _).monotone
        (div_le_div_of_nonneg_right (by exact_mod_cast hc_last) m.rate_pos.le)
    exact h1.trans (w.source.handed_after c)
  exact lt_of_le_of_lt (hcap_le_handed.trans (hhanded_le_t.trans ht_le_asked)) hout_gt

/-- Latency threshold `L` above which `levelPenalty c target 0 L ≥ M_val`. -/
def levelThreshold (c : Weights) (target M_val : ℝ) : ℝ :=
  if 0 < (c.latency : ℝ) then max 0 (M_val / (c.latency : ℝ))
  else if 0 < (c.tracking : ℝ) then max 0 target + Real.sqrt (max 0 M_val / (c.tracking : ℝ))
  else 0

theorem levelThreshold_nonneg (c : Weights) (target M_val : ℝ) :
    0 ≤ levelThreshold c target M_val := by
  unfold levelThreshold
  split_ifs
  · exact le_max_left _ _
  · exact add_nonneg (le_max_left _ _) (Real.sqrt_nonneg _)
  · exact le_rfl

theorem levelPenalty_ge_of_ge_threshold (c : Weights) (target M_val : ℝ)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    {L : ℝ} (hL : levelThreshold c target M_val ≤ L) :
    M_val ≤ levelPenalty c target 0 L := by
  unfold levelPenalty
  unfold levelThreshold at hL
  rw [zero_add]
  by_cases hlat : 0 < (c.latency : ℝ)
  · rw [ite_eq_left hlat] at hL
    have hL0 : M_val / (c.latency : ℝ) ≤ L := (le_max_right _ _).trans hL
    have h1 : M_val ≤ (c.latency : ℝ) * L := by
      have := (div_le_iff₀ hlat).mp hL0; linarith
    have h2 : 0 ≤ (c.tracking : ℝ) * (L - target) ^ 2 :=
      mul_nonneg c.tracking.coe_nonneg (sq_nonneg _)
    linarith
  · rw [ite_eq_right hlat] at hL
    have htrk : 0 < (c.tracking : ℝ) := hpos.resolve_left hlat
    rw [ite_eq_left htrk] at hL
    have hsq_ge : Real.sqrt (max 0 M_val / (c.tracking : ℝ)) ≤ L - target := by
      have : target ≤ max 0 target := le_max_right _ _
      linarith
    have hsq_nn : 0 ≤ Real.sqrt (max 0 M_val / (c.tracking : ℝ)) := Real.sqrt_nonneg _
    have harg_nn : 0 ≤ max 0 M_val / (c.tracking : ℝ) :=
      div_nonneg (le_max_left _ _) htrk.le
    have hsq2 : max 0 M_val / (c.tracking : ℝ) ≤ (L - target) ^ 2 := by
      calc max 0 M_val / (c.tracking : ℝ)
          = (Real.sqrt (max 0 M_val / (c.tracking : ℝ))) ^ 2 := (Real.sq_sqrt harg_nn).symm
        _ ≤ (L - target) ^ 2 := by nlinarith
    have h1 : max 0 M_val ≤ (c.tracking : ℝ) * (L - target) ^ 2 := by
      have := (div_le_iff₀ htrk).mp hsq2; linarith
    have hlat0 : (c.latency : ℝ) = 0 := le_antisymm (not_lt.mp hlat) c.latency.coe_nonneg
    rw [hlat0, zero_mul, zero_add]
    exact (le_max_right 0 M_val).trans h1

/-- Elementary step-count bound from `NewGround.le_card_newFrames` + `replay_le_missed`
+ `le_continuousBefore_add`: for any stretch `[a, b)`, the length `b - a` is controlled
by `(1 / (1 - u)) * (newFrames p a b).card + (syncMissCoeff u - 4) * missedBefore p (b + 1) + 2 / (1 - u)`. -/
theorem stretch_le_newFrames_add_missed {p : ℕ → Option ℝ} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hpos : ∀ k x, p k = some x → 0 ≤ x)
    (hstep : ∀ k x y, p k = some x → p (k + 1) = some y → x < y → y < x + 2 → x + (1 - u) ≤ y)
    {a b : ℕ} (hab : a ≤ b) :
    ((b : ℝ) - a) ≤ (1 / (1 - u)) * ((newFrames p a b).card : ℝ)
      + ((1 + 2 * (1 - u)) / (1 - u)) * (2 + 1 / (1 - u)) * (missedBefore p (b + 1) : ℝ)
      + (1 + (1 - u)) / (1 - u) := by
  set s : ℝ := 1 - u
  have hs0 : 0 < s := sub_pos.mpr hu1
  have hs1 : s ≤ 1 := by dsimp only [s]; linarith
  have hcard := le_card_newFrames (plays := p) hs0.le hstep hab
  have hrep_eq := newGroundCount_add_replay (plays := p) b hab
  have hcont_b := le_continuousBefore_add p b
  have hcont_a : continuousBefore p a ≤ a := continuousBefore_le p a
  have hmiss_mono := missedBefore_mono p (Nat.le_succ b)
  have hrep_le := replay_le_missed (plays := p) (s := s) hpos hstep b
  have hmax_ge : (lastPlayed p (b + 1)).getD 0 ≤ maxPlayed p (b + 1) := by
    cases hl : lastPlayed p (b + 1) with
    | none => simp [maxPlayed_nonneg]
    | some L =>
      obtain ⟨ht, hk⟩ := lastPlayed_some hl
      simp only [Option.getD_some]
      exact le_maxPlayed hk (by omega)
  have hrep_b : (replayBefore p b : ℝ) ≤ (1 / s) * (missedBefore p (b + 1) : ℝ) := by
    have h1 : s * (replayBefore p b : ℝ) ≤ (missedBefore p (b + 1) : ℝ) := by linarith
    have h2 : (replayBefore p b : ℝ) ≤ (missedBefore p (b + 1) : ℝ) / s :=
      (le_div_iff₀ hs0).mpr (by linarith)
    linarith [show (missedBefore p (b + 1) : ℝ) / s = (1 / s) * (missedBefore p (b + 1) : ℝ) by ring]
  have hgap : (b : ℝ) - a - (newGroundCount p a b : ℝ)
      ≤ (2 + 1 / s) * (missedBefore p (b + 1) : ℝ) := by
    have h1 : (b : ℝ) - (continuousBefore p b : ℝ) ≤ 2 * (missedBefore p (b + 1) : ℝ) := by
      have hcb : (b : ℝ) ≤ (continuousBefore p b : ℝ) + (missedBefore p b : ℝ)
          + (missedBefore p (b + 1) : ℝ) := by exact_mod_cast hcont_b
      have hmm : (missedBefore p b : ℝ) ≤ (missedBefore p (b + 1) : ℝ) := by exact_mod_cast hmiss_mono
      linarith
    have h2 : (newGroundCount p a b : ℝ) + (replayBefore p b : ℝ) + (continuousBefore p a : ℝ)
        = (continuousBefore p b : ℝ) + (replayBefore p a : ℝ) := by exact_mod_cast hrep_eq
    have hca : (continuousBefore p a : ℝ) ≤ (a : ℝ) := by exact_mod_cast hcont_a
    have hra : (0 : ℝ) ≤ (replayBefore p a : ℝ) := Nat.cast_nonneg _
    linarith
  have hmul : s * ((b : ℝ) - a)
      ≤ ((newFrames p a b).card : ℝ)
        + (1 + 2 * s) * ((2 + 1 / s) * (missedBefore p (b + 1) : ℝ)) + (1 + s) := by
    have h12 : 0 ≤ 1 + 2 * s := by linarith
    have h2 := mul_le_mul_of_nonneg_left hgap h12
    linarith
  have hdiv := (div_le_div_iff_of_pos_right hs0).mpr hmul
  have hlhs : s * ((b : ℝ) - a) / s = (b : ℝ) - a := by field_simp [hs0.ne']
  rw [hlhs] at hdiv
  refine hdiv.trans_eq ?_
  field_simp [hs0.ne']

/-- For every frame `n ∈ newFrames p a b`, there is a step `k ∈ [a, b)` where
`n` is FIRST covered (`playTime` lies in `[outAt k, outAt (k+1)]`), `n ≤ ⌊x_k⌋₊ + 2`,
and `n ≤ ⌊y_k⌋₊`. -/
theorem playTime_of_mem_newFrames {p : ℕ → Option ℝ} {out : ℕ → Time}
    (hout_mono : Monotone out) {a b n : ℕ} (hn : n ∈ newFrames p a b) :
    ∃ k x y, a ≤ k ∧ k < b ∧ p k = some x ∧ p (k + 1) = some y
      ∧ x < y ∧ y < x + 2 ∧ (n : ℝ) ≤ y ∧ n ≤ ⌊x⌋₊ + 2
      ∧ ∃ t, Spec.playTime out p n = some t ∧ out k ≤ t := by
  classical
  obtain ⟨k, hak, hkb, hng, hlo, hhi⟩ := exists_of_mem_newFrames a b n hn
  obtain ⟨x, y, hx, hy, hxy, hy2, hmy⟩ := hng
  have hmax_k1 : maxPlayed p (k + 1 + 1) = y := NewGround.maxPlayed_eq ⟨x, y, hx, hy, hxy, hy2, hmy⟩ hy
  rw [hmax_k1] at hhi
  have hx_le : x ≤ maxPlayed p (k + 1) := le_maxPlayed hx (Nat.lt_succ_self k)
  have hcov_k : Covers p k n := ⟨x, y, hx, hy, hxy, hy2, (hx_le.trans_lt hlo).le, hhi⟩
  -- `k` is the FIRST step covering `n`!
  have hmin : ∀ j < k, ¬ Covers p j n := by
    intro j hjk ⟨_, z, _, hz, _, _, _, hnz⟩
    have hzm : z ≤ maxPlayed p (k + 1) := le_maxPlayed hz (by omega)
    linarith
  have hex : ∃ j, Covers p j n := ⟨k, hcov_k⟩
  have hfind : Nat.find hex = k := by
    refine le_antisymm (Nat.find_min' hex hcov_k) ?_
    by_contra hlt
    exact hmin (Nat.find hex) (not_le.mp hlt) (Nat.find_spec hex)
  have hpt : Spec.playTime out p n
      = some (out k + ((n : ℝ) - x) / (y - x) * (out (k + 1) - out k)) := by
    unfold Spec.playTime
    rw [dite_eq_left hex, hfind, hx, hy]
  have hfrac_nn : 0 ≤ ((n : ℝ) - x) / (y - x) * (out (k + 1) - out k) :=
    mul_nonneg (div_nonneg (by linarith) (by linarith)) (sub_nonneg.mpr (hout_mono (Nat.le_succ k)))
  have hnx : n ≤ ⌊x⌋₊ + 2 := by
    have h1 : (n : ℝ) < (⌊x⌋₊ : ℝ) + 3 := by
      have hx_lt := Nat.lt_floor_add_one x
      linarith
    have h2 : (n : ℝ) < ((⌊x⌋₊ + 3 : ℕ) : ℝ) := by push_cast; linarith
    have h3 : n < ⌊x⌋₊ + 3 := by exact_mod_cast h2
    omega
  exact ⟨k, x, y, hak, hkb, hx, hy, hxy, hy2, hhi, hnx,
    out k + ((n : ℝ) - x) / (y - x) * (out (k + 1) - out k), hpt, by linarith⟩

/-! ## 3. Measurable Stage-1 observables (`StallSet`, `frameCapSyncSG`, `excessLvlSumSG`, `localFrameLvlSG`, `missedSumSG`, `asymHorizonObs`) -/

/-- Measurable event that at least one speaker stops playing forever.
Contains every Zeno (stalled) draw outside the comparison null set `N`. -/
def StallSet (S : Fin R → ℕ → Set (Draw H R)) : Set (Draw H R) :=
  {d | ∃ r : Fin R, ∃ K₀ : ℕ, ∀ k ≥ K₀, d ∉ S r k}

theorem measurableSet_stallSet {S : Fin R → ℕ → Set (Draw H R)}
    (hSm : ∀ r k, MeasurableSet (S r k)) : MeasurableSet (StallSet S) := by
  have heq : StallSet S = ⋃ r : Fin R, ⋃ K₀ : ℕ, ⋂ k ≥ K₀, (S r k)ᶜ := by
    ext d; simp [StallSet]
  rw [heq]
  exact MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun K₀ =>
    MeasurableSet.biInter (Set.to_countable _) fun k _ => (hSm r k).compl

/-- Measurability of `(Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome` and `.getD 0`. -/
private theorem measurable_playTimeSG {m : Told H R} (f : Member m)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k))
    (r : Fin R) (n : ℕ) :
    MeasurableSet {d : Draw H R | (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome}
    ∧ Measurable fun d : Draw H R => (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 := by
  classical
  have hcont : ∀ k, MeasurableSet {d : Draw H R | PlaysContinuously (playsSG S G d r) k} := fun k => by
    have heq : {d : Draw H R | PlaysContinuously (playsSG S G d r) k}
        = S r k ∩ S r (k + 1) ∩ {d | G r k d < G r (k + 1) d}
          ∩ {d | G r (k + 1) d < G r k d + 2} := by
      ext d; simp only [PlaysContinuously, playsSG, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, y, hx, hy, h1, h2⟩
        by_cases hSk : d ∈ S r k <;> by_cases hSk1 : d ∈ S r (k + 1) <;> simp_all
      · rintro ⟨⟨⟨hSk, hSk1⟩, h1⟩, h2⟩
        exact ⟨G r k d, G r (k + 1) d, by simp [hSk], by simp [hSk1], h1, h2⟩
    rw [heq]
    exact (((hSm r k).inter (hSm r (k + 1))).inter (measurableSet_lt (hGm r k) (hGm r (k + 1)))).inter
      (measurableSet_lt (hGm r (k + 1)) ((hGm r k).add measurable_const))
  let cov : ℕ → Set (Draw H R) := fun k => {d | Covers (playsSG S G d r) k n}
  have hcov : ∀ k, MeasurableSet (cov k) := fun k => by
    have heq : cov k = {d | PlaysContinuously (playsSG S G d r) k}
        ∩ {d | G r k d ≤ (n : ℝ)} ∩ {d | (n : ℝ) ≤ G r (k + 1) d} := by
      ext d; simp only [cov, Covers, PlaysContinuously, playsSG, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, y, hx, hy, h1, h2, h3, h4⟩
        by_cases hSk : d ∈ S r k <;> by_cases hSk1 : d ∈ S r (k + 1) <;> simp_all
      · rintro ⟨⟨⟨x, y, hx, hy, h1, h2⟩, h3⟩, h4⟩
        by_cases hSk : d ∈ S r k <;> by_cases hSk1 : d ∈ S r (k + 1) <;> simp_all
    rw [heq]
    exact ((hcont k).inter (measurableSet_le (hGm r k) measurable_const)).inter
      (measurableSet_le measurable_const (hGm r (k + 1)))
  let firstSet : ℕ → Set (Draw H R) := fun k => cov k ∩ ⋂ j < k, (cov j)ᶜ
  have hfirst : ∀ k, MeasurableSet (firstSet k) := fun k =>
    (hcov k).inter (MeasurableSet.biInter (Set.to_countable _) fun j _ => (hcov j).compl)
  let valAt : ℕ → Draw H R → ℝ := fun k d =>
    d.outAtM f r k + ((n : ℝ) - G r k d) / (G r (k + 1) d - G r k d)
      * (d.outAtM f r (k + 1) - d.outAtM f r k)
  have hval : ∀ k, Measurable (valAt k) := fun k =>
    (measurable_outAtM f r k).add
      (((measurable_const.sub (hGm r k)).div ((hGm r (k + 1)).sub (hGm r k))).mul
        ((measurable_outAtM f r (k + 1)).sub (measurable_outAtM f r k)))
  have hpt_eq : ∀ d,
      ((Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome ↔ ∃ k, d ∈ firstSet k)
      ∧ (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0
          = limsup (fun N : ℕ => ∑ k ∈ Finset.range N, if d ∈ firstSet k then valAt k d else 0)
              atTop := by
    intro d
    by_cases hex : ∃ k, Covers (playsSG S G d r) k n
    · set k₀ := Nat.find hex
      have hk₀ : Covers (playsSG S G d r) k₀ n := Nat.find_spec hex
      have hmin : ∀ j < k₀, ¬ Covers (playsSG S G d r) j n := fun j hj => Nat.find_min hex hj
      obtain ⟨x, y, hx, hy, h1, h2, h3, h4⟩ := hk₀
      have hmem₀ : d ∈ firstSet k₀ := ⟨⟨x, y, hx, hy, h1, h2, h3, h4⟩, by simpa [cov] using hmin⟩
      have huniq : ∀ k, d ∈ firstSet k ↔ k = k₀ := fun k => by
        constructor
        · rintro ⟨hk, hkmin⟩
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hmin k hlt hk
          · exact (Set.mem_iInter₂.mp hkmin k₀ hgt) hmem₀.1
        · rintro rfl; exact hmem₀
      have hSk₀ : d ∈ S r k₀ := by by_contra h; simp [playsSG, h] at hx
      have hSk₁ : d ∈ S r (k₀ + 1) := by by_contra h; simp [playsSG, h] at hy
      have hxG : G r k₀ d = x := by simpa [playsSG, hSk₀] using hx
      have hyG : G r (k₀ + 1) d = y := by simpa [playsSG, hSk₁] using hy
      have hpt : Spec.playTime (d.outAtM f r) (playsSG S G d r) n = some (valAt k₀ d) := by
        unfold Spec.playTime
        rw [dite_eq_left hex]
        change (match playsSG S G d r k₀, playsSG S G d r (k₀ + 1) with
          | some x, some y => some (d.outAtM f r k₀ + (n - x) / (y - x) * (d.outAtM f r (k₀ + 1) - d.outAtM f r k₀))
          | _, _ => none) = some (valAt k₀ d)
        rw [hx, hy, ← hxG, ← hyG]
      refine ⟨by simp [hpt]; exact ⟨k₀, hmem₀⟩, ?_⟩
      rw [hpt, Option.getD_some]
      have hev : ∀ᶠ N : ℕ in atTop,
          (∑ k ∈ Finset.range N, if d ∈ firstSet k then valAt k d else 0) = valAt k₀ d := by
        filter_upwards [eventually_ge_atTop (k₀ + 1)] with N hN
        rw [Finset.sum_eq_single k₀]
        · rw [ite_eq_left hmem₀]
        · intro k _ hne; rw [ite_eq_right (mt (huniq k).mp hne)]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      exact (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)).limsup_eq.symm
    · have hpt : Spec.playTime (d.outAtM f r) (playsSG S G d r) n = none := by
        unfold Spec.playTime; rw [dite_eq_right hex]
      have hno : ∀ k, d ∉ firstSet k := fun k ⟨hk, _⟩ => hex ⟨k, hk⟩
      refine ⟨by simp [hpt]; exact hno, ?_⟩
      rw [hpt, Option.getD_none]
      have hzero : (fun N : ℕ => ∑ k ∈ Finset.range N, if d ∈ firstSet k then valAt k d else 0)
          = fun _ => 0 := funext fun N => Finset.sum_eq_zero fun k _ => ite_eq_right (hno k)
      rw [hzero]; exact tendsto_const_nhds.limsup_eq.symm
  refine ⟨?_, ?_⟩
  · have hset : {d : Draw H R | (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome}
        = ⋃ k, firstSet k := by
      ext d; exact (hpt_eq d).1.trans Set.mem_iUnion.symm
    rw [hset]; exact MeasurableSet.iUnion hfirst
  · have hfun : (fun d => (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0)
        = fun d => limsup (fun N : ℕ => ∑ k ∈ Finset.range N, if d ∈ firstSet k then valAt k d else 0)
            atTop := funext fun d => (hpt_eq d).2
    rw [hfun]
    exact Measurable.limsup fun N => Finset.measurable_sum (Finset.range N) fun k _ =>
      Measurable.ite (hfirst k) (hval k) measurable_const

/-- Measurability of `missedAt (playsSG S G d r) k : ℝ≥0∞`. -/
private theorem measurable_missedAtSG
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k))
    (r : Fin R) (k : ℕ) :
    Measurable fun d : Draw H R => (missedAt (playsSG S G d r) k : ℝ≥0∞) := by
  classical
  let lastSet : ℕ → Set (Draw H R) := fun j => S r j ∩ ⋂ i ∈ Finset.Ioo j k, (S r i)ᶜ
  have hlast : ∀ j, MeasurableSet (lastSet j) := fun j =>
    (hSm r j).inter (MeasurableSet.biInter (Set.to_countable _) fun i _ => (hSm r i).compl)
  let missWith : ℕ → Draw H R → ℝ≥0∞ := fun j d =>
    ((((⌊G r k d - G r j d - 1⌋ - ((k - 1 - j : ℕ) : ℤ)).toNat
      + ⌊1 - (G r k d - G r j d)⌋.toNat : ℕ) : ℝ≥0∞))
  have hmissWith : ∀ j, Measurable (missWith j) := fun j => by
    have hdiff : Measurable fun d => G r k d - G r j d := (hGm r k).sub (hGm r j)
    have h1 : Measurable fun d => (⌊G r k d - G r j d - 1⌋ - ((k - 1 - j : ℕ) : ℤ)).toNat :=
      (Measurable.of_discrete (f := Int.toNat)).comp
        ((Int.measurable_floor.comp (hdiff.sub measurable_const)).sub measurable_const)
    have h2 : Measurable fun d => ⌊1 - (G r k d - G r j d)⌋.toNat :=
      (Measurable.of_discrete (f := Int.toNat)).comp
        (Int.measurable_floor.comp (measurable_const.sub hdiff))
    exact (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ≥0∞))).comp (h1.add h2)
  have heq : (fun d : Draw H R => (missedAt (playsSG S G d r) k : ℝ≥0∞))
      = fun d => if d ∈ S r k then
          ∑ j ∈ Finset.range k, if d ∈ lastSet j then missWith j d else 0
        else 1 := by
    funext d
    unfold missedAt
    by_cases hSk : d ∈ S r k
    · rw [ite_eq_left hSk]
      have hpk : playsSG S G d r k = some (G r k d) := by simp [playsSG, hSk]
      rw [hpk]; dsimp only
      by_cases hex : ∃ j < k, (playsSG S G d r j).isSome
      · rw [ite_eq_left hex]
        set j₀ := Nat.findGreatest (fun j => (playsSG S G d r j).isSome) (k - 1)
        obtain ⟨j₁, hj₁lt, hj₁s⟩ := hex
        have hj₀_le : j₀ ≤ k - 1 := Nat.findGreatest_le (k - 1)
        have hj₀_lt : j₀ < k := by omega
        have hj₀_some : (playsSG S G d r j₀).isSome :=
          Nat.findGreatest_spec (P := fun j => (playsSG S G d r j).isSome)
            (m := j₁) (by omega) hj₁s
        have hSj₀ : d ∈ S r j₀ := by by_contra h; simp [playsSG, h] at hj₀_some
        have hpj₀ : playsSG S G d r j₀ = some (G r j₀ d) := by simp [playsSG, hSj₀]
        have hmem₀ : d ∈ lastSet j₀ := by
          refine ⟨hSj₀, Set.mem_iInter₂.mpr fun i hi => ?_⟩
          rw [Finset.mem_Ioo] at hi
          intro hSi
          have hle : i ≤ j₀ := Nat.le_findGreatest (P := fun j => (playsSG S G d r j).isSome)
            (m := i) (n := k - 1) (by omega) (by simp [playsSG, hSi])
          omega
        have huniq : ∀ j ∈ Finset.range k, d ∈ lastSet j → j = j₀ := by
          intro j hj hlj
          rw [Finset.mem_range] at hj
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact (Set.mem_iInter₂.mp hlj.2 j₀ (Finset.mem_Ioo.mpr ⟨hlt, hj₀_lt⟩)) hSj₀
          · have hle : j ≤ j₀ := Nat.le_findGreatest (P := fun i => (playsSG S G d r i).isSome)
              (m := j) (n := k - 1) (by omega) (by simp [playsSG, hlj.1])
            omega
        rw [hpj₀, Finset.sum_eq_single j₀]
        · rw [ite_eq_left hmem₀]
        · intro j hj hne; rw [ite_eq_right (fun h => hne (huniq j hj h))]
        · intro hnot; exact absurd (Finset.mem_range.mpr hj₀_lt) hnot
      · rw [ite_eq_right hex, Nat.cast_zero]
        symm
        refine Finset.sum_eq_zero fun j hj => ite_eq_right fun hlj => ?_
        exact hex ⟨j, Finset.mem_range.mp hj, by simp [playsSG, hlj.1]⟩
    · rw [ite_eq_right hSk]
      have hpk : playsSG S G d r k = none := by simp [playsSG, hSk]
      rw [hpk]; simp
  rw [heq]
  exact Measurable.ite (hSm r k)
    (Finset.measurable_sum (Finset.range k) fun j _ => Measurable.ite (hlast j) (hmissWith j) measurable_const)
    measurable_const

/-- Measurable Stage-1 capped sync frame cost accrued strictly before horizon `T`. -/
def frameCapSyncSG [Fintype H] (m : Told H R) (f : Member m) (c : Weights)
    (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ)
    (T : ℝ) (d : Draw H R) : ℝ≥0∞ := by
  classical
  exact ∑' n : ℕ,
    if d.captureAtM f n < T ∧ ∀ r : Fin R, (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome then
      min (ENNReal.ofReal (10 * maxSyncFrameCost m f c))
        (ENNReal.ofReal (frameCost (syncWeights c)
          (fun r => (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 - d.captureAtM f n)
          m.targetLatency))
        * ENNReal.ofReal (d.captureAtM f (n + 1) - d.captureAtM f n)
    else 0

theorem measurable_frameCapSyncSG [Fintype H] (m : Told H R) (f : Member m) (c : Weights)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k)) (T : ℝ) :
    Measurable (frameCapSyncSG m f c S G T) := by
  classical
  have hterm : ∀ n : ℕ, Measurable fun d : Draw H R =>
      if d.captureAtM f n < T ∧ ∀ r : Fin R, (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome then
        min (ENNReal.ofReal (10 * maxSyncFrameCost m f c))
          (ENNReal.ofReal (frameCost (syncWeights c)
            (fun r => (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 - d.captureAtM f n)
            m.targetLatency))
          * ENNReal.ofReal (d.captureAtM f (n + 1) - d.captureAtM f n)
      else 0 := fun n => by
    have hcond : MeasurableSet {d : Draw H R | d.captureAtM f n < T
        ∧ ∀ r : Fin R, (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome} := by
      have heq : {d : Draw H R | d.captureAtM f n < T
          ∧ ∀ r : Fin R, (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome}
          = {d | d.captureAtM f n < T}
            ∩ ⋂ r : Fin R, {d | (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome} := by
        ext d; simp
      rw [heq]
      exact (measurableSet_lt (measurable_captureAtM f n) measurable_const).inter
        (MeasurableSet.iInter fun r => (measurable_playTimeSG f hSm hGm r n).1)
    have hlat : ∀ r : Fin R, Measurable fun d : Draw H R =>
        (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 - d.captureAtM f n := fun r =>
      (measurable_playTimeSG f hSm hGm r n).2.sub (measurable_captureAtM f n)
    have hfc : Measurable fun d : Draw H R =>
        frameCost (syncWeights c)
          (fun r => (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 - d.captureAtM f n)
          m.targetLatency := by
      unfold frameCost varFin meanFin
      refine (measurable_const.mul ((Finset.measurable_sum Finset.univ fun r _ =>
        (((hlat r).sub ((Finset.measurable_sum Finset.univ fun r' _ => hlat r').div_const _)).pow_const 2)).div_const _)).add
        (measurable_const.mul ((((Finset.measurable_sum Finset.univ fun r _ => hlat r).div_const _).sub
          measurable_const).pow_const 2))
    have hdt : Measurable fun d : Draw H R => ENNReal.ofReal (d.captureAtM f (n + 1) - d.captureAtM f n) :=
      ENNReal.measurable_ofReal.comp ((measurable_captureAtM f (n + 1)).sub (measurable_captureAtM f n))
    exact Measurable.ite hcond ((measurable_const.min (ENNReal.measurable_ofReal.comp hfc)).mul hdt)
      measurable_const
  have heq : frameCapSyncSG m f c S G T
      = fun d => ⨆ N : ℕ, ∑ n ∈ Finset.range N,
          if d.captureAtM f n < T ∧ ∀ r : Fin R, (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome then
            min (ENNReal.ofReal (10 * maxSyncFrameCost m f c))
              (ENNReal.ofReal (frameCost (syncWeights c)
                (fun r => (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 - d.captureAtM f n)
                m.targetLatency))
              * ENNReal.ofReal (d.captureAtM f (n + 1) - d.captureAtM f n)
          else 0 := funext fun d => by unfold frameCapSyncSG; exact ENNReal.tsum_eq_iSup_nat
  rw [heq]
  exact Measurable.iSup fun N => Finset.measurable_sum (Finset.range N) fun n _ => hterm n

/-- Measurable remote excess-level sum `(min (levelPenalty) C_tot - min (levelPenalty) C_lvl)`
up to sample `K d` (completely disjoint from `bufLevelSumSG` at cap `C_lvl`, and
their sum equals `bufLevelSumSG` at cap `C_tot`). -/
def excessLvlSumSG [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights)
    (C_lvl C_tot : ℝ) (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ)
    (r : Fin R) (K : Draw H R → ℕ) (d : Draw H R) : ℝ≥0∞ := by
  classical
  exact ∑' k : ℕ, if k < K d ∧ d ∈ S r k then
    ENNReal.ofReal ((d.outAtM f r (k + 1) - d.outAtM f r k)
      * max (min (levelPenalty c m.targetLatency
          (d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r))
          (bufAtM m f d r k (G r k d))) C_tot - C_lvl) 0)
  else 0

theorem measurable_excessLvlSumSG [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights)
    (C_lvl C_tot : ℝ) {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k)) (r : Fin R)
    {K : Draw H R → ℕ} (hKm : Measurable K) :
    Measurable (excessLvlSumSG m f c C_lvl C_tot S G r K) := by
  classical
  have hterm : ∀ k : ℕ, Measurable fun d : Draw H R =>
      if k < K d ∧ d ∈ S r k then
        ENNReal.ofReal ((d.outAtM f r (k + 1) - d.outAtM f r k)
          * max (min (levelPenalty c m.targetLatency
              (d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r))
              (bufAtM m f d r k (G r k d))) C_tot - C_lvl) 0)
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
        max (min (levelPenalty c m.targetLatency
          (d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r))
          (bufAtM m f d r k (G r k d))) C_tot - C_lvl) 0 := by
      unfold levelPenalty
      exact ((((measurable_const.mul (hδm.add hBm)).add
        (measurable_const.mul (((hδm.add hBm).sub measurable_const).pow_const 2))).min measurable_const).sub
        measurable_const).max measurable_const
    exact Measurable.ite hcond (ENNReal.measurable_ofReal.comp (hΔm.mul hpm)) measurable_const
  have heq : excessLvlSumSG m f c C_lvl C_tot S G r K
      = fun d => ⨆ N : ℕ, ∑ k ∈ Finset.range N,
          if k < K d ∧ d ∈ S r k then
            ENNReal.ofReal ((d.outAtM f r (k + 1) - d.outAtM f r k)
              * max (min (levelPenalty c m.targetLatency
                  (d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r))
                  (bufAtM m f d r k (G r k d))) C_tot - C_lvl) 0)
          else 0 := funext fun d => by unfold excessLvlSumSG; exact ENNReal.tsum_eq_iSup_nat
  rw [heq]
  exact Measurable.iSup fun N => Finset.measurable_sum (Finset.range N) fun k _ => hterm k

/-- Exact splitting identity: `bufLevelSumSG(C_lvl) + excessLvlSumSG(C_lvl, C_tot) = bufLevelSumSG(C_tot)`
on every regular draw whenever `0 ≤ C_lvl ≤ C_tot`. -/
theorem bufLevelSumSG_add_excessLvlSumSG [DecidableEq H] {m : Told H R} {f : Member m}
    {d : Draw H R} (hd : d.Regular f) (c : Weights) {C_lvl C_tot : ℝ}
    (hC : 0 ≤ C_lvl) (hC_le : C_lvl ≤ C_tot)
    (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ)
    (r : Fin R) (K : Draw H R → ℕ) :
    bufLevelSumSG m f c C_lvl S G r K d + excessLvlSumSG m f c C_lvl C_tot S G r K d
      = bufLevelSumSG m f c C_tot S G r K d := by
  classical
  have hex_fin : excessLvlSumSG m f c C_lvl C_tot S G r K d
      = ∑ k ∈ Finset.range (K d), if d ∈ S r k then
          ENNReal.ofReal ((d.outAt f r (k + 1) - d.outAt f r k)
            * max (min (levelPenalty c m.targetLatency
                (d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r))
                (bufAtM m f d r k (G r k d))) C_tot - C_lvl) 0)
        else 0 := by
    unfold excessLvlSumSG
    rw [tsum_eq_sum (s := Finset.range (K d)) fun k hk =>
      ite_eq_right fun h => hk (Finset.mem_range.mpr h.1)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hlt : k < K d := Finset.mem_range.mp hk
    rw [Draw.outAtM_eq hd, Draw.outAtM_eq hd]
    by_cases hS : d ∈ S r k
    · rw [ite_eq_left ⟨hlt, hS⟩, ite_eq_left hS]
    · rw [ite_eq_right fun h => hS h.2, ite_eq_right hS]
  rw [bufLevelSumSG_eq_finset hd, bufLevelSumSG_eq_finset hd, hex_fin, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hS : d ∈ S r k
  · rw [ite_eq_left hS, ite_eq_left hS, ite_eq_left hS]
    have hdt : 0 ≤ d.outAt f r (k + 1) - d.outAt f r k := by
      linarith [(hd.outAt_succ_sub_bounds r k).1, div_pos (Real.exp_pos (-m.clockTolerance)) m.rate_pos]
    have hδ0 : 0 ≤ d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r) :=
      mul_nonneg (hd.split_mem _ _).1.le (f.roundTrip_pos _ _).le
    have hB0 : 0 ≤ bufAtM m f d r k (G r k d) := le_max_right _ _
    set L := levelPenalty c m.targetLatency
      (d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r))
      (bufAtM m f d r k (G r k d))
    have hL0 : 0 ≤ L := levelPenalty_nonneg c m.targetLatency hδ0 hB0
    have hmin_nn : 0 ≤ min L C_lvl := le_min hL0 hC
    rw [← ENNReal.ofReal_add (mul_nonneg hdt hmin_nn) (mul_nonneg hdt (le_max_right _ _))]
    congr 1
    have hsplit : min L C_lvl + max (min L C_tot - C_lvl) 0 = min L C_tot := by
      rcases le_total L C_lvl with h1 | h1
      · rw [min_eq_left h1, min_eq_left (h1.trans hC_le), max_eq_right (by linarith)]; ring
      · rw [min_eq_right h1]
        rcases le_total L C_tot with h2 | h2
        · rw [min_eq_left h2, max_eq_left (by linarith)]; ring
        · rw [min_eq_right h2, max_eq_left (by linarith)]; ring
    rw [← mul_add, hsplit]
  · simp [hS]

/-- Measurable local-speaker frame level observable capped at `C_loc`. -/
def localFrameLvlSG (m : Told H R) (f : Member m) (c : Weights) (C_loc : ℝ)
    (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ)
    (r : Fin R) (T : ℝ) (d : Draw H R) : ℝ≥0∞ := by
  classical
  exact ∑' n : ℕ,
    if d.captureAtM f n < T ∧ (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome then
      ENNReal.ofReal (min (levelPenalty c m.targetLatency 0
          ((Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 - d.captureAtM f n)) C_loc)
        * ENNReal.ofReal (d.captureAtM f (n + 1) - d.captureAtM f n)
    else 0

theorem measurable_localFrameLvlSG (m : Told H R) (f : Member m) (c : Weights) (C_loc : ℝ)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k))
    (r : Fin R) (T : ℝ) : Measurable (localFrameLvlSG m f c C_loc S G r T) := by
  classical
  have hterm : ∀ n : ℕ, Measurable fun d : Draw H R =>
      if d.captureAtM f n < T ∧ (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome then
        ENNReal.ofReal (min (levelPenalty c m.targetLatency 0
            ((Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 - d.captureAtM f n)) C_loc)
          * ENNReal.ofReal (d.captureAtM f (n + 1) - d.captureAtM f n)
      else 0 := fun n => by
    have hcond : MeasurableSet {d : Draw H R | d.captureAtM f n < T
        ∧ (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome} :=
      (measurableSet_lt (measurable_captureAtM f n) measurable_const).inter
        (measurable_playTimeSG f hSm hGm r n).1
    have hlat : Measurable fun d : Draw H R =>
        (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 - d.captureAtM f n :=
      (measurable_playTimeSG f hSm hGm r n).2.sub (measurable_captureAtM f n)
    have hlp : Measurable fun d : Draw H R =>
        min (levelPenalty c m.targetLatency 0
          ((Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 - d.captureAtM f n)) C_loc := by
      unfold levelPenalty
      exact ((measurable_const.mul (measurable_const.add hlat)).add
        (measurable_const.mul (((measurable_const.add hlat).sub measurable_const).pow_const 2))).min
        measurable_const
    have hdt : Measurable fun d : Draw H R => ENNReal.ofReal (d.captureAtM f (n + 1) - d.captureAtM f n) :=
      ENNReal.measurable_ofReal.comp ((measurable_captureAtM f (n + 1)).sub (measurable_captureAtM f n))
    exact Measurable.ite hcond ((ENNReal.measurable_ofReal.comp hlp).mul hdt) measurable_const
  have heq : localFrameLvlSG m f c C_loc S G r T
      = fun d => ⨆ N : ℕ, ∑ n ∈ Finset.range N,
          if d.captureAtM f n < T ∧ (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome then
            ENNReal.ofReal (min (levelPenalty c m.targetLatency 0
                ((Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 - d.captureAtM f n)) C_loc)
              * ENNReal.ofReal (d.captureAtM f (n + 1) - d.captureAtM f n)
          else 0 := funext fun d => by unfold localFrameLvlSG; exact ENNReal.tsum_eq_iSup_nat
  rw [heq]
  exact Measurable.iSup fun N => Finset.measurable_sum (Finset.range N) fun n _ => hterm n

/-- Measurable sum of `missedAt` up to `K d` samples. -/
def missedSumSG (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ)
    (r : Fin R) (K : Draw H R → ℕ) (d : Draw H R) : ℝ≥0∞ := by
  classical
  exact ∑' k : ℕ, if k < K d then (missedAt (playsSG S G d r) k : ℝ≥0∞) else 0

theorem measurable_missedSumSG {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k)) (r : Fin R)
    {K : Draw H R → ℕ} (hKm : Measurable K) : Measurable (missedSumSG S G r K) := by
  classical
  have hterm : ∀ k : ℕ, Measurable fun d : Draw H R =>
      if k < K d then (missedAt (playsSG S G d r) k : ℝ≥0∞) else 0 := fun k =>
    Measurable.ite (measurableSet_lt measurable_const hKm) (measurable_missedAtSG hSm hGm r k)
      measurable_const
  have heq : missedSumSG S G r K
      = fun d => ⨆ N : ℕ, ∑ k ∈ Finset.range N,
          if k < K d then (missedAt (playsSG S G d r) k : ℝ≥0∞) else 0 :=
    funext fun d => by unfold missedSumSG; exact ENNReal.tsum_eq_iSup_nat
  rw [heq]
  exact Measurable.iSup fun N => Finset.measurable_sum (Finset.range N) fun k _ => hterm k

theorem missedSumSG_eq_missedBefore (S : Fin R → ℕ → Set (Draw H R))
    (G : Fin R → ℕ → Draw H R → ℝ) (r : Fin R) (K : Draw H R → ℕ) (d : Draw H R) :
    missedSumSG S G r K d = (missedBefore (playsSG S G d r) (K d) : ℝ≥0∞) := by
  classical
  unfold missedSumSG
  rw [tsum_eq_sum (s := Finset.range (K d)) fun k hk =>
    ite_eq_right fun h => hk (Finset.mem_range.mpr h)]
  have hcongr : ∑ k ∈ Finset.range (K d),
        (if k < K d then (missedAt (playsSG S G d r) k : ℝ≥0∞) else 0)
      = ∑ k ∈ Finset.range (K d), (missedAt (playsSG S G d r) k : ℝ≥0∞) :=
    Finset.sum_congr rfl fun k hk => ite_eq_left (Finset.mem_range.mp hk)
  rw [hcongr]
  have hmb : ∀ N : ℕ, ∑ k ∈ Finset.range N, (missedAt (playsSG S G d r) k : ℝ≥0∞)
      = (missedBefore (playsSG S G d r) N : ℝ≥0∞) := by
    intro N; induction N with
    | zero => simp [missedBefore]
    | succ N ih => rw [Finset.sum_range_succ, missedBefore_succ, Nat.cast_add, ih]
  exact hmb (K d)

/-- Local-speaker cap `C_loc` used inside `localFrameLvlSG`. -/
def localExcessCap [Fintype H] (m : Told H R) (f : Member m) (c : Weights) (u : ℝ) : ℝ :=
  2 * (R : ℝ) * maxSyncFrameCost m f c * Real.exp (2 * m.clockTolerance) / (1 - u)

theorem localExcessCap_nonneg [Fintype H] (m : Told H R) (f : Member m) (c : Weights)
    {u : ℝ} (hu1 : u < 1) : 0 ≤ localExcessCap m f c u := by
  unfold localExcessCap
  have h1 : 0 < 1 - u := sub_pos.mpr hu1
  have h2 : 0 ≤ maxSyncFrameCost m f c := maxSyncFrameCost_nonneg m f c
  positivity

/-- Uniform per-second cap `M_asym` on `asymHorizonObs / T`. -/
def asymObsRateCap [Fintype H] (m : Told H R) (f : Member m) (c : Weights) (u : ℝ) : ℝ :=
  45 * maxSyncFrameCost m f c + 2 * localExcessCap m f c u + 1

theorem asymObsRateCap_nonneg [Fintype H] (m : Told H R) (f : Member m) (c : Weights)
    {u : ℝ} (hu1 : u < 1) : 0 ≤ asymObsRateCap m f c u := by
  unfold asymObsRateCap
  have h1 := maxSyncFrameCost_nonneg m f c
  have h2 := localExcessCap_nonneg m f c hu1
  linarith

/-- **Measurable Stage-1 horizon observable** evaluated at deterministic grid
horizon `(J, T)` (with `K_rem r d = outSampleFromM m f d r (J * ℓ + Rtt)`).
Truncated at `asymObsRateCap * T` so Reverse Fatou applies unconditionally. -/
def asymHorizonObs [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights)
    (u C_lvl ℓ : ℝ) (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ)
    (J : ℕ) (T : ℝ) (d : Draw H R) : ℝ≥0∞ :=
  let C_tot := e2eLevelCap m f c C_lvl
  let C_loc := localExcessCap m f c u
  let wM_s := syncMissWeight m f c u
  let K_r : Fin R → Draw H R → ℕ := fun r d' =>
    outSampleFromM m f d' r ((J : ℝ) * ℓ + f.roundTrip m.sender (m.host r))
  min (frameCapSyncSG m f c S G T d
        + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            (if m.host r = m.sender then localFrameLvlSG m f c C_loc S G r T d
             else excessLvlSumSG m f c C_lvl C_tot S G r (K_r r) d)
        + ENNReal.ofReal wM_s * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, missedSumSG S G r (K_r r) d))
      (ENNReal.ofReal (asymObsRateCap m f c u * T))

theorem measurable_asymHorizonObs [Fintype H] [DecidableEq H] (m : Told H R) (f : Member m)
    (c : Weights) (u C_lvl ℓ : ℝ)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k))
    (J : ℕ) (T : ℝ) : Measurable (asymHorizonObs m f c u C_lvl ℓ S G J T) := by
  unfold asymHorizonObs
  dsimp only
  have h1 := measurable_frameCapSyncSG m f c hSm hGm T
  have h2 : Measurable fun d : Draw H R => (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
      (if m.host r = m.sender then localFrameLvlSG m f c (localExcessCap m f c u) S G r T d
       else excessLvlSumSG m f c C_lvl (e2eLevelCap m f c C_lvl) S G r
         (fun d' => outSampleFromM m f d' r ((J : ℝ) * ℓ + f.roundTrip m.sender (m.host r))) d) := by
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ => ?_)
    by_cases hr : m.host r = m.sender
    · simp_rw [ite_eq_left hr]
      exact measurable_localFrameLvlSG m f c _ hSm hGm r T
    · simp_rw [ite_eq_right hr]
      exact measurable_excessLvlSumSG m f c C_lvl _ hSm hGm r
        (measurable_outSampleFromM f r measurable_const)
  have h3 : Measurable fun d : Draw H R => ENNReal.ofReal (syncMissWeight m f c u)
      * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, missedSumSG S G r
          (fun d' => outSampleFromM m f d' r ((J : ℝ) * ℓ + f.roundTrip m.sender (m.host r))) d) :=
    measurable_const.mul (measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ =>
      measurable_missedSumSG hSm hGm r (measurable_outSampleFromM f r measurable_const)))
  exact ((h1.add h2).add h3).min measurable_const

/-! ## 4. Pointwise unplayed-frame accounting at a single deterministic horizon `T` -/

/-- **Deterministic-horizon unplayed-frame accounting for one speaker `r`:**
for any regular draw `d`, common playback `p`, and `δ ∈ shiftBox`, the total
`C_sync`-weighted capture duration of frames `n < F_cap(T)` NOT played by speaker `r`
is paid at the EXACT SAME horizon `T` by:
* `excessLvlSumSG` (if `r` is remote) or `localFrameLvlSG` (if `r` is local),
* `syncMissWeight / R * missedBefore (p r) (K_min r)`,
* plus a fixed `O(1)` startup/lag constant `Const(d)` independent of `T` and `δ`. -/
theorem speaker_unplayed_duration_le [Fintype H] [DecidableEq H]
    {m : Told H R} {f : Member m} (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    {d : Draw H R} (hd : d.Regular f)
    {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+) (c : Weights)
    {u C_lvl ℓ T : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hC_sync : 0 < maxSyncFrameCost m f c)
    (hframes : σ.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    {δ₀ δ : NonSender m → ℝ} (hδ_box : δ ∈ shiftBox m f)
    (hδ₀_sp : ∀ i j, d.split i j + (extendDelta m δ₀ j - extendDelta m δ₀ i) / f.roundTrip i j ∈ Set.Ioo (0 : ℝ) 1)
    (hδ_sp : ∀ i j, d.split i j + (extendDelta m δ j - extendDelta m δ i) / f.roundTrip i j ∈ Set.Ioo (0 : ℝ) 1)
    (hint : ∀ i j t, ∃ k : ℤ, d.jitterCount i j t = (k : ℝ))
    (htxint : ∀ i t, ∃ k : ℤ, d.txJitterCount i t = (k : ℝ))
    (hrxint : ∀ j t, ∃ k : ℤ, d.rxJitterCount j t = (k : ℝ))
    {r : Fin R} {J M : ℕ}
    (hT_eq : T = ((J + M : ℕ) : ℝ) * ℓ + maxHostRtt m f + Real.exp m.clockTolerance / m.rate + 1)
    (hℓ : 0 < ℓ)
    (hJ_lo : |d.outAt f r 0| + 2 * maxHostRtt m f < (J : ℝ) * ℓ)
    (hT_cap : |d.captureAt f 0| + Real.exp m.clockTolerance / m.rate < T)
    (hplays_δ₀ : ∀ k, σ.plays (drawWorld m f hex (d.gaugeShift m f (extendDelta m δ₀))
        (hd.gaugeShift _ hδ₀_sp)) lookahead r k
      = playsSG S G (d.gaugeShift m f (extendDelta m δ₀)) r k)
    (hstep_δ₀ : σ.WithinStep (drawWorld m f hex (d.gaugeShift m f (extendDelta m δ₀))
        (hd.gaugeShift _ hδ₀_sp)) lookahead u)
    (hp_eq : playsSG S G (d.gaugeShift m f (extendDelta m δ)) r
      = playsSG S G (d.gaugeShift m f (extendDelta m δ₀)) r) :
    let d' := d.gaugeShift m f (extendDelta m δ)
    let p := playsSG S G (d.gaugeShift m f (extendDelta m δ₀)) r
    let F_cap := Nat.find (hd.capture_unbounded T)
    let K_min := outSampleFromM m f d r ((J : ℝ) * ℓ - maxHostRtt m f)
    let K_rem : Draw H R → ℕ := fun d₁ =>
      outSampleFromM m f d₁ r ((J : ℝ) * ℓ + f.roundTrip m.sender (m.host r))
    let C_sync := maxSyncFrameCost m f c
    let Δ₀ := Real.exp m.clockTolerance / m.rate
    let L_thr := max (levelThreshold c m.targetLatency (e2eLevelCap m f c C_lvl))
      (levelThreshold c m.targetLatency (localExcessCap m f c u) + 2 * Δ₀)
    ENNReal.ofReal (2 * C_sync * ∑ n ∈ Finset.range F_cap,
        (unplayedAt p n : ℝ) * (d.captureAt f (n + 1) - d.captureAt f n))
      ≤ (R : ℝ≥0∞)⁻¹ * (if m.host r = m.sender then
            localFrameLvlSG m f c (localExcessCap m f c u) S G r T d'
          else excessLvlSumSG m f c C_lvl (e2eLevelCap m f c C_lvl) S G r K_rem d')
        + ENNReal.ofReal (syncMissWeight m f c u / (R : ℝ)) * (missedBefore p K_min : ℝ≥0∞)
        + ENNReal.ofReal (2 * C_sync * (Δ₀ * (firstFrames p : ℝ) + L_thr + 4 * maxHostRtt m f
            + ((M : ℝ) * ℓ + 4 * Δ₀ + 1) + (3 / (1 - u)) * Δ₀ + |d.outAt f r 0| + |d.captureAt f 0|)) := by
  classical
  dsimp only
  set d₀ := d.gaugeShift m f (extendDelta m δ₀)
  set d' := d.gaugeShift m f (extendDelta m δ)
  have hd₀ : d₀.Regular f := hd.gaugeShift _ hδ₀_sp
  have hd' : d'.Regular f := hd.gaugeShift _ hδ_sp
  set w₀ := drawWorld m f hex d₀ hd₀
  set p := playsSG S G d₀ r
  set F_cap := Nat.find (hd.capture_unbounded T)
  set Rtt_max := maxHostRtt m f
  set Δ₀ := Real.exp m.clockTolerance / m.rate
  set K_min := outSampleFromM m f d r ((J : ℝ) * ℓ - Rtt_max)
  set K_rem : Draw H R → ℕ := fun d₁ =>
    outSampleFromM m f d₁ r ((J : ℝ) * ℓ + f.roundTrip m.sender (m.host r))
  set C_sync := maxSyncFrameCost m f c
  set C_tot := e2eLevelCap m f c C_lvl
  set C_loc := localExcessCap m f c u
  set L_thr := max (levelThreshold c m.targetLatency C_tot)
    (levelThreshold c m.targetLatency C_loc + 2 * Δ₀)
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hΔ₀ : 0 < Δ₀ := div_pos (Real.exp_pos _) m.rate_pos
  have hRtt_pos : 0 < Rtt_max := maxHostRtt_pos m f
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hLthr_nn : 0 ≤ L_thr := (levelThreshold_nonneg c m.targetLatency C_tot).trans (le_max_left _ _)
  have hsyncW_div : syncMissWeight m f c u / (R : ℝ) = 2 * syncMissCoeff u * C_sync * Δ₀ := by
    unfold syncMissWeight; dsimp only [C_sync, Δ₀]
    field_simp [hRpos.ne', m.rate_pos.ne']
  -- Basic invariance/shift properties of `d'` and `d₀`:
  have hcap_d' : ∀ n, d'.captureAt f n = d.captureAt f n := fun n => by
    have hw' := drawWorld_gaugeShift hex hd (extendDelta m δ) (extendDelta_sender m δ) hδ_sp
      (fun i j => hint i j _) (fun i => htxint i _) (fun j => hrxint j _)
    change (drawWorld m f hex d' hd').source.capture n = d.captureAt f n
    rw [hw']; rfl
  have hout_d' : ∀ k, d'.outAt f r k = d.outAt f r k + extendDelta m δ (m.host r) := fun k => by
    have hw' := drawWorld_gaugeShift hex hd (extendDelta m δ) (extendDelta_sender m δ) hδ_sp
      (fun i j => hint i j _) (fun i => htxint i _) (fun j => hrxint j _)
    change ((drawWorld m f hex d' hd').speaker r).out k = d.outAt f r k + extendDelta m δ (m.host r)
    rw [hw']; rfl
  have hout_d₀ : ∀ k, d₀.outAt f r k = d.outAt f r k + extendDelta m δ₀ (m.host r) := fun k => by
    have hw0 := drawWorld_gaugeShift hex hd (extendDelta m δ₀) (extendDelta_sender m δ₀) hδ₀_sp
      (fun i j => hint i j _) (fun i => htxint i _) (fun j => hrxint j _)
    change (drawWorld m f hex d₀ hd₀ |>.speaker r).out k = d.outAt f r k + extendDelta m δ₀ (m.host r)
    rw [hw0]; rfl
  have hcap_d₀ : ∀ n, d₀.captureAt f n = d.captureAt f n := fun n => by
    have hw0 := drawWorld_gaugeShift hex hd (extendDelta m δ₀) (extendDelta_sender m δ₀) hδ₀_sp
      (fun i j => hint i j _) (fun i => htxint i _) (fun j => hrxint j _)
    change (drawWorld m f hex d₀ hd₀).source.capture n = d.captureAt f n
    rw [hw0]; rfl
  have hδ_abs : |extendDelta m δ (m.host r)| ≤ Rtt_max := abs_extendDelta_le_maxHostRtt hδ_box (m.host r)
  -- `K_min ≤ K_rem d'`, and `d.outAt f r K_min ≥ J * ℓ - Rtt_max`.
  have hKmin_le : K_min ≤ K_rem d' := by
    by_contra hgt
    have hlt : K_rem d' < K_min := not_le.mp hgt
    have h1 : d.outAt f r (K_rem d') < (J : ℝ) * ℓ - Rtt_max :=
      outAt_lt_of_lt_outSampleFromM hd r _ hlt
    have h2 : (J : ℝ) * ℓ + f.roundTrip m.sender (m.host r) ≤ d'.outAt f r (K_rem d') :=
      le_outAt_outSampleFromM hd' r _
    rw [hout_d'] at h2
    have h3 : extendDelta m δ (m.host r) ≤ Rtt_max := (le_abs_self _).trans hδ_abs
    linarith [f.roundTrip_pos m.sender (m.host r)]
  have hKmin_ge : (J : ℝ) * ℓ - Rtt_max ≤ d.outAt f r K_min := le_outAt_outSampleFromM hd r _
  -- Playback positivity & `WithinStep` properties of `p`:
  have hp_pos : ∀ k x, p k = some x → 0 ≤ x := fun k x hx => by
    rw [← hplays_δ₀ k] at hx; exact σ.nonneg_of_plays w₀ lookahead hx
  have hp_slow : ∀ k x y, p k = some x → p (k + 1) = some y → x < y → y < x + 2 → x + (1 - u) ≤ y :=
    fun k x y hx hy h1 h2 => by
      rw [← hplays_δ₀ k] at hx; rw [← hplays_δ₀ (k + 1)] at hy
      have := (abs_le.mp (hstep_δ₀ r k x y hx hy h1 h2)).1; linarith
  -- Step-size bounds on capture and output:
  have hΔcap_nn : ∀ n, 0 ≤ d.captureAt f (n + 1) - d.captureAt f n := fun n => by
    linarith [(hd.captureAt_succ_sub_bounds n).1, div_pos (Real.exp_pos (-m.clockTolerance)) m.rate_pos]
  have hΔcap_ub : ∀ n, d.captureAt f (n + 1) - d.captureAt f n ≤ Δ₀ := fun n =>
    (hd.captureAt_succ_sub_bounds n).2
  have hΔout_nn : ∀ k, 0 ≤ d.outAt f r (k + 1) - d.outAt f r k := fun k => by
    linarith [(hd.outAt_succ_sub_bounds r k).1, div_pos (Real.exp_pos (-m.clockTolerance)) m.rate_pos]
  have hΔout_ub : ∀ k, d.outAt f r (k + 1) - d.outAt f r k ≤ Δ₀ := fun k =>
    (hd.outAt_succ_sub_bounds r k).2
  -- Upper bound on `d.captureAt f F_cap`:
  have hFcap_lt : d.captureAt f F_cap < T + Δ₀ := by
    have hF0_ne : F_cap ≠ 0 := by
      intro h0
      have hspec : T ≤ d.captureAt f 0 := by simpa [F_cap, h0] using Nat.find_spec (hd.capture_unbounded T)
      linarith [le_abs_self (d.captureAt f 0)]
    have hprev : d.captureAt f (F_cap - 1) < T :=
      not_le.mp (Nat.find_min (hd.capture_unbounded T) (by omega))
    have hst := hΔcap_ub (F_cap - 1)
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hF0_ne)] at hst
    linarith
  -- Bound the tail `[a, K_min)` where every played sample `k ∈ [a, K_min)` has
  -- `d.outAt f r k - d.captureAt f ⌊x⌋₊ > L_thr + Rtt_max`!
  have htail_bound : ∀ (a : ℕ), a ≤ K_min →
      (∀ k, a ≤ k → k < K_min → ∀ x, p k = some x → L_thr + Rtt_max < d.outAt f r k - d.captureAt f ⌊x⌋₊) →
      ENNReal.ofReal (2 * C_sync * (d.outAt f r K_min - d.outAt f r a))
        ≤ (R : ℝ≥0∞)⁻¹ * (if m.host r = m.sender then
              localFrameLvlSG m f c C_loc S G r T d'
            else excessLvlSumSG m f c C_lvl C_tot S G r K_rem d')
          + ENNReal.ofReal (2 * (syncMissCoeff u - 3) * C_sync * Δ₀) * (missedBefore p K_min : ℝ≥0∞)
          + ENNReal.ofReal (2 * C_sync * ((3 / (1 - u)) * Δ₀)) := by
    intro a haK hhigh
    by_cases hloc : m.host r = m.sender
    · -- Local speaker: pay via `localFrameLvlSG` on `newFrames p a (K_min - 1)`!
      rw [ite_eq_left hloc]
      rcases eq_or_lt_of_le haK with rfl | ha_lt
      · simp
      have hδ_loc : extendDelta m δ (m.host r) = 0 := by rw [hloc, extendDelta_sender]
      have hδ₀_loc : extendDelta m δ₀ (m.host r) = 0 := by rw [hloc, extendDelta_sender]
      set b := K_min - 1
      have hab : a ≤ b := by omega
      have hb1 : b + 1 = K_min := by omega
      have hstr := stretch_le_newFrames_add_missed hu0 hu1 hp_pos hp_slow hab
      rw [hb1] at hstr
      have hout_step : d.outAt f r K_min - d.outAt f r a ≤ ((K_min : ℝ) - a) * Δ₀ := by
        have htele : d.outAt f r K_min - d.outAt f r a
            = ∑ k ∈ Finset.Ico a K_min, (d.outAt f r (k + 1) - d.outAt f r k) := by
          have h1 := Finset.sum_Ico_consecutive (f := fun k => d.outAt f r (k + 1) - d.outAt f r k)
            (Nat.zero_le a) haK
          rw [← Finset.range_eq_Ico, ← Finset.range_eq_Ico,
            Finset.sum_range_sub (d.outAt f r), Finset.sum_range_sub (d.outAt f r)] at h1
          linarith
        rw [htele]
        calc _ ≤ ∑ _k ∈ Finset.Ico a K_min, Δ₀ := Finset.sum_le_sum fun k _ => hΔout_ub k
          _ = ((K_min - a : ℕ) : ℝ) * Δ₀ := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          _ = ((K_min : ℝ) - a) * Δ₀ := by rw [Nat.cast_sub haK]
      -- Each `n ∈ newFrames p a b` contributes `≥ C_loc * (exp(-η) / rate)` to `localFrameLvlSG`!
      have hnf_le : ENNReal.ofReal (C_loc * (Real.exp (-m.clockTolerance) / m.rate)
            * ((newFrames p a b).card : ℝ))
          ≤ localFrameLvlSG m f c C_loc S G r T d' := by
        unfold localFrameLvlSG
        have hterm : ∀ n ∈ newFrames p a b,
            ENNReal.ofReal (C_loc * (Real.exp (-m.clockTolerance) / m.rate))
              ≤ if d'.captureAtM f n < T ∧ (Spec.playTime (d'.outAtM f r) (playsSG S G d' r) n).isSome then
                  ENNReal.ofReal (min (levelPenalty c m.targetLatency 0
                      ((Spec.playTime (d'.outAtM f r) (playsSG S G d' r) n).getD 0 - d'.captureAtM f n)) C_loc)
                    * ENNReal.ofReal (d'.captureAtM f (n + 1) - d'.captureAtM f n)
                else 0 := by
          intro n hn
          have hout_mono : Monotone (d'.outAt f r) := fun i j hij =>
            (hd'.deviceTime_strict (some (m.device r)) _).monotone
              (div_le_div_of_nonneg_right (by exact_mod_cast hij) m.rate_pos.le)
          obtain ⟨k, x, y, hak, hkb, hpk, hpk1, _, _, hny, hnx2, t_n, hpt_n, hout_le_t⟩ :=
            playTime_of_mem_newFrames hout_mono hn
          have hkK : k < K_min := by omega
          have hpt_eq : Spec.playTime (d'.outAtM f r) (playsSG S G d' r) n = some t_n := by
            have houtM : d'.outAtM f r = d'.outAt f r := funext fun j => Draw.outAtM_eq hd' r j
            rw [houtM, hp_eq]; exact hpt_n
          have hy0 : 0 ≤ y := hp_pos (k + 1) y hpk1
          have hny_fl : n ≤ ⌊y⌋₊ := (Nat.le_floor_iff hy0).mpr hny
          have hcap_lt_T : d'.captureAtM f n < T := by
            rw [Draw.captureAtM_eq hd', hcap_d']
            have h1 : d.captureAt f n ≤ d.captureAt f ⌊y⌋₊ :=
              (hd.deviceTime_strict none _).monotone
                (div_le_div_of_nonneg_right (by exact_mod_cast hny_fl) m.rate_pos.le)
            have h2 : d₀.captureAt f ⌊y⌋₊ < d₀.outAt f r (k + 1) := by
              rw [← hplays_δ₀ (k + 1)] at hpk1
              exact captureAt_lt_outAt_any hex hd₀ σ lookahead hframes hpk1
            rw [hcap_d₀, hout_d₀, hδ₀_loc, add_zero] at h2
            have h3 : d.outAt f r (k + 1) ≤ d.outAt f r K_min :=
              (hd.deviceTime_strict (some (m.device r)) _).monotone
                (div_le_div_of_nonneg_right (by exact_mod_cast (show k + 1 ≤ K_min by omega)) m.rate_pos.le)
            have hKmin_lt : d.outAt f r K_min < (J : ℝ) * ℓ - Rtt_max + Δ₀ := by
              have h0lt : d.outAt f r 0 < (J : ℝ) * ℓ - Rtt_max := by
                linarith [le_abs_self (d.outAt f r 0)]
              exact (outSampleFromM_bounds hd r h0lt).2.2.2
            have hJM : (J : ℝ) * ℓ ≤ ((J + M : ℕ) : ℝ) * ℓ :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right J M) hℓ.le
            linarith
          have his : (Spec.playTime (d'.outAtM f r) (playsSG S G d' r) n).isSome := by
            rw [hpt_eq]; rfl
          rw [ite_eq_left ⟨hcap_lt_T, his⟩, hpt_eq, Option.getD_some, Draw.captureAtM_eq hd',
            Draw.captureAtM_eq hd', hcap_d', hcap_d']
          have hcap_diff : d.captureAt f n - d.captureAt f ⌊x⌋₊ ≤ 2 * Δ₀ := by
            rcases le_total n ⌊x⌋₊ with hle | hle
            · have h1 : d.captureAt f n ≤ d.captureAt f ⌊x⌋₊ :=
                (hd.deviceTime_strict none _).monotone
                  (div_le_div_of_nonneg_right (by exact_mod_cast hle) m.rate_pos.le)
              linarith
            · have h1 : d.captureAt f n ≤ d.captureAt f (⌊x⌋₊ + 2) :=
                (hd.deviceTime_strict none _).monotone
                  (div_le_div_of_nonneg_right (by exact_mod_cast hnx2) m.rate_pos.le)
              have h2 := hΔcap_ub ⌊x⌋₊
              have h3 := hΔcap_ub (⌊x⌋₊ + 1)
              linarith
          have hhi_k := hhigh k hak hkK x hpk
          rw [hout_d', hδ_loc, add_zero] at hout_le_t
          have hL_ge : levelThreshold c m.targetLatency C_loc ≤ t_n - d.captureAt f n := by
            have hL1 : levelThreshold c m.targetLatency C_loc + 2 * Δ₀ ≤ L_thr := le_max_right _ _
            linarith
          have hpen_ge : C_loc ≤ levelPenalty c m.targetLatency 0 (t_n - d.captureAt f n) :=
            levelPenalty_ge_of_ge_threshold c m.targetLatency C_loc hpos hL_ge
          have hmin_eq : min (levelPenalty c m.targetLatency 0 (t_n - d.captureAt f n)) C_loc = C_loc :=
            min_eq_right hpen_ge
          rw [hmin_eq, ENNReal.ofReal_mul (localExcessCap_nonneg m f c hu1)]
          exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hd.captureAt_succ_sub_bounds n).1) _
        calc ENNReal.ofReal (C_loc * (Real.exp (-m.clockTolerance) / m.rate) * ((newFrames p a b).card : ℝ))
            = ∑ _n ∈ newFrames p a b, ENNReal.ofReal (C_loc * (Real.exp (-m.clockTolerance) / m.rate)) := by
              rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_comm]
          _ ≤ ∑ n ∈ newFrames p a b,
                if d'.captureAtM f n < T ∧ (Spec.playTime (d'.outAtM f r) (playsSG S G d' r) n).isSome then
                  ENNReal.ofReal (min (levelPenalty c m.targetLatency 0
                      ((Spec.playTime (d'.outAtM f r) (playsSG S G d' r) n).getD 0 - d'.captureAtM f n)) C_loc)
                    * ENNReal.ofReal (d'.captureAtM f (n + 1) - d'.captureAtM f n)
                else 0 := Finset.sum_le_sum hterm
          _ ≤ _ := sum_le_tsum _
      -- Exact algebra: `(1 / R) * C_loc * (exp(-η) / rate) = 2 * C_sync * Δ₀ / (1 - u)`!
      have hcoeff_eq : (1 / (R : ℝ)) * (C_loc * (Real.exp (-m.clockTolerance) / m.rate))
          = 2 * C_sync * ((1 / (1 - u)) * Δ₀) := by
        dsimp only [C_loc, localExcessCap, Δ₀]
        have hexp : Real.exp (2 * m.clockTolerance) * Real.exp (-m.clockTolerance)
            = Real.exp m.clockTolerance := by rw [← Real.exp_add]; congr 1; ring
        have hrate : m.rate ≠ 0 := m.rate_pos.ne'
        calc (1 / (R : ℝ)) * ((2 * (R : ℝ) * C_sync * Real.exp (2 * m.clockTolerance) / (1 - u))
              * (Real.exp (-m.clockTolerance) / m.rate))
            = 2 * C_sync * (1 / (1 - u))
                * ((Real.exp (2 * m.clockTolerance) * Real.exp (-m.clockTolerance)) / m.rate) := by
              field_simp [hRpos.ne', h1u.ne', hrate]
          _ = 2 * C_sync * ((1 / (1 - u)) * (Real.exp m.clockTolerance / m.rate)) := by rw [hexp]; ring
      have hcoeff_miss : ((1 + 2 * (1 - u)) / (1 - u)) * (2 + 1 / (1 - u)) ≤ syncMissCoeff u - 3 := by
        have h1 : 4 + ((1 + 2 * (1 - u)) / (1 - u)) * (2 + 1 / (1 - u)) ≤ syncMissCoeff u := le_max_right _ _
        linarith
      have hconst_le : (1 + (1 - u)) / (1 - u) + 1 ≤ 3 / (1 - u) := by
        have hrew : (1 + (1 - u)) / (1 - u) + 1 = (1 + 2 * (1 - u)) / (1 - u) := by
          field_simp [h1u.ne']; ring
        rw [hrew]
        exact div_le_div_of_nonneg_right (by linarith) h1u.le
      have hK_b : (K_min : ℝ) = (b : ℝ) + 1 := by exact_mod_cast hb1.symm
      have hreal : 2 * C_sync * (d.outAt f r K_min - d.outAt f r a)
          ≤ (1 / (R : ℝ)) * (C_loc * (Real.exp (-m.clockTolerance) / m.rate) * ((newFrames p a b).card : ℝ))
            + (2 * (syncMissCoeff u - 3) * C_sync * Δ₀) * (missedBefore p K_min : ℝ)
            + 2 * C_sync * ((3 / (1 - u)) * Δ₀) := by
        have hm0 : (0 : ℝ) ≤ (missedBefore p K_min : ℝ) := Nat.cast_nonneg _
        have h1 : d.outAt f r K_min - d.outAt f r a
            ≤ ((1 / (1 - u)) * ((newFrames p a b).card : ℝ)
              + (syncMissCoeff u - 3) * (missedBefore p K_min : ℝ)
              + 3 / (1 - u)) * Δ₀ := by
          refine hout_step.trans (mul_le_mul_of_nonneg_right ?_ hΔ₀.le)
          have h2 : ((1 + 2 * (1 - u)) / (1 - u)) * (2 + 1 / (1 - u)) * (missedBefore p K_min : ℝ)
              ≤ (syncMissCoeff u - 3) * (missedBefore p K_min : ℝ) :=
            mul_le_mul_of_nonneg_right hcoeff_miss hm0
          linarith
        have hmul := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * C_sync by linarith)
        refine hmul.trans_eq ?_
        have h1' : (1 / (R : ℝ)) * (C_loc * (Real.exp (-m.clockTolerance) / m.rate) * ((newFrames p a b).card : ℝ))
            = (2 * C_sync * ((1 / (1 - u)) * Δ₀)) * ((newFrames p a b).card : ℝ) := by
          rw [← mul_assoc, hcoeff_eq]
        rw [h1']
        ring
      have hRinv_eq : (R : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / (R : ℝ)) := by
        rw [one_div, ENNReal.ofReal_inv_of_pos hRpos, ENNReal.ofReal_natCast]
      have hcoeff_nn : 0 ≤ 2 * (syncMissCoeff u - 3) * C_sync * Δ₀ := by
        have : 0 ≤ syncMissCoeff u - 3 := by linarith [syncMissCoeff_ge_12 u]
        positivity
      calc ENNReal.ofReal (2 * C_sync * (d.outAt f r K_min - d.outAt f r a))
          ≤ ENNReal.ofReal ((1 / (R : ℝ)) * (C_loc * (Real.exp (-m.clockTolerance) / m.rate) * ((newFrames p a b).card : ℝ))
              + (2 * (syncMissCoeff u - 3) * C_sync * Δ₀) * (missedBefore p K_min : ℝ)
              + 2 * C_sync * ((3 / (1 - u)) * Δ₀)) := ENNReal.ofReal_le_ofReal hreal
        _ ≤ ENNReal.ofReal ((1 / (R : ℝ)) * (C_loc * (Real.exp (-m.clockTolerance) / m.rate) * ((newFrames p a b).card : ℝ)))
              + ENNReal.ofReal ((2 * (syncMissCoeff u - 3) * C_sync * Δ₀) * (missedBefore p K_min : ℝ))
              + ENNReal.ofReal (2 * C_sync * ((3 / (1 - u)) * Δ₀)) :=
            ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le le_rfl)
        _ = (R : ℝ≥0∞)⁻¹ * ENNReal.ofReal (C_loc * (Real.exp (-m.clockTolerance) / m.rate) * ((newFrames p a b).card : ℝ))
              + ENNReal.ofReal (2 * (syncMissCoeff u - 3) * C_sync * Δ₀) * (missedBefore p K_min : ℝ≥0∞)
              + ENNReal.ofReal (2 * C_sync * ((3 / (1 - u)) * Δ₀)) := by
            rw [ENNReal.ofReal_mul (by positivity), ← hRinv_eq,
              ENNReal.ofReal_mul hcoeff_nn, ENNReal.ofReal_natCast]
        _ ≤ _ := by gcongr
    · -- Remote speaker: pay directly via `excessLvlSumSG` + `missedBefore`!
      rw [ite_eq_right hloc]
      have htele : d.outAt f r K_min - d.outAt f r a
          = ∑ k ∈ Finset.Ico a K_min, (d.outAt f r (k + 1) - d.outAt f r k) := by
        have h1 := Finset.sum_Ico_consecutive (f := fun k => d.outAt f r (k + 1) - d.outAt f r k)
          (Nat.zero_le a) haK
        rw [← Finset.range_eq_Ico, ← Finset.range_eq_Ico,
          Finset.sum_range_sub (d.outAt f r), Finset.sum_range_sub (d.outAt f r)] at h1
        linarith
      rw [htele, Finset.mul_sum,
        ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (by linarith) (hΔout_nn k)]
      let Played := (Finset.Ico a K_min).filter fun k => d' ∈ S r k
      let Unplayed := (Finset.Ico a K_min).filter fun k => d' ∉ S r k
      have hpart : ∑ k ∈ Finset.Ico a K_min, ENNReal.ofReal (2 * C_sync * (d.outAt f r (k + 1) - d.outAt f r k))
          = (∑ k ∈ Played, ENNReal.ofReal (2 * C_sync * (d.outAt f r (k + 1) - d.outAt f r k)))
            + (∑ k ∈ Unplayed, ENNReal.ofReal (2 * C_sync * (d.outAt f r (k + 1) - d.outAt f r k))) :=
        (Finset.sum_filter_add_sum_filter_not (Finset.Ico a K_min) (fun k => d' ∈ S r k) _).symm
      rw [hpart]
      have hRinv_eq : (R : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / (R : ℝ)) := by
        rw [one_div, ENNReal.ofReal_inv_of_pos hRpos, ENNReal.ofReal_natCast]
      -- Played steps: paid 100% by `(R : ℝ≥0∞)⁻¹ * excessLvlSumSG`!
      have hplayed_le : ∑ k ∈ Played, ENNReal.ofReal (2 * C_sync * (d.outAt f r (k + 1) - d.outAt f r k))
          ≤ (R : ℝ≥0∞)⁻¹ * excessLvlSumSG m f c C_lvl C_tot S G r K_rem d' := by
        unfold excessLvlSumSG
        rw [← ENNReal.tsum_mul_left]
        refine (Finset.sum_le_sum fun k hk => ?_).trans (sum_le_tsum Played)
        rw [Finset.mem_filter, Finset.mem_Ico] at hk
        obtain ⟨⟨hak, hkK⟩, hSk⟩ := hk
        have hk_rem : k < K_rem d' := lt_of_lt_of_le hkK hKmin_le
        rw [ite_eq_left ⟨hk_rem, hSk⟩, Draw.outAtM_eq hd', Draw.outAtM_eq hd', hout_d', hout_d']
        have hdt_eq : d.outAt f r (k + 1) + extendDelta m δ (m.host r)
            - (d.outAt f r k + extendDelta m δ (m.host r)) = d.outAt f r (k + 1) - d.outAt f r k := by ring
        rw [hdt_eq]
        have hpk : p k = some (G r k d') := by
          have h1 : playsSG S G d' r k = some (G r k d') := by simp [playsSG, hSk]
          rw [← hp_eq]; exact h1
        have hhi_k := hhigh k hak hkK (G r k d') hpk
        have hδ_lo : -Rtt_max ≤ extendDelta m δ (m.host r) := (abs_le.mp hδ_abs).1
        have hsum_ge : d.outAt f r k - d.captureAt f ⌊G r k d'⌋₊ + extendDelta m δ (m.host r)
            ≤ d'.split m.sender (m.host r) * f.roundTrip m.sender (m.host r)
              + bufAtM m f d' r k (G r k d') := by
          unfold bufAtM
          rw [Draw.outAtM_eq hd', Draw.captureAtM_eq hd', hout_d', hcap_d']
          linarith [le_max_left (d.outAt f r k + extendDelta m δ (m.host r) - d.captureAt f ⌊G r k d'⌋₊
            - d'.split m.sender (m.host r) * f.roundTrip m.sender (m.host r)) 0]
        have hL_ge : levelThreshold c m.targetLatency C_tot
            ≤ d'.split m.sender (m.host r) * f.roundTrip m.sender (m.host r)
              + bufAtM m f d' r k (G r k d') := by
          have hL1 : levelThreshold c m.targetLatency C_tot ≤ L_thr := le_max_left _ _
          linarith
        have hpen_ge : C_tot ≤ levelPenalty c m.targetLatency
            (d'.split m.sender (m.host r) * f.roundTrip m.sender (m.host r))
            (bufAtM m f d' r k (G r k d')) := by
          have hpen_eq : levelPenalty c m.targetLatency
                (d'.split m.sender (m.host r) * f.roundTrip m.sender (m.host r))
                (bufAtM m f d' r k (G r k d'))
              = levelPenalty c m.targetLatency 0
                  (d'.split m.sender (m.host r) * f.roundTrip m.sender (m.host r)
                    + bufAtM m f d' r k (G r k d')) := by
            unfold levelPenalty; rw [zero_add]
          rw [hpen_eq]
          exact levelPenalty_ge_of_ge_threshold c m.targetLatency C_tot hpos hL_ge
        have hmax_eq : max (min (levelPenalty c m.targetLatency
              (d'.split m.sender (m.host r) * f.roundTrip m.sender (m.host r))
              (bufAtM m f d' r k (G r k d'))) C_tot - C_lvl) 0 = 2 * (R : ℝ) * C_sync := by
          rw [min_eq_right hpen_ge]
          have hsub : C_tot - C_lvl = 2 * (R : ℝ) * C_sync := by dsimp only [C_tot, e2eLevelCap]; ring
          rw [hsub]
          exact max_eq_left (by positivity)
        rw [hmax_eq, hRinv_eq, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        field_simp [hRpos.ne']
      -- Unplayed steps: each has `missedAt p k = 1`, paid by `2 * (syncMissCoeff u - 3) * C_sync * Δ₀ * missedBefore p K_min`!
      have hunplayed_le : ∑ k ∈ Unplayed, ENNReal.ofReal (2 * C_sync * (d.outAt f r (k + 1) - d.outAt f r k))
          ≤ ENNReal.ofReal (2 * (syncMissCoeff u - 3) * C_sync * Δ₀) * (missedBefore p K_min : ℝ≥0∞) := by
        have hmiss_ge : (Unplayed.card : ℝ≥0∞) ≤ (missedBefore p K_min : ℝ≥0∞) := by
          have hnat : Unplayed.card ≤ missedBefore p K_min := by
            unfold missedBefore
            have hsub : Unplayed ⊆ Finset.range K_min := fun k hk => by
              rw [Finset.mem_filter, Finset.mem_Ico] at hk
              exact Finset.mem_range.mpr hk.1.2
            calc Unplayed.card = ∑ _k ∈ Unplayed, 1 := by simp
              _ ≤ ∑ k ∈ Unplayed, missedAt p k := Finset.sum_le_sum fun k hk => by
                  rw [Finset.mem_filter] at hk
                  have hnone : p k = none := by rw [← hp_eq]; simp [playsSG, hk.2]
                  rw [missedAt_of_none hnone]
              _ ≤ ∑ k ∈ Finset.range K_min, missedAt p k :=
                  Finset.sum_le_sum_of_subset hsub
          exact_mod_cast hnat
        have hstep_le : ∀ k ∈ Unplayed,
            ENNReal.ofReal (2 * C_sync * (d.outAt f r (k + 1) - d.outAt f r k))
              ≤ ENNReal.ofReal (2 * (syncMissCoeff u - 3) * C_sync * Δ₀) := fun k _ => by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : 1 ≤ syncMissCoeff u - 3 := by linarith [syncMissCoeff_ge_12 u]
          have h2 : d.outAt f r (k + 1) - d.outAt f r k ≤ Δ₀ := hΔout_ub k
          calc 2 * C_sync * (d.outAt f r (k + 1) - d.outAt f r k)
              ≤ 2 * C_sync * Δ₀ := mul_le_mul_of_nonneg_left h2 (by linarith)
            _ = 1 * (2 * C_sync * Δ₀) := (one_mul _).symm
            _ ≤ (syncMissCoeff u - 3) * (2 * C_sync * Δ₀) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = 2 * (syncMissCoeff u - 3) * C_sync * Δ₀ := by ring
        calc _ ≤ ∑ _k ∈ Unplayed, ENNReal.ofReal (2 * (syncMissCoeff u - 3) * C_sync * Δ₀) :=
              Finset.sum_le_sum hstep_le
          _ = ENNReal.ofReal (2 * (syncMissCoeff u - 3) * C_sync * Δ₀) * (Unplayed.card : ℝ≥0∞) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ _ := mul_le_mul_right hmiss_ge _
      exact (add_le_add hplayed_le hunplayed_le).trans le_self_add
  -- Now split on whether there is any "good low-latency sample" `k < K_min`:
  let GoodK : Finset ℕ := (Finset.range K_min).filter fun k =>
    ∃ x, p k = some x ∧ d.outAt f r k - d.captureAt f ⌊x⌋₊ ≤ L_thr + Rtt_max
  by_cases hne : GoodK.Nonempty
  · set k_star := GoodK.max' hne
    have hk_mem : k_star ∈ GoodK := Finset.max'_mem GoodK hne
    rw [Finset.mem_filter, Finset.mem_range] at hk_mem
    obtain ⟨hk_lt, x_star, hpk_star, hlat_star⟩ := hk_mem
    have htail_hi : ∀ k, k_star + 1 ≤ k → k < K_min → ∀ x, p k = some x →
        L_thr + Rtt_max < d.outAt f r k - d.captureAt f ⌊x⌋₊ := by
      intro k hk1 hkK x hpk
      by_contra hle
      push Not at hle
      have hmem : k ∈ GoodK := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkK, x, hpk, hle⟩
      have hle_max : k ≤ k_star := Finset.le_max' GoodK k hmem
      omega
    have htail := htail_bound (k_star + 1) (by omega) htail_hi
    -- Split `Finset.range F_cap` at `N_cut := min F_cap (⌊x_star⌋₊ + 1)`:
    set N_cut := min F_cap (⌊x_star⌋₊ + 1)
    have hsplit_sum : ∑ n ∈ Finset.range F_cap,
          (unplayedAt p n : ℝ) * (d.captureAt f (n + 1) - d.captureAt f n)
        = (∑ n ∈ Finset.range N_cut,
            (unplayedAt p n : ℝ) * (d.captureAt f (n + 1) - d.captureAt f n))
          + (∑ n ∈ Finset.Ico N_cut F_cap,
            (unplayedAt p n : ℝ) * (d.captureAt f (n + 1) - d.captureAt f n)) := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
        Finset.sum_Ico_consecutive _ (Nat.zero_le N_cut) (min_le_left _ _)]
    -- Low part (`n < N_cut`): controlled by `firstFrames p + 3 * missedBefore p K_min` via `card_unpassed_le`!
    have hlow_part : ∑ n ∈ Finset.range N_cut,
          (unplayedAt p n : ℝ) * (d.captureAt f (n + 1) - d.captureAt f n)
        ≤ Δ₀ * (firstFrames p : ℝ) + 3 * Δ₀ * (missedBefore p K_min : ℝ) := by
      have hsub : ((Finset.range N_cut).filter fun n => ¬ PlaysFrame p n)
          ⊆ unpassed p (k_star + 1) x_star := by
        intro n hn
        rw [Finset.mem_filter, Finset.mem_range] at hn
        rw [mem_unpassed]
        have hn_le : n ≤ ⌊x_star⌋₊ := by have := min_le_right F_cap (⌊x_star⌋₊ + 1); omega
        exact ⟨hn_le, fun ⟨k, _, hc⟩ => hn.2 ⟨k, hc⟩⟩
      have hcard_le : neverPlayed p N_cut ≤ firstFrames p + 3 * missedBefore p K_min := by
        unfold neverPlayed
        have h1 := Finset.card_le_card hsub
        have h2 := card_unpassed_le hp_pos (k_star + 1) x_star (lastPlayed_succ_some hpk_star)
        have h3 := missedBefore_mono p (show k_star + 1 ≤ K_min by omega)
        omega
      calc ∑ n ∈ Finset.range N_cut, (unplayedAt p n : ℝ) * (d.captureAt f (n + 1) - d.captureAt f n)
          ≤ ∑ n ∈ Finset.range N_cut, (unplayedAt p n : ℝ) * Δ₀ :=
            Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hΔcap_ub n) (Nat.cast_nonneg _)
        _ = (∑ n ∈ Finset.range N_cut, (unplayedAt p n : ℝ)) * Δ₀ := (Finset.sum_mul _ _ _).symm
        _ = (neverPlayed p N_cut : ℝ) * Δ₀ := by rw [neverPlayed_eq_sum, Nat.cast_sum]
        _ ≤ ((firstFrames p + 3 * missedBefore p K_min : ℕ) : ℝ) * Δ₀ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) hΔ₀.le
        _ = Δ₀ * (firstFrames p : ℝ) + 3 * Δ₀ * (missedBefore p K_min : ℝ) := by push_cast; ring
    -- High part (`N_cut ≤ n < F_cap`): bounded by `(d.outAt f r K_min - d.outAt f r (k_star + 1)) + L_thr + ...`!
    have hhigh_part : ∑ n ∈ Finset.Ico N_cut F_cap,
          (unplayedAt p n : ℝ) * (d.captureAt f (n + 1) - d.captureAt f n)
        ≤ (d.outAt f r K_min - d.outAt f r (k_star + 1))
          + (L_thr + 4 * Rtt_max + ((M : ℝ) * ℓ + 4 * Δ₀ + 1) + |d.outAt f r 0| + |d.captureAt f 0|) := by
      have hout_nn : 0 ≤ d.outAt f r K_min - d.outAt f r (k_star + 1) := sub_nonneg.mpr
        ((hd.deviceTime_strict (some (m.device r)) _).monotone
          (div_le_div_of_nonneg_right (by exact_mod_cast (show k_star + 1 ≤ K_min by omega)) m.rate_pos.le))
      have hunp_le1 : ∀ n, (unplayedAt p n : ℝ) ≤ 1 := fun n => by
        unfold unplayedAt; split_ifs <;> norm_num
      have hsum_le : ∑ n ∈ Finset.Ico N_cut F_cap,
            (unplayedAt p n : ℝ) * (d.captureAt f (n + 1) - d.captureAt f n)
          ≤ d.captureAt f F_cap - d.captureAt f N_cut := by
        calc _ ≤ ∑ n ∈ Finset.Ico N_cut F_cap, (d.captureAt f (n + 1) - d.captureAt f n) :=
              Finset.sum_le_sum fun n _ => by nlinarith [hunp_le1 n, hΔcap_nn n]
          _ = d.captureAt f F_cap - d.captureAt f N_cut := by
              have h1 := Finset.sum_Ico_consecutive (f := fun n => d.captureAt f (n + 1) - d.captureAt f n)
                (Nat.zero_le N_cut) (min_le_left _ _)
              rw [← Finset.range_eq_Ico, ← Finset.range_eq_Ico,
                Finset.sum_range_sub (d.captureAt f), Finset.sum_range_sub (d.captureAt f)] at h1
              linarith
      rcases le_or_gt F_cap (⌊x_star⌋₊ + 1) with hle | hgt
      · have hN_eq : N_cut = F_cap := min_eq_left hle
        rw [hN_eq, sub_self] at hsum_le
        rw [hN_eq]
        have hM_nn : 0 ≤ (M : ℝ) * ℓ := mul_nonneg (Nat.cast_nonneg M) hℓ.le
        linarith [abs_nonneg (d.outAt f r 0), abs_nonneg (d.captureAt f 0)]
      · have hN_eq : N_cut = ⌊x_star⌋₊ + 1 := min_eq_right hgt.le
        rw [hN_eq] at hsum_le ⊢
        have hcap_mono : d.captureAt f ⌊x_star⌋₊ ≤ d.captureAt f (⌊x_star⌋₊ + 1) :=
          (hd.deviceTime_strict none _).monotone
            (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) m.rate_pos.le)
        have hout_step_k := hΔout_ub k_star
        have hJM : ((J + M : ℕ) : ℝ) * ℓ = (J : ℝ) * ℓ + (M : ℝ) * ℓ := by push_cast; ring
        linarith [abs_nonneg (d.outAt f r 0), abs_nonneg (d.captureAt f 0)]
    have hcomb_real : 2 * C_sync * ∑ n ∈ Finset.range F_cap,
          (unplayedAt p n : ℝ) * (d.captureAt f (n + 1) - d.captureAt f n)
        ≤ 2 * C_sync * (d.outAt f r K_min - d.outAt f r (k_star + 1))
          + (2 * 3 * C_sync * Δ₀) * (missedBefore p K_min : ℝ)
          + 2 * C_sync * (Δ₀ * (firstFrames p : ℝ) + L_thr + 4 * Rtt_max
              + ((M : ℝ) * ℓ + 4 * Δ₀ + 1) + |d.outAt f r 0| + |d.captureAt f 0|) := by
      rw [hsplit_sum]
      have h1 := add_le_add hlow_part hhigh_part
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * C_sync by linarith)
      linarith
    have hmiss_add : ENNReal.ofReal (2 * (syncMissCoeff u - 3) * C_sync * Δ₀)
          + ENNReal.ofReal (2 * 3 * C_sync * Δ₀)
        = ENNReal.ofReal (syncMissWeight m f c u / (R : ℝ)) := by
      have h1 : 0 ≤ 2 * (syncMissCoeff u - 3) * C_sync * Δ₀ := by
        have : 0 ≤ syncMissCoeff u - 3 := by linarith [syncMissCoeff_ge_12 u]
        positivity
      rw [← ENNReal.ofReal_add h1 (by positivity), hsyncW_div]
      congr 1; ring
    have hconst_add : ENNReal.ofReal (2 * C_sync * ((3 / (1 - u)) * Δ₀))
          + ENNReal.ofReal (2 * C_sync * (Δ₀ * (firstFrames p : ℝ) + L_thr + 4 * Rtt_max
              + ((M : ℝ) * ℓ + 4 * Δ₀ + 1) + |d.outAt f r 0| + |d.captureAt f 0|))
        = ENNReal.ofReal (2 * C_sync * (Δ₀ * (firstFrames p : ℝ) + L_thr + 4 * Rtt_max
              + ((M : ℝ) * ℓ + 4 * Δ₀ + 1) + (3 / (1 - u)) * Δ₀ + |d.outAt f r 0| + |d.captureAt f 0|)) := by
      have hnn1 : 0 ≤ 2 * C_sync * ((3 / (1 - u)) * Δ₀) := by positivity
      have hnn2 : 0 ≤ 2 * C_sync * (Δ₀ * (firstFrames p : ℝ) + L_thr + 4 * Rtt_max
          + ((M : ℝ) * ℓ + 4 * Δ₀ + 1) + |d.outAt f r 0| + |d.captureAt f 0|) := by
        have hM_nn : 0 ≤ (M : ℝ) * ℓ := mul_nonneg (Nat.cast_nonneg M) hℓ.le
        have hff_nn : (0 : ℝ) ≤ (firstFrames p : ℝ) := Nat.cast_nonneg _
        have hinner : 0 ≤ Δ₀ * (firstFrames p : ℝ) + L_thr + 4 * Rtt_max
            + ((M : ℝ) * ℓ + 4 * Δ₀ + 1) + |d.outAt f r 0| + |d.captureAt f 0| := by
          linarith [mul_nonneg hΔ₀.le hff_nn, abs_nonneg (d.outAt f r 0), abs_nonneg (d.captureAt f 0)]
        exact mul_nonneg (by linarith) hinner
      rw [← ENNReal.ofReal_add hnn1 hnn2]
      congr 1; ring
    calc ENNReal.ofReal (2 * C_sync * ∑ n ∈ Finset.range F_cap,
            (unplayedAt p n : ℝ) * (d.captureAt f (n + 1) - d.captureAt f n))
        ≤ ENNReal.ofReal (2 * C_sync * (d.outAt f r K_min - d.outAt f r (k_star + 1)))
            + ENNReal.ofReal (2 * 3 * C_sync * Δ₀) * (missedBefore p K_min : ℝ≥0∞)
            + ENNReal.ofReal (2 * C_sync * (Δ₀ * (firstFrames p : ℝ) + L_thr + 4 * Rtt_max
                + ((M : ℝ) * ℓ + 4 * Δ₀ + 1) + |d.outAt f r 0| + |d.captureAt f 0|)) := by
          refine (ENNReal.ofReal_le_ofReal hcomb_real).trans ?_
          refine ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_add_le.trans ?_) le_rfl)
          exact add_le_add le_rfl (by rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast])
      _ ≤ ((R : ℝ≥0∞)⁻¹ * (if m.host r = m.sender then localFrameLvlSG m f c C_loc S G r T d'
                else excessLvlSumSG m f c C_lvl C_tot S G r K_rem d')
              + ENNReal.ofReal (2 * (syncMissCoeff u - 3) * C_sync * Δ₀) * (missedBefore p K_min : ℝ≥0∞)
              + ENNReal.ofReal (2 * C_sync * ((3 / (1 - u)) * Δ₀)))
            + ENNReal.ofReal (2 * 3 * C_sync * Δ₀) * (missedBefore p K_min : ℝ≥0∞)
            + ENNReal.ofReal (2 * C_sync * (Δ₀ * (firstFrames p : ℝ) + L_thr + 4 * Rtt_max
                + ((M : ℝ) * ℓ + 4 * Δ₀ + 1) + |d.outAt f r 0| + |d.captureAt f 0|)) := by
          gcongr
      _ = (R : ℝ≥0∞)⁻¹ * (if m.host r = m.sender then localFrameLvlSG m f c C_loc S G r T d'
                else excessLvlSumSG m f c C_lvl C_tot S G r K_rem d')
            + (ENNReal.ofReal (2 * (syncMissCoeff u - 3) * C_sync * Δ₀)
                + ENNReal.ofReal (2 * 3 * C_sync * Δ₀)) * (missedBefore p K_min : ℝ≥0∞)
            + (ENNReal.ofReal (2 * C_sync * ((3 / (1 - u)) * Δ₀))
                + ENNReal.ofReal (2 * C_sync * (Δ₀ * (firstFrames p : ℝ) + L_thr + 4 * Rtt_max
                    + ((M : ℝ) * ℓ + 4 * Δ₀ + 1) + |d.outAt f r 0| + |d.captureAt f 0|))) := by ring
      _ = _ := by rw [hmiss_add, hconst_add]
  · -- Empty `GoodK`: every played sample `k < K_min` has high latency!
    have htail_hi : ∀ k, 0 ≤ k → k < K_min → ∀ x, p k = some x →
        L_thr + Rtt_max < d.outAt f r k - d.captureAt f ⌊x⌋₊ := by
      intro k _ hkK x hpk
      by_contra hle
      push Not at hle
      exact hne ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkK, x, hpk, hle⟩⟩
    have htail := htail_bound 0 (Nat.zero_le K_min) htail_hi
    have hunp_le1 : ∀ n, (unplayedAt p n : ℝ) ≤ 1 := fun n => by
      unfold unplayedAt; split_ifs <;> norm_num
    have hsum_le : ∑ n ∈ Finset.range F_cap,
          (unplayedAt p n : ℝ) * (d.captureAt f (n + 1) - d.captureAt f n)
        ≤ d.captureAt f F_cap - d.captureAt f 0 := by
      calc _ ≤ ∑ n ∈ Finset.range F_cap, (d.captureAt f (n + 1) - d.captureAt f n) :=
            Finset.sum_le_sum fun n _ => by nlinarith [hunp_le1 n, hΔcap_nn n]
        _ = d.captureAt f F_cap - d.captureAt f 0 := Finset.sum_range_sub (d.captureAt f) F_cap
    have hcomb_real : 2 * C_sync * ∑ n ∈ Finset.range F_cap,
          (unplayedAt p n : ℝ) * (d.captureAt f (n + 1) - d.captureAt f n)
        ≤ 2 * C_sync * (d.outAt f r K_min - d.outAt f r 0)
          + 2 * C_sync * (Δ₀ * (firstFrames p : ℝ) + L_thr + 4 * Rtt_max
              + ((M : ℝ) * ℓ + 4 * Δ₀ + 1) + |d.outAt f r 0| + |d.captureAt f 0|) := by
      have hJM : ((J + M : ℕ) : ℝ) * ℓ = (J : ℝ) * ℓ + (M : ℝ) * ℓ := by push_cast; ring
      have hff_nn : 0 ≤ Δ₀ * (firstFrames p : ℝ) := mul_nonneg hΔ₀.le (Nat.cast_nonneg _)
      have h1 : d.captureAt f F_cap - d.captureAt f 0
          ≤ (d.outAt f r K_min - d.outAt f r 0)
            + (Δ₀ * (firstFrames p : ℝ) + L_thr + 4 * Rtt_max
                + ((M : ℝ) * ℓ + 4 * Δ₀ + 1) + |d.outAt f r 0| + |d.captureAt f 0|) := by
        linarith [le_abs_self (d.outAt f r 0), neg_le_abs (d.captureAt f 0)]
      have h2 := mul_le_mul_of_nonneg_left (hsum_le.trans h1) (show (0 : ℝ) ≤ 2 * C_sync by linarith)
      linarith
    have hmiss_le : ENNReal.ofReal (2 * (syncMissCoeff u - 3) * C_sync * Δ₀)
        ≤ ENNReal.ofReal (syncMissWeight m f c u / (R : ℝ)) := by
      rw [hsyncW_div]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [hC_sync, hΔ₀])
    have hconst_add : ENNReal.ofReal (2 * C_sync * ((3 / (1 - u)) * Δ₀))
          + ENNReal.ofReal (2 * C_sync * (Δ₀ * (firstFrames p : ℝ) + L_thr + 4 * Rtt_max
              + ((M : ℝ) * ℓ + 4 * Δ₀ + 1) + |d.outAt f r 0| + |d.captureAt f 0|))
        = ENNReal.ofReal (2 * C_sync * (Δ₀ * (firstFrames p : ℝ) + L_thr + 4 * Rtt_max
              + ((M : ℝ) * ℓ + 4 * Δ₀ + 1) + (3 / (1 - u)) * Δ₀ + |d.outAt f r 0| + |d.captureAt f 0|)) := by
      have hnn1 : 0 ≤ 2 * C_sync * ((3 / (1 - u)) * Δ₀) := by positivity
      have hnn2 : 0 ≤ 2 * C_sync * (Δ₀ * (firstFrames p : ℝ) + L_thr + 4 * Rtt_max
          + ((M : ℝ) * ℓ + 4 * Δ₀ + 1) + |d.outAt f r 0| + |d.captureAt f 0|) := by
        have hM_nn : 0 ≤ (M : ℝ) * ℓ := mul_nonneg (Nat.cast_nonneg M) hℓ.le
        have hff_nn : (0 : ℝ) ≤ (firstFrames p : ℝ) := Nat.cast_nonneg _
        have hinner : 0 ≤ Δ₀ * (firstFrames p : ℝ) + L_thr + 4 * Rtt_max
            + ((M : ℝ) * ℓ + 4 * Δ₀ + 1) + |d.outAt f r 0| + |d.captureAt f 0| := by
          linarith [mul_nonneg hΔ₀.le hff_nn, abs_nonneg (d.outAt f r 0), abs_nonneg (d.captureAt f 0)]
        exact mul_nonneg (by linarith) hinner
      rw [← ENNReal.ofReal_add hnn1 hnn2]
      congr 1; ring
    calc ENNReal.ofReal (2 * C_sync * ∑ n ∈ Finset.range F_cap,
            (unplayedAt p n : ℝ) * (d.captureAt f (n + 1) - d.captureAt f n))
        ≤ ENNReal.ofReal (2 * C_sync * (d.outAt f r K_min - d.outAt f r 0))
            + ENNReal.ofReal (2 * C_sync * (Δ₀ * (firstFrames p : ℝ) + L_thr + 4 * Rtt_max
                + ((M : ℝ) * ℓ + 4 * Δ₀ + 1) + |d.outAt f r 0| + |d.captureAt f 0|)) :=
          (ENNReal.ofReal_le_ofReal hcomb_real).trans ENNReal.ofReal_add_le
      _ ≤ ((R : ℝ≥0∞)⁻¹ * (if m.host r = m.sender then localFrameLvlSG m f c C_loc S G r T d'
                else excessLvlSumSG m f c C_lvl C_tot S G r K_rem d')
              + ENNReal.ofReal (2 * (syncMissCoeff u - 3) * C_sync * Δ₀) * (missedBefore p K_min : ℝ≥0∞)
              + ENNReal.ofReal (2 * C_sync * ((3 / (1 - u)) * Δ₀)))
            + ENNReal.ofReal (2 * C_sync * (Δ₀ * (firstFrames p : ℝ) + L_thr + 4 * Rtt_max
                + ((M : ℝ) * ℓ + 4 * Δ₀ + 1) + |d.outAt f r 0| + |d.captureAt f 0|)) := by
          gcongr
      _ = (R : ℝ≥0∞)⁻¹ * (if m.host r = m.sender then localFrameLvlSG m f c C_loc S G r T d'
                else excessLvlSumSG m f c C_lvl C_tot S G r K_rem d')
            + ENNReal.ofReal (2 * (syncMissCoeff u - 3) * C_sync * Δ₀) * (missedBefore p K_min : ℝ≥0∞)
            + (ENNReal.ofReal (2 * C_sync * ((3 / (1 - u)) * Δ₀))
                + ENNReal.ofReal (2 * C_sync * (Δ₀ * (firstFrames p : ℝ) + L_thr + 4 * Rtt_max
                    + ((M : ℝ) * ℓ + 4 * Δ₀ + 1) + |d.outAt f r 0| + |d.captureAt f 0|))) := by ring
      _ ≤ _ := by rw [hconst_add]; gcongr

/-! ## 5. Stage-1 deterministic-horizon `liminf` lower bound (`asym_horizon_liminf_ge`) -/

private theorem measurable_gaugeShiftM_ext [DecidableEq H] (m : Told H R) (f : Member m) :
    Measurable fun p : Draw H R × (NonSender m → ℝ) =>
      p.1.gaugeShiftM m f (extendDelta m p.2) := by
  have hext : Measurable fun p : Draw H R × (NonSender m → ℝ) => extendDelta m p.2 :=
    measurable_pi_iff.mpr fun h => (measurable_extendDelta m h).comp measurable_snd
  exact (measurable_gaugeShiftM m f).comp (measurable_fst.prodMk hext)

private theorem measurable_gaugeShiftM_ext_at [DecidableEq H] (m : Told H R) (f : Member m) (d : Draw H R) :
    Measurable fun δ : NonSender m → ℝ => d.gaugeShiftM m f (extendDelta m δ) :=
  (measurable_gaugeShiftM_ext m f).comp ((measurable_const (a := d)).prodMk measurable_id)

private theorem ennreal_add_liminf_le_e2e (u v : ℕ → ℝ≥0∞) :
    liminf u atTop + liminf v atTop ≤ liminf (fun n => u n + v n) atTop := by
  rw [Filter.liminf_eq_iSup_iInf_of_nat, Filter.liminf_eq_iSup_iInf_of_nat,
    Filter.liminf_eq_iSup_iInf_of_nat, ENNReal.iSup_add]
  refine iSup_le fun n₁ => ?_
  rw [ENNReal.add_iSup]
  refine iSup_le fun n₂ => ?_
  exact le_iSup_of_le (max n₁ n₂) (le_iInf fun m => le_iInf fun hm =>
    add_le_add (iInf₂_le m (le_trans (le_max_left _ _) hm))
      (iInf₂_le m (le_trans (le_max_right _ _) hm)))

private theorem ennreal_liminf_add_zero_le {u v : ℕ → ℝ≥0∞} (hv : Tendsto v atTop (𝓝 0)) :
    liminf (fun n => u n + v n) atTop ≤ liminf u atTop := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hev : ∀ᶠ n in atTop, v n ≤ (ε : ℝ≥0∞) := by
    have hlt := (ENNReal.tendsto_nhds_zero.mp hv) (ε : ℝ≥0∞) (ENNReal.coe_pos.mpr hε)
    exact hlt
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  rw [Filter.liminf_eq_iSup_iInf_of_nat, Filter.liminf_eq_iSup_iInf_of_nat]
  refine iSup_le fun N => ?_
  have h1 : (⨅ m, ⨅ (_ : N ≤ m), (u m + v m)) ≤ ⨅ m, ⨅ (_ : max N N₀ ≤ m), (u m + (ε : ℝ≥0∞)) := by
    refine le_iInf fun m => le_iInf fun hm => ?_
    exact (iInf₂_le m (le_trans (le_max_left _ _) hm)).trans
      (add_le_add le_rfl (hN₀ m (le_trans (le_max_right _ _) hm)))
  have h2 : (⨅ m, ⨅ (_ : max N N₀ ≤ m), (u m + (ε : ℝ≥0∞)))
      = (⨅ m, ⨅ (_ : max N N₀ ≤ m), u m) + (ε : ℝ≥0∞) := by
    have hinner : ∀ m, (⨅ (_ : max N N₀ ≤ m), (u m + (ε : ℝ≥0∞)))
        = (⨅ (_ : max N N₀ ≤ m), u m) + (ε : ℝ≥0∞) := fun m => by
      by_cases hm : max N N₀ ≤ m
      · simp [hm]
      · simp [hm]
    simp_rw [hinner]
    rw [ENNReal.iInf_add]
  rw [h2] at h1
  exact h1.trans (add_le_add (le_iSup (fun k => ⨅ m, ⨅ (_ : k ≤ m), u m) (max N N₀)) le_rfl)

/-- Fiberwise `liminf` lower bound on `asymHorizonObs / T n` for a single good
interior draw `d`. Uses `StallSet S` to separate stalled runs (which pay
`≥ 24 * C_sync`) from non-Zeno runs (which share a common playback `p` and pay
`≥ bayesAsymRiskAt(syncWeights c) - 2α * C_sync` via `speaker_unplayed_duration_le`). -/
private theorem fiber_asym_horizon_liminf_ge [Fintype H] [DecidableEq H]
    {m : Told H R} {f : Member m} (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    {lookahead : ℕ+} {c : Weights} {u C_lvl ℓ : ℝ} {M : ℕ} {Msg : Type} {τ : Solution H R Msg}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hℓ : 0 < ℓ)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hC_sync : 0 < maxSyncFrameCost m f c)
    (hframes : τ.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ} {N : Set (Draw H R)}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k))
    (hNok : ∀ d : Draw H R, (hd : d.Regular f) → d.Shaped f → d ∉ N →
      (∀ r k, τ.plays (drawWorld m f hex d hd) lookahead r k = playsSG S G d r k)
      ∧ τ.WithinStep (drawWorld m f hex d hd) lookahead u)
    {J : ℕ → ℕ} {T : ℕ → ℝ}
    (hT_eq : ∀ n, T n = ((J n + M : ℕ) : ℝ) * ℓ + maxHostRtt m f + Real.exp m.clockTolerance / m.rate + 1)
    (hT_pos : ∀ n, 0 < T n) (hT_tendsto : Tendsto T atTop atTop)
    (hJ_tendsto : Tendsto (fun n => (J n : ℝ)) atTop atTop)
    (hJ_ratio : Tendsto (fun n => (J n : ℝ) * ℓ / T n) atTop (𝓝 1))
    {d : Draw H R} (hr : d.Regular f) (hs : d.Shaped f)
    (hint : ∀ i j t, ∃ k : ℤ, d.jitterCount i j t = (k : ℝ))
    (htxint : ∀ i t, ∃ k : ℤ, d.txJitterCount i t = (k : ℝ))
    (hrxint : ∀ j t, ∃ k : ℤ, d.rxJitterCount j t = (k : ℝ))
    (hZpos : 0 < fiberZ m f d.edgeSplits) (hZfin : fiberZ m f d.edgeSplits < ⊤)
    (hae_good : ∀ᵐ δ ∂(fiberMeasure m f d.edgeSplits), d.gaugeShift m f (extendDelta m δ) ∉ N) :
    ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) d.edgeSplits)
      ≤ liminf (fun n => ∫⁻ δ, asymHorizonObs m f c u C_lvl ℓ S G (J n) (T n)
            (d.gaugeShift m f (extendDelta m δ)) / ENNReal.ofReal (T n)
          ∂(fiberMeasure m f d.edgeSplits)) atTop := by
  classical
  have _ := isProbabilityMeasure_fiberMeasure hZpos hZfin
  let s := d.edgeSplits
  let μ := fiberMeasure m f s
  have hs_ioo : ∀ z : Edge H, s z ∈ Set.Ioo (0 : ℝ) 1 := fun z => hr.split_mem _ _
  set C_sync := maxSyncFrameCost m f c
  set C_tot := e2eLevelCap m f c C_lvl
  set C_loc := localExcessCap m f c u
  set Rtt_max := maxHostRtt m f
  set Δ₀ := Real.exp m.clockTolerance / m.rate
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hΔ₀ : 0 < Δ₀ := div_pos (Real.exp_pos _) m.rate_pos
  have hRtt_pos : 0 < Rtt_max := maxHostRtt_pos m f
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  have hCtot_ge : C_lvl ≤ C_tot := e2eLevelCap_ge m f c C_lvl
  have hCloc_nn : 0 ≤ C_loc := localExcessCap_nonneg m f c hu1
  have hRCsync_le_Cloc : 2 * (R : ℝ) * C_sync ≤ C_loc := by
    dsimp only [C_loc, localExcessCap]
    have hexp1 : 1 ≤ Real.exp (2 * m.clockTolerance) :=
      Real.one_le_exp (by linarith [m.clockTolerance_nonneg])
    have hinv1 : 1 ≤ 1 / (1 - u) := (one_le_div h1u).mpr (by linarith)
    have h2R : 0 ≤ 2 * (R : ℝ) * C_sync := by positivity
    calc 2 * (R : ℝ) * C_sync = (2 * (R : ℝ) * C_sync) * 1 * 1 := by ring
      _ ≤ (2 * (R : ℝ) * C_sync) * Real.exp (2 * m.clockTolerance) * (1 / (1 - u)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp1 h2R) hinv1 zero_le_one (by positivity)
      _ = 2 * (R : ℝ) * C_sync * Real.exp (2 * m.clockTolerance) / (1 - u) := by ring
  have hsyncW_div : syncMissWeight m f c u / (R : ℝ) = 2 * syncMissCoeff u * C_sync * Δ₀ := by
    unfold syncMissWeight; dsimp only [C_sync, Δ₀]
    field_simp [hRpos.ne', m.rate_pos.ne']
  have hsyncW_ge24 : 24 * C_sync * Δ₀ ≤ syncMissWeight m f c u / (R : ℝ) := by
    rw [hsyncW_div]
    have h12 := syncMissCoeff_ge_12 u
    have : 0 ≤ C_sync * Δ₀ := by positivity
    nlinarith
  have hshiftM_eq : ∀ δ, d.gaugeShiftM m f (extendDelta m δ) = d.gaugeShift m f (extendDelta m δ) :=
    fun δ => Draw.gaugeShiftM_eq_gaugeShift hs _
  -- Partition `shiftBox m f` into `H_stall` (stalled in `StallSet S`) and `Q := shiftBox \ H_stall`.
  let H_stall : Set (NonSender m → ℝ) :=
    shiftBox m f ∩ (fun δ => d.gaugeShiftM m f (extendDelta m δ)) ⁻¹' StallSet S
  let Q : Set (NonSender m → ℝ) := shiftBox m f \ H_stall
  have hHm : MeasurableSet H_stall :=
    (measurableSet_shiftBox m f).inter ((measurableSet_stallSet hSm).preimage (measurable_gaugeShiftM_ext_at m f d))
  have hQm : MeasurableSet Q := (measurableSet_shiftBox m f).diff hHm
  set α := (μ H_stall).toReal
  have hα0 : 0 ≤ α := ENNReal.toReal_nonneg
  let U_feas : Set (NonSender m → ℝ) :=
    {δ | ∀ z : Edge H, shiftEdgeSplits m f s δ z ∈ Set.Ioo (0 : ℝ) 1}
  have hU_meas : MeasurableSet U_feas := by
    have : U_feas = ⋂ z : Edge H,
        (fun δ => shiftEdgeSplits m f s δ z) ⁻¹' Set.Ioo (0 : ℝ) 1 := by
      ext δ; simp [U_feas]
    rw [this]
    exact MeasurableSet.iInter fun z => measurableSet_Ioo.preimage
      (measurable_const.add (((measurable_extendDelta m _).sub (measurable_extendDelta m _)).div_const _))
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
  have hQH_disj : Disjoint Q H_stall := disjoint_sdiff_self_left
  have hQH_union : Q ∪ H_stall = shiftBox m f := Set.sdiff_union_of_subset Set.inter_subset_left
  have hμQ_add : μ Q + μ H_stall = 1 := by
    rw [← measure_union hQH_disj hHm, hQH_union, hbox_meas]
  have hμQ_real : (μ Q).toReal = 1 - α := by
    have h1 := congrArg ENNReal.toReal hμQ_add
    rw [ENNReal.toReal_add (measure_ne_top μ Q) (measure_ne_top μ H_stall), ENNReal.toReal_one] at h1
    linarith
  have hsplit_all : ∀ δ ∈ U_feas,
      ∀ i j, d.split i j + (extendDelta m δ j - extendDelta m δ i) / f.roundTrip i j
        ∈ Set.Ioo (0 : ℝ) 1 := fun δ hδ =>
    (shiftEdgeSplits_mem_Ioo_iff hs.split_swap (fun i => hr.split_mem i i) δ).mp hδ
  have hhr_δ : ∀ δ ∈ U_feas, (d.gaugeShift m f (extendDelta m δ)).Regular f :=
    fun δ hδ => hr.gaugeShift (extendDelta m δ) (hsplit_all δ hδ)
  have hhs_δ : ∀ δ ∈ U_feas, (d.gaugeShift m f (extendDelta m δ)).Shaped f :=
    fun δ hδ => hs.gaugeShift (extendDelta m δ) (hsplit_all δ hδ)
  set w := drawWorld m f hex d hr
  have hworld_eq : ∀ δ (hδ : δ ∈ U_feas),
      drawWorld m f hex (d.gaugeShift m f (extendDelta m δ)) (hhr_δ δ hδ)
        = w.shiftHosts (extendDelta m δ)
            (hnet_of_gaugeShift hex hr (extendDelta m δ) fun i j => (hsplit_all δ hδ i j).1) :=
    fun δ hδ => drawWorld_gaugeShift hex hr (extendDelta m δ) (extendDelta_sender m δ)
      (hsplit_all δ hδ) (fun i j => hint i j _) (fun i => htxint i _) (fun j => hrxint j _)
  have hobs_meas : ∀ n, Measurable fun δ : NonSender m → ℝ =>
      asymHorizonObs m f c u C_lvl ℓ S G (J n) (T n) (d.gaugeShift m f (extendDelta m δ))
        / ENNReal.ofReal (T n) := fun n => by
    have heq : (fun δ => asymHorizonObs m f c u C_lvl ℓ S G (J n) (T n)
          (d.gaugeShift m f (extendDelta m δ)) / ENNReal.ofReal (T n))
        = fun δ => asymHorizonObs m f c u C_lvl ℓ S G (J n) (T n)
          (d.gaugeShiftM m f (extendDelta m δ)) / ENNReal.ofReal (T n) :=
      funext fun δ => by rw [hshiftM_eq δ]
    rw [heq]
    exact ((measurable_asymHorizonObs m f c u C_lvl ℓ hSm hGm (J n) (T n)).comp
      (measurable_gaugeShiftM_ext_at m f d)).div_const _
  -- Step 1: On `H_stall`, every `δ ∈ H_stall ∩ U_feas` has `liminf_n (asymHorizonObs / T n) ≥ 24 * C_sync`!
  have hH_liminf : ENNReal.ofReal (24 * α * C_sync)
      ≤ liminf (fun n => ∫⁻ δ in H_stall,
          asymHorizonObs m f c u C_lvl ℓ S G (J n) (T n) (d.gaugeShift m f (extendDelta m δ))
            / ENNReal.ofReal (T n) ∂μ) atTop := by
    have hpt_stall : ∀ᵐ δ ∂(μ.restrict H_stall),
        ENNReal.ofReal (24 * C_sync)
          ≤ liminf (fun n => asymHorizonObs m f c u C_lvl ℓ S G (J n) (T n)
              (d.gaugeShift m f (extendDelta m δ)) / ENNReal.ofReal (T n)) atTop := by
      refine ((ae_restrict_mem hHm).and (ae_restrict_of_ae hU_ae)).mono fun δ ⟨hδH, hδU⟩ => ?_
      set d' := d.gaugeShift m f (extendDelta m δ)
      have hd' : d'.Regular f := hhr_δ δ hδU
      have hst : d' ∈ StallSet S := by dsimp only [d']; rw [← hshiftM_eq δ]; exact hδH.2
      obtain ⟨r₀, K₀, hK₀⟩ := hst
      have hout_d' : ∀ k, d'.outAt f r₀ k = d.outAt f r₀ k + extendDelta m δ (m.host r₀) := fun k => by
        change ((drawWorld m f hex d' hd').speaker r₀).out k = _
        rw [hworld_eq δ hδU]; rfl
      have hδ_abs : |extendDelta m δ (m.host r₀)| ≤ Rtt_max :=
        abs_extendDelta_le_maxHostRtt hδH.1 (m.host r₀)
      let C_off : ℝ := |d.outAt f r₀ 0| + Rtt_max + (K₀ : ℝ) * Δ₀
      have hpt_n : ∀ n,
          ENNReal.ofReal (24 * C_sync * ((J n : ℝ) * ℓ - C_off) / T n)
            ≤ asymHorizonObs m f c u C_lvl ℓ S G (J n) (T n) d' / ENNReal.ofReal (T n) := by
        intro n
        have hTn0 : 0 < T n := hT_pos n
        rw [ENNReal.ofReal_div_of_pos hTn0]
        refine ENNReal.div_le_div_right ?_ _
        set K_r := outSampleFromM m f d' r₀ ((J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r₀))
        have hK_ge : (J n : ℝ) * ℓ - (|d.outAt f r₀ 0| + Rtt_max) ≤ (K_r : ℝ) * Δ₀ := by
          have h1 : (J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r₀) ≤ d'.outAt f r₀ K_r :=
            le_outAt_outSampleFromM hd' r₀ _
          have h2 : d'.outAt f r₀ K_r - d'.outAt f r₀ 0 ≤ (K_r : ℝ) * Δ₀ := by
            have htele : d'.outAt f r₀ K_r - d'.outAt f r₀ 0
                = ∑ k ∈ Finset.range K_r, (d'.outAt f r₀ (k + 1) - d'.outAt f r₀ k) :=
              (Finset.sum_range_sub (d'.outAt f r₀) K_r).symm
            rw [htele]
            calc _ ≤ ∑ _k ∈ Finset.range K_r, Δ₀ :=
                  Finset.sum_le_sum fun k _ => (hd'.outAt_succ_sub_bounds r₀ k).2
              _ = (K_r : ℝ) * Δ₀ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have h3 : d'.outAt f r₀ 0 ≤ |d.outAt f r₀ 0| + Rtt_max := by
            rw [hout_d' 0]; linarith [le_abs_self (d.outAt f r₀ 0), le_abs_self (extendDelta m δ (m.host r₀))]
          linarith [f.roundTrip_pos m.sender (m.host r₀)]
        have hmiss_ge : ((K_r : ℝ) - (K₀ : ℝ)) ≤ (missedBefore (playsSG S G d' r₀) K_r : ℝ) := by
          rcases le_or_gt K_r K₀ with hle | hgt
          · have h1 : (K_r : ℝ) - (K₀ : ℝ) ≤ 0 := by
              have : (K_r : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hle
              linarith
            exact h1.trans (Nat.cast_nonneg _)
          · have hnat : K_r - K₀ ≤ missedBefore (playsSG S G d' r₀) K_r := by
              unfold missedBefore
              have hsub : Finset.Ico K₀ K_r ⊆ Finset.range K_r := fun k hk =>
                Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
              calc K_r - K₀ = ∑ _k ∈ Finset.Ico K₀ K_r, 1 := by simp [Nat.card_Ico]
                _ ≤ ∑ k ∈ Finset.Ico K₀ K_r, missedAt (playsSG S G d' r₀) k :=
                    Finset.sum_le_sum fun k hk => by
                      have hge : K₀ ≤ k := (Finset.mem_Ico.mp hk).1
                      have hnone : playsSG S G d' r₀ k = none := by simp [playsSG, hK₀ k hge]
                      rw [missedAt_of_none hnone]
                _ ≤ ∑ k ∈ Finset.range K_r, missedAt (playsSG S G d' r₀) k :=
                    Finset.sum_le_sum_of_subset hsub
            have hcast : ((K_r - K₀ : ℕ) : ℝ) ≤ (missedBefore (playsSG S G d' r₀) K_r : ℝ) := by
              exact_mod_cast hnat
            rwa [Nat.cast_sub hgt.le] at hcast
        have hmiss_bound : ENNReal.ofReal (24 * C_sync * ((J n : ℝ) * ℓ - C_off))
            ≤ ENNReal.ofReal (syncMissWeight m f c u)
                * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, missedSumSG S G r
                    (fun d₁ => outSampleFromM m f d₁ r ((J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r))) d') := by
          have h1 : 24 * C_sync * ((J n : ℝ) * ℓ - C_off)
              ≤ (syncMissWeight m f c u / (R : ℝ)) * (missedBefore (playsSG S G d' r₀) K_r : ℝ) := by
            have h2 : (J n : ℝ) * ℓ - C_off ≤ ((K_r : ℝ) - (K₀ : ℝ)) * Δ₀ := by
              dsimp only [C_off]; linarith
            have h3 : ((K_r : ℝ) - (K₀ : ℝ)) * Δ₀ ≤ (missedBefore (playsSG S G d' r₀) K_r : ℝ) * Δ₀ :=
              mul_le_mul_of_nonneg_right hmiss_ge hΔ₀.le
            calc 24 * C_sync * ((J n : ℝ) * ℓ - C_off)
                ≤ 24 * C_sync * ((missedBefore (playsSG S G d' r₀) K_r : ℝ) * Δ₀) :=
                  mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
              _ = (24 * C_sync * Δ₀) * (missedBefore (playsSG S G d' r₀) K_r : ℝ) := by ring
              _ ≤ (syncMissWeight m f c u / (R : ℝ)) * (missedBefore (playsSG S G d' r₀) K_r : ℝ) :=
                  mul_le_mul_of_nonneg_right hsyncW_ge24 (Nat.cast_nonneg _)
          have hRinv : (R : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / (R : ℝ)) := by
            rw [one_div, ENNReal.ofReal_inv_of_pos hRpos, ENNReal.ofReal_natCast]
          have hsingle : (missedBefore (playsSG S G d' r₀) K_r : ℝ≥0∞)
              ≤ ∑ r : Fin R, missedSumSG S G r
                  (fun d₁ => outSampleFromM m f d₁ r ((J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r))) d' := by
            rw [← missedSumSG_eq_missedBefore S G r₀
              (fun d₁ => outSampleFromM m f d₁ r₀ ((J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r₀))) d']
            exact Finset.single_le_sum
              (f := fun r : Fin R => missedSumSG S G r
                (fun d₁ => outSampleFromM m f d₁ r ((J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r))) d')
              (fun _ _ => zero_le) (Finset.mem_univ r₀)
          calc ENNReal.ofReal (24 * C_sync * ((J n : ℝ) * ℓ - C_off))
              ≤ ENNReal.ofReal ((syncMissWeight m f c u / (R : ℝ)) * (missedBefore (playsSG S G d' r₀) K_r : ℝ)) :=
                ENNReal.ofReal_le_ofReal h1
            _ = ENNReal.ofReal (syncMissWeight m f c u * (1 / (R : ℝ))) * (missedBefore (playsSG S G d' r₀) K_r : ℝ≥0∞) := by
                rw [ENNReal.ofReal_mul (div_nonneg (syncMissWeight_nonneg m f c u) hRpos.le),
                  ENNReal.ofReal_natCast, div_eq_mul_one_div]
            _ = ENNReal.ofReal (syncMissWeight m f c u) * ((R : ℝ≥0∞)⁻¹ * (missedBefore (playsSG S G d' r₀) K_r : ℝ≥0∞)) := by
                rw [ENNReal.ofReal_mul (syncMissWeight_nonneg m f c u), ← hRinv, mul_assoc]
            _ ≤ _ := mul_le_mul_right (mul_le_mul_right hsingle _) _
        have hcap_ge : ENNReal.ofReal (24 * C_sync * ((J n : ℝ) * ℓ - C_off))
            ≤ ENNReal.ofReal (asymObsRateCap m f c u * T n) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hJ_le_T : (J n : ℝ) * ℓ ≤ T n := by
            have h1 : (J n : ℝ) * ℓ ≤ ((J n + M : ℕ) : ℝ) * ℓ :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right (J n) M) hℓ.le
            rw [hT_eq n]; linarith
          have hCoff_nn : 0 ≤ C_off := by
            dsimp only [C_off]; linarith [abs_nonneg (d.outAt f r₀ 0), mul_nonneg (Nat.cast_nonneg K₀) hΔ₀.le]
          have h24_le : 24 * C_sync ≤ asymObsRateCap m f c u := by
            unfold asymObsRateCap; dsimp only [C_sync]; linarith [hCloc_nn]
          nlinarith [hTn0]
        unfold asymHorizonObs
        exact le_min (hmiss_bound.trans le_add_self) hcap_ge
      have hlim : Tendsto (fun n => ENNReal.ofReal (24 * C_sync * ((J n : ℝ) * ℓ - C_off) / T n))
          atTop (𝓝 (ENNReal.ofReal (24 * C_sync))) := by
        refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
        have hrew : ∀ n, 24 * C_sync * ((J n : ℝ) * ℓ - C_off) / T n
            = (24 * C_sync) * ((J n : ℝ) * ℓ / T n) - (24 * C_sync * C_off) / T n := fun n => by
          have hne : T n ≠ 0 := (hT_pos n).ne'
          field_simp [hne]
        simp_rw [hrew]
        simpa only [mul_one, sub_zero] using
          (tendsto_const_nhds.mul hJ_ratio).sub (tendsto_const_nhds.div_atTop hT_tendsto)
      rw [← hlim.liminf_eq]
      exact Filter.liminf_le_liminf (Eventually.of_forall hpt_n)
        (isBoundedUnder_of ⟨0, fun _ => zero_le⟩) (isCoboundedUnder_ge_of_le atTop (x := ⊤) (fun _ => le_top))
    calc ENNReal.ofReal (24 * α * C_sync)
        = ENNReal.ofReal (24 * C_sync) * μ H_stall := by
          rw [← ENNReal.ofReal_toReal (measure_ne_top μ H_stall),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp only [α]; ring
      _ = ∫⁻ _ in H_stall, ENNReal.ofReal (24 * C_sync) ∂μ := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ δ in H_stall, liminf (fun n => asymHorizonObs m f c u C_lvl ℓ S G (J n) (T n)
            (d.gaugeShift m f (extendDelta m δ)) / ENNReal.ofReal (T n)) atTop ∂μ :=
          lintegral_mono_ae hpt_stall
      _ ≤ _ := lintegral_liminf_le hobs_meas
  have hbar_le : bayesAsymRiskAt m f (syncWeights c) s ≤ C_sync :=
    bayesAsymRiskAt_le_maxAsymFrameCost hs_ioo hZpos hZfin (syncWeights c) hR
  -- Case split on whether `H_stall` alone already covers `bayesAsymRiskAt`:
  by_cases hH_suff : 1 / 2 ≤ α ∨ bayesAsymRiskAt m f (syncWeights c) s ≤ 2 * α * C_sync
  · have h1 : bayesAsymRiskAt m f (syncWeights c) s ≤ 24 * α * C_sync := by
      rcases hH_suff with hα_big | hbar_small <;> nlinarith
    exact (ENNReal.ofReal_le_ofReal h1).trans (hH_liminf.trans
      (Filter.liminf_le_liminf (Eventually.of_forall fun n => setLIntegral_le_lintegral H_stall _)
        (isBoundedUnder_of ⟨0, fun _ => zero_le⟩) (isCoboundedUnder_ge_of_le atTop (x := ⊤) (fun _ => le_top))))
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
      by_contra hno; push Not at hno; rw [ae_iff] at hsub
      have huniv : {δ | ¬ (δ ∈ Q ∧ δ ∈ U_feas ∧ d.gaugeShift m f (extendDelta m δ) ∉ N)} = Set.univ := by
        ext δ; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        rintro ⟨h1, h2, h3⟩; exact h3 (hno δ h1 h2)
      rw [huniv, Measure.restrict_apply_univ] at hsub
      exact hμQ_pos.ne' hsub
    obtain ⟨δ₀, hδ₀Q, hδ₀U, hδ₀N⟩ := hne_Q
    -- Every `δ ∈ Q ∩ U_feas` with `d.gaugeShift δ ∉ N` is non-Zeno (since `δ ∉ H_stall`)!
    have hprog_of_Q : ∀ δ (hδQ : δ ∈ Q) (hδU : δ ∈ U_feas)
        (hδN : d.gaugeShift m f (extendDelta m δ) ∉ N),
        ∀ T_ev : Time, ∃ step,
          T_ev < τ.eventTime (drawWorld m f hex (d.gaugeShift m f (extendDelta m δ)) (hhr_δ δ hδU))
            lookahead step := by
      intro δ hδQ hδU hδN
      by_contra hno
      push Not at hno
      obtain ⟨T₀, hT₀⟩ := hno
      set d' := d.gaugeShift m f (extendDelta m δ)
      have hd' := hhr_δ δ hδU
      set wδ := drawWorld m f hex d' hd'
      let r₀ : Fin R := ⟨0, hR⟩
      obtain ⟨b₀, hb₀⟩ := hd'.asked_unbounded hex r₀ T₀
      have hstall : d' ∈ StallSet S := by
        refine ⟨r₀, (wδ.speaker r₀).first b₀, fun k hk => ?_⟩
        have hnone : τ.plays wδ lookahead r₀ k = none :=
          τ.plays_eq_none_of_stalled wδ lookahead hT₀ r₀ hb₀ hk
        have hsg := (hNok d' hd' (hhs_δ δ hδU) hδN).1 r₀ k
        rw [hnone] at hsg
        intro hSk; simp [playsSG, hSk] at hsg
      exact hδQ.2 ⟨hδQ.1, by simp only [Set.mem_preimage, hshiftM_eq δ]; exact hstall⟩
    set d₀ := d.gaugeShift m f (extendDelta m δ₀)
    have hd₀ := hhr_δ δ₀ hδ₀U
    set w₀ := drawWorld m f hex d₀ hd₀
    set p := playsSG S G d₀
    have hplays_δ₀ : ∀ r k, τ.plays w₀ lookahead r k = p r k := (hNok d₀ hd₀ (hhs_δ δ₀ hδ₀U) hδ₀N).1
    have hstep_δ₀ : τ.WithinStep w₀ lookahead u := (hNok d₀ hd₀ (hhs_δ δ₀ hδ₀U) hδ₀N).2
    have hprog₀ := hprog_of_Q δ₀ hδ₀Q hδ₀U hδ₀N
    -- Common playback `playsSG S G (d.gaugeShift δ) = p` on `Q ∩ U_feas \ N`!
    have hplays_eq : ∀ δ (hδQ : δ ∈ Q) (hδU : δ ∈ U_feas)
        (hδN : d.gaugeShift m f (extendDelta m δ) ∉ N),
        playsSG S G (d.gaugeShift m f (extendDelta m δ)) = p := by
      intro δ hδQ hδU hδN
      set d' := d.gaugeShift m f (extendDelta m δ)
      have hd' := hhr_δ δ hδU
      set wδ := drawWorld m f hex d' hd'
      have hprog_δ := hprog_of_Q δ hδQ hδU hδN
      have hw0_eq := hworld_eq δ₀ hδ₀U
      have hwδ_eq := hworld_eq δ hδU
      have hcomp := World.shiftHosts_shiftHosts w (extendDelta m δ₀) (extendDelta m δ)
        (hnet_of_gaugeShift hex hr (extendDelta m δ₀) fun i j => (hsplit_all δ₀ hδ₀U i j).1)
        (hnet_of_gaugeShift hex hr (extendDelta m δ) fun i j => (hsplit_all δ hδU i j).1)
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
      have hprog' : ∀ T_ev : Time, ∃ step,
          T_ev < τ.eventTime (w₀.shiftHosts (fun h => extendDelta m δ h - extendDelta m δ₀ h) hnet_rel)
            lookahead step := by rw [← hrel]; exact hprog_δ
      have hsh := τ.plays_shiftHosts w₀ lookahead
        (fun h => extendDelta m δ h - extendDelta m δ₀ h) hΔs hnet_rel hprog₀ hprog'
      rw [← hrel] at hsh
      funext r k
      rw [← (hNok d' hd' (hhs_δ δ hδU) hδN).1 r k, hsh, hplays_δ₀ r k]
    -- Choose `n₀` large enough that all initial offsets/startup bounds are smaller than `J n * ℓ` and `T n`.
    let outMax : ℝ := Finset.univ.sup' ⟨⟨0, hR⟩, Finset.mem_univ _⟩ (fun r => |d.outAt f r 0|)
    have houtMax_ge : ∀ r : Fin R, |d.outAt f r 0| ≤ outMax :=
      fun r => Finset.le_sup' (fun r => |d.outAt f r 0|) (Finset.mem_univ r)
    have hev_n : ∀ᶠ n : ℕ in atTop,
        outMax + 2 * Rtt_max < (J n : ℝ) * ℓ ∧ |d.captureAt f 0| + Δ₀ < T n
          ∧ outMax + 2 * Rtt_max < T n := by
      have h1 : ∀ᶠ n in atTop, outMax + 2 * Rtt_max < (J n : ℝ) * ℓ :=
        (hJ_tendsto.atTop_mul_const hℓ).eventually (eventually_gt_atTop _)
      have h2 : ∀ᶠ n in atTop, |d.captureAt f 0| + Δ₀ < T n :=
        hT_tendsto.eventually (eventually_gt_atTop _)
      have h3 : ∀ᶠ n in atTop, outMax + 2 * Rtt_max < T n :=
        hT_tendsto.eventually (eventually_gt_atTop _)
      exact h1.and (h2.and h3)
    -- Define the `δ`- and `n`-independent `O(1)` startup constant summed over speakers:
    set L_thr := max (levelThreshold c m.targetLatency C_tot)
      (levelThreshold c m.targetLatency C_loc + 2 * Δ₀)
    let Const_d : ℝ := ∑ r : Fin R, 2 * C_sync * (Δ₀ * (firstFrames (p r) : ℝ) + L_thr + 4 * Rtt_max
      + ((M : ℝ) * ℓ + 4 * Δ₀ + 1) + (3 / (1 - u)) * Δ₀ + |d.outAt f r 0| + |d.captureAt f 0|)
    have hConst_nn : 0 ≤ Const_d := Finset.sum_nonneg fun r _ => by
      have hL_nn : 0 ≤ L_thr := (levelThreshold_nonneg c m.targetLatency C_tot).trans (le_max_left _ _)
      have hM_nn : 0 ≤ (M : ℝ) * ℓ := mul_nonneg (Nat.cast_nonneg M) hℓ.le
      have hff_nn : 0 ≤ Δ₀ * (firstFrames (p r) : ℝ) := mul_nonneg hΔ₀.le (Nat.cast_nonneg _)
      have h3u_nn : 0 ≤ (3 / (1 - u)) * Δ₀ := by positivity
      have hinner : 0 ≤ Δ₀ * (firstFrames (p r) : ℝ) + L_thr + 4 * Rtt_max
          + ((M : ℝ) * ℓ + 4 * Δ₀ + 1) + (3 / (1 - u)) * Δ₀ + |d.outAt f r 0| + |d.captureAt f 0| := by
        linarith [abs_nonneg (d.outAt f r 0), abs_nonneg (d.captureAt f 0)]
      exact mul_nonneg (by linarith) hinner
    -- Per-`n` lower bound on `∫⁻ δ in Q, asymHorizonObs n / T n ∂μ` (for all sufficiently large `n`):
    have hQ_per_n : ∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal ((bayesAsymRiskAt m f (syncWeights c) s - 2 * α * C_sync)
            * (1 - d.captureAt f 0 / T n))
          ≤ (∫⁻ δ in Q, asymHorizonObs m f c u C_lvl ℓ S G (J n) (T n)
                (d.gaugeShift m f (extendDelta m δ)) / ENNReal.ofReal (T n) ∂μ)
            + ENNReal.ofReal (Const_d / T n) := by
      filter_upwards [hev_n] with n ⟨hJn_lo, hTn_cap, hTn_out⟩
      have hTn0 : 0 < T n := hT_pos n
      let F_cap := Nat.find (hr.capture_unbounded (T n))
      let K_min : Fin R → ℕ := fun r => outSampleFromM m f d r ((J n : ℝ) * ℓ - Rtt_max)
      let M_tot : ℝ≥0∞ := ENNReal.ofReal (syncMissWeight m f c u / (R : ℝ))
        * ∑ r : Fin R, (missedBefore (p r) (K_min r) : ℝ≥0∞)
      have hΔcap_nn : ∀ i, 0 ≤ d.captureAt f (i + 1) - d.captureAt f i := fun i => by
        linarith [(hr.captureAt_succ_sub_bounds i).1, div_pos (Real.exp_pos (-m.clockTolerance)) m.rate_pos]
      have hFcap_lt : d.captureAt f F_cap < T n + Δ₀ := by
        have hF0 : F_cap ≠ 0 := by
          intro h0
          have hspec : T n ≤ d.captureAt f 0 := by simpa [F_cap, h0] using Nat.find_spec (hr.capture_unbounded (T n))
          linarith [le_abs_self (d.captureAt f 0)]
        have hprev : d.captureAt f (F_cap - 1) < T n :=
          not_le.mp (Nat.find_min (hr.capture_unbounded (T n)) (by omega))
        have hst := (hr.captureAt_succ_sub_bounds (F_cap - 1)).2
        rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hF0)] at hst
        linarith
      by_cases hM_big : ENNReal.ofReal (24 * C_sync * T n) ≤ M_tot
      · -- Case (i): `M_tot ≥ 24 * C_sync * T n` → `asymHorizonObs ≥ 24 * C_sync * T n` a.e. on `Q`!
        have hpt_big : ∀ᵐ δ ∂(μ.restrict Q),
            ENNReal.ofReal (24 * C_sync)
              ≤ asymHorizonObs m f c u C_lvl ℓ S G (J n) (T n)
                  (d.gaugeShift m f (extendDelta m δ)) / ENNReal.ofReal (T n) := by
          refine ((ae_restrict_mem hQm).and hQ_good_ae).mono fun δ ⟨hδQ, hδU, hδN⟩ => ?_
          set d' := d.gaugeShift m f (extendDelta m δ)
          have hd' := hhr_δ δ hδU
          have hp_d' := hplays_eq δ hδQ hδU hδN
          have hK_le : ∀ r, K_min r ≤ outSampleFromM m f d' r ((J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r)) := by
            intro r; by_contra hgt
            have hlt := not_le.mp hgt
            have h1 := outAt_lt_of_lt_outSampleFromM hr r _ hlt
            have h2 := le_outAt_outSampleFromM hd' r ((J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r))
            have hout_d' : d'.outAt f r (outSampleFromM m f d' r ((J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r)))
                = d.outAt f r (outSampleFromM m f d' r ((J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r)))
                  + extendDelta m δ (m.host r) := by
              change ((drawWorld m f hex d' hd').speaker r).out _ = _
              rw [hworld_eq δ hδU]; rfl
            rw [hout_d'] at h2
            have h3 : extendDelta m δ (m.host r) ≤ Rtt_max :=
              (le_abs_self _).trans (abs_extendDelta_le_maxHostRtt hδQ.1 (m.host r))
            linarith [f.roundTrip_pos m.sender (m.host r)]
          have hmiss_ge : M_tot ≤ ENNReal.ofReal (syncMissWeight m f c u)
              * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, missedSumSG S G r
                  (fun d₁ => outSampleFromM m f d₁ r ((J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r))) d') := by
            have hRinv : (R : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / (R : ℝ)) := by
              rw [one_div, ENNReal.ofReal_inv_of_pos hRpos, ENNReal.ofReal_natCast]
            have hcoeff : ENNReal.ofReal (syncMissWeight m f c u / (R : ℝ))
                = ENNReal.ofReal (syncMissWeight m f c u) * (R : ℝ≥0∞)⁻¹ := by
              rw [div_eq_mul_one_div, ENNReal.ofReal_mul (syncMissWeight_nonneg m f c u), hRinv]
            dsimp only [M_tot]
            rw [hcoeff, mul_assoc]
            refine mul_le_mul_right (mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _) _
            rw [missedSumSG_eq_missedBefore, hp_d']
            exact_mod_cast missedBefore_mono (p r) (hK_le r)
          have hcap_ge : ENNReal.ofReal (24 * C_sync * T n)
              ≤ ENNReal.ofReal (asymObsRateCap m f c u * T n) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have : 24 * C_sync ≤ asymObsRateCap m f c u := by
              unfold asymObsRateCap; dsimp only [C_sync]; linarith [hCloc_nn]
            nlinarith [hTn0]
          rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hTn0).ne') (Or.inl ENNReal.ofReal_ne_top),
            ← ENNReal.ofReal_mul (by positivity)]
          unfold asymHorizonObs
          exact le_min ((hM_big.trans hmiss_ge).trans le_add_self) hcap_ge
        have hQ_ge : ENNReal.ofReal ((1 - α) * (24 * C_sync))
            ≤ ∫⁻ δ in Q, asymHorizonObs m f c u C_lvl ℓ S G (J n) (T n)
                (d.gaugeShift m f (extendDelta m δ)) / ENNReal.ofReal (T n) ∂μ := by
          calc ENNReal.ofReal ((1 - α) * (24 * C_sync))
              = ENNReal.ofReal (24 * C_sync) * μ Q := by
                rw [← ENNReal.ofReal_toReal (measure_ne_top μ Q), hμQ_real,
                  ← ENNReal.ofReal_mul (by positivity), mul_comm]
            _ = ∫⁻ _ in Q, ENNReal.ofReal (24 * C_sync) ∂μ := (setLIntegral_const _ _).symm
            _ ≤ _ := lintegral_mono_ae hpt_big
        have h1 : (bayesAsymRiskAt m f (syncWeights c) s - 2 * α * C_sync) * (1 - d.captureAt f 0 / T n)
            ≤ (1 - α) * (24 * C_sync) := by
          have hfrac : 1 - d.captureAt f 0 / T n ≤ 2 := by
            have h1' : -d.captureAt f 0 / T n ≤ 1 := by
              rw [div_le_one hTn0]; linarith [neg_le_abs (d.captureAt f 0)]
            linarith [show -d.captureAt f 0 / T n = -(d.captureAt f 0 / T n) by ring]
          have hbar_sub : bayesAsymRiskAt m f (syncWeights c) s - 2 * α * C_sync ≤ C_sync := by nlinarith
          nlinarith [hbar_gt]
        exact (ENNReal.ofReal_le_ofReal h1).trans (hQ_ge.trans le_self_add)
      · -- Case (ii): `M_tot < 24 * C_sync * T n` → `asymHorizonObs` does NOT clip `A(δ) + B(δ) + M_tot`!
        have hM_lt : M_tot ≤ ENNReal.ofReal (24 * C_sync * T n) := (not_le.mp hM_big).le
        let K_r : Fin R → Draw H R → ℕ := fun r d₁ =>
          outSampleFromM m f d₁ r ((J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r))
        let B_obs : (NonSender m → ℝ) → ℝ≥0∞ := fun δ =>
          (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            (if m.host r = m.sender then
              localFrameLvlSG m f c C_loc S G r (T n) (d.gaugeShift m f (extendDelta m δ))
             else excessLvlSumSG m f c C_lvl C_tot S G r (K_r r) (d.gaugeShift m f (extendDelta m δ)))
        have hA_meas : Measurable fun δ : NonSender m → ℝ =>
            frameCapSyncSG m f c S G (T n) (d.gaugeShift m f (extendDelta m δ)) := by
          have heq : (fun δ => frameCapSyncSG m f c S G (T n) (d.gaugeShift m f (extendDelta m δ)))
              = fun δ => frameCapSyncSG m f c S G (T n) (d.gaugeShiftM m f (extendDelta m δ)) :=
            funext fun δ => by rw [hshiftM_eq δ]
          rw [heq]; exact (measurable_frameCapSyncSG m f c hSm hGm (T n)).comp (measurable_gaugeShiftM_ext_at m f d)
        have hB_meas : Measurable B_obs := by
          have heq : B_obs = fun δ => (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              (if m.host r = m.sender then
                localFrameLvlSG m f c C_loc S G r (T n) (d.gaugeShiftM m f (extendDelta m δ))
               else excessLvlSumSG m f c C_lvl C_tot S G r (K_r r) (d.gaugeShiftM m f (extendDelta m δ))) :=
            funext fun δ => by dsimp only [B_obs]; simp_rw [hshiftM_eq δ]
          rw [heq]
          refine measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ => ?_)
          by_cases hloc : m.host r = m.sender
          · simp_rw [ite_eq_left hloc]
            exact (measurable_localFrameLvlSG m f c C_loc hSm hGm r (T n)).comp (measurable_gaugeShiftM_ext_at m f d)
          · simp_rw [ite_eq_right hloc]
            exact (measurable_excessLvlSumSG m f c C_lvl C_tot hSm hGm r
              (measurable_outSampleFromM f r measurable_const)).comp (measurable_gaugeShiftM_ext_at m f d)
        -- Unclipped lower bound `A(δ) + B(δ) + M_tot ≤ asymHorizonObs n (d.gaugeShift δ)` a.e. on `Q`!
        have hunclip : ∀ᵐ δ ∂(μ.restrict Q),
            frameCapSyncSG m f c S G (T n) (d.gaugeShift m f (extendDelta m δ)) + B_obs δ + M_tot
              ≤ asymHorizonObs m f c u C_lvl ℓ S G (J n) (T n) (d.gaugeShift m f (extendDelta m δ)) := by
          refine ((ae_restrict_mem hQm).and hQ_good_ae).mono fun δ ⟨hδQ, hδU, hδN⟩ => ?_
          set d' := d.gaugeShift m f (extendDelta m δ)
          have hd' := hhr_δ δ hδU
          have hp_d' := hplays_eq δ hδQ hδU hδN
          have hcap_d' : ∀ i, d'.captureAt f i = d.captureAt f i := fun i => by
            change (drawWorld m f hex d' hd').source.capture i = _; rw [hworld_eq δ hδU]; rfl
          have hout_d' : ∀ r k, d'.outAt f r k = d.outAt f r k + extendDelta m δ (m.host r) := fun r k => by
            change ((drawWorld m f hex d' hd').speaker r).out k = _; rw [hworld_eq δ hδU]; rfl
          -- 1) `M_tot ≤ missed term`
          have hmiss_ge : M_tot ≤ ENNReal.ofReal (syncMissWeight m f c u)
              * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, missedSumSG S G r (K_r r) d') := by
            have hRinv : (R : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / (R : ℝ)) := by
              rw [one_div, ENNReal.ofReal_inv_of_pos hRpos, ENNReal.ofReal_natCast]
            have hcoeff : ENNReal.ofReal (syncMissWeight m f c u / (R : ℝ))
                = ENNReal.ofReal (syncMissWeight m f c u) * (R : ℝ≥0∞)⁻¹ := by
              rw [div_eq_mul_one_div, ENNReal.ofReal_mul (syncMissWeight_nonneg m f c u), hRinv]
            dsimp only [M_tot]; rw [hcoeff, mul_assoc]
            refine mul_le_mul_right (mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _) _
            rw [missedSumSG_eq_missedBefore, hp_d']
            have hK_le : K_min r ≤ K_r r d' := by
              by_contra hgt; have hlt := not_le.mp hgt
              have h1 := outAt_lt_of_lt_outSampleFromM hr r _ hlt
              have h2 := le_outAt_outSampleFromM hd' r ((J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r))
              rw [hout_d'] at h2
              have h3 : extendDelta m δ (m.host r) ≤ Rtt_max :=
                (le_abs_self _).trans (abs_extendDelta_le_maxHostRtt hδQ.1 (m.host r))
              linarith [f.roundTrip_pos m.sender (m.host r)]
            exact_mod_cast missedBefore_mono (p r) hK_le
          -- 2) `A(δ) ≤ 20 * C_sync * T n`
          have hcap_span : d.captureAt f F_cap - d.captureAt f 0 ≤ 2 * T n := by
            linarith [neg_le_abs (d.captureAt f 0)]
          have hA_le : frameCapSyncSG m f c S G (T n) d' ≤ ENNReal.ofReal (20 * C_sync * T n) := by
            unfold frameCapSyncSG
            rw [tsum_eq_sum (s := Finset.range F_cap) fun i hi => by
              refine ite_eq_right fun hcond => ?_
              have hge : F_cap ≤ i := not_lt.mp fun hlt => hi (Finset.mem_range.mpr hlt)
              have h1 : T n ≤ d.captureAt f F_cap := Nat.find_spec (hr.capture_unbounded (T n))
              have h2 : d.captureAt f F_cap ≤ d.captureAt f i :=
                (hr.deviceTime_strict none _).monotone
                  (div_le_div_of_nonneg_right (by exact_mod_cast hge) m.rate_pos.le)
              rw [Draw.captureAtM_eq hd', hcap_d'] at hcond
              linarith [hcond.1]]
            calc _ ≤ ∑ i ∈ Finset.range F_cap,
                    ENNReal.ofReal (10 * C_sync) * ENNReal.ofReal (d.captureAt f (i + 1) - d.captureAt f i) := by
                  refine Finset.sum_le_sum fun i _ => ?_
                  split_ifs
                  · rw [Draw.captureAtM_eq hd', Draw.captureAtM_eq hd', hcap_d', hcap_d']
                    exact mul_le_mul_left (min_le_left _ _) _
                  · exact zero_le
              _ = ENNReal.ofReal (10 * C_sync) * ENNReal.ofReal (d.captureAt f F_cap - d.captureAt f 0) := by
                  rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hΔcap_nn i),
                    Finset.sum_range_sub (d.captureAt f)]
              _ ≤ ENNReal.ofReal (10 * C_sync) * ENNReal.ofReal (2 * T n) :=
                  mul_le_mul_right (ENNReal.ofReal_le_ofReal hcap_span) _
              _ = ENNReal.ofReal (20 * C_sync * T n) := by
                  rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
          -- 3) `B_obs δ ≤ 2 * C_loc * T n`
          have hB_le : B_obs δ ≤ ENNReal.ofReal (2 * C_loc * T n) := by
            have hper_r : ∀ r : Fin R,
                (if m.host r = m.sender then localFrameLvlSG m f c C_loc S G r (T n) d'
                 else excessLvlSumSG m f c C_lvl C_tot S G r (K_r r) d')
                  ≤ ENNReal.ofReal (2 * C_loc * T n) := by
              intro r
              by_cases hloc : m.host r = m.sender
              · rw [ite_eq_left hloc]; unfold localFrameLvlSG
                rw [tsum_eq_sum (s := Finset.range F_cap) fun i hi => by
                  refine ite_eq_right fun hcond => ?_
                  have hge : F_cap ≤ i := not_lt.mp fun hlt => hi (Finset.mem_range.mpr hlt)
                  have h1 : T n ≤ d.captureAt f F_cap := Nat.find_spec (hr.capture_unbounded (T n))
                  have h2 : d.captureAt f F_cap ≤ d.captureAt f i :=
                    (hr.deviceTime_strict none _).monotone
                      (div_le_div_of_nonneg_right (by exact_mod_cast hge) m.rate_pos.le)
                  rw [Draw.captureAtM_eq hd', hcap_d'] at hcond; linarith [hcond.1]]
                calc _ ≤ ∑ i ∈ Finset.range F_cap,
                        ENNReal.ofReal C_loc * ENNReal.ofReal (d.captureAt f (i + 1) - d.captureAt f i) := by
                      refine Finset.sum_le_sum fun i _ => ?_
                      split_ifs
                      · rw [Draw.captureAtM_eq hd', Draw.captureAtM_eq hd', hcap_d', hcap_d']
                        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (min_le_right _ _)) _
                      · exact zero_le
                  _ = ENNReal.ofReal C_loc * ENNReal.ofReal (d.captureAt f F_cap - d.captureAt f 0) := by
                      rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hΔcap_nn i),
                        Finset.sum_range_sub (d.captureAt f)]
                  _ ≤ ENNReal.ofReal C_loc * ENNReal.ofReal (2 * T n) :=
                      mul_le_mul_right (ENNReal.ofReal_le_ofReal hcap_span) _
                  _ = ENNReal.ofReal (2 * C_loc * T n) := by
                      rw [← ENNReal.ofReal_mul hCloc_nn]; congr 1; ring
              · rw [ite_eq_right hloc]; unfold excessLvlSumSG
                rw [tsum_eq_sum (s := Finset.range (K_r r d')) fun k hk =>
                  ite_eq_right fun h => hk (Finset.mem_range.mpr h.1)]
                have hΔo_nn : ∀ k, 0 ≤ d'.outAt f r (k + 1) - d'.outAt f r k := fun k => by
                  linarith [(hd'.outAt_succ_sub_bounds r k).1, div_pos (Real.exp_pos (-m.clockTolerance)) m.rate_pos]
                have hout_span : d'.outAt f r (K_r r d') - d'.outAt f r 0 ≤ 2 * T n := by
                  have hδ_abs := abs_extendDelta_le_maxHostRtt hδQ.1 (m.host r)
                  have hout0_lt : d'.outAt f r 0 < (J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r) := by
                    rw [hout_d' r 0]
                    have h1 := houtMax_ge r
                    linarith [le_abs_self (d.outAt f r 0), le_abs_self (extendDelta m δ (m.host r)),
                      f.roundTrip_pos m.sender (m.host r)]
                  have hKr_lt := (outSampleFromM_bounds hd' r hout0_lt).2.2.2
                  have hJM : (J n : ℝ) * ℓ ≤ ((J n + M : ℕ) : ℝ) * ℓ :=
                    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right (J n) M) hℓ.le
                  have hRtt_le := le_maxHostRtt m f (m.host r)
                  have h0_lo : -(outMax + Rtt_max) ≤ d'.outAt f r 0 := by
                    rw [hout_d' r 0]
                    have h1 := houtMax_ge r
                    linarith [neg_le_abs (d.outAt f r 0), neg_le_abs (extendDelta m δ (m.host r))]
                  rw [hT_eq n] at hTn_out ⊢
                  linarith
                calc _ ≤ ∑ k ∈ Finset.range (K_r r d'),
                        ENNReal.ofReal ((d'.outAt f r (k + 1) - d'.outAt f r k) * C_loc) := by
                      refine Finset.sum_le_sum fun k _ => ?_
                      split_ifs
                      · rw [Draw.outAtM_eq hd', Draw.outAtM_eq hd']
                        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (hΔo_nn k))
                        have hsub : C_tot - C_lvl = 2 * (R : ℝ) * C_sync := by
                          dsimp only [C_tot, e2eLevelCap]; ring
                        exact max_le (by linarith [min_le_right (levelPenalty c m.targetLatency
                          (d'.split m.sender (m.host r) * f.roundTrip m.sender (m.host r))
                          (bufAtM m f d' r k (G r k d'))) C_tot]) hCloc_nn
                      · exact zero_le
                  _ = ENNReal.ofReal ((d'.outAt f r (K_r r d') - d'.outAt f r 0) * C_loc) := by
                      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (hΔo_nn k) hCloc_nn),
                        ← Finset.sum_mul, Finset.sum_range_sub (d'.outAt f r)]
                  _ ≤ ENNReal.ofReal (2 * C_loc * T n) :=
                      ENNReal.ofReal_le_ofReal (by nlinarith [hCloc_nn])
            have hRne : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
            have hRtop : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
            calc B_obs δ ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R, ENNReal.ofReal (2 * C_loc * T n) :=
                  mul_le_mul_right (Finset.sum_le_sum fun r _ => hper_r r) _
              _ = ENNReal.ofReal (2 * C_loc * T n) := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                    ← mul_assoc, ENNReal.inv_mul_cancel hRne hRtop, one_mul]
          -- Combine into `≤ asymObsRateCap * T n`:
          have hsum_le_cap : frameCapSyncSG m f c S G (T n) d' + B_obs δ + M_tot
              ≤ ENNReal.ofReal (asymObsRateCap m f c u * T n) := by
            calc _ ≤ ENNReal.ofReal (20 * C_sync * T n) + ENNReal.ofReal (2 * C_loc * T n)
                    + ENNReal.ofReal (24 * C_sync * T n) := add_le_add (add_le_add hA_le hB_le) hM_lt
              _ = ENNReal.ofReal ((20 * C_sync * T n + 2 * C_loc * T n) + 24 * C_sync * T n) := by
                  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
                    ← ENNReal.ofReal_add (by positivity) (by positivity)]
              _ ≤ ENNReal.ofReal (asymObsRateCap m f c u * T n) := by
                  refine ENNReal.ofReal_le_ofReal ?_
                  unfold asymObsRateCap; dsimp only [C_sync]; nlinarith [hTn0]
          unfold asymHorizonObs
          exact le_min (add_le_add le_rfl hmiss_ge) hsum_le_cap
        -- Lower bound `∫⁻ δ in Q, A(δ) ∂μ` via `fiber_frame_capped_integral_ge`!
        let fTerm : ℕ → (NonSender m → ℝ) → ℝ≥0∞ := fun i δ =>
          if ∀ r, PlaysFrame (p r) i then
            min (ENNReal.ofReal (10 * C_sync))
              (ENNReal.ofReal (frameCost (syncWeights c)
                (fun r => ((w.playTime p r i).getD 0 - d.captureAt f i) + extendDelta m δ (m.host r))
                m.targetLatency))
              * ENNReal.ofReal (d.captureAt f (i + 1) - d.captureAt f i)
          else 0
        have hfTerm_meas : ∀ i, Measurable (fTerm i) := fun i => by
          dsimp only [fTerm]
          by_cases hall : ∀ r, PlaysFrame (p r) i
          · simp only [ite_eq_left hall]
            have hfc_m : Measurable fun δ : NonSender m → ℝ =>
                frameCost (syncWeights c)
                  (fun r => ((w.playTime p r i).getD 0 - d.captureAt f i) + extendDelta m δ (m.host r))
                  m.targetLatency := by
              unfold frameCost varFin meanFin
              refine (measurable_const.mul ((Finset.measurable_sum Finset.univ fun r _ =>
                (((measurable_const.add (measurable_extendDelta m _)).sub
                  ((Finset.measurable_sum Finset.univ fun r' _ =>
                    measurable_const.add (measurable_extendDelta m _)).div_const _)).pow_const 2)).div_const _)).add
                (measurable_const.mul ((((Finset.measurable_sum Finset.univ fun r _ =>
                  measurable_const.add (measurable_extendDelta m _)).div_const _).sub measurable_const).pow_const 2))
            exact (measurable_const.min (ENNReal.measurable_ofReal.comp hfc_m)).mul measurable_const
          · simp only [ite_eq_right hall]; exact measurable_const
        have hA_ge_sum : ∀ᵐ δ ∂(μ.restrict Q),
            ∑ i ∈ Finset.range F_cap, fTerm i δ
              ≤ frameCapSyncSG m f c S G (T n) (d.gaugeShift m f (extendDelta m δ)) := by
          refine ((ae_restrict_mem hQm).and hQ_good_ae).mono fun δ ⟨hδQ, hδU, hδN⟩ => ?_
          set d' := d.gaugeShift m f (extendDelta m δ)
          have hd' := hhr_δ δ hδU
          have hp_d' := hplays_eq δ hδQ hδU hδN
          have hcap_d' : ∀ i, d'.captureAt f i = d.captureAt f i := fun i => by
            change (drawWorld m f hex d' hd').source.capture i = _; rw [hworld_eq δ hδU]; rfl
          unfold frameCapSyncSG
          refine (Finset.sum_le_sum fun i hi => ?_).trans (sum_le_tsum (Finset.range F_cap))
          have hi_lt : d.captureAt f i < T n :=
            not_le.mp (Nat.find_min (hr.capture_unbounded (T n)) (Finset.mem_range.mp hi))
          dsimp only [fTerm]
          by_cases hall : ∀ r, PlaysFrame (p r) i
          · rw [ite_eq_left hall]
            have hpt_eq : ∀ r, Spec.playTime (d'.outAtM f r) (playsSG S G d' r) i
                = some ((w.playTime p r i).getD 0 + extendDelta m δ (m.host r)) := by
              intro r
              have houtM : d'.outAtM f r = ((drawWorld m f hex d' hd').speaker r).out :=
                funext fun k => Draw.outAtM_eq hd' r k
              rw [houtM, hp_d']
              change (drawWorld m f hex d' hd').playTime p r i = _
              rw [hworld_eq δ hδU, World.playTime_shiftHosts]
              have his : (w.playTime p r i).isSome :=
                (playTime_isSome_iff (w.speaker r).out (p r) i).mpr (hall r)
              obtain ⟨t₀, ht₀⟩ := Option.isSome_iff_exists.mp his
              rw [ht₀]; rfl
            have his_all : ∀ r, (Spec.playTime (d'.outAtM f r) (playsSG S G d' r) i).isSome :=
              fun r => by rw [hpt_eq r]; rfl
            have hcap_lt' : d'.captureAtM f i < T n := by rw [Draw.captureAtM_eq hd', hcap_d']; exact hi_lt
            rw [ite_eq_left ⟨hcap_lt', his_all⟩, Draw.captureAtM_eq hd', Draw.captureAtM_eq hd',
              hcap_d', hcap_d']
            refine le_of_eq ?_
            congr 4; funext r; rw [hpt_eq r, Option.getD_some]; ring
          · rw [ite_eq_right hall]; exact zero_le
        have hA_int_ge : ENNReal.ofReal ((bayesAsymRiskAt m f (syncWeights c) s - 2 * α * C_sync)
              * (T n - d.captureAt f 0))
            ≤ (∫⁻ δ in Q, frameCapSyncSG m f c S G (T n) (d.gaugeShift m f (extendDelta m δ)) ∂μ)
              + ∑ r : Fin R, ENNReal.ofReal (C_sync * ∑ i ∈ Finset.range F_cap,
                  (unplayedAt (p r) i : ℝ) * (d.captureAt f (i + 1) - d.captureAt f i)) := by
          have hper_i : ∀ i : ℕ,
              ENNReal.ofReal (((bayesAsymRiskAt m f (syncWeights c) s - 2 * α * C_sync)
                  - C_sync * ∑ r : Fin R, (unplayedAt (p r) i : ℝ))
                  * (d.captureAt f (i + 1) - d.captureAt f i))
                ≤ ∫⁻ δ in Q, fTerm i δ ∂μ := by
            intro i
            dsimp only [fTerm]
            by_cases hall : ∀ r, PlaysFrame (p r) i
            · simp only [ite_eq_left hall]
              have hu0_sum : ∑ r : Fin R, (unplayedAt (p r) i : ℝ) = 0 :=
                Finset.sum_eq_zero fun r _ => by rw [unplayedAt_of (hall r), Nat.cast_zero]
              rw [hu0_sum, mul_zero, sub_zero, ENNReal.ofReal_mul' (hΔcap_nn i),
                lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
              have hdiff_eq : shiftBox m f \ Q = H_stall := by ext δ; simp [Q, H_stall]
              have hfg := fiber_frame_capped_integral_ge hs_ioo hZpos hZfin (syncWeights c)
                hR hQm Set.sdiff_subset (by rw [hdiff_eq]; exact hα_lt)
                (fun r => (w.playTime p r i).getD 0 - d.captureAt f i) m.targetLatency
              rw [hdiff_eq] at hfg
              exact mul_le_mul_left hfg _
            · push Not at hall
              obtain ⟨r₀, hr₀⟩ := hall
              have hge1 : (1 : ℝ) ≤ ∑ r : Fin R, (unplayedAt (p r) i : ℝ) := by
                have h1 : (1 : ℝ) = (unplayedAt (p r₀) i : ℝ) := by rw [unplayedAt_of_not hr₀, Nat.cast_one]
                rw [h1]
                exact Finset.single_le_sum (f := fun r => (unplayedAt (p r) i : ℝ))
                  (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ r₀)
              have hle0 : ((bayesAsymRiskAt m f (syncWeights c) s - 2 * α * C_sync)
                  - C_sync * ∑ r : Fin R, (unplayedAt (p r) i : ℝ))
                  * (d.captureAt f (i + 1) - d.captureAt f i) ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (hΔcap_nn i)
              rw [ENNReal.ofReal_of_nonpos hle0]; exact zero_le
          have hreal_i : (bayesAsymRiskAt m f (syncWeights c) s - 2 * α * C_sync) * (T n - d.captureAt f 0)
              ≤ (∑ i ∈ Finset.range F_cap,
                  ((bayesAsymRiskAt m f (syncWeights c) s - 2 * α * C_sync)
                    - C_sync * ∑ r : Fin R, (unplayedAt (p r) i : ℝ))
                    * (d.captureAt f (i + 1) - d.captureAt f i))
                + ∑ r : Fin R, C_sync * ∑ i ∈ Finset.range F_cap,
                    (unplayedAt (p r) i : ℝ) * (d.captureAt f (i + 1) - d.captureAt f i) := by
            have hcap_ge : T n - d.captureAt f 0 ≤ d.captureAt f F_cap - d.captureAt f 0 := by
              linarith [Nat.find_spec (hr.capture_unbounded (T n))]
            have hrew : ∀ i, ((bayesAsymRiskAt m f (syncWeights c) s - 2 * α * C_sync)
                  - C_sync * ∑ r : Fin R, (unplayedAt (p r) i : ℝ))
                  * (d.captureAt f (i + 1) - d.captureAt f i)
                = (bayesAsymRiskAt m f (syncWeights c) s - 2 * α * C_sync)
                    * (d.captureAt f (i + 1) - d.captureAt f i)
                  - C_sync * ∑ r : Fin R, (unplayedAt (p r) i : ℝ) * (d.captureAt f (i + 1) - d.captureAt f i) :=
              fun i => by rw [sub_mul]; congr 1; rw [mul_assoc, Finset.sum_mul]
            simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_range_sub (d.captureAt f)]
            rw [Finset.sum_comm]
            have := mul_le_mul_of_nonneg_left hcap_ge (sub_nonneg.mpr hbar_gt.le)
            linarith
          have hsum_int : ∑ i ∈ Finset.range F_cap, ∫⁻ δ in Q, fTerm i δ ∂μ
              ≤ ∫⁻ δ in Q, frameCapSyncSG m f c S G (T n) (d.gaugeShift m f (extendDelta m δ)) ∂μ := by
            rw [← lintegral_finsetSum _ fun i _ => hfTerm_meas i]
            exact lintegral_mono_ae hA_ge_sum
          calc ENNReal.ofReal ((bayesAsymRiskAt m f (syncWeights c) s - 2 * α * C_sync)
                  * (T n - d.captureAt f 0))
              ≤ ENNReal.ofReal (∑ i ∈ Finset.range F_cap,
                  ((bayesAsymRiskAt m f (syncWeights c) s - 2 * α * C_sync)
                    - C_sync * ∑ r : Fin R, (unplayedAt (p r) i : ℝ))
                    * (d.captureAt f (i + 1) - d.captureAt f i))
                + ENNReal.ofReal (∑ r : Fin R, C_sync * ∑ i ∈ Finset.range F_cap,
                    (unplayedAt (p r) i : ℝ) * (d.captureAt f (i + 1) - d.captureAt f i)) :=
                (ENNReal.ofReal_le_ofReal hreal_i).trans ENNReal.ofReal_add_le
            _ ≤ (∑ i ∈ Finset.range F_cap, ∫⁻ δ in Q, fTerm i δ ∂μ)
                + ∑ r : Fin R, ENNReal.ofReal (C_sync * ∑ i ∈ Finset.range F_cap,
                    (unplayedAt (p r) i : ℝ) * (d.captureAt f (i + 1) - d.captureAt f i)) :=
                add_le_add ((ofReal_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hper_i i))
                  (ofReal_sum_le _ _)
            _ ≤ _ := add_le_add hsum_int le_rfl
        -- Lower bound `∫⁻ δ in Q, (B_obs δ + M_tot) ∂μ` via `speaker_unplayed_duration_le`!
        have hBM_int_ge : ∑ r : Fin R, ENNReal.ofReal (C_sync * ∑ i ∈ Finset.range F_cap,
              (unplayedAt (p r) i : ℝ) * (d.captureAt f (i + 1) - d.captureAt f i))
            ≤ (∫⁻ δ in Q, (B_obs δ + M_tot) ∂μ) + ENNReal.ofReal Const_d := by
          have hpt_BM : ∀ᵐ δ ∂(μ.restrict Q),
              2 * ∑ r : Fin R, ENNReal.ofReal (C_sync * ∑ i ∈ Finset.range F_cap,
                  (unplayedAt (p r) i : ℝ) * (d.captureAt f (i + 1) - d.captureAt f i))
                ≤ B_obs δ + M_tot + ENNReal.ofReal Const_d := by
            refine ((ae_restrict_mem hQm).and hQ_good_ae).mono fun δ ⟨hδQ, hδU, hδN⟩ => ?_
            have hp_d' := hplays_eq δ hδQ hδU hδN
            have hper_r : ∀ r : Fin R,
                2 * ENNReal.ofReal (C_sync * ∑ i ∈ Finset.range F_cap,
                    (unplayedAt (p r) i : ℝ) * (d.captureAt f (i + 1) - d.captureAt f i))
                  ≤ (R : ℝ≥0∞)⁻¹ * (if m.host r = m.sender then
                        localFrameLvlSG m f c C_loc S G r (T n) (d.gaugeShift m f (extendDelta m δ))
                      else excessLvlSumSG m f c C_lvl C_tot S G r (K_r r) (d.gaugeShift m f (extendDelta m δ)))
                    + ENNReal.ofReal (syncMissWeight m f c u / (R : ℝ)) * (missedBefore (p r) (K_min r) : ℝ≥0∞)
                    + ENNReal.ofReal (2 * C_sync * (Δ₀ * (firstFrames (p r) : ℝ) + L_thr + 4 * Rtt_max
                        + ((M : ℝ) * ℓ + 4 * Δ₀ + 1) + (3 / (1 - u)) * Δ₀ + |d.outAt f r 0| + |d.captureAt f 0|)) := by
              intro r
              have hsp := speaker_unplayed_duration_le hex hR hr τ lookahead c (C_lvl := C_lvl) hu0 hu1 hpos hC_sync hframes
                (S := S) (G := G) (δ₀ := δ₀) (δ := δ) hδQ.1 (hsplit_all δ₀ hδ₀U) (hsplit_all δ hδU)
                hint htxint hrxint (r := r) (J := J n) (M := M) (hT_eq n) hℓ
                (lt_of_le_of_lt (add_le_add (houtMax_ge r) le_rfl) hJn_lo) hTn_cap
                (hplays_δ₀ r) hstep_δ₀ (congrFun hp_d' r)
              dsimp only at hsp
              refine le_trans ?_ hsp
              rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
                ← ENNReal.ofReal_mul zero_le_two]
              exact le_of_eq (by congr 1; ring)
            calc 2 * ∑ r : Fin R, ENNReal.ofReal (C_sync * ∑ i ∈ Finset.range F_cap,
                    (unplayedAt (p r) i : ℝ) * (d.captureAt f (i + 1) - d.captureAt f i))
                = ∑ r : Fin R, 2 * ENNReal.ofReal (C_sync * ∑ i ∈ Finset.range F_cap,
                    (unplayedAt (p r) i : ℝ) * (d.captureAt f (i + 1) - d.captureAt f i)) := Finset.mul_sum _ _ _
              _ ≤ ∑ r : Fin R, ((R : ℝ≥0∞)⁻¹ * (if m.host r = m.sender then
                        localFrameLvlSG m f c C_loc S G r (T n) (d.gaugeShift m f (extendDelta m δ))
                      else excessLvlSumSG m f c C_lvl C_tot S G r (K_r r) (d.gaugeShift m f (extendDelta m δ)))
                    + ENNReal.ofReal (syncMissWeight m f c u / (R : ℝ)) * (missedBefore (p r) (K_min r) : ℝ≥0∞)
                    + ENNReal.ofReal (2 * C_sync * (Δ₀ * (firstFrames (p r) : ℝ) + L_thr + 4 * Rtt_max
                        + ((M : ℝ) * ℓ + 4 * Δ₀ + 1) + (3 / (1 - u)) * Δ₀ + |d.outAt f r 0| + |d.captureAt f 0|))) :=
                  Finset.sum_le_sum fun r _ => hper_r r
              _ = B_obs δ + M_tot + ENNReal.ofReal Const_d := by
                  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
                  congr 1
                  dsimp only [Const_d]
                  rw [ENNReal.ofReal_sum_of_nonneg]
                  intro r _
                  have hL_nn : 0 ≤ L_thr := (levelThreshold_nonneg c m.targetLatency C_tot).trans (le_max_left _ _)
                  have hM_nn : 0 ≤ (M : ℝ) * ℓ := mul_nonneg (Nat.cast_nonneg M) hℓ.le
                  have hff_nn : 0 ≤ Δ₀ * (firstFrames (p r) : ℝ) := mul_nonneg hΔ₀.le (Nat.cast_nonneg _)
                  have h3u_nn : 0 ≤ (3 / (1 - u)) * Δ₀ := by positivity
                  have hinner : 0 ≤ Δ₀ * (firstFrames (p r) : ℝ) + L_thr + 4 * Rtt_max
                      + ((M : ℝ) * ℓ + 4 * Δ₀ + 1) + (3 / (1 - u)) * Δ₀ + |d.outAt f r 0| + |d.captureAt f 0| := by
                    linarith [abs_nonneg (d.outAt f r 0), abs_nonneg (d.captureAt f 0)]
                  exact mul_nonneg (by linarith) hinner
          have h2Q_ge1 : (1 : ℝ≥0∞) ≤ 2 * μ Q := by
            have hQ_ge : ENNReal.ofReal (1 / 2) ≤ μ Q := by
              rw [← ENNReal.ofReal_toReal (measure_ne_top μ Q), hμQ_real]
              exact ENNReal.ofReal_le_ofReal (by linarith)
            calc (1 : ℝ≥0∞) = ENNReal.ofReal (2 * (1 / 2)) := by norm_num
              _ = 2 * ENNReal.ofReal (1 / 2) := by rw [ENNReal.ofReal_mul zero_le_two]; norm_num
              _ ≤ 2 * μ Q := mul_le_mul_right hQ_ge 2
          have hQ_le1 : μ Q ≤ 1 := prob_le_one
          calc ∑ r : Fin R, ENNReal.ofReal (C_sync * ∑ i ∈ Finset.range F_cap,
                  (unplayedAt (p r) i : ℝ) * (d.captureAt f (i + 1) - d.captureAt f i))
              = 1 * _ := (one_mul _).symm
            _ ≤ (2 * μ Q) * _ := mul_le_mul_left h2Q_ge1 _
            _ = (2 * ∑ r : Fin R, ENNReal.ofReal (C_sync * ∑ i ∈ Finset.range F_cap,
                  (unplayedAt (p r) i : ℝ) * (d.captureAt f (i + 1) - d.captureAt f i))) * μ Q := by ring
            _ = ∫⁻ _ in Q, (2 * ∑ r : Fin R, ENNReal.ofReal (C_sync * ∑ i ∈ Finset.range F_cap,
                  (unplayedAt (p r) i : ℝ) * (d.captureAt f (i + 1) - d.captureAt f i))) ∂μ :=
                (setLIntegral_const _ _).symm
            _ ≤ ∫⁻ δ in Q, (B_obs δ + M_tot + ENNReal.ofReal Const_d) ∂μ := lintegral_mono_ae hpt_BM
            _ = (∫⁻ δ in Q, (B_obs δ + M_tot) ∂μ) + ENNReal.ofReal Const_d * μ Q := by
                rw [lintegral_add_right _ measurable_const, setLIntegral_const]
            _ ≤ (∫⁻ δ in Q, (B_obs δ + M_tot) ∂μ) + ENNReal.ofReal Const_d :=
                add_le_add le_rfl (by simpa only [mul_one] using mul_le_mul_right hQ_le1 (ENNReal.ofReal Const_d))
        -- Combine `hA_int_ge`, `hBM_int_ge`, and `hunclip`, then divide by `ENNReal.ofReal (T n)`!
        have htot_Q : ENNReal.ofReal ((bayesAsymRiskAt m f (syncWeights c) s - 2 * α * C_sync)
              * (T n - d.captureAt f 0))
            ≤ (∫⁻ δ in Q, asymHorizonObs m f c u C_lvl ℓ S G (J n) (T n)
                (d.gaugeShift m f (extendDelta m δ)) ∂μ) + ENNReal.ofReal Const_d := by
          calc _ ≤ (∫⁻ δ in Q, frameCapSyncSG m f c S G (T n) (d.gaugeShift m f (extendDelta m δ)) ∂μ)
                  + ((∫⁻ δ in Q, (B_obs δ + M_tot) ∂μ) + ENNReal.ofReal Const_d) :=
                hA_int_ge.trans (add_le_add le_rfl hBM_int_ge)
            _ = (∫⁻ δ in Q, (frameCapSyncSG m f c S G (T n) (d.gaugeShift m f (extendDelta m δ))
                    + B_obs δ + M_tot) ∂μ) + ENNReal.ofReal Const_d := by
                rw [← add_assoc, ← lintegral_add_left hA_meas]
                congr 1; exact lintegral_congr fun δ => by ring
            _ ≤ _ := add_le_add (lintegral_mono_ae hunclip) le_rfl
        have hdiv := ENNReal.div_le_div_right htot_Q (ENNReal.ofReal (T n))
        rw [ENNReal.add_div, ← ENNReal.ofReal_div_of_pos hTn0, ← ENNReal.ofReal_div_of_pos hTn0] at hdiv
        have hlint_div : (∫⁻ δ in Q, asymHorizonObs m f c u C_lvl ℓ S G (J n) (T n)
                (d.gaugeShift m f (extendDelta m δ)) ∂μ) / ENNReal.ofReal (T n)
            = ∫⁻ δ in Q, asymHorizonObs m f c u C_lvl ℓ S G (J n) (T n)
                (d.gaugeShift m f (extendDelta m δ)) / ENNReal.ofReal (T n) ∂μ := by
          simp_rw [div_eq_mul_inv]
          rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hTn0).ne')]
        rw [hlint_div] at hdiv
        refine le_trans ?_ hdiv
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        have hne : T n ≠ 0 := hTn0.ne'
        field_simp [hne]
    -- Pass to `liminf` on `Q` using `ennreal_liminf_add_zero_le`!
    have hQ_liminf : ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) s - 2 * α * C_sync)
        ≤ liminf (fun n => ∫⁻ δ in Q,
            asymHorizonObs m f c u C_lvl ℓ S G (J n) (T n) (d.gaugeShift m f (extendDelta m δ))
              / ENNReal.ofReal (T n) ∂μ) atTop := by
      have hlhs_lim : Tendsto (fun n => ENNReal.ofReal ((bayesAsymRiskAt m f (syncWeights c) s - 2 * α * C_sync)
            * (1 - d.captureAt f 0 / T n))) atTop
          (𝓝 (ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) s - 2 * α * C_sync))) := by
        refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
        have h1 : Tendsto (fun n => d.captureAt f 0 / T n) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hT_tendsto
        have h2 : Tendsto (fun n => (1 : ℝ) - d.captureAt f 0 / T n) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub h1
        have h3 : Tendsto (fun n => (bayesAsymRiskAt m f (syncWeights c) s - 2 * α * C_sync)
              * ((1 : ℝ) - d.captureAt f 0 / T n)) atTop
            (𝓝 ((bayesAsymRiskAt m f (syncWeights c) s - 2 * α * C_sync) * (1 - 0))) :=
          tendsto_const_nhds.mul h2
        simpa only [sub_zero, mul_one] using h3
      have hconst_lim : Tendsto (fun n => ENNReal.ofReal (Const_d / T n)) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        exact (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_const_nhds.div_atTop hT_tendsto)
      calc ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) s - 2 * α * C_sync)
          = liminf (fun n => ENNReal.ofReal ((bayesAsymRiskAt m f (syncWeights c) s - 2 * α * C_sync)
              * (1 - d.captureAt f 0 / T n))) atTop := hlhs_lim.liminf_eq.symm
        _ ≤ liminf (fun n => (∫⁻ δ in Q, asymHorizonObs m f c u C_lvl ℓ S G (J n) (T n)
                (d.gaugeShift m f (extendDelta m δ)) / ENNReal.ofReal (T n) ∂μ)
              + ENNReal.ofReal (Const_d / T n)) atTop :=
            Filter.liminf_le_liminf hQ_per_n
              (isBoundedUnder_of ⟨0, fun _ => zero_le⟩) (isCoboundedUnder_ge_of_le atTop (x := ⊤) (fun _ => le_top))
        _ ≤ _ := ennreal_liminf_add_zero_le hconst_lim
    -- Add `hQ_liminf` and `hH_liminf` via `ennreal_add_liminf_le_e2e`!
    have h2α : ENNReal.ofReal (2 * α * C_sync) ≤ ENNReal.ofReal (24 * α * C_sync) :=
      ENNReal.ofReal_le_ofReal (by nlinarith)
    calc ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) s)
        = ENNReal.ofReal ((bayesAsymRiskAt m f (syncWeights c) s - 2 * α * C_sync) + 2 * α * C_sync) := by
          congr 1; ring
      _ ≤ ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) s - 2 * α * C_sync)
            + ENNReal.ofReal (2 * α * C_sync) := ENNReal.ofReal_add_le
      _ ≤ liminf (fun n => ∫⁻ δ in Q, asymHorizonObs m f c u C_lvl ℓ S G (J n) (T n)
              (d.gaugeShift m f (extendDelta m δ)) / ENNReal.ofReal (T n) ∂μ) atTop
          + liminf (fun n => ∫⁻ δ in H_stall, asymHorizonObs m f c u C_lvl ℓ S G (J n) (T n)
              (d.gaugeShift m f (extendDelta m δ)) / ENNReal.ofReal (T n) ∂μ) atTop :=
          add_le_add hQ_liminf (h2α.trans hH_liminf)
      _ ≤ liminf (fun n => (∫⁻ δ in Q, asymHorizonObs m f c u C_lvl ℓ S G (J n) (T n)
              (d.gaugeShift m f (extendDelta m δ)) / ENNReal.ofReal (T n) ∂μ)
            + (∫⁻ δ in H_stall, asymHorizonObs m f c u C_lvl ℓ S G (J n) (T n)
              (d.gaugeShift m f (extendDelta m δ)) / ENNReal.ofReal (T n) ∂μ)) atTop :=
          ennreal_add_liminf_le_e2e _ _
      _ ≤ _ := Filter.liminf_le_liminf (Eventually.of_forall fun n => by
          rw [← lintegral_union hHm hQH_disj]
          exact setLIntegral_le_lintegral (Q ∪ H_stall) _)
          (isBoundedUnder_of ⟨0, fun _ => zero_le⟩) (isCoboundedUnder_ge_of_le atTop (x := ⊤) (fun _ => le_top))

/-- **Global Stage-1 deterministic-horizon `liminf` lower bound in `StreamingWorld`:**
integrates `fiber_asym_horizon_liminf_ge` over `P` via ordinary Fatou and
`lintegral_gaugeFiber_le`. -/
theorem asym_horizon_liminf_ge [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    {lookahead : ℕ+} {c : Weights} {u C_lvl ℓ : ℝ} {M : ℕ} {Msg : Type} {τ : Solution H R Msg}
    (hτ : Compared m f lookahead c u Msg τ)
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hℓ : 0 < ℓ)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hC_sync : 0 < maxSyncFrameCost m f c)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ} {N : Set (Draw H R)}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k))
    (hNm : MeasurableSet N) (hN0 : P (D ⁻¹' N) = 0)
    (hNok : ∀ d : Draw H R, (hd : d.Regular f) → d.Shaped f → d ∉ N →
      (∀ r k, τ.plays (drawWorld m f hex d hd) lookahead r k = playsSG S G d r k)
      ∧ τ.WithinStep (drawWorld m f hex d hd) lookahead u)
    {J : ℕ → ℕ} {T : ℕ → ℝ}
    (hT_eq : ∀ n, T n = ((J n + M : ℕ) : ℝ) * ℓ + maxHostRtt m f + Real.exp m.clockTolerance / m.rate + 1)
    (hT_pos : ∀ n, 0 < T n) (hT_tendsto : Tendsto T atTop atTop)
    (hJ_tendsto : Tendsto (fun n => (J n : ℝ)) atTop atTop)
    (hJ_ratio : Tendsto (fun n => (J n : ℝ) * ℓ / T n) atTop (𝓝 1)) :
    interiorProb m f * bayesAsymRisk m f (syncWeights c)
      ≤ liminf (fun n => ∫⁻ ω, asymHorizonObs m f c u C_lvl ℓ S G (J n) (T n) (D ω)
          / ENNReal.ofReal (T n) ∂P) atTop := by
  classical
  have hprob := hD.prob
  have hm := hD.aemeasurable
  let Φ (g : Draw H R → ℝ≥0∞) (d : Draw H R) : ℝ≥0∞ :=
    (interiorOffsets m f).indicator
      (fun d => (fiberZ m f d.edgeSplits)⁻¹ * ∫⁻ δ,
        fiberWeight m f d.edgeSplits δ * g (d.gaugeShiftM m f (extendDelta m δ)) ∂volume)
      d
  have hΦ_meas : ∀ {g : Draw H R → ℝ≥0∞}, Measurable g → Measurable (Φ g) := fun hg => by
    have harg_w : Measurable fun p : Draw H R × (NonSender m → ℝ) => (p.1.edgeSplits, p.2) :=
      (measurable_edgeSplits.comp measurable_fst).prodMk measurable_snd
    have hbody_m := ((measurable_fiberWeight m f).comp harg_w).mul (hg.comp (measurable_gaugeShiftM_ext m f))
    have hZinv_m : Measurable fun d : Draw H R => (fiberZ m f d.edgeSplits)⁻¹ :=
      ((measurable_fiberZ m f).comp measurable_edgeSplits).inv
    exact (hZinv_m.mul hbody_m.lintegral_prod_right').indicator (measurableSet_interiorOffsets m f)
  have hΦ_eq : ∀ {g : Draw H R → ℝ≥0∞}, Measurable g → ∀ ω,
      Φ g (D ω) = (interiorOffsets m f).indicator
        (fun d => ∫⁻ δ, g (d.gaugeShift m f (extendDelta m δ)) ∂(fiberMeasure m f d.edgeSplits))
        (D ω) := fun {g} hg ω => by
    by_cases hmem : D ω ∈ interiorOffsets m f
    · simp only [Φ, Set.indicator_of_mem hmem, fiberMeasure, lintegral_smul_measure, smul_eq_mul]
      congr 1
      have harg_w : Measurable fun δ : NonSender m → ℝ => ((D ω).edgeSplits, δ) :=
        (measurable_const (a := (D ω).edgeSplits)).prodMk measurable_id
      have hfw_m := (measurable_fiberWeight m f).comp harg_w
      have hsh_m := hg.comp (measurable_gaugeShiftM_ext_at m f (D ω))
      have hrew : (fun δ => g ((D ω).gaugeShift m f (extendDelta m δ)))
          = fun δ => g ((D ω).gaugeShiftM m f (extendDelta m δ)) :=
        funext fun δ => by rw [Draw.gaugeShiftM_eq_gaugeShift (hD.shaped ω)]
      rw [hrew]
      exact (lintegral_withDensity_eq_lintegral_mul volume hfw_m hsh_m).symm
    · simp only [Φ, Set.indicator_of_notMem hmem]
  -- Transport null set `N` onto the gauge fiber via `lintegral_gaugeFiber_le`.
  have hN_fiber_zero :
      ∫⁻ ω, Φ (N.indicator (fun _ => (1 : ℝ≥0∞))) (D ω) ∂P = 0 := by
    refine le_antisymm ?_ zero_le
    have hind_m : Measurable (N.indicator (fun _ : Draw H R => (1 : ℝ≥0∞))) :=
      measurable_const.indicator hNm
    simp_rw [hΦ_eq hind_m]
    calc _ ≤ ∫⁻ ω, N.indicator (fun _ => (1 : ℝ≥0∞)) (D ω) ∂P :=
          lintegral_gaugeFiber_le hD hind_m
      _ = P (D ⁻¹' N) := by
          rw [← lintegral_map' hind_m.aemeasurable hm]
          change ∫⁻ d, N.indicator (1 : Draw H R → ℝ≥0∞) d ∂(P.map D) = _
          rw [lintegral_indicator_one hNm, Measure.map_apply_of_aemeasurable hm hNm]
      _ = 0 := hN0
  have hae_N_fiber : ∀ᵐ ω ∂P, D ω ∈ interiorOffsets m f →
      ∀ᵐ δ ∂(fiberMeasure m f (D ω).edgeSplits),
        (D ω).gaugeShift m f (extendDelta m δ) ∉ N := by
    have hind_m : Measurable (N.indicator (fun _ : Draw H R => (1 : ℝ≥0∞))) :=
      measurable_const.indicator hNm
    have hzero := (lintegral_eq_zero_iff' ((hΦ_meas hind_m).comp_aemeasurable hm)).mp hN_fiber_zero
    filter_upwards [hzero] with ω hω hmem
    simp only [Function.comp_apply, Pi.zero_apply] at hω
    rw [hΦ_eq hind_m, Set.indicator_of_mem hmem] at hω
    have hmeas_ind : Measurable fun δ : NonSender m → ℝ =>
        N.indicator (fun _ => (1 : ℝ≥0∞)) ((D ω).gaugeShift m f (extendDelta m δ)) := by
      have heq : (fun δ => N.indicator (fun _ => (1 : ℝ≥0∞)) ((D ω).gaugeShift m f (extendDelta m δ)))
          = fun δ => N.indicator (fun _ => (1 : ℝ≥0∞)) ((D ω).gaugeShiftM m f (extendDelta m δ)) :=
        funext fun δ => by rw [Draw.gaugeShiftM_eq_gaugeShift (hD.shaped ω)]
      rw [heq]; exact hind_m.comp (measurable_gaugeShiftM_ext_at m f (D ω))
    filter_upwards [(lintegral_eq_zero_iff hmeas_ind).mp hω] with δ hδ hmemN
    rw [Set.indicator_of_mem hmemN] at hδ; exact one_ne_zero hδ
  let o := refOrientation H
  have hlaw_s : P.map (fun ω => (D ω).edgeSplits) = splitPrior m := by
    have hXsm : AEMeasurable (fun ω => (D ω).edgeSplits) P := measurable_edgeSplits.comp_aemeasurable hm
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
    have hXsm : AEMeasurable (fun ω => (D ω).edgeSplits) P := measurable_edgeSplits.comp_aemeasurable hm
    exact (QuasiMeasurePreserving.ae ⟨hXsm, by rw [hlaw_s]⟩ (ae_fiberZ_pos_lt_top m f)).mono fun _ h => h.2
  let gn : ℕ → Draw H R → ℝ≥0∞ := fun n d =>
    asymHorizonObs m f c u C_lvl ℓ S G (J n) (T n) d / ENNReal.ofReal (T n)
  have hgn_m : ∀ n, Measurable (gn n) := fun n =>
    (measurable_asymHorizonObs m f c u C_lvl ℓ hSm hGm (J n) (T n)).div_const _
  -- Pointwise a.s. lower bound: `interior.indicator (bayesAsymRiskAt) ≤ liminf_n Φ (gn n) (D ω)`!
  have hpoint : ∀ᵐ ω ∂P,
      (interiorOffsets m f).indicator
          (fun d => ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) d.edgeSplits)) (D ω)
        ≤ liminf (fun n => Φ (gn n) (D ω)) atTop := by
    filter_upwards [hD.ae_regular, hD.ae_jitterCount_int_all, hD.ae_txJitterCount_int_all,
        hD.ae_rxJitterCount_int_all, hae_Z, hae_N_fiber]
      with ω hr hint htxint hrxint ⟨hZpos, hZfin⟩ hNfib
    by_cases hmem : D ω ∈ interiorOffsets m f
    · rw [Set.indicator_of_mem hmem]
      have hrew : (fun n => Φ (gn n) (D ω))
          = fun n => ∫⁻ δ, gn n ((D ω).gaugeShift m f (extendDelta m δ))
              ∂(fiberMeasure m f (D ω).edgeSplits) :=
        funext fun n => by rw [hΦ_eq (hgn_m n) ω, Set.indicator_of_mem hmem]
      rw [hrew]
      exact fiber_asym_horizon_liminf_ge hex hR hu0 hu1 hℓ hpos hC_sync hτ.carriesFrames
        hSm hGm hNok hT_eq hT_pos hT_tendsto hJ_tendsto hJ_ratio hr (hD.shaped ω) hint htxint hrxint
        hZpos hZfin (hNfib hmem)
    · rw [Set.indicator_of_notMem hmem]; exact zero_le
  -- Compute LHS integral `= interiorProb m f * bayesAsymRisk m f (syncWeights c)` via independence:
  have hlhs : ∫⁻ ω, (interiorOffsets m f).indicator
        (fun d => ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) d.edgeSplits)) (D ω) ∂P
      = interiorProb m f * bayesAsymRisk m f (syncWeights c) := by
    let S₀ : Set (Part H R) := {p | match p with | .split _ => true | _ => false}
    let S₁ : Set (Part H R) := {p | match p with | .offset _ => true | _ => false}
    have hdisj : Disjoint S₀ S₁ := Set.disjoint_left.mpr fun p h0 h1 => by cases p <;> simp_all [S₀, S₁]
    have hind : IndepFun (fun ω => (D ω).edgeSplits) (fun ω => (D ω).offset) P := by
      have h1 := iIndepFun.indepFun_set₀ hdisj (hD.independent o)
        fun p => (measurable_part o p).comp_aemeasurable hm
      have hφ : Measurable fun (v : (p : S₀) → p.1.Val) (z : Edge H) => (v ⟨.split z, rfl⟩ : ℝ) :=
        measurable_pi_iff.mpr fun z => measurable_pi_apply (⟨.split z, rfl⟩ : S₀)
      have hψ : Measurable fun (v : (p : S₁) → p.1.Val) (h : H) => (v ⟨.offset h, rfl⟩ : ℝ) :=
        measurable_pi_iff.mpr fun h => measurable_pi_apply (⟨.offset h, rfl⟩ : S₁)
      exact h1.comp hφ hψ
    let Iθ : Set (H → ℝ) := {θ | ∀ h : NonSender m,
      |θ h.1| ≤ f.offsetRange - Real.exp m.clockTolerance * f.roundTrip m.sender h.1}
    have hIθ : MeasurableSet Iθ := by
      have : Iθ = ⋂ h : NonSender m, {θ : H → ℝ | |θ h.1|
          ≤ f.offsetRange - Real.exp m.clockTolerance * f.roundTrip m.sender h.1} := by ext θ; simp [Iθ]
      rw [this]
      exact MeasurableSet.iInter fun h => measurableSet_le (measurable_pi_apply h.1).abs measurable_const
    have hXsm : AEMeasurable (fun ω => (D ω).edgeSplits) P := measurable_edgeSplits.comp_aemeasurable hm
    have hXθm : AEMeasurable (fun ω => (D ω).offset) P := measurable_draw_offset.comp_aemeasurable hm
    have hprod : P.map (fun ω => ((D ω).edgeSplits, (D ω).offset))
        = (splitPrior m).prod (P.map fun ω => (D ω).offset) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map hXsm hXθm).mp hind, hlaw_s]
    have hrew : ∀ ω, (interiorOffsets m f).indicator
          (fun d => ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) d.edgeSplits)) (D ω)
        = (fun q : (Edge H → ℝ) × (H → ℝ) =>
            ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) q.1)
              * Iθ.indicator (1 : (H → ℝ) → ℝ≥0∞) q.2)
          ((D ω).edgeSplits, (D ω).offset) := fun ω => by
      by_cases hmem : D ω ∈ interiorOffsets m f
      · have hmem' : (D ω).offset ∈ Iθ := hmem
        simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
      · have hmem' : (D ω).offset ∉ Iθ := hmem
        simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem']
    have haem1 := aemeasurable_bayesAsymRiskAt m f (syncWeights c) hR
    have haem2 : AEMeasurable (Iθ.indicator (1 : (H → ℝ) → ℝ≥0∞)) (P.map fun ω => (D ω).offset) :=
      (measurable_const.indicator hIθ).aemeasurable
    have _ : IsProbabilityMeasure (P.map fun ω => (D ω).offset) :=
      (Measure.isProbabilityMeasure_map_iff hXθm).mpr hprob
    have hpair_aem : AEMeasurable
        (fun q : (Edge H → ℝ) × (H → ℝ) =>
          ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) q.1)
            * Iθ.indicator (1 : (H → ℝ) → ℝ≥0∞) q.2)
        (P.map fun ω => ((D ω).edgeSplits, (D ω).offset)) := by
      rw [hprod]
      exact (haem1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
        (haem2.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    simp_rw [hrew]
    rw [← lintegral_map' hpair_aem (hXsm.prodMk hXθm), hprod,
      lintegral_prod_mul haem1 haem2, lintegral_indicator_one hIθ,
      Measure.map_apply_of_aemeasurable hXθm hIθ]
    have hpre_eq : (fun ω => (D ω).offset) ⁻¹' Iθ = D ⁻¹' interiorOffsets m f := rfl
    rw [hpre_eq, hD.measure_interiorOffsets, mul_comm]; rfl
  -- Ordinary Fatou on `P.map D` + `lintegral_gaugeFiber_le` at each `n`:
  have hfatou : ∫⁻ ω, liminf (fun n => Φ (gn n) (D ω)) atTop ∂P
      ≤ liminf (fun n => ∫⁻ ω, Φ (gn n) (D ω) ∂P) atTop := by
    have hlim_m : Measurable fun d : Draw H R => liminf (fun n => Φ (gn n) d) atTop :=
      Measurable.liminf fun n => hΦ_meas (hgn_m n)
    rw [← lintegral_map' hlim_m.aemeasurable hm]
    refine (lintegral_liminf_le fun n => hΦ_meas (hgn_m n)).trans_eq ?_
    congr 1; funext n
    exact lintegral_map' (hΦ_meas (hgn_m n)).aemeasurable hm
  have hfib_le : ∀ n, ∫⁻ ω, Φ (gn n) (D ω) ∂P ≤ ∫⁻ ω, gn n (D ω) ∂P := fun n => by
    simp_rw [hΦ_eq (hgn_m n)]
    exact lintegral_gaugeFiber_le hD (hgn_m n)
  calc interiorProb m f * bayesAsymRisk m f (syncWeights c)
      = ∫⁻ ω, (interiorOffsets m f).indicator
          (fun d => ENNReal.ofReal (bayesAsymRiskAt m f (syncWeights c) d.edgeSplits)) (D ω) ∂P := hlhs.symm
    _ ≤ ∫⁻ ω, liminf (fun n => Φ (gn n) (D ω)) atTop ∂P := lintegral_mono_ae hpoint
    _ ≤ liminf (fun n => ∫⁻ ω, Φ (gn n) (D ω) ∂P) atTop := hfatou
    _ ≤ liminf (fun n => ∫⁻ ω, gn n (D ω) ∂P) atTop :=
        Filter.liminf_le_liminf (Eventually.of_forall hfib_le)
          (isBoundedUnder_of ⟨0, fun _ => zero_le⟩)
          (isCoboundedUnder_ge_of_le atTop (x := ⊤) (fun _ => le_top))

/-! ## 6. Pointwise zero-double-counting bound against `World.cost` -/

/-- **Additive Stage 1 + Stage 2 + Stage 3 accrued-cost bound (zero double-counting):**
on every regular shaped draw `d`, the sum of `asymHorizonObs` (Stage 1) and the
speaker-averaged `remoteHorizonObs` + `localHorizonObs` (Stages 2 + 3) at the
**exact same deterministic horizon `T`** is bounded by the true accrued cost of
`σ` in `drawWorld` up to `bridgeRateErr(C_tot) * (T + t0) + bridgeConst(C_tot)`. -/
theorem asym_add_stage23_le_accrued [Fintype H] [DecidableEq H]
    {m : Told H R} {f : Member m} (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    {d : Draw H R} (hd : d.Regular f) (hs : d.Shaped f)
    {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+) (c : Weights)
    {u wM C_cap C_lvl ℓ T : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hC : 0 ≤ C_lvl) (hℓ : 0 < ℓ)
    {M : ℕ} (hM : 1 ≤ M)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hframes : σ.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    (hplays : ∀ r k, σ.plays (drawWorld m f hex d hd) lookahead r k = playsSG S G d r k)
    (hstep : σ.WithinStep (drawWorld m f hex d hd) lookahead u)
    (htame : ∀ r : Fin R, Tame (d.outage m.sender (m.host r)))
    (hoff : ∀ h : H, |d.offset h| ≤ f.offsetRange)
    {J₀ J₁ J : ℕ} {nBlk : Fin R → ℕ} (hJ₀J₁ : J₀ ≤ J₁) (hJ₁J : J₁ ≤ J)
    (hJ₀_lo : allStartMax m f hR + Real.exp m.clockTolerance / m.rate < (J₀ : ℝ) * ℓ)
    (hJT : ∀ r : Fin R, ((J + M : ℕ) : ℝ) * ℓ + f.roundTrip m.sender (m.host r)
        + Real.exp m.clockTolerance / m.rate < T)
    (hnT : ∀ r : Fin R, allStartMax m f hR + ((nBlk r * m.devBlockSize (some (m.device r)) : ℕ) : ℝ) / (m.rate * Real.exp (-m.clockTolerance)) ≤ T)
    (hwM0 : 0 ≤ wM)
    (hwM_loc0 : 0 ≤ localMissedWeightE2E m f c u)
    (hwM_budget : wM + ℓ * e2eLevelCap m f c C_lvl ≤ effMissedWeightE2E m f c C_lvl u)
    (capR : ℝ≥0∞) :
    let w := drawWorld m f hex d hd
    let plays := σ.plays w lookahead
    let C_tot := e2eLevelCap m f c C_lvl
    let wM_loc := localMissedWeightE2E m f c u
    asymHorizonObs m f c u C_lvl ℓ S G J T d
      + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          (if m.host r = m.sender then localHorizonObs m f wM_loc r (nBlk r) d
           else remoteHorizonObs m f c wM (c.discontinuities : ℝ) u C_cap C_lvl ℓ M r S G J₀ J₁ J capR d)
      ≤ (c.sync : ℝ≥0∞) * w.accruedFrames (w.syncCost plays) T
        + (c.latency : ℝ≥0∞) * w.accruedFrames (w.latencyCost plays) T
        + (c.tracking : ℝ≥0∞) * w.accruedFrames (w.trackingCost plays) T
        + (c.missed : ℝ≥0∞) * w.accruedOutputs (fun r k => (missedAt (plays r) k : ℝ≥0∞)) T
        + (c.discontinuities : ℝ≥0∞) * w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T
        + ENNReal.ofReal (bridgeRateErr m c C_tot u * (T + allStartMax m f hR) + bridgeConst m c C_tot u) := by
  classical
  dsimp only
  set w := drawWorld m f hex d hd
  set plays := σ.plays w lookahead
  set C_tot := e2eLevelCap m f c C_lvl
  set C_loc := localExcessCap m f c u
  set wM_s := syncMissWeight m f c u
  set wM_loc := localMissedWeightE2E m f c u
  set Δ₀ := Real.exp m.clockTolerance / m.rate
  set t0 := allStartMax m f hR
  have hCtot_nn : 0 ≤ C_tot := hC.trans (e2eLevelCap_ge m f c C_lvl)
  have hCtot_ge : C_lvl ≤ C_tot := e2eLevelCap_ge m f c C_lvl
  have ht0_nn : 0 ≤ t0 := allStartMax_nonneg m f hR
  have hΔ₀ : 0 < Δ₀ := div_pos (Real.exp_pos _) m.rate_pos
  have hRne : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
  have hRtop : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
  have hT_pos : 0 < T := by
    have h0 := hJT ⟨0, hR⟩
    have h1 : 0 ≤ ((J + M : ℕ) : ℝ) * ℓ := mul_nonneg (Nat.cast_nonneg _) hℓ.le
    linarith [f.roundTrip_pos m.sender (m.host ⟨0, hR⟩)]
  have hplays_fun : ∀ r, plays r = playsSG S G d r := fun r => funext (hplays r)
  -- 1) Sync term: `frameCapSyncSG ≤ c.sync * w.accruedFrames (w.syncCost plays) T`.
  have hsync_le : frameCapSyncSG m f c S G T d
      ≤ (c.sync : ℝ≥0∞) * w.accruedFrames (w.syncCost plays) T := by
    unfold frameCapSyncSG World.accruedFrames
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun n => ?_
    have hcapM : d.captureAtM f n = w.source.capture n := Draw.captureAtM_eq hd n
    have hcapM1 : d.captureAtM f (n + 1) = w.source.capture (n + 1) := Draw.captureAtM_eq hd (n + 1)
    by_cases hcond : d.captureAtM f n < T ∧ ∀ r : Fin R, (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome
    · rw [ite_eq_left hcond, hcapM, hcapM1]
      rw [ite_eq_left (by rw [← hcapM]; exact hcond.1)]
      rw [← mul_assoc]
      refine mul_le_mul_left ?_ _
      refine (min_le_right _ _).trans ?_
      have hT_eq : ∀ r : Fin R, w.playTime plays r n
          = some ((Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0) := fun r => by
        have houtM : d.outAtM f r = (w.speaker r).out := funext fun k => Draw.outAtM_eq hd r k
        have hpt_eq : w.playTime plays r n = Spec.playTime (d.outAtM f r) (playsSG S G d r) n := by
          unfold World.playTime; rw [houtM, hplays_fun r]
        rw [hpt_eq]
        obtain ⟨t₀, ht₀⟩ := Option.isSome_iff_exists.mp (hcond.2 r)
        rw [ht₀, Option.getD_some]
      have hmod := w.weighted_frame_modal_split plays (syncWeights c) hR n hT_eq
      have htgt : w.target n = m.targetLatency := rfl
      rw [htgt] at hmod
      have hsync_eq : (syncWeights c).sync = c.sync ∧ (syncWeights c).tracking = 0 := ⟨rfl, rfl⟩
      rw [hsync_eq.1, hsync_eq.2, ENNReal.coe_zero, zero_mul, add_zero] at hmod
      exact hmod.symm.le
    · rw [ite_eq_right hcond]; exact zero_le
  -- 2) Per-speaker bound combining Stage 1's excess/local-level + `wM_s * missedSumSG` with Stage 2 / Stage 3!
  let K_r : Fin R → Draw H R → ℕ := fun r d' =>
    outSampleFromM m f d' r ((J : ℝ) * ℓ + f.roundTrip m.sender (m.host r))
  have hper_r : ∀ r : Fin R,
      (if m.host r = m.sender then localFrameLvlSG m f c C_loc S G r T d
       else excessLvlSumSG m f c C_lvl C_tot S G r (K_r r) d)
      + ENNReal.ofReal wM_s * missedSumSG S G r (K_r r) d
      + (if m.host r = m.sender then localHorizonObs m f wM_loc r (nBlk r) d
         else remoteHorizonObs m f c wM (c.discontinuities : ℝ) u C_cap C_lvl ℓ M r S G J₀ J₁ J capR d)
      ≤ (c.latency : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
            w.latencyAt plays r n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
        + (c.tracking : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
            w.trackingAt plays r n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
        + (c.missed : ℝ≥0∞) * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0)
        + (c.discontinuities : ℝ≥0∞) * (∑' k, if (w.speaker r).out k < T then (discontinuityAt (plays r) k : ℝ≥0∞) else 0)
        + ENNReal.ofReal (bridgeRateErr m c C_tot u * (T + t0) + bridgeConst m c C_tot u) := by
    intro r
    set Rtt := f.roundTrip m.sender (m.host r)
    set K := K_r r d
    have hout_abs : |d.outAt f r 0| ≤ t0 :=
      (hd.abs_outAt_zero_le_speakerStartMax r (hoff (m.host r))).trans
        ((Finset.le_sup' (speakerStartMax m f) (Finset.mem_univ r)).trans
          ((le_max_right _ _).trans (le_max_left _ _)))
    have hout0_lt : d.outAt f r 0 < (J : ℝ) * ℓ + Rtt := by
      have hJ₀J : (J₀ : ℝ) * ℓ ≤ (J : ℝ) * ℓ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hJ₀J₁.trans hJ₁J) hℓ.le
      linarith [le_abs_self (d.outAt f r 0), f.roundTrip_pos m.sender (m.host r)]
    have hK_lt_T : d.outAt f r K < T := by
      have hkb := (outSampleFromM_bounds hd r hout0_lt).2.2.2
      have hJM : (J : ℝ) * ℓ ≤ ((J + M : ℕ) : ℝ) * ℓ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right J M) hℓ.le
      linarith [hJT r]
    have hmiss_sum_le : ∀ N : ℕ, (∀ k < N, d.outAt f r k < T) →
        (missedBefore (plays r) N : ℝ≥0∞)
          ≤ ∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0 := by
      intro N hN
      have hmb : ∀ j, ∑ k ∈ Finset.range j, (missedAt (plays r) k : ℝ≥0∞) = (missedBefore (plays r) j : ℝ≥0∞) := by
        intro j; induction j with
        | zero => simp [missedBefore]
        | succ j ih => rw [Finset.sum_range_succ, missedBefore_succ, Nat.cast_add, ih]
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
    have hms_le : missedSumSG S G r (K_r r) d
        ≤ ∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0 := by
      rw [missedSumSG_eq_missedBefore, ← hplays_fun r]; exact hM_tsum_K
    by_cases hloc : m.host r = m.sender
    · -- Local speaker: `localFrameLvlSG` → `latency + tracking`, `wM_s + wM_loc = c.missed`!
      rw [ite_eq_left hloc, ite_eq_left hloc]
      have hlvl_le : localFrameLvlSG m f c C_loc S G r T d
          ≤ (c.latency : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
                w.latencyAt plays r n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
            + (c.tracking : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
                w.trackingAt plays r n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0) := by
        unfold localFrameLvlSG
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
          ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
        refine tsum_le_tsum fun n => ?_
        have hcapM : d.captureAtM f n = w.source.capture n := Draw.captureAtM_eq hd n
        have hcapM1 : d.captureAtM f (n + 1) = w.source.capture (n + 1) := Draw.captureAtM_eq hd (n + 1)
        by_cases hcond : d.captureAtM f n < T ∧ (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome
        · rw [ite_eq_left hcond, hcapM, hcapM1]
          have hcT : w.source.capture n < T := by rw [← hcapM]; exact hcond.1
          rw [ite_eq_left hcT, ite_eq_left hcT]
          have houtM : d.outAtM f r = (w.speaker r).out := funext fun k => Draw.outAtM_eq hd r k
          have hpt_eq : w.playTime plays r n = Spec.playTime (d.outAtM f r) (playsSG S G d r) n := by
            unfold World.playTime; rw [houtM, hplays_fun r]
          obtain ⟨t₀, ht₀⟩ := Option.isSome_iff_exists.mp hcond.2
          have hlat_eq : w.latency plays r n = some (t₀ - w.source.capture n) := by
            unfold World.latency; rw [hpt_eq, ht₀]; rfl
          have hlatAt : w.latencyAt plays r n = ENNReal.ofReal (t₀ - w.source.capture n) := by
            unfold World.latencyAt; rw [hlat_eq]
          have htrkAt : w.trackingAt plays r n = ENNReal.ofReal ((t₀ - w.source.capture n - m.targetLatency) ^ 2) := by
            unfold World.trackingAt; rw [hlat_eq]; rfl
          rw [ht₀, Option.getD_some, hlatAt, htrkAt]
          have hlp_le : ENNReal.ofReal (min (levelPenalty c m.targetLatency 0 (t₀ - w.source.capture n)) C_loc)
              ≤ (c.latency : ℝ≥0∞) * ENNReal.ofReal (t₀ - w.source.capture n)
                + (c.tracking : ℝ≥0∞) * ENNReal.ofReal ((t₀ - w.source.capture n - m.targetLatency) ^ 2) := by
            refine (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans ?_
            unfold levelPenalty; rw [zero_add]
            refine ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_)
            · rw [ENNReal.ofReal_mul c.latency.coe_nonneg, ENNReal.ofReal_coe_nnreal]
            · rw [ENNReal.ofReal_mul c.tracking.coe_nonneg, ENNReal.ofReal_coe_nnreal]
          calc _ ≤ ((c.latency : ℝ≥0∞) * ENNReal.ofReal (t₀ - w.source.capture n)
                    + (c.tracking : ℝ≥0∞) * ENNReal.ofReal ((t₀ - w.source.capture n - m.targetLatency) ^ 2))
                  * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) :=
                mul_le_mul_left hlp_le _
            _ = _ := by ring
        · rw [ite_eq_right hcond]; exact zero_le
      have hloc_obs := localHorizonObs_le_accrued (wM_loc := wM_loc) hex hR hd hs σ lookahead
        (hoff (m.host r)) (hnT r)
      have hmiss_comb : ENNReal.ofReal wM_s + ENNReal.ofReal wM_loc = (c.missed : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_add (syncMissWeight_nonneg m f c u) hwM_loc0,
          show wM_s + wM_loc = (c.missed : ℝ) by dsimp only [wM_s, wM_loc, localMissedWeightE2E]; ring,
          ENNReal.ofReal_coe_nnreal]
      calc _ ≤ ((c.latency : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
                  w.latencyAt plays r n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
                + (c.tracking : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
                  w.trackingAt plays r n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0))
              + ENNReal.ofReal wM_s * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0)
              + ENNReal.ofReal wM_loc * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0) :=
            add_le_add (add_le_add hlvl_le (mul_le_mul_right hms_le _)) hloc_obs
        _ = (c.latency : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
                w.latencyAt plays r n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
            + (c.tracking : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
                w.trackingAt plays r n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
            + (ENNReal.ofReal wM_s + ENNReal.ofReal wM_loc)
                * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0) := by ring
        _ = (c.latency : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
                w.latencyAt plays r n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
            + (c.tracking : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
                w.trackingAt plays r n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
            + (c.missed : ℝ≥0∞) * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0) := by
            rw [hmiss_comb]
        _ ≤ _ := le_add_right le_self_add
    · -- Remote speaker: combine `excessLvlSumSG(C_lvl, C_tot) + bufLevelSumSG(C_lvl) = bufLevelSumSG(C_tot)`!
      rw [ite_eq_right hloc, ite_eq_right hloc]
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
      -- 2a) `bufLevelSumSG(C_tot)` via `sum_buf_level_le_accrued`:
      have h1 : bufLevelSumSG m f c C_tot S G r (K_r r) d
          ≤ (c.latency : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
                w.latencyAt plays r n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
            + (c.tracking : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
                w.trackingAt plays r n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
            + ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_tot / m.rate)
                * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0)
            + ENNReal.ofReal (bridgeRateErr m c C_tot u * (T + t0) + bridgeConst m c C_tot u) := by
        have hbr := sum_buf_level_le_accrued hex hd σ lookahead hu0 hu1 hCtot_nn hframes hstep hloc c hpos hK_lt_T.le
        rw [bufLevelSumSG_eq_finset hd c C_tot S G r]
        have hcongr : (∑ k ∈ Finset.range K,
              if d ∈ S r k then
                ENNReal.ofReal ((d.outAt f r (k + 1) - d.outAt f r k)
                  * min (levelPenalty c m.targetLatency
                      (d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r))
                      (bufAtM m f d r k (G r k d))) C_tot) else 0)
            = ∑ k ∈ Finset.range K,
              if (plays r k).isSome then
                ENNReal.ofReal ((d.outAt f r (k + 1) - d.outAt f r k)
                  * min (levelPenalty c m.targetLatency
                      (d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r))
                      (bufAtM m f d r k ((plays r k).getD 0))) C_tot) else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hplays r k]; by_cases hS : d ∈ S r k <;> simp [playsSG, hS]
        rw [hcongr]
        refine hbr.trans ?_
        have hrate_le : ENNReal.ofReal (bridgeRateErr m c C_tot u * max (T - d.outAt f r 0) 0)
            ≤ ENNReal.ofReal (bridgeRateErr m c C_tot u * (T + t0)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (max_le (by linarith [neg_le_abs (d.outAt f r 0)]) (by linarith))
            (bridgeRateErr_nonneg m c hCtot_nn))
        have hmiss_le : ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_tot / m.rate
              * (missedBefore (plays r) (K + 1) : ℝ))
            ≤ ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_tot / m.rate)
              * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0) := by
          rw [ENNReal.ofReal_mul (div_nonneg (mul_nonneg (bridgeMissCoeff_nonneg _ hu1) hCtot_nn) m.rate_pos.le),
            ENNReal.ofReal_natCast]
          exact mul_le_mul_right hM_tsum_K1 _
        rw [ENNReal.ofReal_add (mul_nonneg (bridgeRateErr_nonneg m c hCtot_nn) (by linarith))
          (bridgeConst_nonneg m c hCtot_nn hu1), ← add_assoc]
        gcongr
      -- 2b) `fireCapSumSG` via `sum_fireWindowCost_le`:
      have h2 : fireCapSumSG m f ℓ C_cap M r wM (c.discontinuities : ℝ) S G J d
          ≤ ENNReal.ofReal wM * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0)
            + (c.discontinuities : ℝ≥0∞)
                * (∑' k, if (w.speaker r).out k < T then (discontinuityAt (plays r) k : ℝ≥0∞) else 0) := by
        have hdrop : fireCapSumSG m f ℓ C_cap M r wM (c.discontinuities : ℝ) S G J d
            ≤ ∑ j ∈ Finset.Ico 0 J,
              @cellWindowCost wM (c.discontinuities : ℝ) (plays r)
                (fireStartSample m f ℓ r d j) (fireEndSample m f ℓ M r d j)
                (fireNonempty m f ℓ M r d j) (Classical.propDecidable _) := by
          unfold fireCapSumSG; rw [Nat.Ico_zero_eq_range]
          refine Finset.sum_le_sum fun j _ => (min_le_right _ _).trans_eq ?_
          unfold fireWindowCostSG; rw [hplays_fun r]
        have hfw := sum_fireWindowCost_le hℓ hM hd hs (htame r) (plays r) wM (c.discontinuities : ℝ)
          (j₀ := 0) (j₁ := J) (T := T) (by linarith [hJT r])
        rw [ENNReal.ofReal_coe_nnreal] at hfw
        exact hdrop.trans (hfw.trans (add_le_add (mul_le_mul_right hM_tsum_T _) (mul_le_mul_right hD_tsum_T _)))
      -- 2c) `unreadyDeficitSG` bounded using `C_lvl ≤ C_tot`:
      have h3 : unreadyDeficitSG m f c wM (c.discontinuities : ℝ) u C_cap C_lvl ℓ M r S J₀ J₁ d
          ≤ ENNReal.ofReal ((Δ₀ + ℓ) * C_tot)
              * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0) := by
        have hcap_le : d.captureAt f (m.devBlockSize none - 1) ≤ t0 :=
          (hd.captureAt_block0_le (hoff m.sender)).trans ((le_max_left _ _).trans (le_max_left _ _))
        have hJ₁_K : (J₁ : ℝ) * ℓ + Rtt ≤ d.outAt f r K := by
          have h1' : (J₁ : ℝ) * ℓ ≤ (J : ℝ) * ℓ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hJ₁J) hℓ.le
          linarith [le_outAt_outSampleFromM hd r ((J : ℝ) * ℓ + Rtt)]
        have hunr := unreadyDeficitSG_le_missed (S := S) (G := G) (wM := wM) (wD := (c.discontinuities : ℝ))
          (C_cap := C_cap) hd c hC hℓ hu0 hu1 (M := M) (r := r) (J₀ := J₀) (J₁ := J₁) (K := K)
          (by dsimp only [Δ₀] at hJ₀_lo; linarith) (by dsimp only [Δ₀] at hJ₀_lo; linarith [le_abs_self (d.outAt f r 0)])
          hJ₁_K
        rw [← hplays_fun r, ENNReal.ofReal_mul (mul_nonneg (by positivity) hC), ENNReal.ofReal_natCast] at hunr
        exact hunr.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hCtot_ge (by positivity)))
          hM_tsum_K)
      have hcomb_M : ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_tot / m.rate)
            + ENNReal.ofReal wM + ENNReal.ofReal ((Δ₀ + ℓ) * C_tot) + ENNReal.ofReal wM_s
          ≤ (c.missed : ℝ≥0∞) := by
        have hnn1 : 0 ≤ bridgeMissCoeff m.clockTolerance u * C_tot / m.rate :=
          div_nonneg (mul_nonneg (bridgeMissCoeff_nonneg _ hu1) hCtot_nn) m.rate_pos.le
        rw [← ENNReal.ofReal_add hnn1 hwM0,
          ← ENNReal.ofReal_add (add_nonneg hnn1 hwM0) (mul_nonneg (by linarith) hCtot_nn),
          ← ENNReal.ofReal_add (add_nonneg (add_nonneg hnn1 hwM0) (mul_nonneg (by linarith) hCtot_nn))
            (syncMissWeight_nonneg m f c u),
          ← ENNReal.ofReal_coe_nnreal]
        refine ENNReal.ofReal_le_ofReal ?_
        unfold effMissedWeightE2E effMissedWeight at hwM_budget
        dsimp only [C_tot, wM_s, Δ₀] at hwM_budget ⊢
        have hrew : bridgeMissCoeff m.clockTolerance u * e2eLevelCap m f c C_lvl / m.rate + wM
              + (Real.exp m.clockTolerance / m.rate + ℓ) * e2eLevelCap m f c C_lvl + syncMissWeight m f c u
            = wM + ℓ * e2eLevelCap m f c C_lvl
              + (bridgeMissCoeff m.clockTolerance u + Real.exp m.clockTolerance)
                  * e2eLevelCap m f c C_lvl / m.rate
              + syncMissWeight m f c u := by ring
        linarith
      have hsplit_lvl := bufLevelSumSG_add_excessLvlSumSG hd c hC hCtot_ge S G r (K_r r)
      calc excessLvlSumSG m f c C_lvl C_tot S G r (K_r r) d
              + ENNReal.ofReal wM_s * missedSumSG S G r (K_r r) d
              + remoteHorizonObs m f c wM (c.discontinuities : ℝ) u C_cap C_lvl ℓ M r S G J₀ J₁ J capR d
          ≤ excessLvlSumSG m f c C_lvl C_tot S G r (K_r r) d
              + ENNReal.ofReal wM_s * missedSumSG S G r (K_r r) d
              + (bufLevelSumSG m f c C_lvl S G r (K_r r) d
                  + fireCapSumSG m f ℓ C_cap M r wM (c.discontinuities : ℝ) S G J d
                  + unreadyDeficitSG m f c wM (c.discontinuities : ℝ) u C_cap C_lvl ℓ M r S J₀ J₁ d) :=
            add_le_add le_rfl (min_le_left _ _)
        _ = (bufLevelSumSG m f c C_lvl S G r (K_r r) d + excessLvlSumSG m f c C_lvl C_tot S G r (K_r r) d)
              + fireCapSumSG m f ℓ C_cap M r wM (c.discontinuities : ℝ) S G J d
              + unreadyDeficitSG m f c wM (c.discontinuities : ℝ) u C_cap C_lvl ℓ M r S J₀ J₁ d
              + ENNReal.ofReal wM_s * missedSumSG S G r (K_r r) d := by ring
        _ = bufLevelSumSG m f c C_tot S G r (K_r r) d
              + fireCapSumSG m f ℓ C_cap M r wM (c.discontinuities : ℝ) S G J d
              + unreadyDeficitSG m f c wM (c.discontinuities : ℝ) u C_cap C_lvl ℓ M r S J₀ J₁ d
              + ENNReal.ofReal wM_s * missedSumSG S G r (K_r r) d := by rw [hsplit_lvl]
        _ ≤ ((c.latency : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
                  w.latencyAt plays r n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
                + (c.tracking : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
                  w.trackingAt plays r n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
                + ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_tot / m.rate)
                    * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0)
                + ENNReal.ofReal (bridgeRateErr m c C_tot u * (T + t0) + bridgeConst m c C_tot u))
              + (ENNReal.ofReal wM * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0)
                + (c.discontinuities : ℝ≥0∞)
                    * (∑' k, if (w.speaker r).out k < T then (discontinuityAt (plays r) k : ℝ≥0∞) else 0))
              + ENNReal.ofReal ((Δ₀ + ℓ) * C_tot)
                  * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0)
              + ENNReal.ofReal wM_s
                  * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0) :=
            add_le_add (add_le_add (add_le_add h1 h2) h3) (mul_le_mul_right hms_le _)
        _ = (c.latency : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
                w.latencyAt plays r n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
            + (c.tracking : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
                w.trackingAt plays r n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
            + (ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_tot / m.rate)
                + ENNReal.ofReal wM + ENNReal.ofReal ((Δ₀ + ℓ) * C_tot) + ENNReal.ofReal wM_s)
                * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0)
            + (c.discontinuities : ℝ≥0∞)
                * (∑' k, if (w.speaker r).out k < T then (discontinuityAt (plays r) k : ℝ≥0∞) else 0)
            + ENNReal.ofReal (bridgeRateErr m c C_tot u * (T + t0) + bridgeConst m c C_tot u) := by ring
        _ ≤ _ := by gcongr
  -- 3) Sum `hper_r` over `r : Fin R`, divide by `R`, and add `hsync_le`!
  have hlat_eq : (R : ℝ≥0∞)⁻¹ * (∑ r : Fin R, ∑' n, if w.source.capture n < T then
        w.latencyAt plays r n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
      = w.accruedFrames (w.latencyCost plays) T := by
    unfold World.accruedFrames World.latencyCost
    rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable), ← ENNReal.tsum_mul_left]
    congr 1; funext n
    by_cases hc : w.source.capture n < T
    · simp only [ite_eq_left hc, ← Finset.sum_mul, mul_assoc]
    · simp [ite_eq_right hc]
  have htrk_eq : (R : ℝ≥0∞)⁻¹ * (∑ r : Fin R, ∑' n, if w.source.capture n < T then
        w.trackingAt plays r n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
      = w.accruedFrames (w.trackingCost plays) T := by
    unfold World.accruedFrames World.trackingCost
    rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable), ← ENNReal.tsum_mul_left]
    congr 1; funext n
    by_cases hc : w.source.capture n < T
    · simp only [ite_eq_left hc, ← Finset.sum_mul, mul_assoc]
    · simp [ite_eq_right hc]
  have hR_sum : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        ((if m.host r = m.sender then localFrameLvlSG m f c C_loc S G r T d
          else excessLvlSumSG m f c C_lvl C_tot S G r (K_r r) d)
        + ENNReal.ofReal wM_s * missedSumSG S G r (K_r r) d
        + (if m.host r = m.sender then localHorizonObs m f wM_loc r (nBlk r) d
           else remoteHorizonObs m f c wM (c.discontinuities : ℝ) u C_cap C_lvl ℓ M r S G J₀ J₁ J capR d))
      ≤ (c.latency : ℝ≥0∞) * w.accruedFrames (w.latencyCost plays) T
        + (c.tracking : ℝ≥0∞) * w.accruedFrames (w.trackingCost plays) T
        + (c.missed : ℝ≥0∞) * w.accruedOutputs (fun r k => (missedAt (plays r) k : ℝ≥0∞)) T
        + (c.discontinuities : ℝ≥0∞) * w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T
        + ENNReal.ofReal (bridgeRateErr m c C_tot u * (T + t0) + bridgeConst m c C_tot u) := by
    calc _ ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              ((c.latency : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
                  w.latencyAt plays r n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
                + (c.tracking : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
                  w.trackingAt plays r n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
                + (c.missed : ℝ≥0∞) * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0)
                + (c.discontinuities : ℝ≥0∞) * (∑' k, if (w.speaker r).out k < T then (discontinuityAt (plays r) k : ℝ≥0∞) else 0)
                + ENNReal.ofReal (bridgeRateErr m c C_tot u * (T + t0) + bridgeConst m c C_tot u)) :=
          mul_le_mul_right (Finset.sum_le_sum fun r _ => hper_r r) _
      _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_add]
          rw [← mul_assoc ((R : ℝ≥0∞)⁻¹) (R : ℝ≥0∞), ENNReal.inv_mul_cancel hRne hRtop, one_mul,
            mul_left_comm ((R : ℝ≥0∞)⁻¹) (c.latency : ℝ≥0∞), hlat_eq,
            mul_left_comm ((R : ℝ≥0∞)⁻¹) (c.tracking : ℝ≥0∞), htrk_eq,
            mul_left_comm ((R : ℝ≥0∞)⁻¹) (c.missed : ℝ≥0∞),
            mul_left_comm ((R : ℝ≥0∞)⁻¹) (c.discontinuities : ℝ≥0∞)]
          rfl
  calc asymHorizonObs m f c u C_lvl ℓ S G J T d
          + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              (if m.host r = m.sender then localHorizonObs m f wM_loc r (nBlk r) d
               else remoteHorizonObs m f c wM (c.discontinuities : ℝ) u C_cap C_lvl ℓ M r S G J₀ J₁ J capR d)
      ≤ (frameCapSyncSG m f c S G T d
            + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
                (if m.host r = m.sender then localFrameLvlSG m f c C_loc S G r T d
                 else excessLvlSumSG m f c C_lvl C_tot S G r (K_r r) d)
            + ENNReal.ofReal wM_s * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, missedSumSG S G r (K_r r) d))
          + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              (if m.host r = m.sender then localHorizonObs m f wM_loc r (nBlk r) d
               else remoteHorizonObs m f c wM (c.discontinuities : ℝ) u C_cap C_lvl ℓ M r S G J₀ J₁ J capR d) :=
        add_le_add (min_le_left _ _) le_rfl
    _ = frameCapSyncSG m f c S G T d
          + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              ((if m.host r = m.sender then localFrameLvlSG m f c C_loc S G r T d
                else excessLvlSumSG m f c C_lvl C_tot S G r (K_r r) d)
              + ENNReal.ofReal wM_s * missedSumSG S G r (K_r r) d
              + (if m.host r = m.sender then localHorizonObs m f wM_loc r (nBlk r) d
                 else remoteHorizonObs m f c wM (c.discontinuities : ℝ) u C_cap C_lvl ℓ M r S G J₀ J₁ J capR d)) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
        rw [mul_left_comm (ENNReal.ofReal wM_s) (R : ℝ≥0∞)⁻¹]
        ring
    _ ≤ (c.sync : ℝ≥0∞) * w.accruedFrames (w.syncCost plays) T
          + ((c.latency : ℝ≥0∞) * w.accruedFrames (w.latencyCost plays) T
            + (c.tracking : ℝ≥0∞) * w.accruedFrames (w.trackingCost plays) T
            + (c.missed : ℝ≥0∞) * w.accruedOutputs (fun r k => (missedAt (plays r) k : ℝ≥0∞)) T
            + (c.discontinuities : ℝ≥0∞) * w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T
            + ENNReal.ofReal (bridgeRateErr m c C_tot u * (T + t0) + bridgeConst m c C_tot u)) :=
        add_le_add hsync_le hR_sum
    _ = _ := by ring

end Unisono.Spec.StreamingWorld
