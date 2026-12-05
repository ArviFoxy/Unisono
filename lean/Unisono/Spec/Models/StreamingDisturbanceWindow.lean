/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.StreamingDisturbanceDef
public import Unisono.Spec.StallDiscontinuity

/-!
# Pathwise disturbance windows, causality, quiet stretches, and disjointness

For any remote speaker `r` (`m.host r ≠ m.sender`), cell spacing `ℓ > 0`, and
truncation horizon `M ≥ 2`, this file defines the four mutually exclusive
per-cell disturbance firing windows (sender host pause, link pause, link
outage, and redrawn link jitter) and proves:

* `plays_eq_before_outSampleFromM_spliceLinkAndHost`: pathwise causality for
  every sample `k < outSampleFromM d₁ r T_cut`, with **zero** receiver-pause,
  callback-jitter, block-size, or request-lead assumptions.
* `le_P_of_out_le_quiet`: every played position up to the quiet-stretch end `e`
  is bounded by `c * m.blockSize - lookahead`, unconditionally.
* `quiet_of_linkPaused`, `quiet_of_outage`, `quiet_of_hostPaused`,
  `quiet_of_jitter`: quiet-stretch bounds for all four disturbance types.
* `eventStall_le_cellWindowCost`: exact algebraic cancellation showing that
  `eventStall` (evaluated at `bufAtM` just before the disturbance) lower-bounds
  the weighted missed-sample and discontinuity cost inside the firing window.
* `disjoint_fireWindows` and `sum_fireWindowCost_le`: all firing windows across
  all four disturbance types are pairwise disjoint subsets of `[0, K_r(T))`.
-/

@[expose] public noncomputable section

namespace Unisono.Spec.StreamingWorld

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open GenerativeWorld (backlog backlogM handledAt Tame isBacklog_backlog)

variable {H : Type} {R : ℕ}

/-! ## Capture-block and output-sample index functions -/

/-- The least capture block `c` whose last frame is captured at or after `t`. -/
def capBlockFrom (m : Told H R) (f : Member m) (d : Draw H R) (t : Time) : ℕ := by
  classical
  exact if h : ∃ c : ℕ, t ≤ d.captureAt f ((c + 1) * m.devBlockSize none - 1) then Nat.find h else 0

theorem exists_capBlockFrom {m : Told H R} {f : Member m} {d : Draw H R} (hd : d.Regular f)
    (t : Time) : ∃ c : ℕ, t ≤ d.captureAt f ((c + 1) * m.devBlockSize none - 1) := by
  obtain ⟨n, hn⟩ := hd.capture_unbounded t
  refine ⟨n, hn.trans ?_⟩
  have hle : n ≤ (n + 1) * m.devBlockSize none - 1 := by
    have hb : 1 ≤ m.devBlockSize none := m.devBlockSize_pos none
    have : n + 1 ≤ (n + 1) * m.devBlockSize none :=
      Nat.le_mul_of_pos_right (n + 1) (m.devBlockSize_pos none)
    omega
  exact (hd.deviceTime_strict none _).monotone
    (div_le_div_of_nonneg_right (by exact_mod_cast hle) m.rate_pos.le)

theorem le_captureAt_capBlockFrom {m : Told H R} {f : Member m} {d : Draw H R} (hd : d.Regular f)
    (t : Time) : t ≤ d.captureAt f ((capBlockFrom m f d t + 1) * m.devBlockSize none - 1) := by
  classical
  unfold capBlockFrom
  have hex := exists_capBlockFrom hd t
  rw [dite_eq_left hex]
  exact Nat.find_spec hex

theorem le_handed_capBlockFrom {m : Told H R} {f : Member m}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) {d : Draw H R} (hd : d.Regular f) (t : Time) :
    t ≤ (drawWorld m f hex d hd).source.handed (capBlockFrom m f d t) :=
  (le_captureAt_capBlockFrom hd t).trans ((drawWorld m f hex d hd).source.handed_after _)

/-- When `d.captureAt f (m.devBlockSize none - 1) < t`, the first frame of
`capBlockFrom m f d t` is captured strictly before `t + exp κ / m.rate`
(with no dependence on `m.devBlockSize none`). -/
theorem captureAt_capBlockFrom_lt {m : Told H R} {f : Member m} {d : Draw H R} (hd : d.Regular f)
    {t : Time} (ht : d.captureAt f (m.devBlockSize none - 1) < t) :
    1 ≤ capBlockFrom m f d t
      ∧ d.captureAt f (capBlockFrom m f d t * m.devBlockSize none)
          < t + Real.exp m.clockTolerance / m.rate := by
  classical
  have hex := exists_capBlockFrom hd t
  have hdef : capBlockFrom m f d t = Nat.find hex := by
    unfold capBlockFrom; exact dite_eq_left hex
  have hpos : 1 ≤ Nat.find hex := by
    by_contra h0
    have hz : Nat.find hex = 0 := by omega
    have hsp := Nat.find_spec hex
    rw [hz, zero_add, one_mul] at hsp
    linarith
  have hprev : d.captureAt f (Nat.find hex * m.devBlockSize none - 1) < t := by
    have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    have hmul : (Nat.find hex - 1 + 1) * m.devBlockSize none - 1
        = Nat.find hex * m.devBlockSize none - 1 := by
      congr 1; congr 1; omega
    rw [hmul] at hmin
    exact not_le.mp hmin
  have hstep := (hd.captureAt_succ_sub_bounds (Nat.find hex * m.devBlockSize none - 1)).2
  have hsucc : Nat.find hex * m.devBlockSize none - 1 + 1 = Nat.find hex * m.devBlockSize none := by
    have : 1 ≤ Nat.find hex * m.devBlockSize none := Nat.mul_pos hpos (m.devBlockSize_pos none)
    omega
  rw [hsucc] at hstep
  rw [hdef]
  exact ⟨hpos, by linarith⟩

/-- Measurable index of the least output sample `k` of speaker `r` with
`t ≤ d.outAtM f r k` (zero if none). -/
def outSampleFromM (m : Told H R) (f : Member m) (d : Draw H R) (r : Fin R) (t : Time) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, t ≤ d.outAtM f r k then Nat.find h else 0

/-- Measurable index of the least output sample `k` of speaker `r` with
`t < d.outAtM f r k` (zero if none). -/
def outSampleAfterM (m : Told H R) (f : Member m) (d : Draw H R) (r : Fin R) (t : Time) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, t < d.outAtM f r k then Nat.find h else 0

theorem measurable_outSampleFromM {m : Told H R} (f : Member m) (r : Fin R)
    {t : Draw H R → Time} (ht : Measurable t) :
    Measurable fun d : Draw H R => outSampleFromM m f d r (t d) := by
  classical
  refine measurable_to_countable' fun k => ?_
  have hpre : (fun d : Draw H R => outSampleFromM m f d r (t d)) ⁻¹' {k}
      = if k = 0 then
          {d | t d ≤ d.outAtM f r 0} ∪ ⋂ j : ℕ, {d | d.outAtM f r j < t d}
        else
          {d | t d ≤ d.outAtM f r k} ∩ ⋂ j ∈ Finset.range k, {d | d.outAtM f r j < t d} := by
    ext d
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [ite_true, Set.mem_union, Set.mem_ofPred_eq, Set.mem_iInter, outSampleFromM]
      by_cases hex : ∃ j, t d ≤ d.outAtM f r j
      · rw [dite_eq_left hex]
        constructor
        · intro h
          left; have := Nat.find_spec hex; rwa [h] at this
        · rintro (h0 | hall)
          · exact Nat.eq_zero_of_le_zero (Nat.find_min' hex h0)
          · obtain ⟨j, hj⟩ := hex; exact absurd (hall j) (not_lt.mpr hj)
      · rw [dite_eq_right hex]
        constructor
        · intro _; right; intro j; exact not_le.mp (not_exists.mp hex j)
        · intro _; rfl
    · rw [ite_eq_right hk0]
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range,
        outSampleFromM]
      by_cases hex : ∃ j, t d ≤ d.outAtM f r j
      · rw [dite_eq_left hex]
        constructor
        · intro h
          refine ⟨by have := Nat.find_spec hex; rwa [h] at this, fun j hj => ?_⟩
          exact not_le.mp (Nat.find_min hex (h ▸ hj))
        · rintro ⟨hk, hlt⟩
          exact (Nat.find_eq_iff hex).mpr ⟨hk, fun j hj => not_le.mpr (hlt j hj)⟩
      · rw [dite_eq_right hex]
        constructor
        · intro h; exact absurd h.symm hk0
        · rintro ⟨hk, _⟩; exact absurd ⟨k, hk⟩ hex
  rw [hpre]
  by_cases hk0 : k = 0
  · rw [ite_eq_left hk0]
    exact (measurableSet_le ht (measurable_outAtM f r 0)).union
      (MeasurableSet.iInter fun j => measurableSet_lt (measurable_outAtM f r j) ht)
  · rw [ite_eq_right hk0]
    exact (measurableSet_le ht (measurable_outAtM f r k)).inter
      (MeasurableSet.biInter (Set.to_countable _) fun j _ =>
        measurableSet_lt (measurable_outAtM f r j) ht)

theorem measurable_outSampleAfterM {m : Told H R} (f : Member m) (r : Fin R)
    {t : Draw H R → Time} (ht : Measurable t) :
    Measurable fun d : Draw H R => outSampleAfterM m f d r (t d) := by
  classical
  refine measurable_to_countable' fun k => ?_
  have hpre : (fun d : Draw H R => outSampleAfterM m f d r (t d)) ⁻¹' {k}
      = if k = 0 then
          {d | t d < d.outAtM f r 0} ∪ ⋂ j : ℕ, {d | d.outAtM f r j ≤ t d}
        else
          {d | t d < d.outAtM f r k} ∩ ⋂ j ∈ Finset.range k, {d | d.outAtM f r j ≤ t d} := by
    ext d
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [ite_true, Set.mem_union, Set.mem_ofPred_eq, Set.mem_iInter, outSampleAfterM]
      by_cases hex : ∃ j, t d < d.outAtM f r j
      · rw [dite_eq_left hex]
        constructor
        · intro h
          left; have := Nat.find_spec hex; rwa [h] at this
        · rintro (h0 | hall)
          · exact Nat.eq_zero_of_le_zero (Nat.find_min' hex h0)
          · obtain ⟨j, hj⟩ := hex; exact absurd (hall j) (not_le.mpr hj)
      · rw [dite_eq_right hex]
        constructor
        · intro _; right; intro j; exact not_lt.mp (not_exists.mp hex j)
        · intro _; rfl
    · rw [ite_eq_right hk0]
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range,
        outSampleAfterM]
      by_cases hex : ∃ j, t d < d.outAtM f r j
      · rw [dite_eq_left hex]
        constructor
        · intro h
          refine ⟨by have := Nat.find_spec hex; rwa [h] at this, fun j hj => ?_⟩
          exact not_lt.mp (Nat.find_min hex (h ▸ hj))
        · rintro ⟨hk, hle⟩
          exact (Nat.find_eq_iff hex).mpr ⟨hk, fun j hj => not_lt.mpr (hle j hj)⟩
      · rw [dite_eq_right hex]
        constructor
        · intro h; exact absurd h.symm hk0
        · rintro ⟨hk, _⟩; exact absurd ⟨k, hk⟩ hex
  rw [hpre]
  by_cases hk0 : k = 0
  · rw [ite_eq_left hk0]
    exact (measurableSet_lt ht (measurable_outAtM f r 0)).union
      (MeasurableSet.iInter fun j => measurableSet_le (measurable_outAtM f r j) ht)
  · rw [ite_eq_right hk0]
    exact (measurableSet_lt ht (measurable_outAtM f r k)).inter
      (MeasurableSet.biInter (Set.to_countable _) fun j _ =>
        measurableSet_le (measurable_outAtM f r j) ht)

theorem le_outAt_outSampleFromM {m : Told H R} {f : Member m} {d : Draw H R} (hd : d.Regular f)
    (r : Fin R) (t : Time) : t ≤ d.outAt f r (outSampleFromM m f d r t) := by
  classical
  have hex : ∃ k, t ≤ d.outAtM f r k := by
    obtain ⟨k, hk⟩ := hd.out_unbounded r t
    exact ⟨k, by rwa [Draw.outAtM_eq hd]⟩
  unfold outSampleFromM
  rw [dite_eq_left hex, ← Draw.outAtM_eq hd]
  exact Nat.find_spec hex

theorem outAt_lt_of_lt_outSampleFromM {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Regular f) (r : Fin R) (t : Time) {k : ℕ} (hk : k < outSampleFromM m f d r t) :
    d.outAt f r k < t := by
  classical
  have hex : ∃ j, t ≤ d.outAtM f r j := by
    obtain ⟨j, hj⟩ := hd.out_unbounded r t
    exact ⟨j, by rwa [Draw.outAtM_eq hd]⟩
  unfold outSampleFromM at hk
  rw [dite_eq_left hex] at hk
  rw [← Draw.outAtM_eq hd]
  exact not_le.mp (Nat.find_min hex hk)

theorem outSampleFromM_bounds {m : Told H R} {f : Member m} {d : Draw H R} (hd : d.Regular f)
    (r : Fin R) {t : Time} (ht : d.outAt f r 0 < t) :
    1 ≤ outSampleFromM m f d r t
      ∧ d.outAt f r (outSampleFromM m f d r t - 1) < t
      ∧ t - Real.exp m.clockTolerance / m.rate ≤ d.outAt f r (outSampleFromM m f d r t - 1)
      ∧ d.outAt f r (outSampleFromM m f d r t) < t + Real.exp m.clockTolerance / m.rate := by
  set k₀ := outSampleFromM m f d r t
  have hge : t ≤ d.outAt f r k₀ := le_outAt_outSampleFromM hd r t
  have hk1 : 1 ≤ k₀ := by
    by_contra h0
    have hz : k₀ = 0 := by omega
    rw [hz] at hge
    linarith
  have hlt : d.outAt f r (k₀ - 1) < t := outAt_lt_of_lt_outSampleFromM hd r t (by omega)
  have hstep := (hd.outAt_succ_sub_bounds r (k₀ - 1)).2
  rw [Nat.sub_add_cancel hk1] at hstep
  exact ⟨hk1, hlt, by linarith, by linarith⟩

theorem lt_outAt_outSampleAfterM {m : Told H R} {f : Member m} {d : Draw H R} (hd : d.Regular f)
    (r : Fin R) (t : Time) : t < d.outAt f r (outSampleAfterM m f d r t) := by
  classical
  have hex : ∃ k, t < d.outAtM f r k := by
    obtain ⟨k, hk⟩ := hd.out_unbounded r (t + 1)
    exact ⟨k, by rw [Draw.outAtM_eq hd]; linarith⟩
  unfold outSampleAfterM
  rw [dite_eq_left hex, ← Draw.outAtM_eq hd]
  exact Nat.find_spec hex

theorem outAt_le_of_lt_outSampleAfterM {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Regular f) (r : Fin R) (t : Time) {k : ℕ} (hk : k < outSampleAfterM m f d r t) :
    d.outAt f r k ≤ t := by
  classical
  have hex : ∃ j, t < d.outAtM f r j := by
    obtain ⟨j, hj⟩ := hd.out_unbounded r (t + 1)
    exact ⟨j, by rw [Draw.outAtM_eq hd]; linarith⟩
  unfold outSampleAfterM at hk
  rw [dite_eq_left hex] at hk
  rw [← Draw.outAtM_eq hd]
  exact not_lt.mp (Nat.find_min hex hk)

theorem outSampleAfterM_bounds {m : Told H R} {f : Member m} {d : Draw H R} (hd : d.Regular f)
    (r : Fin R) {k₀ : ℕ} {t : Time} (hkt : d.outAt f r k₀ ≤ t) :
    k₀ ≤ outSampleAfterM m f d r t - 1
      ∧ d.outAt f r (outSampleAfterM m f d r t - 1) ≤ t
      ∧ t < d.outAt f r ((outSampleAfterM m f d r t - 1) + 1)
      ∧ m.rate * Real.exp (-m.clockTolerance) * (t - d.outAt f r k₀)
          ≤ ((outSampleAfterM m f d r t - 1 : ℕ) : ℝ) + 1 - (k₀ : ℝ) := by
  set a := outSampleAfterM m f d r t
  have ha_gt : t < d.outAt f r a := lt_outAt_outSampleAfterM hd r t
  have hka : k₀ < a := by
    by_contra hle
    have hleR : (a : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast not_lt.mp hle
    have hmono : d.outAt f r a ≤ d.outAt f r k₀ :=
      (hd.deviceTime_strict (some (m.device r)) _).monotone
        (div_le_div_of_nonneg_right hleR m.rate_pos.le)
    linarith
  have ha1 : 1 ≤ a := by omega
  have hKge : k₀ ≤ a - 1 := by omega
  have hKle : d.outAt f r (a - 1) ≤ t := outAt_le_of_lt_outSampleAfterM hd r t (by omega)
  have hKsucc : (a - 1) + 1 = a := Nat.sub_add_cancel ha1
  have hsub := (hd.deviceTime_sub_bounds (some (m.device r))
    (d.timeOf f (m.host r) (f.speakerStart (m.device r)))
    (a := (k₀ : ℝ) / m.rate) (b := (a : ℝ) / m.rate)
    (div_le_div_of_nonneg_right (by exact_mod_cast hka.le) m.rate_pos.le)).2
  change d.outAt f r a - d.outAt f r k₀ ≤ Real.exp m.clockTolerance * ((a : ℝ) / m.rate - (k₀ : ℝ) / m.rate) at hsub
  have hrate : m.rate * Real.exp (-m.clockTolerance) * (t - d.outAt f r k₀) ≤ (a : ℝ) - (k₀ : ℝ) := by
    have h1 : t - d.outAt f r k₀ ≤ Real.exp m.clockTolerance / m.rate * ((a : ℝ) - (k₀ : ℝ)) := by
      have : Real.exp m.clockTolerance * ((a : ℝ) / m.rate - (k₀ : ℝ) / m.rate)
          = Real.exp m.clockTolerance / m.rate * ((a : ℝ) - (k₀ : ℝ)) := by ring
      linarith
    have hpos : 0 < m.rate * Real.exp (-m.clockTolerance) := mul_pos m.rate_pos (Real.exp_pos _)
    have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
    have hcancel' : m.rate * Real.exp (-m.clockTolerance) * (Real.exp m.clockTolerance / m.rate * ((a : ℝ) - (k₀ : ℝ)))
        = (m.rate / m.rate) * (Real.exp (-m.clockTolerance) * Real.exp m.clockTolerance) * ((a : ℝ) - (k₀ : ℝ)) := by
      ring
    rw [hcancel', div_self m.rate_pos.ne', ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      one_mul, one_mul] at h2
    exact h2
  have hcast : ((a - 1 : ℕ) : ℝ) + 1 = (a : ℝ) := by
    rw [Nat.cast_sub ha1, Nat.cast_one]; ring
  rw [hKsucc, hcast]
  exact ⟨hKge, hKle, ha_gt, hrate⟩

/-- Measurable buffer-in-time above propagation delay at output sample `k` and
played position `x`: `max (outAtM r k - captureAtM ⌊x⌋₊ - δ_r) 0`. -/
def bufAtM (m : Told H R) (f : Member m) (d : Draw H R) (r : Fin R) (k : ℕ) (x : ℝ) : ℝ :=
  max (d.outAtM f r k - d.captureAtM f ⌊x⌋₊
    - d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r)) 0

theorem bufAtM_nonneg (m : Told H R) (f : Member m) (d : Draw H R) (r : Fin R) (k : ℕ) (x : ℝ) :
    0 ≤ bufAtM m f d r k x := le_max_right _ _

private theorem measurable_eval_nat_draw {g : Draw H R → ℕ → ℝ}
    (hg : ∀ n, Measurable fun d => g d n) {k : Draw H R → ℕ} (hk : Measurable k) :
    Measurable fun d : Draw H R => g d (k d) :=
  (measurable_from_prod_countable_left (f := fun p : Draw H R × ℕ => g p.1 p.2) hg).comp
    (measurable_id.prodMk hk)

theorem measurable_bufAtM {m : Told H R} (f : Member m) (r : Fin R)
    {k : Draw H R → ℕ} (hk : Measurable k) {x : Draw H R → ℝ} (hx : Measurable x) :
    Measurable fun d : Draw H R => bufAtM m f d r (k d) (x d) := by
  unfold bufAtM
  have hout : Measurable fun d : Draw H R => d.outAtM f r (k d) :=
    measurable_eval_nat_draw (fun j => measurable_outAtM f r j) hk
  have hcap : Measurable fun d : Draw H R => d.captureAtM f ⌊x d⌋₊ :=
    measurable_eval_nat_draw (fun n => measurable_captureAtM f n) (Nat.measurable_floor.comp hx)
  have hsp : Measurable fun d : Draw H R => d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r) :=
    ((measurable_pi_apply (m.host r)).comp ((measurable_pi_apply m.sender).comp measurable_draw_split)).mul
      measurable_const
  exact ((hout.sub hcap).sub hsp).max measurable_const

/-! ## Causality before `outSampleFromM` and quiet-window position bound -/

/-- **Unconditional causality before `outSampleFromM`:** splicing link
`(m.sender, m.host r)` at `θ_L` and host `m.sender` at `θ_H` leaves `σ.plays`
on speaker `r` identical at every output sample `k < outSampleFromM d₁ r T_cut`,
whenever `T_cut ≤ θ_L + δ_r` and `T_cut ≤ θ_H` — with **no** assumption on
receiver pauses, callback jitter, block size, or request lead. -/
theorem plays_eq_before_outSampleFromM_spliceLinkAndHost [DecidableEq H]
    {m : Told H R} {f : Member m} (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    {d₁ d₂ : Draw H R} (hd₁ : d₁.Regular f) (hd₂ : d₂.Regular f)
    {r : Fin R} (hjc₁ : Monotone (d₁.jitterCount m.sender (m.host r)))
    {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+)
    {θ_L θ_H T_cut : Time}
    (hTL : T_cut ≤ θ_L + d₁.split m.sender (m.host r) * f.roundTrip m.sender (m.host r))
    (hTH : T_cut ≤ θ_H)
    {k : ℕ} (hk : k < outSampleFromM m f d₁ r T_cut) :
    σ.plays (drawWorld m f hex (d₁.spliceLinkAndHost m.sender (m.host r) m.sender θ_L θ_H d₂)
      (hd₁.spliceLinkAndHost hd₂ m.sender (m.host r) m.sender θ_L θ_H)) lookahead r k
      = σ.plays (drawWorld m f hex d₁ hd₁) lookahead r k := by
  set d' := d₁.spliceLinkAndHost m.sender (m.host r) m.sender θ_L θ_H d₂
  set hd' := hd₁.spliceLinkAndHost hd₂ m.sender (m.host r) m.sender θ_L θ_H
  set w₁ := drawWorld m f hex d₁ hd₁
  set w' := drawWorld m f hex d' hd'
  set B_r := m.devBlockSize (some (m.device r))
  set b := k / B_r
  have hkb₁ : k ∈ (w₁.speaker r).block b := by
    unfold PlaybackDevice.block
    rw [List.mem_range'_1]
    change b * B_r ≤ k ∧ k < b * B_r + ((b + 1) * B_r - b * B_r)
    have hdiv : b * B_r ≤ k := Nat.div_mul_le_self k B_r
    have hlt : k < (b + 1) * B_r := by
      have := Nat.lt_div_mul_add (a := k) (m.devBlockSize_pos (some (m.device r)))
      simpa [b, B_r, Nat.add_mul, one_mul] using this
    have hmul : b * B_r ≤ (b + 1) * B_r :=
      Nat.mul_le_mul_right B_r (Nat.le_succ b)
    omega
  have hkb' : k ∈ (w'.speaker r).block b := hkb₁
  have hout_lt : d₁.outAt f r k < T_cut := outAt_lt_of_lt_outSampleFromM hd₁ r T_cut hk
  by_cases ha : (w₁.speaker r).asked b < T_cut
  · exact plays_eq_of_spliceLinkAndHost hex hd₁ hd₂ hjc₁ σ lookahead θ_L θ_H
      (lt_of_lt_of_le ha hTL) (lt_of_lt_of_le ha hTH) hkb₁
  · have ha_ge : T_cut ≤ (w₁.speaker r).asked b := not_lt.mp ha
    have hnone₁ : σ.plays w₁ lookahead r k = none := by
      by_contra hne
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hne
      have hlt := σ.asked_lt_out_of_plays w₁ lookahead hkb₁ hx
      change (w₁.speaker r).asked b < d₁.outAt f r k at hlt
      linarith
    have ha_ge' : T_cut ≤ (w'.speaker r).asked b := by
      set q₀ := fifoMax (fun b' => d₁.requestAt f r b' + d₁.deviceJitter (some (m.device r)) b') b
      have hreq_eq : ∀ b', d'.requestAt f r b' = d₁.requestAt f r b' := fun _ => rfl
      have hdj_eq : ∀ b', d'.deviceJitter (some (m.device r)) b' = d₁.deviceJitter (some (m.device r)) b' :=
        fun _ => rfl
      change T_cut ≤ handledAt (d'.hostPaused (m.host r)) q₀
      by_cases hq : q₀ ≤ θ_H
      · have hbk : backlog (d'.hostPaused (m.host r)) q₀ = backlog (d₁.hostPaused (m.host r)) q₀ := by
          by_cases hh : m.host r = m.sender
          · simp only [d', Draw.spliceLinkAndHost, Draw.spliceHost, Draw.spliceLink, ite_eq_left hh]
            exact backlog_splicePath_of_le hq
          · simp only [d', Draw.spliceLinkAndHost, Draw.spliceHost, Draw.spliceLink, ite_eq_right hh]
        unfold handledAt; rw [hbk]; exact ha_ge
      · have hgt : θ_H ≤ q₀ := (not_le.mp hq).le
        exact hTH.trans (hgt.trans (GenerativeWorld.le_handledAt (hd'.hostPaused_tame _)
          (hd'.hostPaused_monotone _) q₀))
    have hnone' : σ.plays w' lookahead r k = none := by
      by_contra hne
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hne
      have hlt := σ.asked_lt_out_of_plays w' lookahead hkb' hx
      change (w'.speaker r).asked b < d'.outAt f r k at hlt
      have hout_eq : d'.outAt f r k = d₁.outAt f r k := rfl
      rw [hout_eq] at hlt
      linarith
    rw [hnone₁, hnone']

/-- **Unconditional quiet-window position bound:** whenever no message sent at
or after `t₀` arrives before `e` on `(m.sender, m.host r)`, every position
played at an output sample `k` with `d.outAt f r k ≤ e` is at most
`c * m.devBlockSize none - lookahead` (with no receiver-pause assumption). -/
theorem le_P_of_out_le_quiet [DecidableEq H] {m : Told H R} {f : Member m}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    {d : Draw H R} (hd : d.Regular f) {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+)
    (hframes : σ.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender)
    {r : Fin R} (hr : m.host r ≠ m.sender) {t₀ e : Time}
    (hquiet : ∀ u q a, t₀ ≤ u →
      (drawWorld m f hex d hd).network.deliver m.sender (m.host r) u q = some a → e ≤ a)
    {c : ℕ} (hc : t₀ ≤ (drawWorld m f hex d hd).source.handed c)
    {k : ℕ} (hk : d.outAt f r k ≤ e) {x : ℝ}
    (hplay : σ.plays (drawWorld m f hex d hd) lookahead r k = some x) :
    x ≤ ((c * m.devBlockSize none : ℕ) : ℝ) - ((lookahead : ℕ) : ℝ) := by
  classical
  set w := drawWorld m f hex d hd
  let E : H → Time → Time := fun h T => if h = m.host r then quietBound t₀ e T else T
  have hE : ∀ h u q a, w.network.deliver w.sender h u q = some a → ∀ T ≤ u, E h T ≤ a := by
    intro h u q a ha T hT
    have hafter : u < a := w.network.after _ _ _ _ _ ha
    by_cases hh : h = m.host r
    · simp only [E, hh, ite_true]
      subst hh
      unfold quietBound
      split_ifs with h1
      · linarith
      · exact max_le (by linarith) (hquiet u q a ((not_lt.mp h1).trans hT) ha)
    · simp only [E, hh, ite_false]; linarith
  have hle : ∀ h T, T ≤ E h T := fun h T => by
    by_cases hh : h = m.host r
    · simp only [E, hh, ite_true]; exact le_quietBound t₀ e T
    · simp only [E, hh, ite_false]; exact le_rfl
  have hmono : ∀ h, Monotone (E h) := fun h => by
    by_cases hh : h = m.host r
    · simp only [E, hh, ite_true]; exact quietBound_mono t₀ e
    · simp only [E, hh, ite_false]; exact monotone_id
  set B_r := m.devBlockSize (some (m.device r))
  set b := k / B_r
  have hkb : k ∈ (w.speaker r).block b := by
    unfold PlaybackDevice.block
    rw [List.mem_range'_1]
    change b * B_r ≤ k ∧ k < b * B_r + ((b + 1) * B_r - b * B_r)
    have hdiv : b * B_r ≤ k := Nat.div_mul_le_self k B_r
    have hlt : k < (b + 1) * B_r := by
      have := Nat.lt_div_mul_add (a := k) (m.devBlockSize_pos (some (m.device r)))
      simpa [b, B_r, Nat.add_mul, one_mul] using this
    have hmul : b * B_r ≤ (b + 1) * B_r :=
      Nat.mul_le_mul_right B_r (Nat.le_succ b)
    omega
  have hasked_lt : (w.speaker r).asked b < d.outAt f r k :=
    σ.asked_lt_out_of_plays w lookahead hkb hplay
  have hcE : (w.speaker r).asked b ≤ E (w.host r) (w.source.handed c) := by
    change (w.speaker r).asked b ≤ E (m.host r) (w.source.handed c)
    simp only [E, ite_true]
    exact (hasked_lt.le.trans hk).trans (le_quietBound_of_le hc)
  have hk_lt : k < (w.speaker r).first (b + 1) := by
    change k < (b + 1) * B_r
    have := Nat.lt_div_mul_add (a := k) (m.devBlockSize_pos (some (m.device r)))
    simpa [b, B_r, Nat.add_mul, one_mul] using this
  exact σ.le_of_plays_before_earliest w lookahead hE hle hmono hframes hr hcE hk_lt hplay

/-! ## Quiet-stretch lemmas for all four disturbance types -/

/-- Increment of an episode path `X` over cell `j`: `X ((j + 1) * ℓ) - X (j * ℓ)`. -/
def cellInc (ℓ : ℝ) (X : Time → ℝ) (j : ℕ) : ℝ :=
  X (((j + 1 : ℕ) : ℝ) * ℓ) - X ((j : ℝ) * ℓ)

theorem quiet_of_linkPaused {m : Told H R} {f : Member m}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    {d : Draw H R} (hd : d.Regular f) {r : Fin R} {ℓ : ℝ} (hℓ : 0 < ℓ) (j : ℕ) :
    ∀ u q a, ((j + 1 : ℕ) : ℝ) * ℓ ≤ u →
      (drawWorld m f hex d hd).network.deliver m.sender (m.host r) u q = some a →
      (j : ℝ) * ℓ + cellInc ℓ (d.linkPaused m.sender (m.host r)) j
        + d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r) ≤ a := by
  intro u q a hu ha
  classical
  change d.delivery f m.sender (m.host r) u q = some a at ha
  unfold Draw.delivery at ha
  split_ifs at ha
  have ha_eq : d.observed f m.sender (m.host r) u q = a := Option.some.inj ha
  rw [← ha_eq]
  have hleaves : ((j + 1 : ℕ) : ℝ) * ℓ ≤ d.leaves m.sender u := by
    unfold Draw.leaves; linarith [hd.hostBacklog_nonneg m.sender u]
  have hge_j : (j : ℝ) * ℓ ≤ d.leaves m.sender u := by push_cast at hleaves; linarith
  have hbk_is := isBacklog_backlog (hd.linkPaused_tame m.sender (m.host r))
    (hd.linkPaused_monotone m.sender (m.host r)) (d.leaves m.sender u)
  have hbk_ge : d.linkPaused m.sender (m.host r) (d.leaves m.sender u)
        - d.linkPaused m.sender (m.host r) ((j : ℝ) * ℓ)
        - (d.leaves m.sender u - (j : ℝ) * ℓ)
      ≤ backlog (d.linkPaused m.sender (m.host r)) (d.leaves m.sender u) :=
    hbk_is.1 ⟨(j : ℝ) * ℓ, hge_j, rfl⟩
  have hmono : d.linkPaused m.sender (m.host r) (((j + 1 : ℕ) : ℝ) * ℓ)
      ≤ d.linkPaused m.sender (m.host r) (d.leaves m.sender u) :=
    hd.linkPaused_monotone m.sender (m.host r) hleaves
  have hrel : (j : ℝ) * ℓ + cellInc ℓ (d.linkPaused m.sender (m.host r)) j
      ≤ d.released m.sender (m.host r) u := by
    unfold Draw.released cellInc; linarith
  have hrx : 0 ≤ d.rxJitter (m.host r) (d.arrivesAtRx f m.sender (m.host r) u q) :=
    hd.rxJitter_nonneg (m.host r) _
  have harr_le : d.arrivesAtRx f m.sender (m.host r) u q ≤ d.reaches f m.sender (m.host r) u q := by
    unfold Draw.reaches; linarith
  have hobs := harr_le.trans (hd.reaches_le_observed m.sender (m.host r) u q)
  have hjit : 0 ≤ d.jitter m.sender (m.host r) (d.released m.sender (m.host r) u) :=
    hd.jitter_nonneg m.sender (m.host r) _
  have hsb : 0 ≤ f.stormCoupling m.sender (m.host r)
      * backlog (d.mediumStorm m.sender) (d.leaves m.sender u) :=
    mul_nonneg (f.stormCoupling_nonneg _ _) (backlog_nonneg _ _)
  have hchb : 0 ≤ f.channelCoupling m.sender (m.host r)
      * backlog d.channelStorm (d.channelTime f m.sender u) :=
    mul_nonneg (f.channelCoupling_nonneg _ _) (backlog_nonneg _ _)
  have hjs : 0 ≤ (1 + (if 0 < backlog (d.mediumStorm m.sender) (d.leaves m.sender u)
          then f.stormJitterFactor m.sender (m.host r) else 0)
        + (if 0 < backlog d.channelStorm (d.channelTime f m.sender u)
          then f.channelJitterFactor m.sender (m.host r) else 0))
      * d.jitter m.sender (m.host r) (d.released m.sender (m.host r) u) := by
    refine mul_nonneg ?_ hjit
    have hsf : 0 ≤ if 0 < backlog (d.mediumStorm m.sender) (d.leaves m.sender u)
        then f.stormJitterFactor m.sender (m.host r) else 0 := by
      split_ifs
      · exact f.stormJitterFactor_nonneg m.sender (m.host r)
      · exact le_rfl
    have hcf : 0 ≤ if 0 < backlog d.channelStorm (d.channelTime f m.sender u)
        then f.channelJitterFactor m.sender (m.host r) else 0 := by
      split_ifs
      · exact f.channelJitterFactor_nonneg m.sender (m.host r)
      · exact le_rfl
    linarith
  have htx : 0 ≤ d.txJitter m.sender (d.leaves m.sender u) := hd.txJitter_nonneg m.sender _
  have hpkt := hd.pktJitter_nonneg m.sender (m.host r) q
  unfold Draw.arrivesAtRx at hobs
  dsimp only at hobs
  linarith

theorem quiet_of_outage {m : Told H R} {f : Member m}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    {d : Draw H R} (hd : d.Regular f) (hs : d.Shaped f) {r : Fin R}
    (hout_tame : Tame (d.outage m.sender (m.host r))) {ℓ : ℝ} (hℓ : 0 < ℓ) (j : ℕ) :
    ∀ u q a, ((j + 1 : ℕ) : ℝ) * ℓ ≤ u →
      (drawWorld m f hex d hd).network.deliver m.sender (m.host r) u q = some a →
      (j : ℝ) * ℓ + cellInc ℓ (d.outage m.sender (m.host r)) j
        + d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r) ≤ a := by
  intro u q a hu ha
  classical
  change d.delivery f m.sender (m.host r) u q = some a at ha
  unfold Draw.delivery at ha
  split_ifs at ha with hlost
  have ha_eq : d.observed f m.sender (m.host r) u q = a := Option.some.inj ha
  rw [← ha_eq]
  have hbk0 : backlog (d.outage m.sender (m.host r)) (d.released m.sender (m.host r) u) ≤ 0 := by
    by_contra hpos
    exact hlost (Or.inl (not_le.mp hpos))
  have hrel_ge : ((j + 1 : ℕ) : ℝ) * ℓ ≤ d.released m.sender (m.host r) u := by
    have h1 := hd.hostBacklog_nonneg m.sender u
    have h2 := hd.linkBacklog_nonneg m.sender (m.host r) (d.leaves m.sender u)
    unfold Draw.released Draw.leaves at h2 ⊢
    linarith
  have hge_j : (j : ℝ) * ℓ ≤ d.released m.sender (m.host r) u := by push_cast at hrel_ge; linarith
  have hbk_is := isBacklog_backlog hout_tame
    (hs.outage_monotone m.sender (m.host r)) (d.released m.sender (m.host r) u)
  have hbk_ge : d.outage m.sender (m.host r) (d.released m.sender (m.host r) u)
        - d.outage m.sender (m.host r) ((j : ℝ) * ℓ)
        - (d.released m.sender (m.host r) u - (j : ℝ) * ℓ)
      ≤ backlog (d.outage m.sender (m.host r)) (d.released m.sender (m.host r) u) :=
    hbk_is.1 ⟨(j : ℝ) * ℓ, hge_j, rfl⟩
  have hmono := hs.outage_monotone m.sender (m.host r) hrel_ge
  have hrel : (j : ℝ) * ℓ + cellInc ℓ (d.outage m.sender (m.host r)) j
      ≤ d.released m.sender (m.host r) u := by
    unfold cellInc; linarith
  have hrx : 0 ≤ d.rxJitter (m.host r) (d.arrivesAtRx f m.sender (m.host r) u q) :=
    hd.rxJitter_nonneg (m.host r) _
  have harr_le : d.arrivesAtRx f m.sender (m.host r) u q ≤ d.reaches f m.sender (m.host r) u q := by
    unfold Draw.reaches; linarith
  have hobs := harr_le.trans (hd.reaches_le_observed m.sender (m.host r) u q)
  have hjit : 0 ≤ d.jitter m.sender (m.host r) (d.released m.sender (m.host r) u) :=
    hd.jitter_nonneg m.sender (m.host r) _
  have hsb : 0 ≤ f.stormCoupling m.sender (m.host r)
      * backlog (d.mediumStorm m.sender) (d.leaves m.sender u) :=
    mul_nonneg (f.stormCoupling_nonneg _ _) (backlog_nonneg _ _)
  have hchb : 0 ≤ f.channelCoupling m.sender (m.host r)
      * backlog d.channelStorm (d.channelTime f m.sender u) :=
    mul_nonneg (f.channelCoupling_nonneg _ _) (backlog_nonneg _ _)
  have hjs : 0 ≤ (1 + (if 0 < backlog (d.mediumStorm m.sender) (d.leaves m.sender u)
          then f.stormJitterFactor m.sender (m.host r) else 0)
        + (if 0 < backlog d.channelStorm (d.channelTime f m.sender u)
          then f.channelJitterFactor m.sender (m.host r) else 0))
      * d.jitter m.sender (m.host r) (d.released m.sender (m.host r) u) := by
    refine mul_nonneg ?_ hjit
    have hsf : 0 ≤ if 0 < backlog (d.mediumStorm m.sender) (d.leaves m.sender u)
        then f.stormJitterFactor m.sender (m.host r) else 0 := by
      split_ifs
      · exact f.stormJitterFactor_nonneg m.sender (m.host r)
      · exact le_rfl
    have hcf : 0 ≤ if 0 < backlog d.channelStorm (d.channelTime f m.sender u)
        then f.channelJitterFactor m.sender (m.host r) else 0 := by
      split_ifs
      · exact f.channelJitterFactor_nonneg m.sender (m.host r)
      · exact le_rfl
    linarith
  have htx : 0 ≤ d.txJitter m.sender (d.leaves m.sender u) := hd.txJitter_nonneg m.sender _
  have hpkt := hd.pktJitter_nonneg m.sender (m.host r) q
  unfold Draw.arrivesAtRx at hobs
  dsimp only at hobs
  linarith

theorem quiet_of_hostPaused {m : Told H R} {f : Member m}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    {d : Draw H R} (hd : d.Regular f) {r : Fin R} {ℓ : ℝ} (hℓ : 0 < ℓ) (j : ℕ) :
    ∀ u q a, ((j + 1 : ℕ) : ℝ) * ℓ ≤ u →
      (drawWorld m f hex d hd).network.deliver m.sender (m.host r) u q = some a →
      (j : ℝ) * ℓ + cellInc ℓ (d.hostPaused m.sender) j
        + d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r) ≤ a := by
  intro u q a hu ha
  classical
  change d.delivery f m.sender (m.host r) u q = some a at ha
  unfold Draw.delivery at ha
  split_ifs at ha
  have ha_eq : d.observed f m.sender (m.host r) u q = a := Option.some.inj ha
  rw [← ha_eq]
  have hge_j : (j : ℝ) * ℓ ≤ u := by push_cast at hu; linarith
  have hbk_is := isBacklog_backlog (hd.hostPaused_tame m.sender) (hd.hostPaused_monotone m.sender) u
  have hbk_ge : d.hostPaused m.sender u - d.hostPaused m.sender ((j : ℝ) * ℓ) - (u - (j : ℝ) * ℓ)
      ≤ backlog (d.hostPaused m.sender) u :=
    hbk_is.1 ⟨(j : ℝ) * ℓ, hge_j, rfl⟩
  have hmono := hd.hostPaused_monotone m.sender hu
  have hleaves : (j : ℝ) * ℓ + cellInc ℓ (d.hostPaused m.sender) j ≤ d.leaves m.sender u := by
    unfold Draw.leaves cellInc; linarith
  have hrel : (j : ℝ) * ℓ + cellInc ℓ (d.hostPaused m.sender) j ≤ d.released m.sender (m.host r) u := by
    unfold Draw.released; linarith [hd.linkBacklog_nonneg m.sender (m.host r) (d.leaves m.sender u)]
  have hrx : 0 ≤ d.rxJitter (m.host r) (d.arrivesAtRx f m.sender (m.host r) u q) :=
    hd.rxJitter_nonneg (m.host r) _
  have harr_le : d.arrivesAtRx f m.sender (m.host r) u q ≤ d.reaches f m.sender (m.host r) u q := by
    unfold Draw.reaches; linarith
  have hobs := harr_le.trans (hd.reaches_le_observed m.sender (m.host r) u q)
  have hjit : 0 ≤ d.jitter m.sender (m.host r) (d.released m.sender (m.host r) u) :=
    hd.jitter_nonneg m.sender (m.host r) _
  have hsb : 0 ≤ f.stormCoupling m.sender (m.host r)
      * backlog (d.mediumStorm m.sender) (d.leaves m.sender u) :=
    mul_nonneg (f.stormCoupling_nonneg _ _) (backlog_nonneg _ _)
  have hchb : 0 ≤ f.channelCoupling m.sender (m.host r)
      * backlog d.channelStorm (d.channelTime f m.sender u) :=
    mul_nonneg (f.channelCoupling_nonneg _ _) (backlog_nonneg _ _)
  have hjs : 0 ≤ (1 + (if 0 < backlog (d.mediumStorm m.sender) (d.leaves m.sender u)
          then f.stormJitterFactor m.sender (m.host r) else 0)
        + (if 0 < backlog d.channelStorm (d.channelTime f m.sender u)
          then f.channelJitterFactor m.sender (m.host r) else 0))
      * d.jitter m.sender (m.host r) (d.released m.sender (m.host r) u) := by
    refine mul_nonneg ?_ hjit
    have hsf : 0 ≤ if 0 < backlog (d.mediumStorm m.sender) (d.leaves m.sender u)
        then f.stormJitterFactor m.sender (m.host r) else 0 := by
      split_ifs
      · exact f.stormJitterFactor_nonneg m.sender (m.host r)
      · exact le_rfl
    have hcf : 0 ≤ if 0 < backlog d.channelStorm (d.channelTime f m.sender u)
        then f.channelJitterFactor m.sender (m.host r) else 0 := by
      split_ifs
      · exact f.channelJitterFactor_nonneg m.sender (m.host r)
      · exact le_rfl
    linarith
  have htx : 0 ≤ d.txJitter m.sender (d.leaves m.sender u) := hd.txJitter_nonneg m.sender _
  have hpkt := hd.pktJitter_nonneg m.sender (m.host r) q
  unfold Draw.arrivesAtRx at hobs
  dsimp only at hobs
  linarith

theorem quiet_of_jitter {m : Told H R} {f : Member m}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    {d : Draw H R} (hd : d.Regular f) (hs : d.Shaped f) {r : Fin R} {t₀ t_end : Time}
    (hconst : d.jitterCount m.sender (m.host r) t_end = d.jitterCount m.sender (m.host r) t₀) :
    ∀ u q a, t₀ ≤ u →
      (drawWorld m f hex d hd).network.deliver m.sender (m.host r) u q = some a →
      min (t₀ + d.jitterLevel m.sender (m.host r) ⌊d.jitterCount m.sender (m.host r) t₀⌋) t_end
        + d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r) ≤ a := by
  intro u q a hu ha
  classical
  change d.delivery f m.sender (m.host r) u q = some a at ha
  unfold Draw.delivery at ha
  split_ifs at ha
  have ha_eq : d.observed f m.sender (m.host r) u q = a := Option.some.inj ha
  rw [← ha_eq]
  have hrel_ge : t₀ ≤ d.released m.sender (m.host r) u := by
    have h1 := hd.hostBacklog_nonneg m.sender u
    have h2 := hd.linkBacklog_nonneg m.sender (m.host r) (d.leaves m.sender u)
    unfold Draw.released Draw.leaves at h2 ⊢
    linarith
  have hrx : 0 ≤ d.rxJitter (m.host r) (d.arrivesAtRx f m.sender (m.host r) u q) :=
    hd.rxJitter_nonneg (m.host r) _
  have harr_le : d.arrivesAtRx f m.sender (m.host r) u q ≤ d.reaches f m.sender (m.host r) u q := by
    unfold Draw.reaches; linarith
  have hobs := harr_le.trans (hd.reaches_le_observed m.sender (m.host r) u q)
  have hsb : 0 ≤ f.stormCoupling m.sender (m.host r)
      * backlog (d.mediumStorm m.sender) (d.leaves m.sender u) :=
    mul_nonneg (f.stormCoupling_nonneg _ _) (backlog_nonneg _ _)
  have hchb : 0 ≤ f.channelCoupling m.sender (m.host r)
      * backlog d.channelStorm (d.channelTime f m.sender u) :=
    mul_nonneg (f.channelCoupling_nonneg _ _) (backlog_nonneg _ _)
  have hjScale : (1 : ℝ) ≤ 1 + (if 0 < backlog (d.mediumStorm m.sender) (d.leaves m.sender u)
        then f.stormJitterFactor m.sender (m.host r) else 0)
      + (if 0 < backlog d.channelStorm (d.channelTime f m.sender u)
        then f.channelJitterFactor m.sender (m.host r) else 0) := by
    have hsf : 0 ≤ if 0 < backlog (d.mediumStorm m.sender) (d.leaves m.sender u)
        then f.stormJitterFactor m.sender (m.host r) else 0 := by
      split_ifs
      · exact f.stormJitterFactor_nonneg m.sender (m.host r)
      · exact le_rfl
    have hcf : 0 ≤ if 0 < backlog d.channelStorm (d.channelTime f m.sender u)
        then f.channelJitterFactor m.sender (m.host r) else 0 := by
      split_ifs
      · exact f.channelJitterFactor_nonneg m.sender (m.host r)
      · exact le_rfl
    linarith
  have htx : 0 ≤ d.txJitter m.sender (d.leaves m.sender u) := hd.txJitter_nonneg m.sender _
  have hpkt := hd.pktJitter_nonneg m.sender (m.host r) q
  unfold Draw.arrivesAtRx Draw.jitter redrawn at hobs
  dsimp only at hobs
  by_cases hlt : d.released m.sender (m.host r) u ≤ t_end
  · have hjc_mono := hs.jitterCount_monotone m.sender (m.host r)
    have hjc_eq : d.jitterCount m.sender (m.host r) (d.released m.sender (m.host r) u)
        = d.jitterCount m.sender (m.host r) t₀ :=
      le_antisymm ((hjc_mono hlt).trans_eq hconst) (hjc_mono hrel_ge)
    rw [hjc_eq] at hobs
    have hjit0 := hd.jitter_nonneg m.sender (m.host r) ⌊d.jitterCount m.sender (m.host r) t₀⌋
    have hmul : d.jitterLevel m.sender (m.host r) ⌊d.jitterCount m.sender (m.host r) t₀⌋
        ≤ (1 + (if 0 < backlog (d.mediumStorm m.sender) (d.leaves m.sender u)
              then f.stormJitterFactor m.sender (m.host r) else 0)
            + (if 0 < backlog d.channelStorm (d.channelTime f m.sender u)
              then f.channelJitterFactor m.sender (m.host r) else 0))
          * d.jitterLevel m.sender (m.host r) ⌊d.jitterCount m.sender (m.host r) t₀⌋ :=
      le_mul_of_one_le_left hjit0 hjScale
    have hmin : min (t₀ + d.jitterLevel m.sender (m.host r)
          ⌊d.jitterCount m.sender (m.host r) t₀⌋) t_end
        ≤ t₀ + d.jitterLevel m.sender (m.host r) ⌊d.jitterCount m.sender (m.host r) t₀⌋ :=
      min_le_left _ _
    linarith
  · have hgt : t_end ≤ d.released m.sender (m.host r) u := (not_le.mp hlt).le
    have hjit := hd.jitter_nonneg m.sender (m.host r)
      ⌊d.jitterCount m.sender (m.host r) (d.released m.sender (m.host r) u)⌋
    have hmul : 0 ≤ (1 + (if 0 < backlog (d.mediumStorm m.sender) (d.leaves m.sender u)
            then f.stormJitterFactor m.sender (m.host r) else 0)
          + (if 0 < backlog d.channelStorm (d.channelTime f m.sender u)
            then f.channelJitterFactor m.sender (m.host r) else 0))
        * d.jitterLevel m.sender (m.host r)
            ⌊d.jitterCount m.sender (m.host r) (d.released m.sender (m.host r) u)⌋ :=
      mul_nonneg (zero_le_one.trans hjScale) hjit
    have hmin : min (t₀ + d.jitterLevel m.sender (m.host r)
          ⌊d.jitterCount m.sender (m.host r) t₀⌋) t_end
        ≤ t_end := min_le_right _ _
    linarith

/-! ## Weighted stall window cost and exact algebraic cancellation -/

/-- Weighted missed-sample + discontinuity cost inside the window
`[kStart - 1, K]` when `nonempty` holds, and `0` otherwise. -/
def cellWindowCost (wM wD : ℝ) (plays : ℕ → Option ℝ) (kStart K : ℕ) (nonempty : Prop)
    [Decidable nonempty] : ℝ≥0∞ :=
  if nonempty then
    ENNReal.ofReal wM * (∑ k ∈ Finset.Ico kStart (K + 1), (missedAt plays k : ℝ≥0∞))
      + ENNReal.ofReal wD * (∑ k ∈ Finset.Ico (kStart - 1) K, (discontinuityAt plays k : ℝ≥0∞))
  else 0

/-- **Exact algebraic cancellation lemma:** for any quiet stretch `[t₀, e]` with
`t₀ = θ + ℓ`, causal cutoff `T_cut ≤ θ + δ_r`, truncated end
`e_trunc = θ + δ_r + L_avail - 2 * exp κ / m.rate ≤ e`, and active playback
`plays (kStart - 1) = some x₀`, the disturbance stall penalty `eventStall` is
bounded above by `cellWindowCost`. -/
theorem eventStall_le_cellWindowCost [DecidableEq H] {m : Told H R} {f : Member m}
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    {d : Draw H R} (hd : d.Regular f) {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+)
    (hframes : σ.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender)
    {r : Fin R} (hr : m.host r ≠ m.sender) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hstep : σ.WithinStep (drawWorld m f hex d hd) lookahead u)
    {wM wD : ℝ} (hwM : 0 ≤ wM) (hwD : 0 ≤ wD)
    {θ ℓ T_cut e L_avail off : Time} (hℓ : 0 ≤ ℓ)
    (hT_le : T_cut ≤ θ + d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r))
    (hcap0 : d.captureAt f (m.devBlockSize none - 1) < θ + ℓ)
    (hout0 : d.outAt f r 0 < T_cut)
    (hquiet : ∀ u q a, θ + ℓ ≤ u →
      (drawWorld m f hex d hd).network.deliver m.sender (m.host r) u q = some a → e ≤ a)
    (he_le : θ + d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r)
        + L_avail - 2 * Real.exp m.clockTolerance / m.rate ≤ e)
    (hoff : Real.exp m.clockTolerance * ℓ
        + (Real.exp m.clockTolerance - (1 - u) * Real.exp (-m.clockTolerance))
          * (θ + d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r) - T_cut) ≤ off)
    {x₀ : ℝ}
    (hprev : σ.plays (drawWorld m f hex d hd) lookahead r
        (outSampleFromM m f d r T_cut - 1) = some x₀) :
    let e_trunc := θ + d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r)
        + L_avail - 2 * Real.exp m.clockTolerance / m.rate
    let kStart := outSampleFromM m f d r T_cut
    let K := outSampleAfterM m f d r e_trunc - 1
    let nonempty := d.outAt f r kStart ≤ e_trunc
    eventStall m wM wD u (bufAtM m f d r (kStart - 1) x₀) off L_avail
      ≤ @cellWindowCost wM wD (σ.plays (drawWorld m f hex d hd) lookahead r) kStart K nonempty
          (Classical.propDecidable _) := by
  classical
  dsimp only
  set δ_r := d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r)
  set κ := m.clockTolerance
  set s := 1 - u
  set e_trunc := θ + δ_r + L_avail - 2 * Real.exp κ / m.rate
  set kStart := outSampleFromM m f d r T_cut
  set K := outSampleAfterM m f d r e_trunc - 1
  set B₀ := bufAtM m f d r (kStart - 1) x₀
  have hs0 : 0 < s := sub_pos.mpr hu1
  have hs1 : s ≤ 1 := by linarith
  have hk_bnds := outSampleFromM_bounds hd r hout0
  have hk1 : 1 ≤ kStart := hk_bnds.1
  have hk_prev_lb : T_cut - Real.exp κ / m.rate ≤ d.outAt f r (kStart - 1) := hk_bnds.2.2.1
  have hk_ub : d.outAt f r kStart < T_cut + Real.exp κ / m.rate := hk_bnds.2.2.2
  -- If `e_trunc < d.outAt f r kStart`, then `eventExcess ≤ 0`, so `eventStall = 0`.
  by_cases hne : d.outAt f r kStart ≤ e_trunc
  · -- Active nonempty window!
    have hK_bnds := outSampleAfterM_bounds hd r hne
    have hKge : kStart ≤ K := hK_bnds.1
    have hKle : d.outAt f r K ≤ e_trunc := hK_bnds.2.1
    have hKrate : m.rate * Real.exp (-κ) * (e_trunc - d.outAt f r kStart)
        ≤ (K : ℝ) + 1 - (kStart : ℝ) := hK_bnds.2.2.2
    -- Capture block `c` handed at or after `θ + ℓ`.
    set c := capBlockFrom m f d (θ + ℓ)
    have hc_handed : θ + ℓ ≤ (drawWorld m f hex d hd).source.handed c :=
      le_handed_capBlockFrom hex hd (θ + ℓ)
    have hc_lt : d.captureAt f (c * m.devBlockSize none) < θ + ℓ + Real.exp κ / m.rate :=
      (captureAt_capBlockFrom_lt hd hcap0).2
    -- Position bound `P := c * m.devBlockSize none - lookahead` for all `k ≤ K`.
    set P : ℝ := ((c * m.devBlockSize none : ℕ) : ℝ) - ((lookahead : ℕ) : ℝ)
    have hP : ∀ k, k ≤ K → ∀ x, σ.plays (drawWorld m f hex d hd) lookahead r k = some x → x ≤ P := by
      intro k hkK x hpx
      have hout_k : d.outAt f r k ≤ e := by
        have hmono : d.outAt f r k ≤ d.outAt f r K :=
          (hd.deviceTime_strict (some (m.device r)) _).monotone
            (div_le_div_of_nonneg_right (by exact_mod_cast hkK) m.rate_pos.le)
        exact (hmono.trans hKle).trans he_le
      exact le_P_of_out_le_quiet hex hd σ lookahead hframes hr hquiet hc_handed hout_k hpx
    have hnn : ∀ k x, σ.plays (drawWorld m f hex d hd) lookahead r k = some x → 0 ≤ x := by
      intro k x hpx
      exact (σ.earliest_lt_asked_of_plays (drawWorld m f hex d hd) lookahead
        (E := fun _ T => T) (fun _ u _ a ha T hT => hT.trans ((drawWorld m f hex d hd).network.after _ _ _ _ _ ha).le)
        (fun _ _ => le_rfl) hframes hr hpx).1
    have hx₀_nn : 0 ≤ x₀ := hnn (kStart - 1) x₀ hprev
    have hx₀_le_P : x₀ ≤ P := hP (kStart - 1) (by omega) x₀ hprev
    have hlast : lastPlayed (σ.plays (drawWorld m f hex d hd) lookahead r) kStart = some x₀ := by
      have hk : kStart = (kStart - 1) + 1 := by omega
      conv_lhs => rw [hk]
      exact lastPlayed_succ_some hprev
    have hget : (lastPlayed (σ.plays (drawWorld m f hex d hd) lookahead r) kStart).getD 0 = x₀ := by
      simp [hlast]
    have hslow : ∀ k x y, σ.plays (drawWorld m f hex d hd) lookahead r k = some x →
        σ.plays (drawWorld m f hex d hd) lookahead r (k + 1) = some y → x < y → y < x + 2 →
          x + s ≤ y := fun k x y hx hy h1 h2 => by
      have h := hstep r k x y hx hy h1 h2
      linarith [abs_le.mp h]
    -- Apply `weighted_stall_ge_of_le`!
    set wM_nn : ℝ≥0 := Real.toNNReal wM
    set wD_nn : ℝ≥0 := Real.toNNReal wD
    have hwM_eq : (wM_nn : ℝ) = wM := Real.coe_toNNReal wM hwM
    have hwD_eq : (wD_nn : ℝ) = wD := Real.coe_toNNReal wD hwD
    have hstall := (weighted_stall_ge_of_le hs0 hs1 hnn hslow hKge (by rwa [hget])
      (fun k _ hkK x hpx => hP k hkK x hpx) wM_nn wD_nn).2 hk1 (by simp [hprev])
    rw [hget, hwM_eq, hwD_eq] at hstall
    -- Upper bound `P - x₀` using `B₀ = bufAtM m f d r (kStart - 1) x₀`.
    have hroom_ub : P - x₀ ≤ m.rate * Real.exp κ * (B₀ + ℓ + (θ + δ_r - T_cut))
        + 2 * Real.exp (2 * κ) := by
      have hfl_le : (⌊x₀⌋₊ : ℝ) ≤ x₀ := Nat.floor_le hx₀_nn
      have hfl_le_cB : ⌊x₀⌋₊ ≤ c * m.devBlockSize none := by
        have h1 : (⌊x₀⌋₊ : ℝ) ≤ ((c * m.devBlockSize none : ℕ) : ℝ) := by
          have : (0 : ℝ) ≤ ((lookahead : ℕ) : ℝ) := Nat.cast_nonneg _
          linarith
        exact_mod_cast h1
      have hcap_lb := (hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
        (a := (⌊x₀⌋₊ : ℝ) / m.rate) (b := ((c * m.devBlockSize none : ℕ) : ℝ) / m.rate)
        (div_le_div_of_nonneg_right (by exact_mod_cast hfl_le_cB) m.rate_pos.le)).1
      change Real.exp (-κ) * (((c * m.devBlockSize none : ℕ) : ℝ) / m.rate - (⌊x₀⌋₊ : ℝ) / m.rate)
        ≤ d.captureAt f (c * m.devBlockSize none) - d.captureAt f ⌊x₀⌋₊ at hcap_lb
      have hdiff_le : ((c * m.devBlockSize none : ℕ) : ℝ) - (⌊x₀⌋₊ : ℝ)
          ≤ m.rate * Real.exp κ * (d.captureAt f (c * m.devBlockSize none) - d.captureAt f ⌊x₀⌋₊) := by
        have hpos : 0 < m.rate * Real.exp κ := mul_pos m.rate_pos (Real.exp_pos _)
        have h1 := mul_le_mul_of_nonneg_left hcap_lb hpos.le
        have hsimp : m.rate * Real.exp κ
              * (Real.exp (-κ) * (((c * m.devBlockSize none : ℕ) : ℝ) / m.rate - (⌊x₀⌋₊ : ℝ) / m.rate))
            = ((c * m.devBlockSize none : ℕ) : ℝ) - (⌊x₀⌋₊ : ℝ) := by
          have hexp : Real.exp κ * Real.exp (-κ) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          have hrew : m.rate * Real.exp κ
                * (Real.exp (-κ) * (((c * m.devBlockSize none : ℕ) : ℝ) / m.rate - (⌊x₀⌋₊ : ℝ) / m.rate))
              = (Real.exp κ * Real.exp (-κ)) * (m.rate * (((c * m.devBlockSize none : ℕ) : ℝ) / m.rate - (⌊x₀⌋₊ : ℝ) / m.rate)) := by
            ring
          rw [hrew, hexp, one_mul]
          field_simp [m.rate_pos.ne']
        linarith
      have hB₀_ge : d.outAt f r (kStart - 1) - d.captureAt f ⌊x₀⌋₊ - δ_r ≤ B₀ := by
        unfold B₀ bufAtM
        rw [Draw.outAtM_eq hd, Draw.captureAtM_eq hd]
        exact le_max_left _ _
      have hcap_diff_ub : d.captureAt f (c * m.devBlockSize none) - d.captureAt f ⌊x₀⌋₊
          ≤ B₀ + ℓ + (θ + δ_r - T_cut) + 2 * Real.exp κ / m.rate := by
        have h2r : 2 * Real.exp κ / m.rate = Real.exp κ / m.rate + Real.exp κ / m.rate := by ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left hcap_diff_ub (mul_nonneg m.rate_pos.le (Real.exp_pos κ).le)
      have h2exp : m.rate * Real.exp κ * (2 * Real.exp κ / m.rate) = 2 * Real.exp (2 * κ) := by
        have hrew : Real.exp (2 * κ) = Real.exp κ * Real.exp κ := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hrew]
        field_simp [m.rate_pos.ne']
      have hP_le : P - x₀ ≤ ((c * m.devBlockSize none : ℕ) : ℝ) - (⌊x₀⌋₊ : ℝ) := by
        have : (0 : ℝ) ≤ ((lookahead : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      have hexpand : m.rate * Real.exp κ * (B₀ + ℓ + (θ + δ_r - T_cut) + 2 * Real.exp κ / m.rate)
          = m.rate * Real.exp κ * (B₀ + ℓ + (θ + δ_r - T_cut))
            + m.rate * Real.exp κ * (2 * Real.exp κ / m.rate) := by ring
      rw [hexpand, h2exp] at hmul
      linarith
    -- Lower bound `s * (K + 1 - kStart)`.
    have hK_lb : m.rate * s * Real.exp (-κ) * (L_avail + (θ + δ_r - T_cut)) - 3 * s
        ≤ s * ((K : ℝ) + 1 - (kStart : ℝ)) := by
      have he_sub : L_avail + (θ + δ_r - T_cut) - 3 * Real.exp κ / m.rate
          ≤ e_trunc - d.outAt f r kStart := by
        have h3r : 3 * Real.exp κ / m.rate = 2 * Real.exp κ / m.rate + Real.exp κ / m.rate := by ring
        simp only [e_trunc]; linarith
      have h1 : m.rate * Real.exp (-κ) * (L_avail + (θ + δ_r - T_cut) - 3 * Real.exp κ / m.rate)
          ≤ (K : ℝ) + 1 - (kStart : ℝ) :=
        (mul_le_mul_of_nonneg_left he_sub (mul_nonneg m.rate_pos.le (Real.exp_pos _).le)).trans hKrate
      have h3cancel : m.rate * Real.exp (-κ) * (3 * Real.exp κ / m.rate) = 3 := by
        have hrew : m.rate * Real.exp (-κ) * (3 * Real.exp κ / m.rate)
            = 3 * (m.rate / m.rate) * (Real.exp (-κ) * Real.exp κ) := by ring
        rw [hrew, div_self m.rate_pos.ne', ← Real.exp_add, neg_add_cancel, Real.exp_zero]
        ring
      have h2 := mul_le_mul_of_nonneg_left h1 hs0.le
      have hexp1 : s * (m.rate * Real.exp (-κ) * (L_avail + (θ + δ_r - T_cut) - 3 * Real.exp κ / m.rate))
          = m.rate * s * Real.exp (-κ) * (L_avail + (θ + δ_r - T_cut))
            - s * (m.rate * Real.exp (-κ) * (3 * Real.exp κ / m.rate)) := by ring
      rw [hexp1, h3cancel] at h2
      linarith
    -- Exact algebraic cancellation combining `hK_lb` and `hroom_ub`!
    have hexcess_le : eventExcess m u B₀ off L_avail
        ≤ s * ((K : ℝ) + 1 - (kStart : ℝ)) - (P - x₀) := by
      unfold eventExcess
      have hoff_mul : m.rate * (Real.exp κ * ℓ
            + (Real.exp κ - s * Real.exp (-κ)) * (θ + δ_r - T_cut))
          ≤ m.rate * off := mul_le_mul_of_nonneg_left hoff m.rate_pos.le
      linarith
    -- Finish by `stallSampleCost_mono` + `hstall`!
    unfold eventStall cellWindowCost
    rw [ite_eq_left hne]
    by_cases hex_pos : 0 < eventExcess m u B₀ off L_avail
    · have hΔ_pos : 0 < s * ((K : ℝ) + 1 - (kStart : ℝ)) - (P - x₀) := lt_of_lt_of_le hex_pos hexcess_le
      have hcost_real := hstall hΔ_pos
      have hsc_le : stallSampleCost wM wD u (eventExcess m u B₀ off L_avail)
          ≤ stallSampleCost wM wD u (s * ((K : ℝ) + 1 - (kStart : ℝ)) - (P - x₀)) :=
        stallSampleCost_mono hwM hwD hu1 hexcess_le
      have hsc_eq : stallSampleCost wM wD u (s * ((K : ℝ) + 1 - (kStart : ℝ)) - (P - x₀))
          = wD + min wM (wD / s) * max (s * ((K : ℝ) + 1 - (kStart : ℝ)) - (P - x₀) - 2 * s) 0 := by
        unfold stallSampleCost; exact ite_eq_left hΔ_pos
      have htot_le : stallSampleCost wM wD u (eventExcess m u B₀ off L_avail)
          ≤ wM * (∑ k ∈ Finset.Ico kStart (K + 1), (missedAt (σ.plays (drawWorld m f hex d hd) lookahead r) k : ℝ))
            + wD * (∑ k ∈ Finset.Ico (kStart - 1) K,
                (discontinuityAt (σ.plays (drawWorld m f hex d hd) lookahead r) k : ℝ)) := by
        linarith
      refine (ENNReal.ofReal_le_ofReal htot_le).trans_eq ?_
      have hMnn : 0 ≤ ∑ k ∈ Finset.Ico kStart (K + 1),
          (missedAt (σ.plays (drawWorld m f hex d hd) lookahead r) k : ℝ) :=
        Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      have hDnn : 0 ≤ ∑ k ∈ Finset.Ico (kStart - 1) K,
          (discontinuityAt (σ.plays (drawWorld m f hex d hd) lookahead r) k : ℝ) :=
        Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      rw [ENNReal.ofReal_add (mul_nonneg hwM hMnn) (mul_nonneg hwD hDnn),
        ENNReal.ofReal_mul hwM, ENNReal.ofReal_mul hwD,
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _)]
      congr 2 <;> exact Finset.sum_congr rfl fun _ _ => ENNReal.ofReal_natCast _
    · rw [stallSampleCost_of_nonpos wM wD u (not_lt.mp hex_pos), ENNReal.ofReal_zero]
      exact zero_le
  · -- Empty window (`e_trunc < d.outAt f r kStart`): `eventExcess ≤ 0`, so `eventStall = 0`.
    have he_lt : e_trunc < T_cut + Real.exp κ / m.rate := lt_trans (not_le.mp hne) hk_ub
    have hL_lt : L_avail + (θ + δ_r - T_cut) < 3 * Real.exp κ / m.rate := by
      have h3r : 3 * Real.exp κ / m.rate = 2 * Real.exp κ / m.rate + Real.exp κ / m.rate := by ring
      simp only [e_trunc] at he_lt; linarith
    have hB0 : 0 ≤ B₀ := bufAtM_nonneg m f d r (kStart - 1) x₀
    have h3cancel : m.rate * (s * Real.exp (-κ) * (3 * Real.exp κ / m.rate)) = 3 * s := by
      have hrew : m.rate * (s * Real.exp (-κ) * (3 * Real.exp κ / m.rate))
          = 3 * s * (m.rate / m.rate) * (Real.exp (-κ) * Real.exp κ) := by ring
      rw [hrew, div_self m.rate_pos.ne', ← Real.exp_add, neg_add_cancel, Real.exp_zero]
      ring
    have hex_nonpos : eventExcess m u B₀ off L_avail ≤ 0 := by
      unfold eventExcess
      have h1 : s * Real.exp (-κ) * (L_avail + (θ + δ_r - T_cut))
          ≤ s * Real.exp (-κ) * (3 * Real.exp κ / m.rate) :=
        mul_le_mul_of_nonneg_left hL_lt.le (mul_nonneg hs0.le (Real.exp_pos _).le)
      have h2 : m.rate * (s * Real.exp (-κ) * (L_avail + (θ + δ_r - T_cut))) ≤ 3 * s :=
        (mul_le_mul_of_nonneg_left h1 m.rate_pos.le).trans_eq h3cancel
      have h3 : 0 ≤ Real.exp κ * B₀ := mul_nonneg (Real.exp_pos _).le hB0
      have h4 : 0 ≤ Real.exp κ * ℓ := mul_nonneg (Real.exp_pos _).le hℓ
      have h5 : 0 ≤ Real.exp κ * (θ + δ_r - T_cut) := mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hT_le)
      have h6 : s * Real.exp (-κ) * L_avail - Real.exp κ * B₀ - off
          ≤ s * Real.exp (-κ) * (L_avail + (θ + δ_r - T_cut)) := by linarith
      have h7 : m.rate * (s * Real.exp (-κ) * L_avail - Real.exp κ * B₀ - off) ≤ 3 * s :=
        (mul_le_mul_of_nonneg_left h6 m.rate_pos.le).trans h2
      have h8 : 0 < 2 * Real.exp (2 * κ) := by positivity
      linarith
    unfold eventStall
    rw [stallSampleCost_of_nonpos wM wD u hex_nonpos, ENNReal.ofReal_zero]
    exact zero_le

/-! ## First future jump offset and four-type mutually exclusive firing windows -/

/-- The least offset `k ∈ [1, M)` satisfying `P k`, or `M` if none does. -/
def firstJumpOffset (M : ℕ) (P : ℕ → Prop) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, k ∈ Finset.Ico 1 M ∧ P k then Nat.find h else M

theorem firstJumpOffset_ge_one {M : ℕ} (hM : 1 ≤ M) (P : ℕ → Prop) :
    1 ≤ firstJumpOffset M P := by
  classical
  unfold firstJumpOffset
  split_ifs with h
  · exact (Finset.mem_Ico.mp (Nat.find_spec h).1).1
  · exact hM

theorem firstJumpOffset_le (M : ℕ) (P : ℕ → Prop) : firstJumpOffset M P ≤ M := by
  classical
  unfold firstJumpOffset
  split_ifs with h
  · exact (Finset.mem_Ico.mp (Nat.find_spec h).1).2.le
  · exact le_rfl

theorem firstJumpOffset_le_of {M : ℕ} {P : ℕ → Prop} {k : ℕ} (hk1 : 1 ≤ k) (hp : P k) :
    firstJumpOffset M P ≤ k := by
  classical
  by_cases hkM : k < M
  · have hex : ∃ m : ℕ, m ∈ Finset.Ico 1 M ∧ P m := ⟨k, Finset.mem_Ico.mpr ⟨hk1, hkM⟩, hp⟩
    unfold firstJumpOffset
    rw [dite_eq_left hex]
    exact Nat.find_min' hex ⟨Finset.mem_Ico.mpr ⟨hk1, hkM⟩, hp⟩
  · exact (firstJumpOffset_le M P).trans (not_lt.mp hkM)

theorem not_of_lt_firstJumpOffset {M : ℕ} {P : ℕ → Prop} {k : ℕ}
    (hk1 : 1 ≤ k) (hlt : k < firstJumpOffset M P) : ¬ P k := by
  intro hp
  have := firstJumpOffset_le_of (M := M) hk1 hp
  omega

theorem measurable_firstJumpOffset {α : Type*} [MeasurableSpace α] (M : ℕ)
    {P : ℕ → α → Prop} (hP : ∀ k, MeasurableSet {a | P k a}) :
    Measurable fun a : α => firstJumpOffset M (fun k => P k a) := by
  classical
  refine measurable_to_countable' fun n => ?_
  have hpre : (fun a : α => firstJumpOffset M (fun k => P k a)) ⁻¹' {n}
      = if n = M then ⋂ k ∈ Finset.Ico 1 M, {a | P k a}ᶜ
        else if 1 ≤ n ∧ n < M then
          {a | P n a} ∩ ⋂ k ∈ Finset.Ico 1 n, {a | P k a}ᶜ
        else ∅ := by
    ext a
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    by_cases hnM : n = M
    · rw [ite_eq_left hnM]
      simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq]
      constructor
      · intro h k hk hpk
        have hle := firstJumpOffset_le_of (M := M) (P := fun k => P k a) (Finset.mem_Ico.mp hk).1 hpk
        have hlt := (Finset.mem_Ico.mp hk).2
        omega
      · intro hall
        rw [hnM]
        unfold firstJumpOffset
        refine dite_eq_right ?_
        rintro ⟨k, hk, hpk⟩
        exact hall k hk hpk
    · rw [ite_eq_right hnM]
      by_cases hmem : 1 ≤ n ∧ n < M
      · rw [ite_eq_left hmem]
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff,
          Finset.mem_Ico]
        constructor
        · intro h
          have hex : ∃ k : ℕ, k ∈ Finset.Ico 1 M ∧ P k a := by
            by_contra hno
            have : firstJumpOffset M (fun k => P k a) = M := by
              unfold firstJumpOffset; exact dite_eq_right hno
            omega
          have heq : Nat.find hex = n := by
            unfold firstJumpOffset at h; rwa [dite_eq_left hex] at h
          have hsp := Nat.find_spec hex
          rw [heq] at hsp
          refine ⟨hsp.2, fun k ⟨hk1, hkn⟩ hpk => ?_⟩
          have := firstJumpOffset_le_of (M := M) (P := fun k => P k a) hk1 hpk
          omega
        · rintro ⟨hpn, hnone⟩
          have hex : ∃ k : ℕ, k ∈ Finset.Ico 1 M ∧ P k a := ⟨n, Finset.mem_Ico.mpr hmem, hpn⟩
          unfold firstJumpOffset
          rw [dite_eq_left hex]
          refine (Nat.find_eq_iff hex).mpr ⟨⟨Finset.mem_Ico.mpr hmem, hpn⟩, fun k hkn ⟨hk, hpk⟩ => ?_⟩
          exact hnone k ⟨(Finset.mem_Ico.mp hk).1, hkn⟩ hpk
      · rw [ite_eq_right hmem]
        simp only [Set.mem_empty_iff_false, iff_false]
        intro h
        by_cases hM1 : 1 ≤ M
        · have h1 := firstJumpOffset_ge_one hM1 (fun k => P k a)
          have h2 := firstJumpOffset_le M (fun k => P k a)
          omega
        · have hM0 : M = 0 := by omega
          subst hM0
          unfold firstJumpOffset at h
          have hno : ¬ ∃ k : ℕ, k ∈ Finset.Ico 1 0 ∧ P k a := by simp
          rw [dite_eq_right hno] at h
          exact hnM h.symm
  rw [hpre]
  split_ifs
  · exact MeasurableSet.biInter (Set.to_countable _) fun k _ => (hP k).compl
  · exact (hP n).inter (MeasurableSet.biInter (Set.to_countable _) fun k _ => (hP k).compl)
  · exact MeasurableSet.empty

/-- First future slow jump (`linkPaused`, `outage`, or `hostPaused m.sender`)
in cells `j + 1, ..., j + M - 1`, or `M`. -/
def firstSlowJumpAfter (m : Told H R) (ℓ : ℝ) (M : ℕ) (r : Fin R) (d : Draw H R) (j : ℕ) : ℕ :=
  firstJumpOffset M fun k =>
    0 < cellInc ℓ (d.linkPaused m.sender (m.host r)) (j + k)
      ∨ 0 < cellInc ℓ (d.outage m.sender (m.host r)) (j + k)
      ∨ 0 < cellInc ℓ (d.hostPaused m.sender) (j + k)

/-- First future link-slow jump (`linkPaused` or `outage`) in cells
`j + 1, ..., j + M - 1`, or `M`. -/
def firstLinkSlowJumpAfter (m : Told H R) (ℓ : ℝ) (M : ℕ) (r : Fin R) (d : Draw H R) (j : ℕ) : ℕ :=
  firstJumpOffset M fun k =>
    0 < cellInc ℓ (d.linkPaused m.sender (m.host r)) (j + k)
      ∨ 0 < cellInc ℓ (d.outage m.sender (m.host r)) (j + k)

/-- First future link jump (`linkPaused`, `outage`, or `jitterCount`) in cells
`j + 1, ..., j + M - 1`, or `M`. -/
def firstLinkAllJumpAfter (m : Told H R) (ℓ : ℝ) (M : ℕ) (r : Fin R) (d : Draw H R) (j : ℕ) : ℕ :=
  firstJumpOffset M fun k =>
    0 < cellInc ℓ (d.linkPaused m.sender (m.host r)) (j + k)
      ∨ 0 < cellInc ℓ (d.outage m.sender (m.host r)) (j + k)
      ∨ 0 < cellInc ℓ (d.jitterCount m.sender (m.host r)) (j + k)

/-- First future sender-host pause jump after `j * ℓ + f.roundTrip s h` in
`ℓ`-spaced intervals `k ∈ [1, M)`, or `M` (always `M` when `hostPauseRate = 0`). -/
def firstHostJumpAfterRtt (m : Told H R) (f : Member m) (ℓ : ℝ) (M : ℕ) (r : Fin R)
    (d : Draw H R) (j : ℕ) : ℕ :=
  if f.hostPauseRate m.sender = 0 then M
  else
    let t₀ := (j : ℝ) * ℓ + f.roundTrip m.sender (m.host r)
    firstJumpOffset M fun k =>
      0 < d.hostPaused m.sender (t₀ + (k : ℝ) * ℓ)
        - d.hostPaused m.sender (t₀ + ((k - 1 : ℕ) : ℝ) * ℓ)

/-- The four mutually exclusive disturbance event kinds at a grid cell. -/
inductive FireKind where
  | hostPause
  | linkPause
  | outage
  | jitter
  deriving DecidableEq

/-- Mutually exclusive firing classification of cell `j` for remote speaker `r`. -/
def fireKindOf (m : Told H R) (f : Member m) (ℓ : ℝ) (r : Fin R) (d : Draw H R) (j : ℕ) :
    Option FireKind := by
  classical
  let s := m.sender
  let h := m.host r
  let θ := (j : ℝ) * ℓ
  let dP := cellInc ℓ (d.linkPaused s h) j
  let dO := cellInc ℓ (d.outage s h) j
  let dH := cellInc ℓ (d.hostPaused s) j
  let dJ := cellInc ℓ (d.jitterCount s h) j
  exact
    if 0 < f.hostPauseRate s ∧ dP = 0 ∧ dO = 0 ∧ 0 < dH then some .hostPause
    else if d ∈ hostClearSet m f r θ ∧ 0 < dP ∧ dO = 0 then some .linkPause
    else if d ∈ hostClearSet m f r θ ∧ dP = 0 ∧ 0 < dO then some .outage
    else if d ∈ hostClearSet m f r θ ∧ d ∈ linkIdleSet m r θ ∧ dP = 0 ∧ dO = 0 ∧ dJ = 1 then
      some .jitter
    else none

/-- Causal cutoff time for cell `j` according to its firing kind. -/
def fireCutTime (m : Told H R) (f : Member m) (ℓ : ℝ) (r : Fin R) (d : Draw H R) (j : ℕ) : Time :=
  let θ := (j : ℝ) * ℓ
  let δ := d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r)
  match fireKindOf m f ℓ r d j with
  | some .hostPause => θ
  | _ => θ + δ

/-- Available truncated quiet duration `L_avail` for cell `j`. -/
def fireAvailLen (m : Told H R) (f : Member m) (ℓ : ℝ) (M : ℕ) (r : Fin R)
    (d : Draw H R) (j : ℕ) : ℝ :=
  let s := m.sender
  let h := m.host r
  let sep := if f.hostPauseRate s = 0 then 0 else f.roundTrip s h
  match fireKindOf m f ℓ r d j with
  | some .hostPause =>
      let mS := firstSlowJumpAfter m ℓ M r d j
      min (cellInc ℓ (d.hostPaused s) j) (((mS - 1 : ℕ) : ℝ) * ℓ - sep)
  | some .linkPause =>
      let mEff := min (firstLinkSlowJumpAfter m ℓ M r d j) (firstHostJumpAfterRtt m f ℓ M r d j)
      min (cellInc ℓ (d.linkPaused s h) j) (((mEff - 1 : ℕ) : ℝ) * ℓ - ℓ)
  | some .outage =>
      let mEff := min (firstLinkSlowJumpAfter m ℓ M r d j) (firstHostJumpAfterRtt m f ℓ M r d j)
      min (cellInc ℓ (d.outage s h) j) (((mEff - 1 : ℕ) : ℝ) * ℓ - ℓ)
  | some .jitter =>
      let mEff := min (firstLinkAllJumpAfter m ℓ M r d j) (firstHostJumpAfterRtt m f ℓ M r d j)
      let J := d.jitterLevel s h ⌊d.jitterCount s h (((j + 1 : ℕ) : ℝ) * ℓ)⌋
      min J (((mEff - 1 : ℕ) : ℝ) * ℓ - ℓ)
  | none => 0

/-- Truncated quiet-window end time for cell `j`. -/
def fireEndTime (m : Told H R) (f : Member m) (ℓ : ℝ) (M : ℕ) (r : Fin R)
    (d : Draw H R) (j : ℕ) : Time :=
  (j : ℝ) * ℓ + d.split m.sender (m.host r) * f.roundTrip m.sender (m.host r)
    + fireAvailLen m f ℓ M r d j - 2 * Real.exp m.clockTolerance / m.rate

/-- Start output sample index of cell `j`'s window. -/
def fireStartSample (m : Told H R) (f : Member m) (ℓ : ℝ) (r : Fin R) (d : Draw H R) (j : ℕ) : ℕ :=
  outSampleFromM m f d r (fireCutTime m f ℓ r d j)

/-- End output sample index of cell `j`'s window. -/
def fireEndSample (m : Told H R) (f : Member m) (ℓ : ℝ) (M : ℕ) (r : Fin R)
    (d : Draw H R) (j : ℕ) : ℕ :=
  outSampleAfterM m f d r (fireEndTime m f ℓ M r d j) - 1

/-- Whether cell `j` has an active nonempty stall window. -/
def fireNonempty (m : Told H R) (f : Member m) (ℓ : ℝ) (M : ℕ) (r : Fin R)
    (d : Draw H R) (j : ℕ) : Prop :=
  (fireKindOf m f ℓ r d j).isSome
    ∧ 1 ≤ fireStartSample m f ℓ r d j
    ∧ d.outAtM f r (fireStartSample m f ℓ r d j) ≤ fireEndTime m f ℓ M r d j

/-- Helper: `backlog X t₂ = 0` bounds any earlier cell increment `cellInc ℓ X j₁`. -/
private theorem cellInc_le_of_backlogM_zero {X : Time → ℝ} (hmono : Monotone X)
    (hrc : ∀ t, ContinuousWithinAt X (Set.Ici t) t) (htame : Tame X)
    {ℓ : ℝ} (hℓ : 0 < ℓ) {j₁ j₂ : ℕ} (hjt : j₁ < j₂)
    (hbk : backlogM X ((j₂ : ℝ) * ℓ) = 0) :
    (j₁ : ℝ) * ℓ + cellInc ℓ X j₁ ≤ (j₂ : ℝ) * ℓ := by
  have hbk_eq : backlog X ((j₂ : ℝ) * ℓ) = 0 := by
    have := GenerativeWorld.backlogM_eq hmono hrc (isBacklog_backlog htame hmono ((j₂ : ℝ) * ℓ))
    linarith
  have h1 : ((j₁ + 1 : ℕ) : ℝ) * ℓ ≤ (j₂ : ℝ) * ℓ := by
    have : (j₁ + 1 : ℕ) ≤ j₂ := hjt
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) hℓ.le
  have h2 : (j₁ : ℝ) * ℓ ≤ (j₂ : ℝ) * ℓ := by push_cast at h1; linarith
  have h3 := (isBacklog_backlog htame hmono ((j₂ : ℝ) * ℓ)).1 ⟨(j₁ : ℝ) * ℓ, h2, rfl⟩
  have h4 := hmono h1
  unfold cellInc
  linarith

/-- **Pairwise disjointness of firing windows across all four disturbance types!** -/
theorem disjoint_fireWindows {m : Told H R} {f : Member m} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {M : ℕ} (hM : 1 ≤ M) {r : Fin R} {d : Draw H R} (hd : d.Regular f) (hs : d.Shaped f)
    (hout_tame : Tame (d.outage m.sender (m.host r)))
    {j₁ j₂ : ℕ} (hlt : j₁ < j₂)
    (h₁ : fireNonempty m f ℓ M r d j₁) (h₂ : fireNonempty m f ℓ M r d j₂) :
    fireEndSample m f ℓ M r d j₁ + 1 ≤ fireStartSample m f ℓ r d j₂ - 1 := by
  set s := m.sender
  set h := m.host r
  set δ := d.split s h * f.roundTrip s h
  set Rtt := f.roundTrip s h
  have hδ_lt : δ < Rtt := by
    have hsp := (hd.split_mem s h).2
    have hR := f.roundTrip_pos s h
    nlinarith
  -- Show `fireEndTime j₁ < fireCutTime j₂ - exp κ / m.rate`, which immediately forces
  -- `d.outAt f r (K₁) < d.outAt f r (kStart₂ - 1)` and hence `K₁ < kStart₂ - 1`.
  have hend_lt : fireEndTime m f ℓ M r d j₁
      < fireCutTime m f ℓ r d j₂ - Real.exp m.clockTolerance / m.rate := by
    have hexp_pos : 0 < Real.exp m.clockTolerance / m.rate :=
      div_pos (Real.exp_pos _) m.rate_pos
    have hle_strict : fireEndTime m f ℓ M r d j₁
        ≤ fireCutTime m f ℓ r d j₂ - 2 * Real.exp m.clockTolerance / m.rate →
        fireEndTime m f ℓ M r d j₁
          < fireCutTime m f ℓ r d j₂ - Real.exp m.clockTolerance / m.rate := fun hle => by
      have h2r : 2 * Real.exp m.clockTolerance / m.rate
          = Real.exp m.clockTolerance / m.rate + Real.exp m.clockTolerance / m.rate := by ring
      linarith
    apply hle_strict
    unfold fireEndTime fireCutTime fireAvailLen
    -- Extract the concrete hypotheses for `fireKindOf d j₁` and `fireKindOf d j₂`.
    have hK₁ : ∃ k₁, fireKindOf m f ℓ r d j₁ = some k₁ := Option.isSome_iff_exists.mp h₁.1
    have hK₂ : ∃ k₂, fireKindOf m f ℓ r d j₂ = some k₂ := Option.isSome_iff_exists.mp h₂.1
    obtain ⟨k₁, hk₁⟩ := hK₁
    obtain ⟨k₂, hk₂⟩ := hK₂
    rw [hk₁, hk₂]
    dsimp only
    -- Extract what `hk₂` implies about cell `j₂`.
    have hdiff_ge1 : 1 ≤ j₂ - j₁ := by omega
    have hadd_eq : j₁ + (j₂ - j₁) = j₂ := by omega
    -- Subcase helper: if `k₂ = .hostPause`, then `0 < f.hostPauseRate s` and `0 < cellInc H j₂`.
    have hH₂ : k₂ = .hostPause →
        0 < f.hostPauseRate s ∧ 0 < cellInc ℓ (d.hostPaused s) j₂ := by
      intro hEq; subst hEq
      classical
      unfold fireKindOf at hk₂; dsimp only at hk₂
      split_ifs at hk₂ with hA hB hC hD
      · exact ⟨hA.1, hA.2.2.2⟩
      all_goals cases hk₂
    have hP₂ : k₂ = .linkPause →
        d ∈ hostClearSet m f r ((j₂ : ℝ) * ℓ) ∧ 0 < cellInc ℓ (d.linkPaused s h) j₂ := by
      intro hEq; subst hEq
      classical
      unfold fireKindOf at hk₂; dsimp only at hk₂
      split_ifs at hk₂ with hA hB hC hD
      · cases hk₂
      · exact ⟨hB.1, hB.2.1⟩
      all_goals cases hk₂
    have hO₂ : k₂ = .outage →
        d ∈ hostClearSet m f r ((j₂ : ℝ) * ℓ) ∧ 0 < cellInc ℓ (d.outage s h) j₂ := by
      intro hEq; subst hEq
      classical
      unfold fireKindOf at hk₂; dsimp only at hk₂
      split_ifs at hk₂ with hA hB hC hD
      · cases hk₂
      · cases hk₂
      · exact ⟨hC.1, hC.2.2⟩
      · cases hk₂
    have hJ₂ : k₂ = .jitter →
        d ∈ hostClearSet m f r ((j₂ : ℝ) * ℓ)
          ∧ d ∈ linkIdleSet m r ((j₂ : ℝ) * ℓ)
          ∧ cellInc ℓ (d.jitterCount s h) j₂ = 1 := by
      intro hEq; subst hEq
      classical
      unfold fireKindOf at hk₂; dsimp only at hk₂
      split_ifs at hk₂ with hA hB hC hD
      · cases hk₂
      · cases hk₂
      · cases hk₂
      · exact ⟨hD.1, hD.2.1, hD.2.2.2.2⟩
    have hLinkClear₁ : k₁ ≠ .hostPause → d ∈ hostClearSet m f r ((j₁ : ℝ) * ℓ) := by
      intro hne
      classical
      unfold fireKindOf at hk₁; dsimp only at hk₁
      split_ifs at hk₁ with hA hB hC hD
      · cases hk₁; exact absurd rfl hne
      · exact hB.1
      · exact hC.1
      · exact hD.1
    -- Helper: when `k₁` is a link event and `k₂ = .hostPause`, `firstHostJumpAfterRtt` gives bound!
    have hLinkVsHost : d ∈ hostClearSet m f r ((j₁ : ℝ) * ℓ) →
        0 < f.hostPauseRate s → 0 < cellInc ℓ (d.hostPaused s) j₂ →
        (j₁ : ℝ) * ℓ + δ + (((firstHostJumpAfterRtt m f ℓ M r d j₁ - 1 : ℕ) : ℝ) * ℓ - ℓ)
          ≤ (j₂ : ℝ) * ℓ := by
      intro hhc hhrpos hHpos
      have hne0 : f.hostPauseRate s ≠ 0 := hhrpos.ne'
      unfold hostClearSet at hhc
      rw [ite_eq_right hne0] at hhc
      have hH0 : d.hostPaused s ((j₁ : ℝ) * ℓ + Rtt) - d.hostPaused s ((j₁ : ℝ) * ℓ) = 0 := hhc.2
      -- First, `(j₁ : ℝ) * ℓ + Rtt < ((j₂ + 1 : ℕ) : ℝ) * ℓ` (otherwise cell `j₂` lies inside
      -- `((j₁ : ℝ)*ℓ, (j₁ : ℝ)*ℓ + Rtt]` where `d.hostPaused s` has zero increment!).
      have hgt_rtt : (j₁ : ℝ) * ℓ + Rtt < ((j₂ + 1 : ℕ) : ℝ) * ℓ := by
        by_contra hle
        have hle' : ((j₂ + 1 : ℕ) : ℝ) * ℓ ≤ (j₁ : ℝ) * ℓ + Rtt := not_lt.mp hle
        have hj1_le_j2 : (j₁ : ℝ) * ℓ ≤ (j₂ : ℝ) * ℓ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hlt.le) hℓ.le
        have hm1 := hd.hostPaused_monotone s hj1_le_j2
        have hm2 := hd.hostPaused_monotone s hle'
        unfold cellInc at hHpos
        linarith
      -- Let `τ := firstHostJumpAfterRtt m f ℓ M r d j₁`. Show `t₀ + (τ - 1)*ℓ < (j₂ + 1)*ℓ`.
      set t₀ := (j₁ : ℝ) * ℓ + Rtt
      set τ := firstHostJumpAfterRtt m f ℓ M r d j₁
      have hτ_eq : τ = firstJumpOffset M (fun k =>
          0 < d.hostPaused s (t₀ + (k : ℝ) * ℓ) - d.hostPaused s (t₀ + ((k - 1 : ℕ) : ℝ) * ℓ)) := by
        simp only [τ, firstHostJumpAfterRtt, ite_eq_right hne0, t₀, s, Rtt, h]
      have hτ1 : 1 ≤ τ := by rw [hτ_eq]; exact firstJumpOffset_ge_one hM _
      have hτ_lt : t₀ + ((τ - 1 : ℕ) : ℝ) * ℓ < ((j₂ + 1 : ℕ) : ℝ) * ℓ := by
        by_contra hge
        have hge' : ((j₂ + 1 : ℕ) : ℝ) * ℓ ≤ t₀ + ((τ - 1 : ℕ) : ℝ) * ℓ := not_lt.mp hge
        -- Since `d.hostPaused s` has zero increment on every sub-interval `[t₀ + (k-1)*ℓ, t₀ + k*ℓ]`
        -- for `1 ≤ k < τ`, it has zero increment on `[t₀, t₀ + (τ - 1)*ℓ]`!
        have hsum0 : ∀ n : ℕ, n < τ →
            d.hostPaused s (t₀ + (n : ℝ) * ℓ) = d.hostPaused s t₀ := by
          intro n
          induction n with
          | zero => intro _; simp
          | succ n ih =>
            intro hn
            have hprev := ih (Nat.lt_of_succ_lt hn)
            have hnot : ¬ (0 < d.hostPaused s (t₀ + ((n + 1 : ℕ) : ℝ) * ℓ)
                - d.hostPaused s (t₀ + (n : ℝ) * ℓ)) := by
              have h1 := not_of_lt_firstJumpOffset (M := M)
                (P := fun k => 0 < d.hostPaused s (t₀ + (k : ℝ) * ℓ)
                  - d.hostPaused s (t₀ + ((k - 1 : ℕ) : ℝ) * ℓ))
                (k := n + 1) (by omega) (by rwa [← hτ_eq])
              simpa using h1
            have hmono := hd.hostPaused_monotone s
              (show t₀ + (n : ℝ) * ℓ ≤ t₀ + ((n + 1 : ℕ) : ℝ) * ℓ by push_cast; linarith)
            linarith
        have hzero_top := hsum0 (τ - 1) (by omega)
        have hmono_end := hd.hostPaused_monotone s hge'
        have hmono_start := hd.hostPaused_monotone s
          (show (j₁ : ℝ) * ℓ ≤ (j₂ : ℝ) * ℓ from
            mul_le_mul_of_nonneg_right (by exact_mod_cast hlt.le) hℓ.le)
        unfold cellInc at hHpos
        linarith
      push_cast at hτ_lt
      linarith
    -- Helper for `firstSlowJumpAfter` when `k₂` is any slow event (`hostPause`, `linkPause`, `outage`):
    have hSlowBound : (0 < cellInc ℓ (d.linkPaused s h) j₂
          ∨ 0 < cellInc ℓ (d.outage s h) j₂
          ∨ 0 < cellInc ℓ (d.hostPaused s) j₂) →
        ((firstSlowJumpAfter m ℓ M r d j₁ - 1 : ℕ) : ℝ) * ℓ
          ≤ (j₂ : ℝ) * ℓ - (j₁ : ℝ) * ℓ := by
      intro hor
      have hle : firstSlowJumpAfter m ℓ M r d j₁ ≤ j₂ - j₁ := by
        refine firstJumpOffset_le_of hdiff_ge1 ?_
        simpa [hadd_eq] using hor
      have hge1 : 1 ≤ firstSlowJumpAfter m ℓ M r d j₁ := firstJumpOffset_ge_one hM _
      have hle' : ((firstSlowJumpAfter m ℓ M r d j₁ - 1 : ℕ) : ℝ) ≤ (j₂ : ℝ) - (j₁ : ℝ) := by
        have : firstSlowJumpAfter m ℓ M r d j₁ - 1 ≤ j₂ - j₁ := by omega
        have hcast : ((firstSlowJumpAfter m ℓ M r d j₁ - 1 : ℕ) : ℝ) ≤ ((j₂ - j₁ : ℕ) : ℝ) := by
          exact_mod_cast this
        rwa [Nat.cast_sub hlt.le] at hcast
      nlinarith
    -- Now split on `(k₁, k₂)`!
    cases k₁ with
    | hostPause =>
      cases k₂ with
      | hostPause =>
        obtain ⟨hhrpos, hHpos⟩ := hH₂ rfl
        have hsep : (if f.hostPauseRate s = 0 then 0 else Rtt) = Rtt := ite_eq_right hhrpos.ne'
        rw [hsep]
        have h1 := hSlowBound (Or.inr (Or.inr hHpos))
        have hmin := min_le_right (cellInc ℓ (d.hostPaused s) j₁)
          (((firstSlowJumpAfter m ℓ M r d j₁ - 1 : ℕ) : ℝ) * ℓ - Rtt)
        linarith
      | linkPause =>
        obtain ⟨hhc, hPpos⟩ := hP₂ rfl
        have hsep_nn : 0 ≤ (if f.hostPauseRate s = 0 then 0 else Rtt) := by
          split_ifs; exact le_rfl; exact (f.roundTrip_pos s h).le
        have h1 := hSlowBound (Or.inl hPpos)
        have hmin := min_le_right (cellInc ℓ (d.hostPaused s) j₁)
          (((firstSlowJumpAfter m ℓ M r d j₁ - 1 : ℕ) : ℝ) * ℓ
            - if f.hostPauseRate s = 0 then 0 else Rtt)
        linarith
      | outage =>
        obtain ⟨hhc, hOpos⟩ := hO₂ rfl
        have hsep_nn : 0 ≤ (if f.hostPauseRate s = 0 then 0 else Rtt) := by
          split_ifs; exact le_rfl; exact (f.roundTrip_pos s h).le
        have h1 := hSlowBound (Or.inr (Or.inl hOpos))
        have hmin := min_le_right (cellInc ℓ (d.hostPaused s) j₁)
          (((firstSlowJumpAfter m ℓ M r d j₁ - 1 : ℕ) : ℝ) * ℓ
            - if f.hostPauseRate s = 0 then 0 else Rtt)
        linarith
      | jitter =>
        -- Here `k₁ = .hostPause` implies `0 < f.hostPauseRate s`, so `hostClearSet j₂` gives
        -- `backlogM (hostPaused s) θ_{j₂} = 0`, forcing `θ_{j₁} + cellInc H j₁ ≤ θ_{j₂}`!
        obtain ⟨hhc₂, -, -⟩ := hJ₂ rfl
        have hhrpos : 0 < f.hostPauseRate s := by
          classical
          unfold fireKindOf at hk₁; dsimp only at hk₁
          split_ifs at hk₁ with hA
          · exact hA.1
          all_goals cases hk₁
        unfold hostClearSet at hhc₂
        rw [ite_eq_right hhrpos.ne'] at hhc₂
        have h1 := cellInc_le_of_backlogM_zero (hd.hostPaused_monotone s)
          (hs.hostPaused_right s) (hd.hostPaused_tame s) hℓ hlt hhc₂.1
        have hmin := min_le_left (cellInc ℓ (d.hostPaused s) j₁)
          (((firstSlowJumpAfter m ℓ M r d j₁ - 1 : ℕ) : ℝ) * ℓ
            - if f.hostPauseRate s = 0 then 0 else Rtt)
        linarith
    | linkPause =>
      have hhc₁ := hLinkClear₁ (by decide)
      cases k₂ with
      | hostPause =>
        obtain ⟨hhrpos, hHpos⟩ := hH₂ rfl
        have h1 := hLinkVsHost hhc₁ hhrpos hHpos
        have hle_m : min (firstLinkSlowJumpAfter m ℓ M r d j₁) (firstHostJumpAfterRtt m f ℓ M r d j₁)
            ≤ firstHostJumpAfterRtt m f ℓ M r d j₁ := min_le_right _ _
        have hsub_le : ((min (firstLinkSlowJumpAfter m ℓ M r d j₁)
              (firstHostJumpAfterRtt m f ℓ M r d j₁) - 1 : ℕ) : ℝ)
            ≤ ((firstHostJumpAfterRtt m f ℓ M r d j₁ - 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.sub_le_sub_right hle_m 1
        have hmin := min_le_right (cellInc ℓ (d.linkPaused s h) j₁)
          (((min (firstLinkSlowJumpAfter m ℓ M r d j₁)
            (firstHostJumpAfterRtt m f ℓ M r d j₁) - 1 : ℕ) : ℝ) * ℓ - ℓ)
        nlinarith
      | linkPause =>
        obtain ⟨-, hPpos⟩ := hP₂ rfl
        have hle1 : firstLinkSlowJumpAfter m ℓ M r d j₁ ≤ j₂ - j₁ :=
          firstJumpOffset_le_of hdiff_ge1 (by simpa [hadd_eq] using Or.inl hPpos)
        have hle_m : min (firstLinkSlowJumpAfter m ℓ M r d j₁) (firstHostJumpAfterRtt m f ℓ M r d j₁)
            ≤ j₂ - j₁ := (min_le_left _ _).trans hle1
        have hsub : ((min (firstLinkSlowJumpAfter m ℓ M r d j₁)
              (firstHostJumpAfterRtt m f ℓ M r d j₁) - 1 : ℕ) : ℝ) ≤ (j₂ : ℝ) - (j₁ : ℝ) := by
          have : min (firstLinkSlowJumpAfter m ℓ M r d j₁)
              (firstHostJumpAfterRtt m f ℓ M r d j₁) - 1 ≤ j₂ - j₁ := by omega
          have hcast : ((min (firstLinkSlowJumpAfter m ℓ M r d j₁)
              (firstHostJumpAfterRtt m f ℓ M r d j₁) - 1 : ℕ) : ℝ) ≤ ((j₂ - j₁ : ℕ) : ℝ) := by
            exact_mod_cast this
          rwa [Nat.cast_sub hlt.le] at hcast
        have hmin := min_le_right (cellInc ℓ (d.linkPaused s h) j₁)
          (((min (firstLinkSlowJumpAfter m ℓ M r d j₁)
            (firstHostJumpAfterRtt m f ℓ M r d j₁) - 1 : ℕ) : ℝ) * ℓ - ℓ)
        nlinarith
      | outage =>
        obtain ⟨-, hOpos⟩ := hO₂ rfl
        have hle1 : firstLinkSlowJumpAfter m ℓ M r d j₁ ≤ j₂ - j₁ :=
          firstJumpOffset_le_of hdiff_ge1 (by simpa [hadd_eq] using Or.inr hOpos)
        have hle_m : min (firstLinkSlowJumpAfter m ℓ M r d j₁) (firstHostJumpAfterRtt m f ℓ M r d j₁)
            ≤ j₂ - j₁ := (min_le_left _ _).trans hle1
        have hsub : ((min (firstLinkSlowJumpAfter m ℓ M r d j₁)
              (firstHostJumpAfterRtt m f ℓ M r d j₁) - 1 : ℕ) : ℝ) ≤ (j₂ : ℝ) - (j₁ : ℝ) := by
          have : min (firstLinkSlowJumpAfter m ℓ M r d j₁)
              (firstHostJumpAfterRtt m f ℓ M r d j₁) - 1 ≤ j₂ - j₁ := by omega
          have hcast : ((min (firstLinkSlowJumpAfter m ℓ M r d j₁)
              (firstHostJumpAfterRtt m f ℓ M r d j₁) - 1 : ℕ) : ℝ) ≤ ((j₂ - j₁ : ℕ) : ℝ) := by
            exact_mod_cast this
          rwa [Nat.cast_sub hlt.le] at hcast
        have hmin := min_le_right (cellInc ℓ (d.linkPaused s h) j₁)
          (((min (firstLinkSlowJumpAfter m ℓ M r d j₁)
            (firstHostJumpAfterRtt m f ℓ M r d j₁) - 1 : ℕ) : ℝ) * ℓ - ℓ)
        nlinarith
      | jitter =>
        obtain ⟨-, hli₂, -⟩ := hJ₂ rfl
        have h1 := cellInc_le_of_backlogM_zero (hd.linkPaused_monotone s h)
          (hs.linkPaused_right s h) (hd.linkPaused_tame s h) hℓ hlt hli₂.1
        have hmin := min_le_left (cellInc ℓ (d.linkPaused s h) j₁)
          (((min (firstLinkSlowJumpAfter m ℓ M r d j₁)
            (firstHostJumpAfterRtt m f ℓ M r d j₁) - 1 : ℕ) : ℝ) * ℓ - ℓ)
        linarith
    | outage =>
      have hhc₁ := hLinkClear₁ (by decide)
      cases k₂ with
      | hostPause =>
        obtain ⟨hhrpos, hHpos⟩ := hH₂ rfl
        have h1 := hLinkVsHost hhc₁ hhrpos hHpos
        have hle_m : min (firstLinkSlowJumpAfter m ℓ M r d j₁) (firstHostJumpAfterRtt m f ℓ M r d j₁)
            ≤ firstHostJumpAfterRtt m f ℓ M r d j₁ := min_le_right _ _
        have hsub_le : ((min (firstLinkSlowJumpAfter m ℓ M r d j₁)
              (firstHostJumpAfterRtt m f ℓ M r d j₁) - 1 : ℕ) : ℝ)
            ≤ ((firstHostJumpAfterRtt m f ℓ M r d j₁ - 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.sub_le_sub_right hle_m 1
        have hmin := min_le_right (cellInc ℓ (d.outage s h) j₁)
          (((min (firstLinkSlowJumpAfter m ℓ M r d j₁)
            (firstHostJumpAfterRtt m f ℓ M r d j₁) - 1 : ℕ) : ℝ) * ℓ - ℓ)
        nlinarith
      | linkPause =>
        obtain ⟨-, hPpos⟩ := hP₂ rfl
        have hle1 : firstLinkSlowJumpAfter m ℓ M r d j₁ ≤ j₂ - j₁ :=
          firstJumpOffset_le_of hdiff_ge1 (by simpa [hadd_eq] using Or.inl hPpos)
        have hle_m : min (firstLinkSlowJumpAfter m ℓ M r d j₁) (firstHostJumpAfterRtt m f ℓ M r d j₁)
            ≤ j₂ - j₁ := (min_le_left _ _).trans hle1
        have hsub : ((min (firstLinkSlowJumpAfter m ℓ M r d j₁)
              (firstHostJumpAfterRtt m f ℓ M r d j₁) - 1 : ℕ) : ℝ) ≤ (j₂ : ℝ) - (j₁ : ℝ) := by
          have : min (firstLinkSlowJumpAfter m ℓ M r d j₁)
              (firstHostJumpAfterRtt m f ℓ M r d j₁) - 1 ≤ j₂ - j₁ := by omega
          have hcast : ((min (firstLinkSlowJumpAfter m ℓ M r d j₁)
              (firstHostJumpAfterRtt m f ℓ M r d j₁) - 1 : ℕ) : ℝ) ≤ ((j₂ - j₁ : ℕ) : ℝ) := by
            exact_mod_cast this
          rwa [Nat.cast_sub hlt.le] at hcast
        have hmin := min_le_right (cellInc ℓ (d.outage s h) j₁)
          (((min (firstLinkSlowJumpAfter m ℓ M r d j₁)
            (firstHostJumpAfterRtt m f ℓ M r d j₁) - 1 : ℕ) : ℝ) * ℓ - ℓ)
        nlinarith
      | outage =>
        obtain ⟨-, hOpos⟩ := hO₂ rfl
        have hle1 : firstLinkSlowJumpAfter m ℓ M r d j₁ ≤ j₂ - j₁ :=
          firstJumpOffset_le_of hdiff_ge1 (by simpa [hadd_eq] using Or.inr hOpos)
        have hle_m : min (firstLinkSlowJumpAfter m ℓ M r d j₁) (firstHostJumpAfterRtt m f ℓ M r d j₁)
            ≤ j₂ - j₁ := (min_le_left _ _).trans hle1
        have hsub : ((min (firstLinkSlowJumpAfter m ℓ M r d j₁)
              (firstHostJumpAfterRtt m f ℓ M r d j₁) - 1 : ℕ) : ℝ) ≤ (j₂ : ℝ) - (j₁ : ℝ) := by
          have : min (firstLinkSlowJumpAfter m ℓ M r d j₁)
              (firstHostJumpAfterRtt m f ℓ M r d j₁) - 1 ≤ j₂ - j₁ := by omega
          have hcast : ((min (firstLinkSlowJumpAfter m ℓ M r d j₁)
              (firstHostJumpAfterRtt m f ℓ M r d j₁) - 1 : ℕ) : ℝ) ≤ ((j₂ - j₁ : ℕ) : ℝ) := by
            exact_mod_cast this
          rwa [Nat.cast_sub hlt.le] at hcast
        have hmin := min_le_right (cellInc ℓ (d.outage s h) j₁)
          (((min (firstLinkSlowJumpAfter m ℓ M r d j₁)
            (firstHostJumpAfterRtt m f ℓ M r d j₁) - 1 : ℕ) : ℝ) * ℓ - ℓ)
        nlinarith
      | jitter =>
        obtain ⟨-, hli₂, -⟩ := hJ₂ rfl
        have h1 := cellInc_le_of_backlogM_zero (hs.outage_monotone s h)
          (hs.outage_right s h) hout_tame hℓ hlt hli₂.2
        have hmin := min_le_left (cellInc ℓ (d.outage s h) j₁)
          (((min (firstLinkSlowJumpAfter m ℓ M r d j₁)
            (firstHostJumpAfterRtt m f ℓ M r d j₁) - 1 : ℕ) : ℝ) * ℓ - ℓ)
        linarith
    | jitter =>
      have hhc₁ := hLinkClear₁ (by decide)
      cases k₂ with
      | hostPause =>
        obtain ⟨hhrpos, hHpos⟩ := hH₂ rfl
        have h1 := hLinkVsHost hhc₁ hhrpos hHpos
        have hle_m : min (firstLinkAllJumpAfter m ℓ M r d j₁) (firstHostJumpAfterRtt m f ℓ M r d j₁)
            ≤ firstHostJumpAfterRtt m f ℓ M r d j₁ := min_le_right _ _
        have hsub_le : ((min (firstLinkAllJumpAfter m ℓ M r d j₁)
              (firstHostJumpAfterRtt m f ℓ M r d j₁) - 1 : ℕ) : ℝ)
            ≤ ((firstHostJumpAfterRtt m f ℓ M r d j₁ - 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.sub_le_sub_right hle_m 1
        have hmin := min_le_right (d.jitterLevel s h ⌊d.jitterCount s h (((j₁ + 1 : ℕ) : ℝ) * ℓ)⌋)
          (((min (firstLinkAllJumpAfter m ℓ M r d j₁)
            (firstHostJumpAfterRtt m f ℓ M r d j₁) - 1 : ℕ) : ℝ) * ℓ - ℓ)
        nlinarith
      | linkPause =>
        obtain ⟨-, hPpos⟩ := hP₂ rfl
        have hle1 : firstLinkAllJumpAfter m ℓ M r d j₁ ≤ j₂ - j₁ :=
          firstJumpOffset_le_of hdiff_ge1 (by simpa [hadd_eq] using Or.inl hPpos)
        have hle_m : min (firstLinkAllJumpAfter m ℓ M r d j₁) (firstHostJumpAfterRtt m f ℓ M r d j₁)
            ≤ j₂ - j₁ := (min_le_left _ _).trans hle1
        have hsub : ((min (firstLinkAllJumpAfter m ℓ M r d j₁)
              (firstHostJumpAfterRtt m f ℓ M r d j₁) - 1 : ℕ) : ℝ) ≤ (j₂ : ℝ) - (j₁ : ℝ) := by
          have : min (firstLinkAllJumpAfter m ℓ M r d j₁)
              (firstHostJumpAfterRtt m f ℓ M r d j₁) - 1 ≤ j₂ - j₁ := by omega
          have hcast : ((min (firstLinkAllJumpAfter m ℓ M r d j₁)
              (firstHostJumpAfterRtt m f ℓ M r d j₁) - 1 : ℕ) : ℝ) ≤ ((j₂ - j₁ : ℕ) : ℝ) := by
            exact_mod_cast this
          rwa [Nat.cast_sub hlt.le] at hcast
        have hmin := min_le_right (d.jitterLevel s h ⌊d.jitterCount s h (((j₁ + 1 : ℕ) : ℝ) * ℓ)⌋)
          (((min (firstLinkAllJumpAfter m ℓ M r d j₁)
            (firstHostJumpAfterRtt m f ℓ M r d j₁) - 1 : ℕ) : ℝ) * ℓ - ℓ)
        nlinarith
      | outage =>
        obtain ⟨-, hOpos⟩ := hO₂ rfl
        have hle1 : firstLinkAllJumpAfter m ℓ M r d j₁ ≤ j₂ - j₁ :=
          firstJumpOffset_le_of hdiff_ge1 (by simpa [hadd_eq] using Or.inr (Or.inl hOpos))
        have hle_m : min (firstLinkAllJumpAfter m ℓ M r d j₁) (firstHostJumpAfterRtt m f ℓ M r d j₁)
            ≤ j₂ - j₁ := (min_le_left _ _).trans hle1
        have hsub : ((min (firstLinkAllJumpAfter m ℓ M r d j₁)
              (firstHostJumpAfterRtt m f ℓ M r d j₁) - 1 : ℕ) : ℝ) ≤ (j₂ : ℝ) - (j₁ : ℝ) := by
          have : min (firstLinkAllJumpAfter m ℓ M r d j₁)
              (firstHostJumpAfterRtt m f ℓ M r d j₁) - 1 ≤ j₂ - j₁ := by omega
          have hcast : ((min (firstLinkAllJumpAfter m ℓ M r d j₁)
              (firstHostJumpAfterRtt m f ℓ M r d j₁) - 1 : ℕ) : ℝ) ≤ ((j₂ - j₁ : ℕ) : ℝ) := by
            exact_mod_cast this
          rwa [Nat.cast_sub hlt.le] at hcast
        have hmin := min_le_right (d.jitterLevel s h ⌊d.jitterCount s h (((j₁ + 1 : ℕ) : ℝ) * ℓ)⌋)
          (((min (firstLinkAllJumpAfter m ℓ M r d j₁)
            (firstHostJumpAfterRtt m f ℓ M r d j₁) - 1 : ℕ) : ℝ) * ℓ - ℓ)
        nlinarith
      | jitter =>
        obtain ⟨-, -, hJ1⟩ := hJ₂ rfl
        have hJpos : 0 < cellInc ℓ (d.jitterCount s h) j₂ := by linarith
        have hle1 : firstLinkAllJumpAfter m ℓ M r d j₁ ≤ j₂ - j₁ :=
          firstJumpOffset_le_of hdiff_ge1 (by simpa [hadd_eq] using Or.inr (Or.inr hJpos))
        have hle_m : min (firstLinkAllJumpAfter m ℓ M r d j₁) (firstHostJumpAfterRtt m f ℓ M r d j₁)
            ≤ j₂ - j₁ := (min_le_left _ _).trans hle1
        have hsub : ((min (firstLinkAllJumpAfter m ℓ M r d j₁)
              (firstHostJumpAfterRtt m f ℓ M r d j₁) - 1 : ℕ) : ℝ) ≤ (j₂ : ℝ) - (j₁ : ℝ) := by
          have : min (firstLinkAllJumpAfter m ℓ M r d j₁)
              (firstHostJumpAfterRtt m f ℓ M r d j₁) - 1 ≤ j₂ - j₁ := by omega
          have hcast : ((min (firstLinkAllJumpAfter m ℓ M r d j₁)
              (firstHostJumpAfterRtt m f ℓ M r d j₁) - 1 : ℕ) : ℝ) ≤ ((j₂ - j₁ : ℕ) : ℝ) := by
            exact_mod_cast this
          rwa [Nat.cast_sub hlt.le] at hcast
        have hmin := min_le_right (d.jitterLevel s h ⌊d.jitterCount s h (((j₁ + 1 : ℕ) : ℝ) * ℓ)⌋)
          (((min (firstLinkAllJumpAfter m ℓ M r d j₁)
            (firstHostJumpAfterRtt m f ℓ M r d j₁) - 1 : ℕ) : ℝ) * ℓ - ℓ)
        nlinarith
  -- Now compare `d.outAt f r (fireEndSample j₁)` and `d.outAt f r (fireStartSample j₂ - 1)`.
  have h1_le : d.outAt f r (fireStartSample m f ℓ r d j₁) ≤ fireEndTime m f ℓ M r d j₁ := by
    have := h₁.2.2; rwa [Draw.outAtM_eq hd] at this
  have hK1_le : d.outAt f r (fireEndSample m f ℓ M r d j₁) ≤ fireEndTime m f ℓ M r d j₁ :=
    (outSampleAfterM_bounds hd r h1_le).2.1
  have hk2_1 : 1 ≤ fireStartSample m f ℓ r d j₂ := h₂.2.1
  have hk2_ge : fireCutTime m f ℓ r d j₂ ≤ d.outAt f r (fireStartSample m f ℓ r d j₂) :=
    le_outAt_outSampleFromM hd r _
  have hstep2 := (hd.outAt_succ_sub_bounds r (fireStartSample m f ℓ r d j₂ - 1)).2
  rw [Nat.sub_add_cancel hk2_1] at hstep2
  have hout_lt : d.outAt f r (fireEndSample m f ℓ M r d j₁)
      < d.outAt f r (fireStartSample m f ℓ r d j₂ - 1) := by linarith
  have hstrict : StrictMono (d.outAt f r) := fun a b hab =>
    hd.deviceTime_strict (some (m.device r)) _
      (div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) m.rate_pos)
  have hidx_lt : fireEndSample m f ℓ M r d j₁ < fireStartSample m f ℓ r d j₂ - 1 :=
    hstrict.lt_iff_lt.mp hout_lt
  omega

/-- Every firing window of cell `j` with `(j + M) * ℓ + Rtt ≤ T` lies strictly
inside `Finset.range (outSampleFromM m f d r T)`. -/
theorem fireEndSample_lt_horizon {m : Told H R} {f : Member m} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {M : ℕ} {r : Fin R} {d : Draw H R} (hd : d.Regular f) {j : ℕ} {T : Time}
    (hT : ((j + M : ℕ) : ℝ) * ℓ + f.roundTrip m.sender (m.host r) ≤ T)
    (hne : fireNonempty m f ℓ M r d j) :
    fireEndSample m f ℓ M r d j < outSampleFromM m f d r T := by
  set s := m.sender
  set h := m.host r
  have h1_le : d.outAt f r (fireStartSample m f ℓ r d j) ≤ fireEndTime m f ℓ M r d j := by
    have := hne.2.2; rwa [Draw.outAtM_eq hd] at this
  have hK_le : d.outAt f r (fireEndSample m f ℓ M r d j) ≤ fireEndTime m f ℓ M r d j :=
    (outSampleAfterM_bounds hd r h1_le).2.1
  have hav_le : fireAvailLen m f ℓ M r d j ≤ (M : ℝ) * ℓ := by
    unfold fireAvailLen
    split
    · have hm : ((firstSlowJumpAfter m ℓ M r d j - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast (Nat.sub_le _ _).trans (firstJumpOffset_le M _)
      have hsep : 0 ≤ (if f.hostPauseRate s = 0 then 0 else f.roundTrip s h) := by
        split_ifs; exact le_rfl; exact (f.roundTrip_pos s h).le
      exact (min_le_right _ _).trans (by nlinarith)
    · have hm : ((min (firstLinkSlowJumpAfter m ℓ M r d j)
          (firstHostJumpAfterRtt m f ℓ M r d j) - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast (Nat.sub_le _ _).trans ((min_le_left _ _).trans (firstJumpOffset_le M _))
      exact (min_le_right _ _).trans (by nlinarith)
    · have hm : ((min (firstLinkSlowJumpAfter m ℓ M r d j)
          (firstHostJumpAfterRtt m f ℓ M r d j) - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast (Nat.sub_le _ _).trans ((min_le_left _ _).trans (firstJumpOffset_le M _))
      exact (min_le_right _ _).trans (by nlinarith)
    · have hm : ((min (firstLinkAllJumpAfter m ℓ M r d j)
          (firstHostJumpAfterRtt m f ℓ M r d j) - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast (Nat.sub_le _ _).trans ((min_le_left _ _).trans (firstJumpOffset_le M _))
      exact (min_le_right _ _).trans (by nlinarith)
    · exact mul_nonneg (Nat.cast_nonneg M) hℓ.le
  have hδ_lt : d.split s h * f.roundTrip s h < f.roundTrip s h := by
    have := (hd.split_mem s h).2; nlinarith [f.roundTrip_pos s h]
  have hexp_pos : 0 < 2 * Real.exp m.clockTolerance / m.rate := by
    exact div_pos (mul_pos zero_lt_two (Real.exp_pos _)) m.rate_pos
  have hend_lt : fireEndTime m f ℓ M r d j < T := by
    unfold fireEndTime
    push_cast at hT
    linarith
  have hout_T : T ≤ d.outAt f r (outSampleFromM m f d r T) := le_outAt_outSampleFromM hd r T
  have hstrict : StrictMono (d.outAt f r) := fun a b hab =>
    hd.deviceTime_strict (some (m.device r)) _
      (div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) m.rate_pos)
  exact hstrict.lt_iff_lt.mp (lt_of_le_of_lt hK_le (lt_of_lt_of_le hend_lt hout_T))

/-- **Disjoint window sum bound:** summing `cellWindowCost` over all grid cells
`j ∈ Finset.Ico j₀ j₁` (with `(j₁ + M) * ℓ + Rtt ≤ T`) is at most the total
weighted missed-sample + discontinuity cost accrued before `T`. -/
theorem sum_fireWindowCost_le {m : Told H R} {f : Member m} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {M : ℕ} (hM : 1 ≤ M) {r : Fin R} {d : Draw H R} (hd : d.Regular f) (hs : d.Shaped f)
    (hout_tame : Tame (d.outage m.sender (m.host r)))
    (plays : ℕ → Option ℝ) (wM wD : ℝ) {j₀ j₁ : ℕ} {T : Time}
    (hT : ((j₁ + M : ℕ) : ℝ) * ℓ + f.roundTrip m.sender (m.host r) ≤ T) :
    ∑ j ∈ Finset.Ico j₀ j₁,
      @cellWindowCost wM wD plays (fireStartSample m f ℓ r d j) (fireEndSample m f ℓ M r d j)
        (fireNonempty m f ℓ M r d j) (Classical.propDecidable _)
      ≤ ENNReal.ofReal wM * (∑ k ∈ Finset.range (outSampleFromM m f d r T), (missedAt plays k : ℝ≥0∞))
        + ENNReal.ofReal wD * (∑ k ∈ Finset.range (outSampleFromM m f d r T),
            (discontinuityAt plays k : ℝ≥0∞)) := by
  classical
  let act : Finset ℕ := (Finset.Ico j₀ j₁).filter (fun j => fireNonempty m f ℓ M r d j)
  let IM : ℕ → Finset ℕ := fun j => Finset.Ico (fireStartSample m f ℓ r d j) (fireEndSample m f ℓ M r d j + 1)
  let ID : ℕ → Finset ℕ := fun j => Finset.Ico (fireStartSample m f ℓ r d j - 1) (fireEndSample m f ℓ M r d j)
  have hdisj_all : ∀ j₁' ∈ act, ∀ j₂' ∈ act, j₁' ≠ j₂' →
      Disjoint (Finset.Ico (fireStartSample m f ℓ r d j₁' - 1) (fireEndSample m f ℓ M r d j₁' + 1))
        (Finset.Ico (fireStartSample m f ℓ r d j₂' - 1) (fireEndSample m f ℓ M r d j₂' + 1)) := by
    intro a ha b hb hab
    have hna := (Finset.mem_filter.mp ha).2
    have hnb := (Finset.mem_filter.mp hb).2
    rw [Finset.disjoint_left]
    intro k hka hkb
    rw [Finset.mem_Ico] at hka hkb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have := disjoint_fireWindows hℓ hM hd hs hout_tame hlt hna hnb; omega
    · have := disjoint_fireWindows hℓ hM hd hs hout_tame hgt hnb hna; omega
  have hdisjM : (act : Set ℕ).PairwiseDisjoint IM := fun a ha b hb hab =>
    (hdisj_all a ha b hb hab).mono
      (Finset.Ico_subset_Ico (Nat.sub_le _ _) le_rfl)
      (Finset.Ico_subset_Ico (Nat.sub_le _ _) le_rfl)
  have hdisjD : (act : Set ℕ).PairwiseDisjoint ID := fun a ha b hb hab =>
    (hdisj_all a ha b hb hab).mono
      (Finset.Ico_subset_Ico le_rfl (Nat.le_succ _))
      (Finset.Ico_subset_Ico le_rfl (Nat.le_succ _))
  have hsubM : act.biUnion IM ⊆ Finset.range (outSampleFromM m f d r T) := by
    intro k hk
    obtain ⟨j, hj, hkj⟩ := Finset.mem_biUnion.mp hk
    have hmem := Finset.mem_filter.mp hj
    have hjlt : j < j₁ := (Finset.mem_Ico.mp hmem.1).2
    have hTj : ((j + M : ℕ) : ℝ) * ℓ + f.roundTrip m.sender (m.host r) ≤ T := by
      have h1 : ((j + M : ℕ) : ℝ) ≤ ((j₁ + M : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hjlt.le M
      nlinarith
    have hlt := fireEndSample_lt_horizon hℓ hd hTj hmem.2
    exact Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hkj).2; omega)
  have hsubD : act.biUnion ID ⊆ Finset.range (outSampleFromM m f d r T) := by
    intro k hk
    obtain ⟨j, hj, hkj⟩ := Finset.mem_biUnion.mp hk
    have hmem := Finset.mem_filter.mp hj
    have hjlt : j < j₁ := (Finset.mem_Ico.mp hmem.1).2
    have hTj : ((j + M : ℕ) : ℝ) * ℓ + f.roundTrip m.sender (m.host r) ≤ T := by
      have h1 : ((j + M : ℕ) : ℝ) ≤ ((j₁ + M : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hjlt.le M
      nlinarith
    have hlt := fireEndSample_lt_horizon hℓ hd hTj hmem.2
    exact Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hkj).2; omega)
  have hsum_act : ∑ j ∈ Finset.Ico j₀ j₁,
        @cellWindowCost wM wD plays (fireStartSample m f ℓ r d j) (fireEndSample m f ℓ M r d j)
          (fireNonempty m f ℓ M r d j) (Classical.propDecidable _)
      = ENNReal.ofReal wM * (∑ j ∈ act, ∑ k ∈ IM j, (missedAt plays k : ℝ≥0∞))
        + ENNReal.ofReal wD * (∑ j ∈ act, ∑ k ∈ ID j, (discontinuityAt plays k : ℝ≥0∞)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold cellWindowCost
    split_ifs <;> rfl
  rw [hsum_act, ← Finset.sum_biUnion hdisjM, ← Finset.sum_biUnion hdisjD]
  exact add_le_add
    (mul_le_mul_right (Finset.sum_le_sum_of_subset hsubM) _)
    (mul_le_mul_right (Finset.sum_le_sum_of_subset hsubD) _)

end Unisono.Spec.StreamingWorld

