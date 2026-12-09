/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.StormFloorLower

/-!
# Long-Run Medium-Storm Level Lower Bound

Completes the medium-storm lower bound of `StormFloorLower`:

Combines `bufLevelSumSG`, `stormCapSumSG`, `lintegral_stormCap_cell_ge`,
`sum_buf_level_le_accrued`, and `sum_stormWindowCostSG_le` via Reverse Fatou (`T → ∞`) to prove
`CodedCompared.mediumStorm_level_lower_bound` for every `CodedCompared` solution in
`StreamingWorld`. Certified numeric instantiations live in `StormFloorCerts`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Regimes

/-! ## Section 1 — Single-Tier Cell Packing & Long-Run Storm Floor -/

section LongRunStormFloor

variable {H : Type} {R : ℕ}

/-- Measurable unready-cell deficit on `[J₀, J₁)` for the single-tier storm floor. -/
def stormUnreadyDeficit [DecidableEq H] (m : Told H R) (f : Member m) (C_lvl ℓ : ℝ)
    (r : Fin R) (S : Fin R → ℕ → Set (Draw H R)) (J₀ J₁ : ℕ) (d : Draw H R) : ℝ≥0∞ := by
  classical
  exact ∑ j ∈ Finset.Ico J₀ J₁,
    if d ∉ readyHostSet S m f ℓ r j then ENNReal.ofReal (ℓ * C_lvl) else 0

theorem measurable_stormUnreadyDeficit [DecidableEq H] (m : Told H R) (f : Member m)
    (C_lvl ℓ : ℝ) (r : Fin R) {S : Fin R → ℕ → Set (Draw H R)}
    (hSm : ∀ r k, MeasurableSet (S r k)) (J₀ J₁ : ℕ) :
    Measurable (stormUnreadyDeficit m f C_lvl ℓ r S J₀ J₁) := by
  classical
  unfold stormUnreadyDeficit
  exact Finset.measurable_sum _ fun j _ =>
    Measurable.ite (measurableSet_readyHostSet hSm m f ℓ r j).compl
      measurable_const measurable_const

theorem stormUnreadyDeficit_le_cap [DecidableEq H] (m : Told H R) (f : Member m)
    {C_lvl ℓ : ℝ} (r : Fin R)
    (S : Fin R → ℕ → Set (Draw H R)) (J₀ J₁ : ℕ) (d : Draw H R) :
    stormUnreadyDeficit m f C_lvl ℓ r S J₀ J₁ d
      ≤ ENNReal.ofReal (((J₁ - J₀ : ℕ) : ℝ) * (ℓ * C_lvl)) := by
  classical
  unfold stormUnreadyDeficit
  calc _ ≤ ∑ _j ∈ Finset.Ico J₀ J₁, ENNReal.ofReal (ℓ * C_lvl) :=
        Finset.sum_le_sum fun j _ => by split_ifs <;> simp
    _ = ENNReal.ofReal (((J₁ - J₀ : ℕ) : ℝ) * (ℓ * C_lvl)) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

/-- Fiber cardinality bound: at most `(outAt(k+1) - outAt k) / ℓ + 1` grid cells `j` satisfy
`hostCutSample j - 1 = k`. -/
private theorem card_hostCutSample_fiber_mul_le {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Regular f) {ℓ : ℝ} (hℓ : 0 < ℓ) (r : Fin R) (A : Finset ℕ) (k : ℕ)
    (hA : ∀ j ∈ A, d.outAt f r 0 < (j : ℝ) * ℓ ∧ hostCutSample m f ℓ r d j - 1 = k) :
    (A.card : ℝ) * ℓ ≤ (d.outAt f r (k + 1) - d.outAt f r k) + ℓ := by
  by_cases hne : A.Nonempty
  · set a := A.min' hne
    set b := A.max' hne
    have ha : a ∈ A := A.min'_mem hne
    have hb : b ∈ A := A.max'_mem hne
    have hab : a ≤ b := A.min'_le b hb
    have hsub : A ⊆ Finset.Icc a b := fun j hj =>
      Finset.mem_Icc.mpr ⟨A.min'_le j hj, A.le_max' j hj⟩
    have hcard : A.card ≤ b - a + 1 := by
      have h1 := Finset.card_le_card hsub
      rw [Nat.card_Icc] at h1
      omega
    have hba_a := outSampleFromM_bounds hd r (hA a ha).1
    have hba_b := outSampleFromM_bounds hd r (hA b hb).1
    have hka : hostCutSample m f ℓ r d a - 1 = k := (hA a ha).2
    have hkb : hostCutSample m f ℓ r d b - 1 = k := (hA b hb).2
    have hka1 : 1 ≤ hostCutSample m f ℓ r d a := hba_a.1
    have hkb1 : 1 ≤ hostCutSample m f ℓ r d b := hba_b.1
    have hlo : d.outAt f r k < (a : ℝ) * ℓ := by
      have h1 : d.outAt f r (hostCutSample m f ℓ r d a - 1) < (a : ℝ) * ℓ := hba_a.2.1
      rwa [hka] at h1
    have hhi : (b : ℝ) * ℓ ≤ d.outAt f r (k + 1) := by
      have h1 : hostCutSample m f ℓ r d b = k + 1 := by omega
      have := hba_b.2.2.1
      -- Wait: `le_outAt_outSampleFromM` gives `b * ℓ ≤ outAt (k + 1)`.
      have h2 := le_outAt_outSampleFromM hd r ((b : ℝ) * ℓ)
      change (b : ℝ) * ℓ ≤ d.outAt f r (hostCutSample m f ℓ r d b) at h2
      rwa [h1] at h2
    have hcast : (A.card : ℝ) ≤ ((b - a : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
    rw [Nat.cast_sub hab] at hcast
    nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero, zero_mul]
    have hstep := (hd.outAt_succ_sub_bounds r k).1
    have hpos : 0 < Real.exp (-m.clockTolerance) / m.rate :=
      div_pos (Real.exp_pos _) m.rate_pos
    linarith

/-- Bounding `stormUnreadyDeficit` by `((Δ₀ + ℓ) * C_lvl) * missedBefore (plays r) K`. -/
theorem stormUnreadyDeficit_le_missed [DecidableEq H] {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Regular f) {C_lvl ℓ : ℝ} (hC : 0 ≤ C_lvl) (hℓ : 0 < ℓ) (r : Fin R)
    (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ)
    {J₀ J₁ K : ℕ} (hJ₀ : d.captureAt f (m.devBlockSize none - 1) < ((J₀ + 1 : ℕ) : ℝ) * ℓ)
    (hout0 : d.outAt f r 0 < (J₀ : ℝ) * ℓ)
    (hJ₁K : (J₁ : ℝ) * ℓ ≤ d.outAt f r K) :
    stormUnreadyDeficit m f C_lvl ℓ r S J₀ J₁ d
      ≤ ENNReal.ofReal ((Real.exp m.clockTolerance / m.rate + ℓ) * C_lvl)
          * ∑ k ∈ Finset.range K, (missedAt (playsSG S G d r) k : ℝ≥0∞) := by
  classical
  let U : Finset ℕ := (Finset.Ico J₀ J₁).filter fun j => d ∉ readyHostSet S m f ℓ r j
  have hmap_k : ∀ j ∈ U, hostCutSample m f ℓ r d j - 1 ∈ Finset.range K
      ∧ d ∉ S r (hostCutSample m f ℓ r d j - 1) ∧ d.outAt f r 0 < (j : ℝ) * ℓ := by
    intro j hj
    have hm := Finset.mem_filter.mp hj
    have hj_lo : J₀ ≤ j := (Finset.mem_Ico.mp hm.1).1
    have hj_hi : j < J₁ := (Finset.mem_Ico.mp hm.1).2
    have hcap : d.captureAtM f (m.devBlockSize none - 1) < ((j + 1 : ℕ) : ℝ) * ℓ := by
      rw [Draw.captureAtM_eq hd]
      have : ((J₀ + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_right hj_lo 1
      nlinarith
    have houtj : d.outAt f r 0 < (j : ℝ) * ℓ := by
      have : (J₀ : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_lo
      nlinarith
    have houtjM : d.outAtM f r 0 < (j : ℝ) * ℓ := by rwa [Draw.outAtM_eq hd]
    have hnotS : d ∉ S r (hostCutSample m f ℓ r d j - 1) := fun hS =>
      hm.2 ⟨hcap, houtjM, hS⟩
    have hkb := outSampleFromM_bounds hd r houtj
    have hlt_out : d.outAt f r (hostCutSample m f ℓ r d j - 1) < d.outAt f r K := by
      have h1 : d.outAt f r (hostCutSample m f ℓ r d j - 1) < (j : ℝ) * ℓ := hkb.2.1
      have : (j : ℝ) * ℓ < (J₁ : ℝ) * ℓ := mul_lt_mul_of_pos_right (by exact_mod_cast hj_hi) hℓ
      linarith
    have hstrict : StrictMono (d.outAt f r) := fun a b hab =>
      hd.deviceTime_strict (some (m.device r)) _
        (div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) m.rate_pos)
    exact ⟨Finset.mem_range.mpr (hstrict.lt_iff_lt.mp hlt_out), hnotS, houtj⟩
  have hdef : stormUnreadyDeficit m f C_lvl ℓ r S J₀ J₁ d
      = ∑ _j ∈ U, ENNReal.ofReal (ℓ * C_lvl) := by
    unfold stormUnreadyDeficit U
    rw [Finset.sum_filter]
  rw [hdef, Finset.mul_sum]
  have hfib : (∑ _j ∈ U, ENNReal.ofReal (ℓ * C_lvl))
      = ∑ k ∈ Finset.range K,
          ((U.filter fun j => hostCutSample m f ℓ r d j - 1 = k).card : ℝ≥0∞)
            * ENNReal.ofReal (ℓ * C_lvl) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun j => hostCutSample m f ℓ r d j - 1)
      (fun j hj => (hmap_k j hj).1)]
    refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hfib]
  refine Finset.sum_le_sum fun k _ => ?_
  set Fk := U.filter fun j => hostCutSample m f ℓ r d j - 1 = k
  by_cases hne : Fk.Nonempty
  · obtain ⟨j₀, hj₀⟩ := hne
    have hnotS : d ∉ S r k := by
      have h1 := (hmap_k j₀ (Finset.mem_filter.mp hj₀).1).2.1
      rwa [(Finset.mem_filter.mp hj₀).2] at h1
    have hmiss : (missedAt (playsSG S G d r) k : ℝ≥0∞) = 1 := by
      simp [missedAt, playsSG, hnotS]
    rw [hmiss, mul_one]
    have hcard := card_hostCutSample_fiber_mul_le hd hℓ r Fk k fun j hj =>
      ⟨(hmap_k j (Finset.mem_filter.mp hj).1).2.2, (Finset.mem_filter.mp hj).2⟩
    have hstep := (hd.outAt_succ_sub_bounds r k).2
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard_le : (Fk.card : ℝ) * ℓ ≤ Real.exp m.clockTolerance / m.rate + ℓ := by linarith
    nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact zero_le

open Classical in
/-- **Single-tier cell packing inequality (`storm_single_tier_packing`):**
packs ready cells on `[J₀, J₁)` into `bufLevelSumSG` + ready `stormRateCurveFixed` sum,
losing at most `K * ℓ * C_lvl`. -/
theorem storm_single_tier_packing [DecidableEq H] {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Regular f) (c : Weights) {wM wD u C_cap C_lvl ℓ D₀ : ℝ} {M : ℕ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (_hC : 0 ≤ C_lvl) (hℓ : 0 < ℓ) (r : Fin R)
    (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ)
    {J₀ J₁ J : ℕ} (_hJ₀J₁ : J₀ ≤ J₁) (hJ₁J : J₁ ≤ J) :
    let K := outSampleFromM m f d r ((J : ℝ) * ℓ + f.roundTrip m.sender (m.host r))
    let V := stormFloorVal m f c wM wD u C_cap C_lvl ℓ M D₀ r
    (∑ j ∈ Finset.Ico J₀ J₁, if d ∈ readyHostSet S m f ℓ r j then ENNReal.ofReal ℓ * V else 0)
      ≤ bufLevelSumSG m f c C_lvl S G r
          (fun d' => outSampleFromM m f d' r ((J : ℝ) * ℓ + f.roundTrip m.sender (m.host r))) d
        + (∑ j ∈ Finset.range J, if d ∈ readyHostSet S m f ℓ r j then
            ENNReal.ofReal ℓ
              * stormRateCurveFixed m f wM wD u C_cap ℓ M D₀ r (bufHostAt G m f ℓ r j d)
          else 0)
        + ENNReal.ofReal ((K : ℝ) * ℓ * C_lvl) := by
  dsimp only
  set Rtt := f.roundTrip m.sender (m.host r)
  set K := outSampleFromM m f d r ((J : ℝ) * ℓ + Rtt)
  set V := stormFloorVal m f c wM wD u C_cap C_lvl ℓ M D₀ r
  set δ := d.split m.sender (m.host r) * Rtt
  have hδ_mem : δ ∈ Set.Icc (0 : ℝ) Rtt := by
    have hs := hd.split_mem m.sender (m.host r)
    exact ⟨mul_nonneg hs.1.le (f.roundTrip_pos _ _).le, by
      dsimp only [δ]; nlinarith [hs.2, f.roundTrip_pos m.sender (m.host r)]⟩
  have hV_le : V ≤ ENNReal.ofReal C_lvl := stormFloorVal_le_cap m f c hu1 hℓ.le hu0 M D₀ r
  have hmapK : ∀ j ∈ Finset.range J, d ∈ readyHostSet S m f ℓ r j →
      hostCutSample m f ℓ r d j - 1 ∈ Finset.range K := fun j hj hA => by
    have hjJ : j < J := Finset.mem_range.mp hj
    have hout0 : d.outAt f r 0 < (j : ℝ) * ℓ := by
      have := hA.2.1; rwa [Draw.outAtM_eq hd] at this
    have hlt1 : d.outAt f r (hostCutSample m f ℓ r d j - 1) < (j : ℝ) * ℓ :=
      (outSampleFromM_bounds hd r hout0).2.1
    have hlt2 : (j : ℝ) * ℓ < (J : ℝ) * ℓ + Rtt := by
      have : (j : ℝ) * ℓ < (J : ℝ) * ℓ := mul_lt_mul_of_pos_right (by exact_mod_cast hjJ) hℓ
      linarith [f.roundTrip_pos m.sender (m.host r)]
    have hlt3 : d.outAt f r (hostCutSample m f ℓ r d j - 1) < d.outAt f r K :=
      lt_of_lt_of_le (lt_trans hlt1 hlt2) (le_outAt_outSampleFromM hd r _)
    have hstrict : StrictMono (d.outAt f r) := fun a b hab =>
      hd.deviceTime_strict (some (m.device r)) _
        (div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) m.rate_pos)
    exact Finset.mem_range.mpr (hstrict.lt_iff_lt.mp hlt3)
  let Jint : ℕ → Finset ℕ := fun k =>
    (Finset.Ico J₀ J₁).filter fun j =>
      d ∈ readyHostSet S m f ℓ r j ∧ hostCutSample m f ℓ r d j - 1 = k
  let Jall : ℕ → Finset ℕ := fun k =>
    (Finset.range J).filter fun j =>
      d ∈ readyHostSet S m f ℓ r j ∧ hostCutSample m f ℓ r d j - 1 = k
  have hIco_sub : Finset.Ico J₀ J₁ ⊆ Finset.range J := fun j hj =>
    Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hJ₁J)
  have hLHS : (∑ j ∈ Finset.Ico J₀ J₁,
        if d ∈ readyHostSet S m f ℓ r j then ENNReal.ofReal ℓ * V else 0)
      = ∑ k ∈ Finset.range K, ENNReal.ofReal ((Jint k).card * ℓ) * V := by
    rw [← Finset.sum_filter,
      ← Finset.sum_fiberwise_of_maps_to (g := fun j => hostCutSample m f ℓ r d j - 1)
        (fun j hj => hmapK j (hIco_sub (Finset.mem_filter.mp hj).1) (Finset.mem_filter.mp hj).2)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hfeq : ((Finset.Ico J₀ J₁).filter fun j => d ∈ readyHostSet S m f ℓ r j).filter
        (fun j => hostCutSample m f ℓ r d j - 1 = k) = Jint k := by
      ext j; simp [Jint, and_assoc]
    rw [hfeq, Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast, mul_assoc]
  have hRHS_curv : (∑ j ∈ Finset.range J, if d ∈ readyHostSet S m f ℓ r j then
          ENNReal.ofReal ℓ
            * stormRateCurveFixed m f wM wD u C_cap ℓ M D₀ r (bufHostAt G m f ℓ r j d)
        else 0)
      = ∑ k ∈ Finset.range K,
          ENNReal.ofReal ((Jall k).card * ℓ)
            * stormRateCurveFixed m f wM wD u C_cap ℓ M D₀ r (bufAtM m f d r k (G r k d)) := by
    rw [← Finset.sum_filter,
      ← Finset.sum_fiberwise_of_maps_to (g := fun j => hostCutSample m f ℓ r d j - 1)
        (fun j hj => hmapK j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hfeq : ((Finset.range J).filter fun j => d ∈ readyHostSet S m f ℓ r j).filter
        (fun j => hostCutSample m f ℓ r d j - 1 = k) = Jall k := by
      ext j; simp [Jall, and_assoc]
    rw [hfeq]
    have hcongr : ∑ j ∈ Jall k, ENNReal.ofReal ℓ
          * stormRateCurveFixed m f wM wD u C_cap ℓ M D₀ r (bufHostAt G m f ℓ r j d)
        = ∑ _j ∈ Jall k, ENNReal.ofReal ℓ
          * stormRateCurveFixed m f wM wD u C_cap ℓ M D₀ r (bufAtM m f d r k (G r k d)) :=
      Finset.sum_congr rfl fun j hj => by
        unfold bufHostAt; rw [(Finset.mem_filter.mp hj).2.2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast, mul_assoc]
  rw [hLHS, bufLevelSumSG_eq_finset hd c C_lvl S G r, hRHS_curv]
  have hK_err : ENNReal.ofReal ((K : ℝ) * ℓ * C_lvl)
      = ∑ _k ∈ Finset.range K, ENNReal.ofReal (ℓ * C_lvl) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1; ring
  rw [hK_err, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  set Δt : ℝ := d.outAt f r (k + 1) - d.outAt f r k
  have hΔt0 : 0 ≤ Δt := by
    have := (hd.outAt_succ_sub_bounds r k).1
    have hpos : 0 < Real.exp (-m.clockTolerance) / m.rate := div_pos (Real.exp_pos _) m.rate_pos
    linarith
  have hcard : ((Jint k).card : ℝ) * ℓ ≤ Δt + ℓ :=
    card_hostCutSample_fiber_mul_le hd hℓ r (Jint k) k fun j hj => by
      have hm := Finset.mem_filter.mp hj
      have hout := hm.2.1.2.1; rw [Draw.outAtM_eq hd] at hout
      exact ⟨hout, hm.2.2⟩
  set w' : ℝ := min (((Jint k).card : ℝ) * ℓ) Δt
  have hw'_nn : 0 ≤ w' := le_min (mul_nonneg (Nat.cast_nonneg _) hℓ.le) hΔt0
  have hstepA : ENNReal.ofReal ((Jint k).card * ℓ) * V
      ≤ ENNReal.ofReal w' * V + ENNReal.ofReal (ℓ * C_lvl) := by
    have h1 : ((Jint k).card : ℝ) * ℓ ≤ w' + ℓ := by
      dsimp only [w']; rcases le_total (((Jint k).card : ℝ) * ℓ) Δt with hle | hge
      · rw [min_eq_left hle]; linarith
      · rw [min_eq_right hge]; exact hcard
    calc ENNReal.ofReal ((Jint k).card * ℓ) * V
        ≤ (ENNReal.ofReal w' + ENNReal.ofReal ℓ) * V := by
          rw [← ENNReal.ofReal_add hw'_nn hℓ.le]
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h1) V
      _ = ENNReal.ofReal w' * V + ENNReal.ofReal ℓ * V := add_mul _ _ _
      _ ≤ ENNReal.ofReal w' * V + ENNReal.ofReal (ℓ * C_lvl) := by
          rw [ENNReal.ofReal_mul hℓ.le]
          exact add_le_add le_rfl (mul_le_mul_right hV_le _)
  refine hstepA.trans (add_le_add ?_ le_rfl)
  by_cases hSk : d ∈ S r k
  · rw [ite_eq_left hSk]
    set B := bufAtM m f d r k (G r k d)
    have hV_B : V ≤ ENNReal.ofReal (min (levelPenalty c m.targetLatency δ B) C_lvl)
        + stormRateCurveFixed m f wM wD u C_cap ℓ M D₀ r B :=
      (iInf₂_le δ hδ_mem).trans (iInf₂_le B (bufAtM_nonneg m f d r k _))
    have hw'_le_all : w' ≤ ((Jall k).card : ℝ) * ℓ := by
      have hsub : Jint k ⊆ Jall k := fun j hj => by
        have hm := Finset.mem_filter.mp hj
        exact Finset.mem_filter.mpr ⟨hIco_sub hm.1, hm.2⟩
      exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Finset.card_le_card hsub) hℓ.le)
    calc ENNReal.ofReal w' * V
        ≤ ENNReal.ofReal w' * (ENNReal.ofReal (min (levelPenalty c m.targetLatency δ B) C_lvl)
            + stormRateCurveFixed m f wM wD u C_cap ℓ M D₀ r B) := mul_le_mul_right hV_B _
      _ = ENNReal.ofReal w' * ENNReal.ofReal (min (levelPenalty c m.targetLatency δ B) C_lvl)
          + ENNReal.ofReal w' * stormRateCurveFixed m f wM wD u C_cap ℓ M D₀ r B := mul_add _ _ _
      _ ≤ ENNReal.ofReal (Δt * min (levelPenalty c m.targetLatency δ B) C_lvl)
          + ENNReal.ofReal ((Jall k).card * ℓ)
            * stormRateCurveFixed m f wM wD u C_cap ℓ M D₀ r B := by
          rw [ENNReal.ofReal_mul hΔt0]
          exact add_le_add
            (mul_le_mul_left (ENNReal.ofReal_le_ofReal (min_le_right _ _)) _)
            (mul_le_mul_left (ENNReal.ofReal_le_ofReal hw'_le_all) _)
  · have hJ0 : Jint k = ∅ := Finset.eq_empty_of_forall_notMem fun j hj => by
      have hm := Finset.mem_filter.mp hj
      have hS := hm.2.1.2.2; rw [hm.2.2] at hS; exact hSk hS
    have hw0 : w' = 0 := by
      dsimp only [w']; rw [hJ0, Finset.card_empty, Nat.cast_zero, zero_mul, min_eq_left hΔt0]
    rw [hw0, ENNReal.ofReal_zero, zero_mul]; exact zero_le

/-- Capped per-speaker storm horizon observable. -/
def stormHorizonObs [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights)
    (wM wD C_cap C_lvl ℓ D₀ : ℝ) (M : ℕ) (r : Fin R)
    (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ)
    (J₀ J₁ J : ℕ) (cap : ℝ≥0∞) (d : Draw H R) : ℝ≥0∞ :=
  min (bufLevelSumSG m f c C_lvl S G r
      (fun d' => outSampleFromM m f d' r ((J : ℝ) * ℓ + f.roundTrip m.sender (m.host r))) d
    + stormCapSumSG m f ℓ C_cap M D₀ r wM wD S G J d
    + stormUnreadyDeficit m f C_lvl ℓ r S J₀ J₁ d) cap

theorem measurable_stormHorizonObs [DecidableEq H] (m : Told H R) (f : Member m) (c : Weights)
    (wM wD C_cap C_lvl ℓ D₀ : ℝ) (M : ℕ) (r : Fin R)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k))
    (J₀ J₁ J : ℕ) (cap : ℝ≥0∞) :
    Measurable (stormHorizonObs m f c wM wD C_cap C_lvl ℓ D₀ M r S G J₀ J₁ J cap) :=
  (((measurable_bufLevelSumSG m f c C_lvl hSm hGm r
      (measurable_outSampleFromM f r measurable_const)).add
    (measurable_stormCapSumSG m f ℓ C_cap M D₀ r wM wD hSm hGm J)).add
    (measurable_stormUnreadyDeficit m f C_lvl ℓ r hSm J₀ J₁)).min measurable_const

/-- Pointwise upper bound of `stormHorizonObs` by speaker `r`'s actual accrued cost before `T`. -/
private theorem stormHorizonObs_le_accrued [Fintype H] [DecidableEq H]
    {m : Told H R} {f : Member m} (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    {d : Draw H R} (hd : d.Regular f)
    {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+) (c : Weights)
    {u wM wD C_cap C_lvl ℓ D₀ T : ℝ} {M : ℕ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hC : 0 ≤ C_lvl) (hℓ : 0 < ℓ)
    {r : Fin R} (hr : m.host r ≠ m.sender)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hframes : σ.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    (hplays : ∀ k, σ.plays (drawWorld m f hex d hd) lookahead r k = playsSG S G d r k)
    (hstep : σ.WithinStep (drawWorld m f hex d hd) lookahead u)
    (hoff : ∀ h : H, |d.offset h| ≤ f.offsetRange)
    {J₀ J₁ J : ℕ} (hJ₀J₁ : J₀ ≤ J₁) (hJ₁J : J₁ ≤ J)
    (hJ₀_lo : allStartMax m f hR + Real.exp m.clockTolerance / m.rate < (J₀ : ℝ) * ℓ)
    (hJT : ((J + M : ℕ) : ℝ) * ℓ + f.roundTrip m.sender (m.host r)
        + Real.exp m.clockTolerance / m.rate < T)
    (hwM_budget : wM + (bridgeMissCoeff m.clockTolerance u + Real.exp m.clockTolerance)
        * C_lvl / m.rate + ℓ * C_lvl ≤ (c.missed : ℝ))
    (hwD_budget : wD ≤ (c.discontinuities : ℝ)) (hwM0 : 0 ≤ wM) (cap : ℝ≥0∞) :
    let w := drawWorld m f hex d hd
    let plays := σ.plays w lookahead
    stormHorizonObs m f c wM wD C_cap C_lvl ℓ D₀ M r S G J₀ J₁ J cap d
      ≤ (c.latency : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
            w.latencyAt plays r n
              * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
        + (c.tracking : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
            w.trackingAt plays r n
              * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
        + (c.missed : ℝ≥0∞) * (∑' k, if (w.speaker r).out k < T then
            (missedAt (plays r) k : ℝ≥0∞) else 0)
        + (c.discontinuities : ℝ≥0∞) * (∑' k, if (w.speaker r).out k < T then
            (discontinuityAt (plays r) k : ℝ≥0∞) else 0)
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
  have hΔ₀ : 0 < Δ₀ := div_pos (Real.exp_pos _) m.rate_pos
  have hcap_le : d.captureAt f (m.devBlockSize none - 1) ≤ t0 :=
    (hd.captureAt_block0_le (hoff m.sender)).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hout_abs : |d.outAt f r 0| ≤ t0 :=
    (hd.abs_outAt_zero_le_speakerStartMax r (hoff (m.host r))).trans
      ((Finset.le_sup' (speakerStartMax m f) (Finset.mem_univ r)).trans
        ((le_max_right _ _).trans (le_max_left _ _)))
  have hout0_lt_J0 : d.outAt f r 0 < (J₀ : ℝ) * ℓ := by linarith [(le_abs_self _).trans hout_abs]
  have hout0_lt : d.outAt f r 0 < (J : ℝ) * ℓ + Rtt := by
    have h1 : (J₀ : ℝ) * ℓ ≤ (J : ℝ) * ℓ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hJ₀J₁.trans hJ₁J) hℓ.le
    linarith [f.roundTrip_pos m.sender (m.host r)]
  have hK_lt_T : d.outAt f r K < T := by
    have hkb := (outSampleFromM_bounds hd r hout0_lt).2.2.2
    have hJM : (J : ℝ) * ℓ ≤ ((J + M : ℕ) : ℝ) * ℓ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right J M) hℓ.le
    linarith
  have hM_tsum : ∀ N, (∀ k < N, d.outAt f r k < T) →
      (∑ k ∈ Finset.range N, (missedAt (plays r) k : ℝ≥0∞))
        ≤ ∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0 :=
    fun N hN => by
    calc _ = ∑ k ∈ Finset.range N,
            (if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0) :=
          Finset.sum_congr rfl fun k hk => (ite_eq_left (hN k (Finset.mem_range.mp hk))).symm
      _ ≤ _ := sum_le_tsum _
  have hM_K1_sum : (∑ k ∈ Finset.range (K + 1), (missedAt (plays r) k : ℝ≥0∞))
      ≤ ∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0 :=
    hM_tsum (K + 1) fun k hk => by
      have hle : d.outAt f r k ≤ d.outAt f r K :=
        (hd.deviceTime_strict (some (m.device r)) _).monotone
          (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k ≤ K)) m.rate_pos.le)
      linarith
  have hM_K1 : (missedBefore (plays r) (K + 1) : ℝ≥0∞)
      ≤ ∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0 := by
    unfold missedBefore; push_cast; exact hM_K1_sum
  have hT_pos : 0 < T := by
    have h1 : 0 ≤ ((J + M : ℕ) : ℝ) * ℓ := by positivity
    linarith [hJT, f.roundTrip_pos m.sender (m.host r), hΔ₀]
  have hM_T : (∑ k ∈ Finset.range (outSampleFromM m f d r T), (missedAt (plays r) k : ℝ≥0∞))
      ≤ ∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0 :=
    hM_tsum _ fun k hk => outAt_lt_of_lt_outSampleFromM hd r T hk
  have hD_T : (∑ k ∈ Finset.range (outSampleFromM m f d r T), (discontinuityAt (plays r) k : ℝ≥0∞))
      ≤ ∑' k, if (w.speaker r).out k < T then (discontinuityAt (plays r) k : ℝ≥0∞) else 0 := by
    calc _ = ∑ k ∈ Finset.range (outSampleFromM m f d r T),
            (if (w.speaker r).out k < T then (discontinuityAt (plays r) k : ℝ≥0∞) else 0) :=
          Finset.sum_congr rfl fun k hk =>
            (ite_eq_left (outAt_lt_of_lt_outSampleFromM hd r T (Finset.mem_range.mp hk))).symm
      _ ≤ _ := sum_le_tsum _
  have hplays_eq : playsSG S G d r = plays r := funext fun k => (hplays k).symm
  -- 1) `bufLevelSumSG`
  have h1 : bufLevelSumSG m f c C_lvl S G r
        (fun d' => outSampleFromM m f d' r ((J : ℝ) * ℓ + Rtt)) d
      ≤ (c.latency : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
            w.latencyAt plays r n
              * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
        + (c.tracking : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
            w.trackingAt plays r n
              * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
        + ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
            * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0)
        + ENNReal.ofReal (bridgeRateErr m c C_lvl u * (T + t0))
        + ENNReal.ofReal (bridgeConst m c C_lvl u) := by
    have hbr := sum_buf_level_le_accrued hex hd σ lookahead hu0 hu1 hC hframes hstep hr c hpos
      hK_lt_T.le
    rw [bufLevelSumSG_eq_finset hd c C_lvl S G r]
    have hcongr : (∑ k ∈ Finset.range K, if d ∈ S r k then
          ENNReal.ofReal ((d.outAt f r (k + 1) - d.outAt f r k)
            * min (levelPenalty c m.targetLatency
                (d.split m.sender (m.host r) * Rtt) (bufAtM m f d r k (G r k d))) C_lvl) else 0)
        = ∑ k ∈ Finset.range K, if (plays r k).isSome then
          ENNReal.ofReal ((d.outAt f r (k + 1) - d.outAt f r k)
            * min (levelPenalty c m.targetLatency
                (d.split m.sender (m.host r) * Rtt)
                (bufAtM m f d r k ((plays r k).getD 0))) C_lvl) else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hplays k]; by_cases hS : d ∈ S r k <;> simp [playsSG, hS]
    rw [hcongr]
    refine hbr.trans ?_
    have hrate_le : ENNReal.ofReal (bridgeRateErr m c C_lvl u * max (T - d.outAt f r 0) 0)
        ≤ ENNReal.ofReal (bridgeRateErr m c C_lvl u * (T + t0)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (max_le (by linarith [(abs_le.mp hout_abs).1])
          (by linarith [allStartMax_nonneg m f hR, hT_pos]))
        (bridgeRateErr_nonneg m c hC))
    have hmiss_le : ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate
          * (missedBefore (plays r) (K + 1) : ℝ))
        ≤ ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
          * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0) := by
      rw [ENNReal.ofReal_mul (div_nonneg (mul_nonneg (bridgeMissCoeff_nonneg _ hu1) hC)
          m.rate_pos.le), ENNReal.ofReal_natCast]
      exact mul_le_mul_right hM_K1 _
    gcongr
  -- 2) `stormCapSumSG`
  have h2 : stormCapSumSG m f ℓ C_cap M D₀ r wM wD S G J d
      ≤ ENNReal.ofReal wM
          * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0)
        + ENNReal.ofReal wD * (∑' k,
            if (w.speaker r).out k < T then (discontinuityAt (plays r) k : ℝ≥0∞) else 0) := by
    have hdrop : stormCapSumSG m f ℓ C_cap M D₀ r wM wD S G J d
        ≤ ∑ j ∈ Finset.range J, stormWindowCostSG m f ℓ M D₀ r wM wD S G d j :=
      Finset.sum_le_sum fun j _ => min_le_right _ _
    have hsw := sum_stormWindowCostSG_le hd hℓ D₀ r wM wD S G (J := J) (T := T) (by linarith)
    rw [hplays_eq] at hsw
    exact hdrop.trans (hsw.trans (add_le_add (mul_le_mul_right hM_T _) (mul_le_mul_right hD_T _)))
  -- 3) `stormUnreadyDeficit`
  have h3 : stormUnreadyDeficit m f C_lvl ℓ r S J₀ J₁ d
      ≤ ENNReal.ofReal ((Δ₀ + ℓ) * C_lvl)
          * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0) := by
    have hcapJ0 : d.captureAt f (m.devBlockSize none - 1) < ((J₀ + 1 : ℕ) : ℝ) * ℓ := by
      push_cast; linarith
    have hJ1K : (J₁ : ℝ) * ℓ ≤ d.outAt f r K := by
      have h1' : (J₁ : ℝ) * ℓ ≤ (J : ℝ) * ℓ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hJ₁J) hℓ.le
      linarith [le_outAt_outSampleFromM hd r ((J : ℝ) * ℓ + Rtt),
        f.roundTrip_pos m.sender (m.host r)]
    have hu := stormUnreadyDeficit_le_missed hd hC hℓ r S G hcapJ0 hout0_lt_J0 hJ1K
    rw [hplays_eq] at hu
    refine hu.trans (mul_le_mul_right ?_ _)
    exact (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ K))).trans hM_K1_sum
  have hcomb_M : ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
        + ENNReal.ofReal wM + ENNReal.ofReal ((Δ₀ + ℓ) * C_lvl) ≤ (c.missed : ℝ≥0∞) := by
    have hnn1 : 0 ≤ bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate :=
      div_nonneg (mul_nonneg (bridgeMissCoeff_nonneg _ hu1) hC) m.rate_pos.le
    have hnn3 : 0 ≤ (Δ₀ + ℓ) * C_lvl := mul_nonneg (add_nonneg hΔ₀.le hℓ.le) hC
    rw [← ENNReal.ofReal_add hnn1 hwM0, ← ENNReal.ofReal_add (add_nonneg hnn1 hwM0) hnn3,
      ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    have hrew : (bridgeMissCoeff m.clockTolerance u + Real.exp m.clockTolerance) * C_lvl / m.rate
        = bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate
          + (Real.exp m.clockTolerance / m.rate) * C_lvl := by ring
    dsimp only [Δ₀] at *; linarith
  have hcomb_D : ENNReal.ofReal wD ≤ (c.discontinuities : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hwD_budget
  refine (min_le_left _ _).trans ?_
  calc bufLevelSumSG m f c C_lvl S G r
          (fun d' => outSampleFromM m f d' r ((J : ℝ) * ℓ + Rtt)) d
        + stormCapSumSG m f ℓ C_cap M D₀ r wM wD S G J d
        + stormUnreadyDeficit m f C_lvl ℓ r S J₀ J₁ d
      ≤ ((c.latency : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
              w.latencyAt plays r n
                * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
            + (c.tracking : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
              w.trackingAt plays r n
                * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
            + ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
              * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0)
            + ENNReal.ofReal (bridgeRateErr m c C_lvl u * (T + t0))
            + ENNReal.ofReal (bridgeConst m c C_lvl u))
        + (ENNReal.ofReal wM
              * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0)
            + ENNReal.ofReal wD
              * (∑' k, if (w.speaker r).out k < T then (discontinuityAt (plays r) k : ℝ≥0∞) else 0))
        + ENNReal.ofReal ((Δ₀ + ℓ) * C_lvl)
            * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0) :=
        add_le_add (add_le_add h1 h2) h3
    _ = (c.latency : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
            w.latencyAt plays r n
              * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
        + (c.tracking : ℝ≥0∞) * (∑' n, if w.source.capture n < T then
            w.trackingAt plays r n
              * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
        + (ENNReal.ofReal (bridgeMissCoeff m.clockTolerance u * C_lvl / m.rate)
            + ENNReal.ofReal wM + ENNReal.ofReal ((Δ₀ + ℓ) * C_lvl))
          * (∑' k, if (w.speaker r).out k < T then (missedAt (plays r) k : ℝ≥0∞) else 0)
        + ENNReal.ofReal wD
          * (∑' k, if (w.speaker r).out k < T then (discontinuityAt (plays r) k : ℝ≥0∞) else 0)
        + ENNReal.ofReal (bridgeRateErr m c C_lvl u * (T + t0))
        + ENNReal.ofReal (bridgeConst m c C_lvl u) := by ring
    _ ≤ _ := by gcongr

/-- **Finite-horizon per-speaker storm expectation lower bound (`stormHorizonObs_lintegral_ge`):**
integrates the single-tier packing + spliced per-cell storm expectation over `[J₀, J₁)`. -/
private theorem stormHorizonObs_lintegral_ge [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    {Msg : Type} (σ : Solution H R Msg) (lookahead : ℕ+) (c : Weights)
    {u wM wD C_cap C_lvl ℓ D₀ T : ℝ} {M : ℕ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hwM : 0 ≤ wM) (hwD : 0 ≤ wD)
    (hC : 0 ≤ C_lvl) (hCcap : 0 ≤ C_cap) (hℓ : 0 < ℓ) (hM : 2 ≤ M) (hD₀ : 0 ≤ D₀)
    (r : Fin R) (hframes : σ.CarriesFramesOn fun h dst => h = m.sender ∨ dst = m.sender)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ} {N : Set (Draw H R)}
    (hSm : ∀ r k, MeasurableSet (S r k)) (hGm : ∀ r k, Measurable (G r k))
    (hNm : MeasurableSet N) (hN0 : P (D ⁻¹' N) = 0)
    (hNok : ∀ d (hd : d.Regular f), d.Shaped f → d ∉ N →
      (∀ r' k, σ.plays (drawWorld m f hex d hd) lookahead r' k = playsSG S G d r' k)
      ∧ σ.WithinStep (drawWorld m f hex d hd) lookahead u
      ∧ ∀ h : H, |d.offset h| ≤ f.offsetRange)
    {J₀ J₁ J : ℕ} (hJ₀J₁ : J₀ ≤ J₁) (hJ₁J : J₁ ≤ J)
    (hJ₀_lo : allStartMax m f hR + Real.exp m.clockTolerance / m.rate < (J₀ : ℝ) * ℓ)
    (hJT : ((J + M : ℕ) : ℝ) * ℓ + f.roundTrip m.sender (m.host r)
        + Real.exp m.clockTolerance / m.rate < T) :
    let t0 := allStartMax m f hR
    let Rtt := f.roundTrip m.sender (m.host r)
    let K_ub := 1 + m.rate * Real.exp m.clockTolerance * ((J : ℝ) * ℓ + Rtt + t0)
    let cap := ENNReal.ofReal
      (C_lvl * (T + t0) + (J : ℝ) * C_cap + ((J₁ - J₀ : ℕ) : ℝ) * (ℓ * C_lvl))
    ENNReal.ofReal (((J₁ - J₀ : ℕ) : ℝ) * ℓ)
        * stormFloorVal m f c wM wD u C_cap C_lvl ℓ M D₀ r
      ≤ (∫⁻ ω, stormHorizonObs m f c wM wD C_cap C_lvl ℓ D₀ M r S G J₀ J₁ J cap (D ω) ∂P)
        + ENNReal.ofReal (K_ub * ℓ * C_lvl) := by
  classical
  dsimp only
  have _ := hD.prob
  have hm := hD.aemeasurable
  set t0 := allStartMax m f hR
  set Rtt := f.roundTrip m.sender (m.host r)
  set K_ub := 1 + m.rate * Real.exp m.clockTolerance * ((J : ℝ) * ℓ + Rtt + t0)
  set cap := ENNReal.ofReal
    (C_lvl * (T + t0) + (J : ℝ) * C_cap + ((J₁ - J₀ : ℕ) : ℝ) * (ℓ * C_lvl))
  set V := stormFloorVal m f c wM wD u C_cap C_lvl ℓ M D₀ r
  have hV_le : V ≤ ENNReal.ofReal C_lvl := stormFloorVal_le_cap m f c hu1 hℓ.le hu0 M D₀ r
  set K : Draw H R → ℕ := fun d => outSampleFromM m f d r ((J : ℝ) * ℓ + Rtt)
  let curvSum : Draw H R → ℝ≥0∞ := fun d =>
    ∑ j ∈ Finset.range J, if d ∈ readyHostSet S m f ℓ r j then
      ENNReal.ofReal ℓ * stormRateCurveFixed m f wM wD u C_cap ℓ M D₀ r (bufHostAt G m f ℓ r j d)
    else 0
  have hcurv_m : Measurable curvSum := Finset.measurable_sum _ fun j _ =>
    Measurable.ite (measurableSet_readyHostSet hSm m f ℓ r j)
      (measurable_const.mul ((stormRateCurveFixed_antitone m f hwM hwD hu1 M D₀ r).measurable.comp
        (measurable_bufHostAt hGm m f ℓ r j))) measurable_const
  have hN_ae : ∀ᵐ ω ∂P, D ω ∉ N := by
    rw [ae_iff]; rw [show {ω | ¬ D ω ∉ N} = D ⁻¹' N by ext ω; simp]; exact hN0
  have hae_pack : ∀ᵐ ω ∂P,
      ENNReal.ofReal (((J₁ - J₀ : ℕ) : ℝ) * ℓ) * V
        ≤ bufLevelSumSG m f c C_lvl S G r K (D ω)
          + curvSum (D ω)
          + stormUnreadyDeficit m f C_lvl ℓ r S J₀ J₁ (D ω)
          + ENNReal.ofReal (K_ub * ℓ * C_lvl) := by
    filter_upwards [hD.ae_regular, hN_ae] with ω hd hNotN
    have hoff := (hNok (D ω) hd (hD.shaped ω) hNotN).2.2
    have hout_abs : |(D ω).outAt f r 0| ≤ t0 :=
      (hd.abs_outAt_zero_le_speakerStartMax r (hoff (m.host r))).trans
        ((Finset.le_sup' (speakerStartMax m f) (Finset.mem_univ r)).trans
          ((le_max_right _ _).trans (le_max_left _ _)))
    have hK_le : (K (D ω) : ℝ) ≤ K_ub := by
      have hout0_lt : (D ω).outAt f r 0 < (J : ℝ) * ℓ + Rtt := by
        have h1 : (J₀ : ℝ) * ℓ ≤ (J : ℝ) * ℓ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hJ₀J₁.trans hJ₁J) hℓ.le
        have hΔ0 : 0 < Real.exp m.clockTolerance / m.rate := div_pos (Real.exp_pos _) m.rate_pos
        linarith [(le_abs_self _).trans hout_abs, f.roundTrip_pos m.sender (m.host r)]
      have hkb := outSampleFromM_bounds hd r hout0_lt
      have hlb := (hd.outAt_bounds r (K (D ω) - 1)).1
      have hpos : 0 < m.rate * Real.exp m.clockTolerance := mul_pos m.rate_pos (Real.exp_pos _)
      have hdiv : ((K (D ω) - 1 : ℕ) : ℝ) / (m.rate * Real.exp m.clockTolerance)
          ≤ (J : ℝ) * ℓ + Rtt + t0 := by linarith [(abs_le.mp hout_abs).1, hkb.2.1]
      have hkm1 : ((K (D ω) - 1 : ℕ) : ℝ)
          ≤ m.rate * Real.exp m.clockTolerance * ((J : ℝ) * ℓ + Rtt + t0) := by
        rwa [div_le_iff₀ hpos, mul_comm] at hdiv
      rw [Nat.cast_sub hkb.1, Nat.cast_one] at hkm1
      dsimp only [K_ub]; linarith
    have hsplit : ENNReal.ofReal (((J₁ - J₀ : ℕ) : ℝ) * ℓ) * V
        ≤ (∑ j ∈ Finset.Ico J₀ J₁,
            if D ω ∈ readyHostSet S m f ℓ r j then ENNReal.ofReal ℓ * V else 0)
          + stormUnreadyDeficit m f C_lvl ℓ r S J₀ J₁ (D ω) := by
      have hsum : ENNReal.ofReal (((J₁ - J₀ : ℕ) : ℝ) * ℓ) * V
          = ∑ _j ∈ Finset.Ico J₀ J₁, ENNReal.ofReal ℓ * V := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast, mul_assoc]
      rw [hsum]; unfold stormUnreadyDeficit; rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hmem : D ω ∈ readyHostSet S m f ℓ r j
      · simp [hmem]
      · simp only [hmem, ↓reduceIte, not_false_eq_true, zero_add]
        rw [ENNReal.ofReal_mul hℓ.le]; exact mul_le_mul_right hV_le _
    have hpk := storm_single_tier_packing (wM := wM) (wD := wD) (C_cap := C_cap) (D₀ := D₀)
      (M := M) hd c hu0 hu1 hC hℓ r S G hJ₀J₁ hJ₁J
    dsimp only at hpk
    have hK_enn : ENNReal.ofReal ((K (D ω) : ℝ) * ℓ * C_lvl)
        ≤ ENNReal.ofReal (K_ub * ℓ * C_lvl) :=
      ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg hℓ.le hC])
    calc ENNReal.ofReal (((J₁ - J₀ : ℕ) : ℝ) * ℓ) * V
        ≤ (∑ j ∈ Finset.Ico J₀ J₁,
            if D ω ∈ readyHostSet S m f ℓ r j then ENNReal.ofReal ℓ * V else 0)
          + stormUnreadyDeficit m f C_lvl ℓ r S J₀ J₁ (D ω) := hsplit
      _ ≤ (bufLevelSumSG m f c C_lvl S G r K (D ω) + curvSum (D ω)
            + ENNReal.ofReal (K_ub * ℓ * C_lvl))
          + stormUnreadyDeficit m f C_lvl ℓ r S J₀ J₁ (D ω) :=
        add_le_add (hpk.trans (add_le_add le_rfl hK_enn)) le_rfl
      _ = _ := by ac_rfl
  have hcurv_le : ∫⁻ ω, curvSum (D ω) ∂P
      ≤ ∫⁻ ω, stormCapSumSG m f ℓ C_cap M D₀ r wM wD S G J (D ω) ∂P := by
    unfold curvSum stormCapSumSG
    have hj_m : ∀ j, Measurable fun d : Draw H R => if d ∈ readyHostSet S m f ℓ r j then
          ENNReal.ofReal ℓ
            * stormRateCurveFixed m f wM wD u C_cap ℓ M D₀ r (bufHostAt G m f ℓ r j d)
        else 0 := fun j =>
      Measurable.ite (measurableSet_readyHostSet hSm m f ℓ r j)
        (measurable_const.mul ((stormRateCurveFixed_antitone m f hwM hwD hu1 M D₀ r).measurable.comp
          (measurable_bufHostAt hGm m f ℓ r j))) measurable_const
    have hlhs_sum : (∫⁻ ω, ∑ j ∈ Finset.range J, if D ω ∈ readyHostSet S m f ℓ r j then
          ENNReal.ofReal ℓ
            * stormRateCurveFixed m f wM wD u C_cap ℓ M D₀ r (bufHostAt G m f ℓ r j (D ω))
          else 0 ∂P)
        = ∑ j ∈ Finset.range J, ∫⁻ ω, if D ω ∈ readyHostSet S m f ℓ r j then
            ENNReal.ofReal ℓ
              * stormRateCurveFixed m f wM wD u C_cap ℓ M D₀ r (bufHostAt G m f ℓ r j (D ω))
            else 0 ∂P :=
      lintegral_finsetSum' (Finset.range J) fun j _ => (hj_m j).comp_aemeasurable hm
    have hrhs_sum : (∫⁻ ω, ∑ j ∈ Finset.range J,
          min (ENNReal.ofReal C_cap) (stormWindowCostSG m f ℓ M D₀ r wM wD S G (D ω) j) ∂P)
        = ∑ j ∈ Finset.range J, ∫⁻ ω,
            min (ENNReal.ofReal C_cap) (stormWindowCostSG m f ℓ M D₀ r wM wD S G (D ω) j) ∂P :=
      lintegral_finsetSum' (Finset.range J) fun j _ =>
        (measurable_const.min
          (measurable_stormWindowCostSG m f ℓ M D₀ r wM wD hSm hGm j)).comp_aemeasurable hm
    rw [hlhs_sum, hrhs_sum]
    refine Finset.sum_le_sum fun j _ =>
      lintegral_stormCap_cell_ge hD hex σ lookahead hframes hu0 hu1 hwM hwD hℓ hM hD₀ r
        hSm hGm hNm hN0 (fun d hd hs hnd => ⟨(hNok d hd hs hnd).1, (hNok d hd hs hnd).2.1⟩) j
  have hae_cap : ∀ᵐ ω ∂P,
      bufLevelSumSG m f c C_lvl S G r K (D ω)
        + stormCapSumSG m f ℓ C_cap M D₀ r wM wD S G J (D ω)
        + stormUnreadyDeficit m f C_lvl ℓ r S J₀ J₁ (D ω)
      ≤ stormHorizonObs m f c wM wD C_cap C_lvl ℓ D₀ M r S G J₀ J₁ J cap (D ω) := by
    filter_upwards [hD.ae_regular, hN_ae] with ω hd hNotN
    have hoff := (hNok (D ω) hd (hD.shaped ω) hNotN).2.2
    have hout_abs : |(D ω).outAt f r 0| ≤ t0 :=
      (hd.abs_outAt_zero_le_speakerStartMax r (hoff (m.host r))).trans
        ((Finset.le_sup' (speakerStartMax m f) (Finset.mem_univ r)).trans
          ((le_max_right _ _).trans (le_max_left _ _)))
    have hout0_lt : (D ω).outAt f r 0 < (J : ℝ) * ℓ + Rtt := by
      have h1 : (J₀ : ℝ) * ℓ ≤ (J : ℝ) * ℓ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hJ₀J₁.trans hJ₁J) hℓ.le
      have hΔ0 : 0 < Real.exp m.clockTolerance / m.rate := div_pos (Real.exp_pos _) m.rate_pos
      linarith [(le_abs_self _).trans hout_abs, f.roundTrip_pos m.sender (m.host r)]
    have hK_lt_T : (D ω).outAt f r (K (D ω)) < T := by
      have hkb := (outSampleFromM_bounds hd r hout0_lt).2.2.2
      have hJM : (J : ℝ) * ℓ ≤ ((J + M : ℕ) : ℝ) * ℓ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right J M) hℓ.le
      linarith
    have hb1 : bufLevelSumSG m f c C_lvl S G r K (D ω) ≤ ENNReal.ofReal (C_lvl * (T + t0)) := by
      rw [bufLevelSumSG_eq_finset hd c C_lvl S G r K]
      calc _ ≤ ∑ k ∈ Finset.range (K (D ω)),
              ENNReal.ofReal (((D ω).outAt f r (k + 1) - (D ω).outAt f r k) * C_lvl) :=
            Finset.sum_le_sum fun k _ => by
              split_ifs
              · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (min_le_right _ _) ?_)
                linarith [(hd.outAt_succ_sub_bounds r k).1,
                  div_pos (Real.exp_pos (-m.clockTolerance)) m.rate_pos]
              · exact zero_le
        _ = ENNReal.ofReal (((D ω).outAt f r (K (D ω)) - (D ω).outAt f r 0) * C_lvl) := by
            rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (by
                linarith [(hd.outAt_succ_sub_bounds r k).1,
                  div_pos (Real.exp_pos (-m.clockTolerance)) m.rate_pos]) hC,
              ← Finset.sum_mul, Finset.sum_range_sub ((D ω).outAt f r) (K (D ω))]
        _ ≤ ENNReal.ofReal (C_lvl * (T + t0)) :=
            ENNReal.ofReal_le_ofReal (by nlinarith [(abs_le.mp hout_abs).1])
    have hb2 : stormCapSumSG m f ℓ C_cap M D₀ r wM wD S G J (D ω)
        ≤ ENNReal.ofReal ((J : ℝ) * C_cap) := by
      unfold stormCapSumSG
      calc _ ≤ ∑ _ ∈ Finset.range J, ENNReal.ofReal C_cap :=
            Finset.sum_le_sum fun _ _ => min_le_left _ _
        _ = ENNReal.ofReal ((J : ℝ) * C_cap) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg J)]
    have hb3 := stormUnreadyDeficit_le_cap m f (C_lvl := C_lvl) (ℓ := ℓ) r S J₀ J₁ (D ω)
    unfold stormHorizonObs
    refine le_min le_rfl ((add_le_add (add_le_add hb1 hb2) hb3).trans_eq ?_)
    have hT0 : 0 ≤ T + t0 := by
      have h1 : 0 ≤ ((J + M : ℕ) : ℝ) * ℓ := by positivity
      have h2 : 0 < Real.exp m.clockTolerance / m.rate := div_pos (Real.exp_pos _) m.rate_pos
      linarith [allStartMax_nonneg m f hR, f.roundTrip_pos m.sender (m.host r)]
    rw [← ENNReal.ofReal_add (mul_nonneg hC hT0) (mul_nonneg (Nat.cast_nonneg J) hCcap),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hbuf_m : AEMeasurable (fun ω => bufLevelSumSG m f c C_lvl S G r K (D ω)) P :=
    (measurable_bufLevelSumSG m f c C_lvl hSm hGm r (K := K)
      (measurable_outSampleFromM f r measurable_const)).comp_aemeasurable hm
  have hcurv_aem : AEMeasurable (fun ω => curvSum (D ω)) P := hcurv_m.comp_aemeasurable hm
  have hsc_m : AEMeasurable (fun ω => stormCapSumSG m f ℓ C_cap M D₀ r wM wD S G J (D ω)) P :=
    (measurable_stormCapSumSG m f ℓ C_cap M D₀ r wM wD hSm hGm J).comp_aemeasurable hm
  have hunr_m : AEMeasurable (fun ω => stormUnreadyDeficit m f C_lvl ℓ r S J₀ J₁ (D ω)) P :=
    (measurable_stormUnreadyDeficit m f C_lvl ℓ r hSm J₀ J₁).comp_aemeasurable hm
  have hbc_m : AEMeasurable (fun ω => bufLevelSumSG m f c C_lvl S G r K (D ω) + curvSum (D ω)) P :=
    hbuf_m.add hcurv_aem
  have hbcu_m : AEMeasurable (fun ω => bufLevelSumSG m f c C_lvl S G r K (D ω) + curvSum (D ω)
      + stormUnreadyDeficit m f C_lvl ℓ r S J₀ J₁ (D ω)) P := hbc_m.add hunr_m
  have hbsc_m : AEMeasurable (fun ω => bufLevelSumSG m f c C_lvl S G r K (D ω)
      + stormCapSumSG m f ℓ C_cap M D₀ r wM wD S G J (D ω)) P := hbuf_m.add hsc_m
  calc ENNReal.ofReal (((J₁ - J₀ : ℕ) : ℝ) * ℓ) * V
      = ∫⁻ _ω, ENNReal.ofReal (((J₁ - J₀ : ℕ) : ℝ) * ℓ) * V ∂P := by
        rw [lintegral_const, measure_univ, mul_one]
    _ ≤ ∫⁻ ω, (bufLevelSumSG m f c C_lvl S G r K (D ω) + curvSum (D ω)
          + stormUnreadyDeficit m f C_lvl ℓ r S J₀ J₁ (D ω)
          + ENNReal.ofReal (K_ub * ℓ * C_lvl)) ∂P := lintegral_mono_ae hae_pack
    _ = (∫⁻ ω, bufLevelSumSG m f c C_lvl S G r K (D ω) ∂P)
          + (∫⁻ ω, curvSum (D ω) ∂P)
          + (∫⁻ ω, stormUnreadyDeficit m f C_lvl ℓ r S J₀ J₁ (D ω) ∂P)
          + ENNReal.ofReal (K_ub * ℓ * C_lvl) := by
        rw [lintegral_add_left' hbcu_m, lintegral_add_left' hbc_m,
          lintegral_add_left' hbuf_m, lintegral_const, measure_univ, mul_one]
    _ ≤ (∫⁻ ω, bufLevelSumSG m f c C_lvl S G r K (D ω) ∂P)
          + (∫⁻ ω, stormCapSumSG m f ℓ C_cap M D₀ r wM wD S G J (D ω) ∂P)
          + (∫⁻ ω, stormUnreadyDeficit m f C_lvl ℓ r S J₀ J₁ (D ω) ∂P)
          + ENNReal.ofReal (K_ub * ℓ * C_lvl) :=
        add_le_add (add_le_add (add_le_add le_rfl hcurv_le) le_rfl) le_rfl
    _ = (∫⁻ ω, (bufLevelSumSG m f c C_lvl S G r K (D ω)
          + stormCapSumSG m f ℓ C_cap M D₀ r wM wD S G J (D ω)
          + stormUnreadyDeficit m f C_lvl ℓ r S J₀ J₁ (D ω)) ∂P)
          + ENNReal.ofReal (K_ub * ℓ * C_lvl) := by
        rw [lintegral_add_left' hbsc_m, lintegral_add_left' hbuf_m]
    _ ≤ _ := add_le_add (lintegral_mono_ae hae_cap) le_rfl

private theorem ennreal_limsup_add_le_nat (u v : ℕ → ℝ≥0∞) :
    limsup (fun n => u n + v n) atTop ≤ limsup u atTop + limsup v atTop := by
  rw [Filter.limsup_eq_iInf_iSup_of_nat, Filter.limsup_eq_iInf_iSup_of_nat,
    Filter.limsup_eq_iInf_iSup_of_nat, ENNReal.iInf_add]
  refine le_iInf fun n₁ => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun n₂ => (iInf_le _ (max n₁ n₂)).trans (iSup_le fun k => iSup_le fun hk => ?_)
  exact add_le_add (le_iSup₂_of_le k ((le_max_left n₁ n₂).trans hk) le_rfl)
    (le_iSup₂_of_le k ((le_max_right n₁ n₂).trans hk) le_rfl)

/-- **Long-run medium-storm level lower bound for every `CodedCompared` solution
(`CodedCompared.mediumStorm_level_lower_bound`):**
for any fixed grid parameters `(ℓ, M, D₀, C_cap, C_lvl)`, the speaker-averaged `stormFloorVal`
is a lower bound on `τ.expectedCost + bridgeRateErr(C_lvl) + m.rate * exp κ * ℓ * C_lvl`. -/
theorem CodedCompared.mediumStorm_level_lower_bound [Fintype H] [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {world : Ω → World H R}
    (hW : Holds m f P world) (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hR : 0 < R)
    {lookahead : ℕ+} {c : Weights} {u : ℝ} {Msg : Type} {τ : CodedSolution H R Msg}
    (hτ : CodedCompared m f lookahead c u Msg τ)
    {wM C_cap C_lvl ℓ D₀ : ℝ} {M : ℕ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hwM : 0 ≤ wM)
    (hC : 0 ≤ C_lvl) (hCcap : 0 ≤ C_cap) (hℓ : 0 < ℓ) (hM : 2 ≤ M) (hD₀ : 0 ≤ D₀)
    (hpos : 0 < (c.latency : ℝ) ∨ 0 < (c.tracking : ℝ))
    (hwM_budget : wM + (bridgeMissCoeff m.clockTolerance u + Real.exp m.clockTolerance)
        * C_lvl / m.rate + ℓ * C_lvl ≤ (c.missed : ℝ)) :
    (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        (if m.host r = m.sender then 0
         else stormFloorVal m f c wM (c.discontinuities : ℝ) u C_cap C_lvl ℓ M D₀ r)
      ≤ τ.expectedCost P world lookahead c
        + ENNReal.ofReal (bridgeRateErr m c C_lvl u)
        + ENNReal.ofReal (m.rate * Real.exp m.clockTolerance * ℓ * C_lvl) := by
  classical
  obtain ⟨D, hD, hB⟩ := hW
  have _ := hD.prob
  have hm := hD.aemeasurable
  set σ := τ.toUncoded lookahead
  rw [← τ.toUncoded_expectedCost_eq P world lookahead c]
  have hframes := τ.toUncoded_carriesFramesOn lookahead hτ.carriesFrames
  obtain ⟨S, G, N, hSm, hGm, hNm, hN0, hNok⟩ := exists_measurableSG_of_coded hτ hex
  have hN0P : P (D ⁻¹' N) = 0 := hN0 Ω P D hD
  have hN_ae : ∀ᵐ ω ∂P, D ω ∉ N := by
    rw [ae_iff]; rw [show {ω | ¬ D ω ∉ N} = D ⁻¹' N by ext ω; simp]; exact hN0P
  set t0 := allStartMax m f hR
  set Δ₀ := Real.exp m.clockTolerance / m.rate
  set Rtt_max := maxHostRtt m f
  have ht0_nn : 0 ≤ t0 := allStartMax_nonneg m f hR
  have hΔ₀ : 0 < Δ₀ := div_pos (Real.exp_pos _) m.rate_pos
  have hRtt_pos : 0 < Rtt_max := maxHostRtt_pos m f
  set J₀ : ℕ := ⌊(t0 + Δ₀) / ℓ⌋₊ + 2
  set padJ : ℕ := ⌊(Rtt_max + Δ₀) / ℓ⌋₊ + 2
  let J₁ : ℕ → ℕ := fun n => J₀ + n + 1
  let J : ℕ → ℕ := fun n => J₁ n + padJ
  let T : ℕ → ℝ := fun n => ((J n + M : ℕ) : ℝ) * ℓ + Rtt_max + Δ₀ + 1
  let K_ub : ℕ → ℝ := fun n =>
    1 + m.rate * Real.exp m.clockTolerance * ((J n : ℝ) * ℓ + Rtt_max + t0)
  have hJ₀_lo : t0 + Δ₀ < (J₀ : ℝ) * ℓ := by
    have h1 : (t0 + Δ₀) / ℓ < (J₀ : ℝ) := by
      dsimp only [J₀]; push_cast; linarith [Nat.lt_floor_add_one ((t0 + Δ₀) / ℓ)]
    exact (div_lt_iff₀ hℓ).mp h1
  have hT_tendsto : Tendsto T atTop atTop := by
    have hT_eq : ∀ n,
        T n = (n : ℝ) * ℓ + (((J₀ + 1 + padJ + M : ℕ) : ℝ) * ℓ + Rtt_max + Δ₀ + 1) := by
      intro n; dsimp only [T, J, J₁]; push_cast; ring
    exact (Filter.Tendsto.atTop_add (tendsto_natCast_atTop_atTop.atTop_mul_const hℓ)
      tendsto_const_nhds).congr fun n => (hT_eq n).symm
  have hlim_ratio : Tendsto (fun n : ℕ => (((J₁ n - J₀ : ℕ) : ℝ) * ℓ) / T n) atTop (𝓝 1) := by
    have hc : ∃ C : ℝ, ∀ n : ℕ, T n = (((J₁ n - J₀ : ℕ) : ℝ) * ℓ) + C := by
      refine ⟨((J₀ + padJ + M : ℕ) : ℝ) * ℓ + Rtt_max + Δ₀ + 1, fun n => ?_⟩
      dsimp only [T, J, J₁]
      rw [show J₀ + n + 1 - J₀ = n + 1 by omega]; push_cast; ring
    obtain ⟨C, hC_eq⟩ := hc
    have hrew : ∀ n, (((J₁ n - J₀ : ℕ) : ℝ) * ℓ) / T n = 1 - C / T n := fun n => by
      have hne : T n ≠ 0 := by
        have : 0 < T n := by dsimp only [T]; positivity
        exact this.ne'
      rw [hC_eq n] at hne ⊢; field_simp; ring
    have h1 : Tendsto (fun n => 1 - C / T n) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hT_tendsto)
    rw [sub_zero] at h1
    exact h1.congr fun n => (hrew n).symm
  have hlim_K : Tendsto (fun n : ℕ => (K_ub n * ℓ * C_lvl) / T n) atTop
      (𝓝 (m.rate * Real.exp m.clockTolerance * ℓ * C_lvl)) := by
    set ρ_hi := m.rate * Real.exp m.clockTolerance
    have hJ_rat : Tendsto (fun n : ℕ => ((J n : ℝ) * ℓ) / T n) atTop (𝓝 1) := by
      have hc : ∃ C : ℝ, ∀ n : ℕ, T n = ((J n : ℝ) * ℓ) + C :=
        ⟨(M : ℝ) * ℓ + Rtt_max + Δ₀ + 1, fun n => by dsimp only [T]; push_cast; ring⟩
      obtain ⟨C, hC_eq⟩ := hc
      have hrew : ∀ n, ((J n : ℝ) * ℓ) / T n = 1 - C / T n := fun n => by
        have hne : T n ≠ 0 := by
          have h1 : 0 < T n := by dsimp only [T]; positivity
          exact h1.ne'
        rw [hC_eq n] at hne ⊢; field_simp; ring
      have h1 : Tendsto (fun n => 1 - C / T n) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hT_tendsto)
      rw [sub_zero] at h1
      exact h1.congr fun n => (hrew n).symm
    have hrew : ∀ n, (K_ub n * ℓ * C_lvl) / T n
        = (ρ_hi * ℓ * C_lvl) * (((J n : ℝ) * ℓ) / T n)
          + ((1 + ρ_hi * (Rtt_max + t0)) * ℓ * C_lvl) / T n := fun n => by
      dsimp only [K_ub, ρ_hi]; ring
    simp_rw [hrew]
    simpa only [mul_one, add_zero] using
      (tendsto_const_nhds.mul hJ_rat).add (tendsto_const_nhds.div_atTop hT_tendsto)
  have hJT : ∀ n r, ((J n + M : ℕ) : ℝ) * ℓ + f.roundTrip m.sender (m.host r) + Δ₀ < T n :=
    fun n r => by
    have h3 : f.roundTrip m.sender (m.host r) ≤ Rtt_max := le_maxHostRtt m f (m.host r)
    dsimp only [T]; linarith
  have hT_pos : ∀ n, 1 < T n := fun n => by
    have h1 : 0 ≤ ((J n + M : ℕ) : ℝ) * ℓ := by positivity
    dsimp only [T]; linarith
  let capR : ℕ → ℝ≥0∞ := fun n =>
    ENNReal.ofReal (C_lvl * (T n + t0) + (J n : ℝ) * C_cap + ((J₁ n - J₀ : ℕ) : ℝ) * (ℓ * C_lvl))
  let obs : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        if m.host r = m.sender then 0
        else stormHorizonObs m f c wM (c.discontinuities : ℝ) C_cap C_lvl ℓ D₀ M r S G
          J₀ (J₁ n) (J n) (capR n) (D ω))
      / ENNReal.ofReal (T n)
  have hobs_aem : ∀ n, AEMeasurable (obs n) P := fun n => by
    have hsum : Measurable fun d : Draw H R => ∑ r : Fin R,
        if m.host r = m.sender then (0 : ℝ≥0∞)
        else stormHorizonObs m f c wM (c.discontinuities : ℝ) C_cap C_lvl ℓ D₀ M r S G
          J₀ (J₁ n) (J n) (capR n) d :=
      Finset.measurable_sum _ fun r _ => by
        split_ifs
        · exact measurable_const
        · exact measurable_stormHorizonObs m f c wM (c.discontinuities : ℝ) C_cap C_lvl ℓ D₀ M
            r hSm hGm J₀ (J₁ n) (J n) (capR n)
    exact ((measurable_const.mul hsum).div_const _).comp_aemeasurable hm
  -- Uniform deterministic bound `obs n ω ≤ ENNReal.ofReal M_bd`.
  set M_bd : ℝ := C_lvl * (2 + t0) + C_cap / ℓ + 1
  have hMbd_nn : 0 ≤ M_bd := by positivity
  have hobs_le : ∀ n ω, obs n ω ≤ ENNReal.ofReal M_bd := fun n ω => by
    have hTn0 : 0 < T n := zero_lt_one.trans (hT_pos n)
    have hJℓ : (J n : ℝ) * ℓ ≤ T n := by
      have h1 : (J n : ℝ) * ℓ ≤ ((J n + M : ℕ) : ℝ) * ℓ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right (J n) M) hℓ.le
      dsimp only [T]; linarith
    have hJ_le : (J n : ℝ) ≤ T n / ℓ := (le_div_iff₀ hℓ).mpr hJℓ
    have hdiff_le : ((J₁ n - J₀ : ℕ) : ℝ) * ℓ ≤ T n := by
      have : ((J₁ n - J₀ : ℕ) : ℝ) ≤ (J n : ℝ) := by exact_mod_cast (by dsimp only [J, J₁]; omega)
      nlinarith
    have hcap_le : capR n ≤ ENNReal.ofReal (M_bd * T n) := by
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : C_lvl * (T n + t0) ≤ C_lvl * (1 + t0) * T n := by
        have hTt : T n + t0 ≤ (1 + t0) * T n := by nlinarith [hT_pos n, ht0_nn]
        exact (mul_le_mul_of_nonneg_left hTt hC).trans_eq (by ring)
      have h2 : (J n : ℝ) * C_cap ≤ (C_cap / ℓ) * T n := by
        have := mul_le_mul_of_nonneg_right hJ_le hCcap
        linarith [show T n / ℓ * C_cap = C_cap / ℓ * T n by ring]
      have h3 : ((J₁ n - J₀ : ℕ) : ℝ) * (ℓ * C_lvl) ≤ C_lvl * T n := by nlinarith
      dsimp only [M_bd]; nlinarith
    have hRne : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
    have hRtop : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
    have hsum_le : (∑ r : Fin R, if m.host r = m.sender then (0 : ℝ≥0∞)
          else stormHorizonObs m f c wM (c.discontinuities : ℝ) C_cap C_lvl ℓ D₀ M r S G
            J₀ (J₁ n) (J n) (capR n) (D ω))
        ≤ (R : ℝ≥0∞) * ENNReal.ofReal (M_bd * T n) := by
      calc _ ≤ ∑ _r : Fin R, ENNReal.ofReal (M_bd * T n) := Finset.sum_le_sum fun r _ => by
            split_ifs
            · exact zero_le
            · exact (min_le_right _ _).trans hcap_le
        _ = (R : ℝ≥0∞) * ENNReal.ofReal (M_bd * T n) := by
            simp [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    dsimp only [obs]
    rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hTn0).ne' ENNReal.ofReal_ne_top,
      ← ENNReal.ofReal_mul hMbd_nn]
    calc (R : ℝ≥0∞)⁻¹ * _ ≤ (R : ℝ≥0∞)⁻¹ * ((R : ℝ≥0∞) * ENNReal.ofReal (M_bd * T n)) :=
          mul_le_mul_right hsum_le _
      _ = ENNReal.ofReal (M_bd * T n) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hRne hRtop, one_mul]
  -- Pointwise a.s. `limsup (obs n ω) ≤ σ.cost (world ω) lookahead c + bridgeRateErr`.
  have hcost_ae : ∀ᵐ ω ∂P,
      limsup (fun n => obs n ω) atTop
        ≤ σ.cost (world ω) lookahead c + ENNReal.ofReal (bridgeRateErr m c C_lvl u) := by
    filter_upwards [hD.ae_regular, hN_ae] with ω hd hNotN
    have hs := hD.shaped ω
    have hw_eq : world ω = drawWorld m f hex (D ω) hd := (hB ω).eq_drawWorld hex hd
    have hok := hNok (D ω) hd hs hNotN
    have hpt : ∀ n, obs n ω
        ≤ ((c.latency : ℝ≥0∞) * (world ω).accruedFrames
              ((world ω).latencyCost (σ.plays (world ω) lookahead)) (T n)
            + (c.tracking : ℝ≥0∞) * (world ω).accruedFrames
                ((world ω).trackingCost (σ.plays (world ω) lookahead)) (T n)
            + (c.missed : ℝ≥0∞) * (world ω).accruedOutputs
                (fun r k => (missedAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞)) (T n)
            + (c.discontinuities : ℝ≥0∞) * (world ω).accruedOutputs
                (fun r k => (discontinuityAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞)) (T n))
            / ENNReal.ofReal (T n)
          + ENNReal.ofReal
              ((bridgeRateErr m c C_lvl u * (T n + t0) + bridgeConst m c C_lvl u) / T n) :=
      fun n => by
      have hTn0 : 0 < T n := zero_lt_one.trans (hT_pos n)
      set w := drawWorld m f hex (D ω) hd
      set plays := σ.plays w lookahead
      have hper_r : ∀ r : Fin R,
          (if m.host r = m.sender then (0 : ℝ≥0∞)
           else stormHorizonObs m f c wM (c.discontinuities : ℝ) C_cap C_lvl ℓ D₀ M r S G
             J₀ (J₁ n) (J n) (capR n) (D ω))
          ≤ (c.latency : ℝ≥0∞) * (∑' m', if w.source.capture m' < T n then
                w.latencyAt plays r m'
                  * ENNReal.ofReal (w.source.capture (m' + 1) - w.source.capture m') else 0)
            + (c.tracking : ℝ≥0∞) * (∑' m', if w.source.capture m' < T n then
                w.trackingAt plays r m'
                  * ENNReal.ofReal (w.source.capture (m' + 1) - w.source.capture m') else 0)
            + (c.missed : ℝ≥0∞) * (∑' k,
                if (w.speaker r).out k < T n then (missedAt (plays r) k : ℝ≥0∞) else 0)
            + (c.discontinuities : ℝ≥0∞) * (∑' k,
                if (w.speaker r).out k < T n then (discontinuityAt (plays r) k : ℝ≥0∞) else 0)
            + ENNReal.ofReal (bridgeRateErr m c C_lvl u * (T n + t0) + bridgeConst m c C_lvl u) :=
        fun r => by
        by_cases hr : m.host r = m.sender
        · rw [ite_eq_left hr]; exact zero_le
        · rw [ite_eq_right hr]
          have hrem := stormHorizonObs_le_accrued (C_cap := C_cap) (D₀ := D₀) (M := M) hex hR hd
            σ lookahead c hu0 hu1 hC hℓ hr hpos hframes (hok.1 r) hok.2.1 hok.2.2.2
            (show J₀ ≤ J₁ n by dsimp only [J₁]; omega)
            (show J₁ n ≤ J n by dsimp only [J]; omega) hJ₀_lo (hJT n r) hwM_budget le_rfl hwM
            (capR n)
          dsimp only at hrem
          refine hrem.trans_eq ?_
          rw [add_assoc, ← ENNReal.ofReal_add
            (mul_nonneg (bridgeRateErr_nonneg m c hC) (by linarith))
            (bridgeConst_nonneg m c hC hu1)]
      have hR_sum : (∑ r : Fin R, if m.host r = m.sender then (0 : ℝ≥0∞)
            else stormHorizonObs m f c wM (c.discontinuities : ℝ) C_cap C_lvl ℓ D₀ M r S G
              J₀ (J₁ n) (J n) (capR n) (D ω))
          ≤ (c.latency : ℝ≥0∞) * (∑ r : Fin R, ∑' m', if w.source.capture m' < T n then
                w.latencyAt plays r m'
                  * ENNReal.ofReal (w.source.capture (m' + 1) - w.source.capture m') else 0)
            + (c.tracking : ℝ≥0∞) * (∑ r : Fin R, ∑' m', if w.source.capture m' < T n then
                w.trackingAt plays r m'
                  * ENNReal.ofReal (w.source.capture (m' + 1) - w.source.capture m') else 0)
            + (c.missed : ℝ≥0∞) * (∑ r : Fin R, ∑' k, if (w.speaker r).out k < T n then
                (missedAt (plays r) k : ℝ≥0∞) else 0)
            + (c.discontinuities : ℝ≥0∞) * (∑ r : Fin R, ∑' k, if (w.speaker r).out k < T n then
                (discontinuityAt (plays r) k : ℝ≥0∞) else 0)
            + (R : ℝ≥0∞)
              * ENNReal.ofReal (bridgeRateErr m c C_lvl u * (T n + t0) + bridgeConst m c C_lvl u) :=
        (Finset.sum_le_sum fun r _ => hper_r r).trans_eq (by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul])
      have hlat_eq : (R : ℝ≥0∞)⁻¹ * (∑ r : Fin R, ∑' m', if w.source.capture m' < T n then
            w.latencyAt plays r m'
              * ENNReal.ofReal (w.source.capture (m' + 1) - w.source.capture m') else 0)
          = w.accruedFrames (w.latencyCost plays) (T n) := by
        unfold World.accruedFrames World.latencyCost
        rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
          ← ENNReal.tsum_mul_left]
        congr 1; funext m'
        by_cases hc : w.source.capture m' < T n
        · simp only [ite_eq_left hc, ← Finset.sum_mul, mul_assoc]
        · simp [ite_eq_right hc]
      have htrk_eq : (R : ℝ≥0∞)⁻¹ * (∑ r : Fin R, ∑' m', if w.source.capture m' < T n then
            w.trackingAt plays r m'
              * ENNReal.ofReal (w.source.capture (m' + 1) - w.source.capture m') else 0)
          = w.accruedFrames (w.trackingCost plays) (T n) := by
        unfold World.accruedFrames World.trackingCost
        rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
          ← ENNReal.tsum_mul_left]
        congr 1; funext m'
        by_cases hc : w.source.capture m' < T n
        · simp only [ite_eq_left hc, ← Finset.sum_mul, mul_assoc]
        · simp [ite_eq_right hc]
      have hRne : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
      have hRtop : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
      dsimp only [obs]; rw [hw_eq]
      calc _ ≤ ((R : ℝ≥0∞)⁻¹ * _) / ENNReal.ofReal (T n) :=
            ENNReal.div_le_div_right (mul_le_mul_right hR_sum _) _
        _ = ((c.latency : ℝ≥0∞) * w.accruedFrames (w.latencyCost plays) (T n)
              + (c.tracking : ℝ≥0∞) * w.accruedFrames (w.trackingCost plays) (T n)
              + (c.missed : ℝ≥0∞) * w.accruedOutputs
                  (fun r k => (missedAt (plays r) k : ℝ≥0∞)) (T n)
              + (c.discontinuities : ℝ≥0∞) * w.accruedOutputs
                  (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) (T n)
              + ENNReal.ofReal (bridgeRateErr m c C_lvl u * (T n + t0) + bridgeConst m c C_lvl u))
            / ENNReal.ofReal (T n) := by
            congr 1
            simp only [mul_add]
            rw [mul_left_comm (R : ℝ≥0∞)⁻¹ (c.latency : ℝ≥0∞), hlat_eq,
              mul_left_comm (R : ℝ≥0∞)⁻¹ (c.tracking : ℝ≥0∞), htrk_eq,
              mul_left_comm (R : ℝ≥0∞)⁻¹ (c.missed : ℝ≥0∞),
              mul_left_comm (R : ℝ≥0∞)⁻¹ (c.discontinuities : ℝ≥0∞),
              ← mul_assoc (R : ℝ≥0∞)⁻¹ (R : ℝ≥0∞), ENNReal.inv_mul_cancel hRne hRtop, one_mul]
            rfl
        _ = _ := by
            rw [ENNReal.add_div, ← ENNReal.ofReal_div_of_pos hTn0]
    have herr_lim : Tendsto (fun n => ENNReal.ofReal
          ((bridgeRateErr m c C_lvl u * (T n + t0) + bridgeConst m c C_lvl u) / T n))
        atTop (𝓝 (ENNReal.ofReal (bridgeRateErr m c C_lvl u))) := by
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have hrew : ∀ n, (bridgeRateErr m c C_lvl u * (T n + t0) + bridgeConst m c C_lvl u) / T n
          = bridgeRateErr m c C_lvl u
            + (bridgeRateErr m c C_lvl u * t0 + bridgeConst m c C_lvl u) / T n := fun n => by
        have hne : T n ≠ 0 := (zero_lt_one.trans (hT_pos n)).ne'
        field_simp; ring
      simp_rw [hrew]
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hT_tendsto)
    have hlim_le := limsup_le_limsup (f := atTop) (Filter.Eventually.of_forall hpt)
      (by isBoundedDefault) (by isBoundedDefault)
    have hadd_lim := ennreal_limsup_add_le_nat
      (fun n => ((c.latency : ℝ≥0∞) * (world ω).accruedFrames
            ((world ω).latencyCost (σ.plays (world ω) lookahead)) (T n)
          + (c.tracking : ℝ≥0∞) * (world ω).accruedFrames
              ((world ω).trackingCost (σ.plays (world ω) lookahead)) (T n)
          + (c.missed : ℝ≥0∞) * (world ω).accruedOutputs
              (fun r k => (missedAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞)) (T n)
          + (c.discontinuities : ℝ≥0∞) * (world ω).accruedOutputs
              (fun r k => (discontinuityAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞)) (T n))
          / ENNReal.ofReal (T n))
      (fun n => ENNReal.ofReal
        ((bridgeRateErr m c C_lvl u * (T n + t0) + bridgeConst m c C_lvl u) / T n))
    rw [herr_lim.limsup_eq] at hadd_lim
    refine hlim_le.trans (hadd_lim.trans (add_le_add ?_ le_rfl))
    let gCost : ℝ → ℝ≥0∞ := fun t =>
      (c.sync : ℝ≥0∞) * (world ω).accruedFrames
          ((world ω).syncCost (σ.plays (world ω) lookahead)) t
        + (c.latency : ℝ≥0∞) * (world ω).accruedFrames
            ((world ω).latencyCost (σ.plays (world ω) lookahead)) t
        + (c.tracking : ℝ≥0∞) * (world ω).accruedFrames
            ((world ω).trackingCost (σ.plays (world ω) lookahead)) t
        + (c.roughness : ℝ≥0∞) * (world ω).accruedOutputs
            ((world ω).roughnessCost (σ.plays (world ω) lookahead)) t
        + (c.missed : ℝ≥0∞) * (world ω).accruedOutputs
            (fun r k => (missedAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞)) t
        + (c.discontinuities : ℝ≥0∞) * (world ω).accruedOutputs
            (fun r k => (discontinuityAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞)) t
    have hsub_cost : ∀ n,
        ((c.latency : ℝ≥0∞) * (world ω).accruedFrames
              ((world ω).latencyCost (σ.plays (world ω) lookahead)) (T n)
            + (c.tracking : ℝ≥0∞) * (world ω).accruedFrames
                ((world ω).trackingCost (σ.plays (world ω) lookahead)) (T n)
            + (c.missed : ℝ≥0∞) * (world ω).accruedOutputs
                (fun r k => (missedAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞)) (T n)
            + (c.discontinuities : ℝ≥0∞) * (world ω).accruedOutputs
                (fun r k => (discontinuityAt (σ.plays (world ω) lookahead r) k : ℝ≥0∞)) (T n))
          / ENNReal.ofReal (T n)
        ≤ gCost (T n) / ENNReal.ofReal (T n) := fun n => by
      refine ENNReal.div_le_div_right ?_ _
      dsimp only [gCost]
      have h12 : (c.latency : ℝ≥0∞) * (world ω).accruedFrames
              ((world ω).latencyCost (σ.plays (world ω) lookahead)) (T n)
            + (c.tracking : ℝ≥0∞) * (world ω).accruedFrames
                ((world ω).trackingCost (σ.plays (world ω) lookahead)) (T n)
          ≤ (c.sync : ℝ≥0∞) * (world ω).accruedFrames
                ((world ω).syncCost (σ.plays (world ω) lookahead)) (T n)
            + (c.latency : ℝ≥0∞) * (world ω).accruedFrames
                ((world ω).latencyCost (σ.plays (world ω) lookahead)) (T n)
            + (c.tracking : ℝ≥0∞) * (world ω).accruedFrames
                ((world ω).trackingCost (σ.plays (world ω) lookahead)) (T n)
            + (c.roughness : ℝ≥0∞) * (world ω).accruedOutputs
                ((world ω).roughnessCost (σ.plays (world ω) lookahead)) (T n) :=
        (add_le_add (le_add_self) le_rfl).trans le_self_add
      exact add_le_add (add_le_add h12 le_rfl) le_rfl
    have hlim_sub := limsup_le_limsup (f := atTop) (Filter.Eventually.of_forall hsub_cost)
      (by isBoundedDefault) (by isBoundedDefault)
    exact hlim_sub.trans (by
      change limsup (fun n => gCost (T n) / ENNReal.ofReal (T n)) atTop
        ≤ limsup (fun t : ℝ => gCost t / ENNReal.ofReal t) atTop
      rw [Filter.limsup_eq, Filter.limsup_eq]
      exact sInf_le_sInf fun a ha => hT_tendsto.eventually ha)
  -- Per-`n` expectation lower bound.
  have hexp_ge : ∀ n,
      ENNReal.ofReal ((((J₁ n - J₀ : ℕ) : ℝ) * ℓ) / T n)
          * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              if m.host r = m.sender then 0
              else stormFloorVal m f c wM (c.discontinuities : ℝ) u C_cap C_lvl ℓ M D₀ r)
        ≤ (∫⁻ ω, obs n ω ∂P) + ENNReal.ofReal ((K_ub n * ℓ * C_lvl) / T n) := fun n => by
    have hTn0 : 0 < T n := zero_lt_one.trans (hT_pos n)
    have hper_r : ∀ r : Fin R,
        ENNReal.ofReal (((J₁ n - J₀ : ℕ) : ℝ) * ℓ)
            * (if m.host r = m.sender then 0
               else stormFloorVal m f c wM (c.discontinuities : ℝ) u C_cap C_lvl ℓ M D₀ r)
          ≤ (∫⁻ ω, (if m.host r = m.sender then (0 : ℝ≥0∞)
              else stormHorizonObs m f c wM (c.discontinuities : ℝ) C_cap C_lvl ℓ D₀ M r S G
                J₀ (J₁ n) (J n) (capR n) (D ω)) ∂P)
            + ENNReal.ofReal (K_ub n * ℓ * C_lvl) := fun r => by
      by_cases hr : m.host r = m.sender
      · simp [hr]
      · rw [ite_eq_right hr]; simp_rw [ite_eq_right hr]
        have hge := stormHorizonObs_lintegral_ge hD hex hR σ lookahead c hu0 hu1 hwM
          c.discontinuities.coe_nonneg hC hCcap hℓ hM hD₀ r hframes hSm hGm hNm hN0P
          (fun d hd hs hnd =>
            ⟨(hNok d hd hs hnd).1, (hNok d hd hs hnd).2.1, (hNok d hd hs hnd).2.2.2⟩)
          (show J₀ ≤ J₁ n by dsimp only [J₁]; omega)
          (show J₁ n ≤ J n by dsimp only [J]; omega) hJ₀_lo (hJT n r)
        dsimp only at hge
        have hK_mono : 1 + m.rate * Real.exp m.clockTolerance
              * ((J n : ℝ) * ℓ + f.roundTrip m.sender (m.host r) + t0) ≤ K_ub n := by
          dsimp only [K_ub]
          have h3 := le_maxHostRtt m f (m.host r)
          nlinarith [mul_pos m.rate_pos (Real.exp_pos m.clockTolerance)]
        exact hge.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by
          nlinarith [mul_nonneg hℓ.le hC])))
    -- Sum over `r`, multiply by `(R : ℝ≥0∞)⁻¹`, divide by `ENNReal.ofReal (T n)`.
    have hRne : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
    have hRtop : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
    have hsum_r : ENNReal.ofReal (((J₁ n - J₀ : ℕ) : ℝ) * ℓ)
          * ∑ r : Fin R, (if m.host r = m.sender then 0
              else stormFloorVal m f c wM (c.discontinuities : ℝ) u C_cap C_lvl ℓ M D₀ r)
        ≤ (∫⁻ ω, (∑ r : Fin R, if m.host r = m.sender then (0 : ℝ≥0∞)
            else stormHorizonObs m f c wM (c.discontinuities : ℝ) C_cap C_lvl ℓ D₀ M r S G
              J₀ (J₁ n) (J n) (capR n) (D ω)) ∂P)
          + (R : ℝ≥0∞) * ENNReal.ofReal (K_ub n * ℓ * C_lvl) := by
      rw [Finset.mul_sum]
      calc _ ≤ ∑ r : Fin R, ((∫⁻ ω, (if m.host r = m.sender then (0 : ℝ≥0∞)
                else stormHorizonObs m f c wM (c.discontinuities : ℝ) C_cap C_lvl ℓ D₀ M r S G
                  J₀ (J₁ n) (J n) (capR n) (D ω)) ∂P) + ENNReal.ofReal (K_ub n * ℓ * C_lvl)) :=
            Finset.sum_le_sum fun r _ => hper_r r
        _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← lintegral_finsetSum' _ fun r _ => by
                split_ifs
                · exact aemeasurable_const
                · exact (measurable_stormHorizonObs m f c wM (c.discontinuities : ℝ) C_cap C_lvl
                    ℓ D₀ M r hSm hGm J₀ (J₁ n) (J n) (capR n)).comp_aemeasurable hm]
    have hdiv := ENNReal.div_le_div_right
      (mul_le_mul_right hsum_r (R : ℝ≥0∞)⁻¹) (ENNReal.ofReal (T n))
    refine le_trans ?_ (hdiv.trans_eq ?_)
    · rw [ENNReal.ofReal_div_of_pos hTn0, div_eq_mul_inv, div_eq_mul_inv]
      exact le_of_eq (by ring)
    · rw [mul_add, ← mul_assoc (R : ℝ≥0∞)⁻¹ (R : ℝ≥0∞), ENNReal.inv_mul_cancel hRne hRtop, one_mul,
        ENNReal.add_div, ← ENNReal.ofReal_div_of_pos hTn0]
      congr 1
      dsimp only [obs]
      simp_rw [div_eq_mul_inv]
      rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hTn0).ne'),
        lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hRne)]
  -- Reverse Fatou (`T n → ∞`).
  have hrf := limsup_lintegral_le_of_bounded (μ := P) (M := ENNReal.ofReal M_bd)
    ENNReal.ofReal_ne_top hobs_le hcost_ae
  have hcost_int :
      ∫⁻ ω, (σ.cost (world ω) lookahead c + ENNReal.ofReal (bridgeRateErr m c C_lvl u)) ∂P
      = σ.expectedCost P world lookahead c + ENNReal.ofReal (bridgeRateErr m c C_lvl u) := by
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]; rfl
  rw [hcost_int] at hrf
  have hV_fin : ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        if m.host r = m.sender then 0
        else stormFloorVal m f c wM (c.discontinuities : ℝ) u C_cap C_lvl ℓ M D₀ r) ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hR.ne')) ?_
    refine (ENNReal.sum_lt_top.mpr fun r _ => ?_).ne
    split_ifs
    · exact ENNReal.zero_lt_top
    · exact lt_of_le_of_lt (stormFloorVal_le_cap m f c hu1 hℓ.le hu0 M D₀ r) ENNReal.ofReal_lt_top
  have hlim_LHS : Tendsto (fun n => ENNReal.ofReal ((((J₁ n - J₀ : ℕ) : ℝ) * ℓ) / T n)
        * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            if m.host r = m.sender then 0
            else stormFloorVal m f c wM (c.discontinuities : ℝ) u C_cap C_lvl ℓ M D₀ r))
      atTop (𝓝 ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            if m.host r = m.sender then 0
            else stormFloorVal m f c wM (c.discontinuities : ℝ) u C_cap C_lvl ℓ M D₀ r)) := by
    have h1 : Tendsto (fun n => ENNReal.ofReal ((((J₁ n - J₀ : ℕ) : ℝ) * ℓ) / T n))
        atTop (𝓝 1) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_ratio
    simpa [one_mul] using ENNReal.Tendsto.mul_const h1 (Or.inr hV_fin)
  have hlim_Kerr : Tendsto (fun n => ENNReal.ofReal ((K_ub n * ℓ * C_lvl) / T n)) atTop
      (𝓝 (ENNReal.ofReal (m.rate * Real.exp m.clockTolerance * ℓ * C_lvl))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_K
  calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          (if m.host r = m.sender then 0
           else stormFloorVal m f c wM (c.discontinuities : ℝ) u C_cap C_lvl ℓ M D₀ r)
      = limsup (fun n => ENNReal.ofReal ((((J₁ n - J₀ : ℕ) : ℝ) * ℓ) / T n)
          * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
              if m.host r = m.sender then 0
              else stormFloorVal m f c wM (c.discontinuities : ℝ) u C_cap C_lvl ℓ M D₀ r)) atTop :=
        hlim_LHS.limsup_eq.symm
    _ ≤ limsup (fun n => (∫⁻ ω, obs n ω ∂P) + ENNReal.ofReal ((K_ub n * ℓ * C_lvl) / T n)) atTop :=
        limsup_le_limsup (Filter.Eventually.of_forall hexp_ge)
          (by isBoundedDefault) (by isBoundedDefault)
    _ ≤ limsup (fun n => ∫⁻ ω, obs n ω ∂P) atTop
          + limsup (fun n => ENNReal.ofReal ((K_ub n * ℓ * C_lvl) / T n)) atTop :=
        ennreal_limsup_add_le_nat (fun n => ∫⁻ ω, obs n ω ∂P)
          (fun n => ENNReal.ofReal ((K_ub n * ℓ * C_lvl) / T n))
    _ = limsup (fun n => ∫⁻ ω, obs n ω ∂P) atTop
          + ENNReal.ofReal (m.rate * Real.exp m.clockTolerance * ℓ * C_lvl) := by
        rw [hlim_Kerr.limsup_eq]
    _ ≤ (σ.expectedCost P world lookahead c + ENNReal.ofReal (bridgeRateErr m c C_lvl u))
          + ENNReal.ofReal (m.rate * Real.exp m.clockTolerance * ℓ * C_lvl) :=
        add_le_add hrf le_rfl

end LongRunStormFloor

end Unisono.Solutions.Adaptive

end
