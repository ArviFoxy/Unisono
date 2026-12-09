/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunArqDrainProb
public import Unisono.Solutions.Adaptive.QueueErgodicRate

/-!
# Pointwise Active-Tick Drain, Stride-Coupled Step Jitter, and Exact `1.00×` Sub-Product SLLN

Refines `RunArqDrainProb` along three axes needed for tight unconditional ARQ delivery and ergodic
Cesàro closure on `adaptiveCodedSolutionOfTold`:

* **Section 1 — Pointwise `1 * Δ` telescoping & weighted separated-direction multi-episode drain:**
  - `pointActiveDur` and `paddedInc1`: pointwise active-tick duration (`0 < backlogM X u`) with
    exact `1 * Δ` jump padding (halving the `2 * Δ` padding of interval-level `activeTickDur`).
  - `weighted_backlogM_past_absorb`: absorbs the initial potential `∑ a, w a * Φ_a(t₀ - m * Δ)`
    across all `m` weighted processes (`w a ≥ 1`) with only `1 * Δ` total overhead (eliminating the
    `m * Δ` overhead of `measure_multiEpisode_drain_le`).
  - `measure_weighted_multiEpisode_drain_le`: separated backward/forward weights (`w a ≥ 1` on
    backward ticks, `1` on forward ticks) with exact `1`-prefactor bound
    `ofReal (exp (ψ_fwd * (M_fwd * Δ) - s * (T - Δ)))`.
* **Section 2 — `S`-stride 3-way `redrawn` step-jitter & tiered `ChosenMessages` excursion bounds:**
  - `exact_tail_exp3_le`: closed-form tail of `X₁ + X₂ + X₃ > D` for independent exponentials.
  - `measure_redrawn3_fresh_subproduct_le`: `S`-stride conditioning on Poisson redraw counts for
    three independent `redrawn` step jitters yielding an exact sub-product bound.
* **Section 3 — Exact `1.00×` sub-product SLLN & 1D discrete Vitali maximal covering:**
  - `ae_limsup_avg_le_of_subproduct` and `ae_limsup_avg_le_of_spaced_subproduct`: exact `1.00×`
    almost-sure Cesàro `limsup` bound for any (spaced) sub-product sequence of events.
  - `vitali_1d_card_le`: 1D discrete greedy covering lemma (`|G| ≤ (2 / α) * ∑ 1_bad`), eliminating
    infinite-lookback (`m_back ≥ H_back`) overflow in the Cesàro limit. -/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-! ## Section 1 — Pointwise `1 * Δ` Telescoping & Weighted Separated Multi-Episode Drain -/

section PointwiseWeightedDrain

/-- Pointwise active-tick duration: `Δ` if `0 < backlogM X u`, else `0`. -/
def pointActiveDur (X : Time → ℝ) (Δ : ℝ) (u : Time) : ℝ :=
  if 0 < backlogM X u then Δ else 0

/-- Single-`Δ` padded increment: `dx + Δ` if `0 < dx`, else `0`. -/
def paddedInc1 (X : Time → ℝ) (Δ : ℝ) (u : Time) : ℝ :=
  (X (u + Δ) - X u) + if 0 < X (u + Δ) - X u then Δ else 0

/-- Potential `Φ X Δ u = backlogM X u + (if 0 < backlogM X u then Δ else 0)`. -/
def backlogPot (X : Time → ℝ) (Δ : ℝ) (u : Time) : ℝ :=
  backlogM X u + if 0 < backlogM X u then Δ else 0

theorem backlogPot_nonneg {X : Time → ℝ} (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t)
    {Δ : ℝ} (hΔ : 0 < Δ) (u : Time) : 0 ≤ backlogPot X Δ u := by
  have hb := backlogM_nonneg hright u
  unfold backlogPot; split_ifs <;> linarith

/-- One-step `1 * Δ` telescoping inequality for `pointActiveDur` and `backlogPot`. -/
theorem pointActiveDur_step_le {X : Time → ℝ} (hmono : Monotone X)
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) {Δ : ℝ} (hΔ : 0 < Δ) (u : Time) :
    pointActiveDur X Δ u + backlogPot X Δ (u + Δ)
      ≤ backlogPot X Δ u + paddedInc1 X Δ u := by
  have hb0 : 0 ≤ backlogM X u := backlogM_nonneg hright u
  have hb1 : 0 ≤ backlogM X (u + Δ) := backlogM_nonneg hright (u + Δ)
  have hdx_nn : 0 ≤ X (u + Δ) - X u := sub_nonneg.2 (hmono (by linarith))
  have hrec := backlogM_add_le hmono hright u hΔ.le
  unfold pointActiveDur backlogPot paddedInc1
  by_cases hdx : 0 < X (u + Δ) - X u
  · have hmax : max 0 (backlogM X u - Δ) ≤ backlogM X u := max_le hb0 (by linarith)
    have h1 : (if 0 < backlogM X (u + Δ) then Δ else 0) ≤ Δ := by split_ifs <;> linarith
    rw [ite_eq_left hdx]
    by_cases h0 : 0 < backlogM X u
    · rw [ite_eq_left h0]; linarith
    · rw [ite_eq_right h0]; linarith
  · have hdx0 : X (u + Δ) - X u = 0 := le_antisymm (not_lt.1 hdx) hdx_nn
    rw [hdx0] at hrec ⊢
    simp only [lt_irrefl, ↓reduceIte, add_zero, zero_add] at hrec ⊢
    by_cases h0 : 0 < backlogM X u
    · rw [ite_eq_left h0]
      by_cases hbig : Δ < backlogM X u
      · have h1 : backlogM X (u + Δ) ≤ backlogM X u - Δ := by
          rwa [max_eq_right (by linarith)] at hrec
        have h2 : (if 0 < backlogM X (u + Δ) then Δ else 0) ≤ Δ := by split_ifs <;> linarith
        linarith
      · have h1 : backlogM X (u + Δ) = 0 :=
          le_antisymm (hrec.trans (max_le le_rfl (by linarith))) hb1
        rw [h1, ite_eq_right (lt_irrefl 0)]; linarith
    · have hb0' : backlogM X u = 0 := le_antisymm (not_lt.1 h0) hb0
      have h1 : backlogM X (u + Δ) = 0 :=
        le_antisymm (hrec.trans (by rw [hb0']; exact max_le le_rfl (by linarith))) hb1
      rw [hb0', h1, ite_eq_right (lt_irrefl 0)]; linarith

/-- Telescoping of `pointActiveDur` over `[t₀, t₀ + M * Δ)` keeping the terminal potential `Φ`. -/
theorem pointActiveDur_sum_add_pot_le {X : Time → ℝ} (hmono : Monotone X)
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) (t₀ : Time) {Δ : ℝ} (hΔ : 0 < Δ) (M : ℕ) :
    (∑ k ∈ Finset.range M, pointActiveDur X Δ (t₀ + (k : ℝ) * Δ))
        + backlogPot X Δ (t₀ + (M : ℝ) * Δ)
      ≤ backlogPot X Δ t₀ + ∑ k ∈ Finset.range M, paddedInc1 X Δ (t₀ + (k : ℝ) * Δ) := by
  let t : ℕ → Time := fun k => t₀ + (k : ℝ) * Δ
  have hstep : ∀ k, pointActiveDur X Δ (t k) + backlogPot X Δ (t (k + 1))
      ≤ backlogPot X Δ (t k) + paddedInc1 X Δ (t k) := fun k => by
    have ht1 : t k + Δ = t (k + 1) := by dsimp only [t]; push_cast; ring
    rw [← ht1]; exact pointActiveDur_step_le hmono hright hΔ (t k)
  have hsum := Finset.sum_le_sum (s := Finset.range M) fun k _ => hstep k
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have htel : ∑ k ∈ Finset.range M, backlogPot X Δ (t (k + 1))
        - ∑ k ∈ Finset.range M, backlogPot X Δ (t k)
      = backlogPot X Δ (t M) - backlogPot X Δ (t 0) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_range_sub (fun k => backlogPot X Δ (t k)) M]
  have ht0 : t 0 = t₀ := by simp [t]
  dsimp only [t] at hsum htel ht0
  rw [ht0] at htel
  linarith

/-- Separated backward (`w ≥ 1`) and forward (`1`) telescoping across `t₀` for one process `X`:
the boundary potential `(w - 1) * backlogPot X Δ t₀ ≥ 0` cancels cleanly! -/
theorem pointActiveDur_separated_le {X : Time → ℝ} (hmono : Monotone X)
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) (t₀ : Time) {Δ w : ℝ} (hΔ : 0 < Δ)
    (hw : 1 ≤ w) (m_back M_fwd : ℕ) :
    w * (∑ k ∈ Finset.range m_back, pointActiveDur X Δ (t₀ - (m_back : ℝ) * Δ + (k : ℝ) * Δ))
        + (∑ j ∈ Finset.range M_fwd, pointActiveDur X Δ (t₀ + (j : ℝ) * Δ))
      ≤ w * backlogPot X Δ (t₀ - (m_back : ℝ) * Δ)
        + w * (∑ k ∈ Finset.range m_back, paddedInc1 X Δ (t₀ - ((k + 1 : ℕ) : ℝ) * Δ))
        + (∑ j ∈ Finset.range M_fwd, paddedInc1 X Δ (t₀ + (j : ℝ) * Δ)) := by
  have hb := pointActiveDur_sum_add_pot_le hmono hright (t₀ - (m_back : ℝ) * Δ) hΔ m_back
  have hf := pointActiveDur_sum_add_pot_le hmono hright t₀ hΔ M_fwd
  have ht0 : t₀ - (m_back : ℝ) * Δ + (m_back : ℝ) * Δ = t₀ := by ring
  rw [ht0] at hb
  have hpot_end := backlogPot_nonneg hright hΔ (t₀ + (M_fwd : ℝ) * Δ)
  have hpot_t0 := backlogPot_nonneg hright hΔ t₀
  have hback_eq : ∑ k ∈ Finset.range m_back,
        paddedInc1 X Δ (t₀ - (m_back : ℝ) * Δ + (k : ℝ) * Δ)
      = ∑ k ∈ Finset.range m_back, paddedInc1 X Δ (t₀ - ((k + 1 : ℕ) : ℝ) * Δ) := by
    rw [← Finset.sum_range_reflect (fun k => paddedInc1 X Δ (t₀ - ((k + 1 : ℕ) : ℝ) * Δ)) m_back]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    congr 1
    have hsub : m_back - 1 - k + 1 = m_back - k := by omega
    rw [hsub, Nat.cast_sub hk'.le]; ring
  rw [hback_eq] at hb
  have hwb := mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ w)
  nlinarith

/-- **Zero-`m*Δ` weighted backward-potential absorption (`weighted_backlogM_past_absorb`):**
for `m` monotone right-continuous processes `X : Fin m → Time → ℝ` with weights `w a ≥ 1`,
`0 < Δ`, `β ≤ 1`, and `Y_back k = ∑ a, w a * paddedInc1 (X a) Δ (t₀ - (k + 1) * Δ)`, the entire
weighted initial potential `∑ a, w a * backlogPot (X a) Δ (t₀ - m_back * Δ)` is absorbed into
`⨆ r, ∑ k < r, (Y_back k - β * Δ)` with ONLY `1 * Δ` total overhead (independent of `m` and `w`)! -/
theorem weighted_backlogM_past_absorb {m : ℕ} {X : Fin m → Time → ℝ}
    (hmono : ∀ a, Monotone (X a)) (hright : ∀ a t, ContinuousWithinAt (X a) (Set.Ici t) t)
    {w : Fin m → ℝ} (hw : ∀ a, 1 ≤ w a) (t₀ : Time) {Δ β : ℝ} (hΔ : 0 < Δ) (hβ1 : β ≤ 1)
    (m_back : ℕ) {x : ℝ}
    (hgt : x < (∑ a : Fin m, w a * backlogPot (X a) Δ (t₀ - (m_back : ℝ) * Δ))
      + ∑ k ∈ Finset.range m_back,
          ((∑ a : Fin m, w a * paddedInc1 (X a) Δ (t₀ - ((k + 1 : ℕ) : ℝ) * Δ)) - β * Δ)) :
    ∃ r ≥ 1, x - Δ < ∑ k ∈ Finset.range r,
      ((∑ a : Fin m, w a * paddedInc1 (X a) Δ (t₀ - ((k + 1 : ℕ) : ℝ) * Δ)) - β * Δ) := by
  let Y : ℕ → ℝ := fun k => ∑ a : Fin m, w a * paddedInc1 (X a) Δ (t₀ - ((k + 1 : ℕ) : ℝ) * Δ)
  set t_s : Time := t₀ - (m_back : ℝ) * Δ with ht_s
  set S_m : ℝ := ∑ k ∈ Finset.range m_back, (Y k - β * Δ) with hSm
  let Active : Finset (Fin m) := Finset.univ.filter fun a => 0 < backlogM (X a) t_s
  have hsum_active : (∑ a : Fin m, w a * backlogPot (X a) Δ t_s)
      = ∑ a ∈ Active, w a * (backlogM (X a) t_s + Δ) := by
    rw [← Finset.sum_subset (Finset.subset_univ Active)]
    · refine Finset.sum_congr rfl fun a ha => ?_
      have hpos : 0 < backlogM (X a) t_s := (Finset.mem_filter.1 ha).2
      simp only [backlogPot, ite_eq_left hpos]
    · intro a _ hnot
      have hle : backlogM (X a) t_s ≤ 0 := not_lt.1 fun h => hnot (Finset.mem_filter.2
        ⟨Finset.mem_univ a, h⟩)
      have heq0 : backlogM (X a) t_s = 0 := le_antisymm hle (backlogM_nonneg (hright a) t_s)
      simp only [backlogPot, heq0, lt_irrefl, ↓reduceIte, add_zero, mul_zero]
  by_cases hAne : Active.Nonempty
  · set gap : ℝ := (∑ a ∈ Active, w a * (backlogM (X a) t_s + Δ)) - (x - S_m) with hgap
    have hgap_pos : 0 < gap := by rw [hsum_active] at hgt; linarith
    set W_tot : ℝ := ∑ a ∈ Active, w a with hWtot
    have hW_pos : 0 < W_tot := by
      obtain ⟨a₀, ha₀⟩ := hAne
      calc (0 : ℝ) < 1 := zero_lt_one
        _ ≤ w a₀ := hw a₀
        _ ≤ ∑ a ∈ Active, w a := Finset.single_le_sum (fun b _ => by linarith [hw b]) ha₀
    let ε : ℝ := gap / (2 * W_tot)
    have hε_pos : 0 < ε := div_pos hgap_pos (by linarith)
    -- For each `a ∈ Active`, pick `q_a ≥ 0` achieving `> max 0 (backlogM (X a) t_s - ε)`.
    have hpick : ∀ a ∈ Active, ∃ q : ℚ, 0 ≤ q
        ∧ 0 < X a t_s - X a (t_s - (q : ℝ)) - (q : ℝ)
        ∧ backlogM (X a) t_s - ε < X a t_s - X a (t_s - (q : ℝ)) - (q : ℝ) := by
      intro a ha
      have hpos : 0 < backlogM (X a) t_s := (Finset.mem_filter.1 ha).2
      have hlt : max 0 (backlogM (X a) t_s - ε) < backlogM (X a) t_s :=
        max_lt hpos (by linarith)
      have hlt' : max 0 (backlogM (X a) t_s - ε)
          < ⨆ q : {q : ℚ // 0 ≤ q}, X a t_s - X a (t_s - (q.1 : ℝ)) - (q.1 : ℝ) :=
        (backlogM_eq_iSup (hright a) t_s) ▸ hlt
      have hne : Nonempty {q : ℚ // 0 ≤ q} := ⟨⟨0, le_rfl⟩⟩
      obtain ⟨⟨q, hq0⟩, hq_gt⟩ := exists_lt_of_lt_ciSup hlt'
      exact ⟨q, hq0, lt_of_le_of_lt (le_max_left _ _) hq_gt,
        lt_of_le_of_lt (le_max_right _ _) hq_gt⟩
    choose qA hqA0 hqA_pos hqA_approx using hpick
    let qOf : Fin m → ℝ := fun a => if h : a ∈ Active then (qA a h : ℝ) else 0
    have hqOf_nn : ∀ a, 0 ≤ qOf a := fun a => by
      dsimp only [qOf]; split_ifs with h
      · exact_mod_cast hqA0 a h
      · exact le_rfl
    let q_max : ℝ := Active.sup' hAne qOf
    obtain ⟨a₀, ha₀, hq_eq⟩ := Finset.exists_mem_eq_sup' hAne qOf
    have hq_max_eq : q_max = qOf a₀ := hq_eq
    have hq_max_nn : 0 ≤ q_max := hq_max_eq ▸ hqOf_nn a₀
    have hqOf_le : ∀ a ∈ Active, qOf a ≤ q_max := fun a ha => Finset.le_sup' qOf ha
    let n : ℕ := Nat.floor (q_max / Δ)
    have hn_le : (n : ℝ) * Δ ≤ q_max :=
      (le_div_iff₀ hΔ).1 (Nat.floor_le (div_nonneg hq_max_nn hΔ.le))
    have hq_lt : q_max < ((n + 1 : ℕ) : ℝ) * Δ := by
      have := (div_lt_iff₀ hΔ).1 (Nat.lt_floor_add_one (q_max / Δ))
      simpa [Nat.cast_add, Nat.cast_one] using this
    -- Every `a ∈ Active` jumps in `[m_back, m_back + n + 1)`, paying its OWN `+ Δ`!
    have hproc_pad : ∀ a ∈ Active,
        X a t_s - X a (t_s - qOf a) + Δ
          ≤ ∑ k ∈ Finset.Ico m_back (m_back + n + 1),
              paddedInc1 (X a) Δ (t₀ - ((k + 1 : ℕ) : ℝ) * Δ) := by
      intro a ha
      have hq_def : qOf a = (qA a ha : ℝ) := dite_eq_left ha
      have hle_pt : t₀ - ((m_back + n + 1 : ℕ) : ℝ) * Δ ≤ t_s - qOf a := by
        have := hqOf_le a ha; rw [ht_s]; push_cast at hq_lt ⊢; linarith
      have htel : X a t_s - X a (t₀ - ((m_back + n + 1 : ℕ) : ℝ) * Δ)
          = ∑ k ∈ Finset.Ico m_back (m_back + n + 1),
              (X a (t₀ - (k : ℝ) * Δ) - X a (t₀ - ((k + 1 : ℕ) : ℝ) * Δ)) := by
        have h1 := Finset.sum_Ico_sub (f := fun k : ℕ => -X a (t₀ - (k : ℝ) * Δ))
          (by omega : m_back ≤ m_back + n + 1)
        have h2 : ∑ k ∈ Finset.Ico m_back (m_back + n + 1),
              (-X a (t₀ - ((k + 1 : ℕ) : ℝ) * Δ) - -X a (t₀ - (k : ℝ) * Δ))
            = ∑ k ∈ Finset.Ico m_back (m_back + n + 1),
              (X a (t₀ - (k : ℝ) * Δ) - X a (t₀ - ((k + 1 : ℕ) : ℝ) * Δ)) :=
          Finset.sum_congr rfl fun _ _ => by ring
        rw [ht_s]; linarith
      have hX_pos : 0 < ∑ k ∈ Finset.Ico m_back (m_back + n + 1),
          (X a (t₀ - (k : ℝ) * Δ) - X a (t₀ - ((k + 1 : ℕ) : ℝ) * Δ)) := by
        have hq0 : 0 ≤ qOf a := hqOf_nn a
        have h1 : 0 < X a t_s - X a (t_s - qOf a) := by
          rw [hq_def] at hq0 ⊢; linarith [hqA_pos a ha]
        have h2 : X a t_s - X a (t_s - qOf a)
            ≤ X a t_s - X a (t₀ - ((m_back + n + 1 : ℕ) : ℝ) * Δ) := by
          linarith [hmono a hle_pt]
        linarith
      obtain ⟨k₀, hk₀, hjump⟩ : ∃ k₀ ∈ Finset.Ico m_back (m_back + n + 1),
          0 < X a (t₀ - (k₀ : ℝ) * Δ) - X a (t₀ - ((k₀ + 1 : ℕ) : ℝ) * Δ) := by
        by_contra hall; push Not at hall
        have hle0 : ∑ k ∈ Finset.Ico m_back (m_back + n + 1),
            (X a (t₀ - (k : ℝ) * Δ) - X a (t₀ - ((k + 1 : ℕ) : ℝ) * Δ)) ≤ 0 :=
          Finset.sum_nonpos fun k hk => hall k hk
        linarith
      have hpad_sum : ∑ k ∈ Finset.Ico m_back (m_back + n + 1),
            paddedInc1 (X a) Δ (t₀ - ((k + 1 : ℕ) : ℝ) * Δ)
          = (∑ k ∈ Finset.Ico m_back (m_back + n + 1),
              (X a (t₀ - (k : ℝ) * Δ) - X a (t₀ - ((k + 1 : ℕ) : ℝ) * Δ)))
            + ∑ k ∈ Finset.Ico m_back (m_back + n + 1),
                (if 0 < X a (t₀ - (k : ℝ) * Δ) - X a (t₀ - ((k + 1 : ℕ) : ℝ) * Δ)
                 then Δ else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have heq : t₀ - ((k + 1 : ℕ) : ℝ) * Δ + Δ = t₀ - (k : ℝ) * Δ := by push_cast; ring
        simp only [paddedInc1, heq]
      have hbonus : Δ ≤ ∑ k ∈ Finset.Ico m_back (m_back + n + 1),
          (if 0 < X a (t₀ - (k : ℝ) * Δ) - X a (t₀ - ((k + 1 : ℕ) : ℝ) * Δ) then Δ else 0) := by
        have h1 := Finset.single_le_sum (f := fun k : ℕ =>
            if 0 < X a (t₀ - (k : ℝ) * Δ) - X a (t₀ - ((k + 1 : ℕ) : ℝ) * Δ) then Δ else 0)
          (fun _ _ => by split_ifs <;> linarith) hk₀
        rwa [ite_eq_left hjump] at h1
      have hmono_le : X a t_s - X a (t_s - qOf a)
          ≤ X a t_s - X a (t₀ - ((m_back + n + 1 : ℕ) : ℝ) * Δ) := by
        linarith [hmono a hle_pt]
      linarith
    have hpad_nn : ∀ (a : Fin m) (k : ℕ),
        0 ≤ w a * paddedInc1 (X a) Δ (t₀ - ((k + 1 : ℕ) : ℝ) * Δ) := fun a k => by
      refine mul_nonneg (by linarith [hw a]) ?_
      have hdx : 0 ≤ X a (t₀ - ((k + 1 : ℕ) : ℝ) * Δ + Δ) - X a (t₀ - ((k + 1 : ℕ) : ℝ) * Δ) :=
        sub_nonneg.2 (hmono a (by linarith))
      unfold paddedInc1; split_ifs <;> linarith
    have hY_ico : ∑ a ∈ Active, w a * (X a t_s - X a (t_s - qOf a) + Δ)
        ≤ ∑ k ∈ Finset.Ico m_back (m_back + n + 1), Y k := by
      calc ∑ a ∈ Active, w a * (X a t_s - X a (t_s - qOf a) + Δ)
          ≤ ∑ a ∈ Active, w a * ∑ k ∈ Finset.Ico m_back (m_back + n + 1),
              paddedInc1 (X a) Δ (t₀ - ((k + 1 : ℕ) : ℝ) * Δ) :=
            Finset.sum_le_sum fun a ha =>
              mul_le_mul_of_nonneg_left (hproc_pad a ha) (by linarith [hw a])
        _ = ∑ a ∈ Active, ∑ k ∈ Finset.Ico m_back (m_back + n + 1),
              w a * paddedInc1 (X a) Δ (t₀ - ((k + 1 : ℕ) : ℝ) * Δ) :=
            Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
        _ = ∑ k ∈ Finset.Ico m_back (m_back + n + 1), ∑ a ∈ Active,
              w a * paddedInc1 (X a) Δ (t₀ - ((k + 1 : ℕ) : ℝ) * Δ) := Finset.sum_comm
        _ ≤ ∑ k ∈ Finset.Ico m_back (m_back + n + 1), Y k :=
            Finset.sum_le_sum fun k _ =>
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Active)
                fun a _ _ => hpad_nn a k
    have hq_sum_ge : q_max ≤ ∑ a ∈ Active, w a * qOf a := by
      calc q_max = 1 * qOf a₀ := by rw [one_mul, hq_max_eq]
        _ ≤ w a₀ * qOf a₀ := mul_le_mul_of_nonneg_right (hw a₀) (hqOf_nn a₀)
        _ ≤ ∑ a ∈ Active, w a * qOf a := Finset.single_le_sum
            (fun a _ => mul_nonneg (by linarith [hw a]) (hqOf_nn a)) ha₀
    have happrox_sum : (∑ a ∈ Active, w a * (backlogM (X a) t_s + Δ)) - gap / 2
        < ∑ a ∈ Active, w a * (X a t_s - X a (t_s - qOf a) - qOf a + Δ) := by
      have h1 : ∑ a ∈ Active, w a * (backlogM (X a) t_s - ε + Δ)
          < ∑ a ∈ Active, w a * (X a t_s - X a (t_s - qOf a) - qOf a + Δ) :=
        Finset.sum_lt_sum_of_nonempty hAne fun a ha => by
          have hlt := hqA_approx a ha
          have hq_def : qOf a = (qA a ha : ℝ) := dite_eq_left ha
          rw [hq_def]
          exact mul_lt_mul_of_pos_left (by linarith) (by linarith [hw a])
      have h2 : ∑ a ∈ Active, w a * (backlogM (X a) t_s - ε + Δ)
          = (∑ a ∈ Active, w a * (backlogM (X a) t_s + Δ)) - W_tot * ε := by
        have : ∀ a, w a * (backlogM (X a) t_s - ε + Δ)
            = w a * (backlogM (X a) t_s + Δ) - w a * ε := fun a => by ring
        simp_rw [this, Finset.sum_sub_distrib, ← Finset.sum_mul, hWtot]
      have h3 : W_tot * ε = gap / 2 := by
        dsimp only [ε]; field_simp [hW_pos.ne']
      linarith
    have hsplit_q : ∑ a ∈ Active, w a * (X a t_s - X a (t_s - qOf a) - qOf a + Δ)
        = (∑ a ∈ Active, w a * (X a t_s - X a (t_s - qOf a) + Δ))
          - ∑ a ∈ Active, w a * qOf a := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    have hdrift : β * ((n + 1 : ℕ) : ℝ) * Δ ≤ q_max + Δ := by
      push_cast
      have hnΔ : (0 : ℝ) ≤ (n : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg n) hΔ.le
      have h1 : β * (n : ℝ) * Δ ≤ (n : ℝ) * Δ := by nlinarith
      have h2 : β * Δ ≤ Δ := by nlinarith
      linarith
    have hsum_ico : ∑ k ∈ Finset.Ico m_back (m_back + n + 1), (Y k - β * Δ)
        = (∑ k ∈ Finset.Ico m_back (m_back + n + 1), Y k) - β * ((n + 1 : ℕ) : ℝ) * Δ := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
        show m_back + n + 1 - m_back = n + 1 by omega]; ring
    have hjoin : ∑ k ∈ Finset.range (m_back + n + 1), (Y k - β * Δ)
        = S_m + ∑ k ∈ Finset.Ico m_back (m_back + n + 1), (Y k - β * Δ) := by
      rw [hSm, Finset.sum_range_add_sum_Ico _ (by omega : m_back ≤ m_back + n + 1)]
    refine ⟨m_back + n + 1, by omega, ?_⟩
    rw [hjoin, hsum_ico]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.1 hAne, Finset.sum_empty] at hsum_active
    rw [hsum_active, zero_add] at hgt
    rcases Nat.eq_zero_or_pos m_back with rfl | hm
    · rw [hSm] at hgt
      simp only [Finset.range_zero, Finset.sum_empty] at hgt
      refine ⟨1, le_rfl, ?_⟩
      simp only [Finset.range_one, Finset.sum_singleton]
      have hY0 : 0 ≤ Y 0 := Finset.sum_nonneg fun a _ => mul_nonneg (by linarith [hw a]) (by
        have hdx : 0 ≤ X a (t₀ - ((0 + 1 : ℕ) : ℝ) * Δ + Δ) - X a (t₀ - ((0 + 1 : ℕ) : ℝ) * Δ) :=
          sub_nonneg.2 (hmono a (by linarith))
        unfold paddedInc1; split_ifs <;> linarith)
      dsimp only [Y] at hY0
      nlinarith
    · exact ⟨m_back, hm, by linarith⟩

/-- **Weighted separated-direction multi-episode drain (`measure_weighted_multiEpisode_drain_le`):**
for `m` mutually independent `EpisodeProcess`es `X : Fin m → Ω → Time → ℝ` with backward weights
`w : Fin m → ℝ` (`1 ≤ w a`), forward weight `1`, `0 < s`, `0 < Δ`, `β ≤ 1`,
`SubExpLaw (μ a) (w a * s) (M_b a)` (backward), `SubExpLaw (μ a) s (M_f a)` (forward), and
backward stability `∑ a, lam a * (exp (w a * s * Δ) * M_b a - 1) ≤ s * β`:
the probability that there exists `m_back : ℕ` with
`T + β * (m_back * Δ) < ∑ a, w a * (∑ k < m_back, pointActiveDur ...) + ∑ a, ∑ j < M_fwd, ...`
is at most `ofReal (exp (ψ_fwd * (M_fwd * Δ) - s * (T - Δ)))` with exact prefactor `1` and ONLY
`1 * Δ` overhead (independent of `m` and `w`). -/
theorem measure_weighted_multiEpisode_drain_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {lam : Fin m → ℝ} {μ : Fin m → Measure ℝ}
    {X : Fin m → Ω → Time → ℝ}
    (hEp : ∀ a, EpisodeProcess (lam a) (μ a) (X a) P)
    (hind_proc : iIndepFun X P) (hmX : ∀ a, Measurable (X a))
    {w : Fin m → ℝ} (hw : ∀ a, 1 ≤ w a)
    {s : ℝ} (hs : 0 < s) {M_b M_f : Fin m → ℝ}
    (hsub_b : ∀ a, SubExpLaw (μ a) (w a * s) (M_b a))
    (hsub_f : ∀ a, SubExpLaw (μ a) s (M_f a))
    (t₀ : Time) {Δ β : ℝ} (hΔ : 0 < Δ) (hβ1 : β ≤ 1)
    (hstab : ∑ a : Fin m, lam a * (Real.exp (w a * s * Δ) * M_b a - 1) ≤ s * β)
    (M_fwd : ℕ) (T : ℝ) :
    let ψ_fwd : ℝ := ∑ a : Fin m, lam a * (Real.exp (s * Δ) * M_f a - 1)
    P {ω | ∃ m_back : ℕ,
        T + β * ((m_back : ℝ) * Δ)
          < (∑ a : Fin m, w a * ∑ k ∈ Finset.range m_back,
                pointActiveDur (X a ω) Δ (t₀ - (m_back : ℝ) * Δ + (k : ℝ) * Δ))
            + ∑ a : Fin m, ∑ j ∈ Finset.range M_fwd,
                pointActiveDur (X a ω) Δ (t₀ + (j : ℝ) * Δ)}
      ≤ ENNReal.ofReal (Real.exp (ψ_fwd * ((M_fwd : ℝ) * Δ) - s * (T - Δ))) := by
  intro ψ_fwd
  let ψ_b : ℝ := ∑ a : Fin m, lam a * (Real.exp (w a * s * Δ) * M_b a - 1)
  let Y_back : ℕ → Ω → ℝ := fun k ω =>
    ∑ a : Fin m, w a * paddedInc1 (X a ω) Δ (t₀ - ((k + 1 : ℕ) : ℝ) * Δ)
  let Y_fwd : ℕ → Ω → ℝ := fun j ω =>
    ∑ a : Fin m, paddedInc1 (X a ω) Δ (t₀ + (j : ℝ) * Δ)
  have hm_pad : ∀ (a : Fin m) (u : Time),
      Measurable fun ω => paddedInc1 (X a ω) Δ u := fun a u => by
    have hm1 : Measurable fun ω => X a ω (u + Δ) - X a ω u :=
      ((measurable_pi_apply (u + Δ)).comp (hmX a)).sub ((measurable_pi_apply u).comp (hmX a))
    exact hm1.add (Measurable.ite (measurableSet_lt measurable_const hm1) measurable_const
      measurable_const)
  have hmYb : ∀ k, Measurable (Y_back k) := fun k =>
    Finset.measurable_sum _ fun a _ => measurable_const.mul (hm_pad a _)
  have hmYf : ∀ j, Measurable (Y_fwd j) := fun j =>
    Finset.measurable_sum _ fun a _ => hm_pad a _
  -- Single-process MGF for `paddedInc1` at tilt `θ > 0`
  have hmgf_gen : ∀ (a : Fin m) (u : Time) (θ Ma : ℝ), SubExpLaw (μ a) θ Ma →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * paddedInc1 (X a ω) Δ u)) ∂P
        ≤ ENNReal.ofReal (Real.exp (lam a * Δ * (Real.exp (θ * Δ) * Ma - 1))) := by
    intro a u θ Ma hsub
    have hlaw := (hEp a).law u (u + Δ) (by linarith)
    have hdiff : u + Δ - u = Δ := by ring
    have hcnt : (lam a * (u + Δ - u)).toNNReal
        = ⟨lam a * Δ, mul_nonneg (hEp a).rate_nonneg hΔ.le⟩ := by
      ext; rw [hdiff, Real.coe_toNNReal _ (mul_nonneg (hEp a).rate_nonneg hΔ.le)]; rfl
    rw [hcnt] at hlaw
    let g : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (θ * (x + if 0 < x then Δ else 0)))
    have hmg : Measurable g := ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_id.add
        (Measurable.ite measurableSet_Ioi measurable_const measurable_const))))
    have heq : (fun ω => ENNReal.ofReal (Real.exp (θ * paddedInc1 (X a ω) Δ u)))
        = fun ω => g (X a ω (u + Δ) - X a ω u) := rfl
    rw [heq, ← lintegral_map' hmg.aemeasurable hlaw.aemeasurable, hlaw.map_eq]
    exact pauseLaw_padded_lintegral_exp_le
      ⟨lam a * Δ, mul_nonneg (hEp a).rate_nonneg hΔ.le⟩ hsub hΔ.le
  -- Combined backward MGF at tilt `s`
  have hmgf_back : ∀ k : ℕ,
      ∫⁻ ω, ENNReal.ofReal (Real.exp (s * Y_back k ω)) ∂P ≤ ENNReal.ofReal (Real.exp (ψ_b * Δ))
      := fun k => by
    let u := t₀ - ((k + 1 : ℕ) : ℝ) * Δ
    have hprod_eq : ∀ ω, ENNReal.ofReal (Real.exp (s * Y_back k ω))
        = ∏ a : Fin m, ENNReal.ofReal (Real.exp ((w a * s) * paddedInc1 (X a ω) Δ u)) := fun ω => by
      dsimp only [Y_back, u]
      rw [Finset.mul_sum, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
      refine Finset.prod_congr rfl fun a _ => by congr 2; ring
    simp_rw [hprod_eq]
    have hind_u : iIndepFun (fun a ω =>
        ENNReal.ofReal (Real.exp ((w a * s) * paddedInc1 (X a ω) Δ u))) P :=
      hind_proc.comp
        (fun a x => ENNReal.ofReal (Real.exp ((w a * s) * paddedInc1 x Δ u)))
        (fun a => ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (measurable_const.mul (((measurable_pi_apply (u + Δ)).sub (measurable_pi_apply u)).add
            (Measurable.ite (measurableSet_lt measurable_const
              ((measurable_pi_apply (u + Δ)).sub (measurable_pi_apply u)))
              measurable_const measurable_const)))))
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind_u
      (fun a => ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul (hm_pad a u))))]
    calc ∏ a : Fin m, ∫⁻ ω, ENNReal.ofReal (Real.exp ((w a * s) * paddedInc1 (X a ω) Δ u)) ∂P
        ≤ ∏ a : Fin m,
            ENNReal.ofReal (Real.exp (lam a * Δ * (Real.exp (w a * s * Δ) * M_b a - 1))) :=
          Finset.prod_le_prod fun a _ => hmgf_gen a u (w a * s) (M_b a) (hsub_b a)
      _ = ENNReal.ofReal (∏ a : Fin m,
            Real.exp (lam a * Δ * (Real.exp (w a * s * Δ) * M_b a - 1))) :=
          (ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le).symm
      _ = ENNReal.ofReal (Real.exp (ψ_b * Δ)) := by
          rw [← Real.exp_sum]; congr 2; dsimp only [ψ_b]; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by ring
  -- Combined forward MGF at tilt `s`
  have hmgf_fwd : ∀ j : ℕ,
      ∫⁻ ω, ENNReal.ofReal (Real.exp (s * Y_fwd j ω)) ∂P ≤ ENNReal.ofReal (Real.exp (ψ_fwd * Δ))
      := fun j => by
    let u := t₀ + (j : ℝ) * Δ
    have hprod_eq : ∀ ω, ENNReal.ofReal (Real.exp (s * Y_fwd j ω))
        = ∏ a : Fin m, ENNReal.ofReal (Real.exp (s * paddedInc1 (X a ω) Δ u)) := fun ω => by
      dsimp only [Y_fwd, u]
      rw [Finset.mul_sum, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
    simp_rw [hprod_eq]
    have hind_u : iIndepFun (fun a ω =>
        ENNReal.ofReal (Real.exp (s * paddedInc1 (X a ω) Δ u))) P :=
      hind_proc.comp
        (fun _ x => ENNReal.ofReal (Real.exp (s * paddedInc1 x Δ u)))
        (fun _ => ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (measurable_const.mul (((measurable_pi_apply (u + Δ)).sub (measurable_pi_apply u)).add
            (Measurable.ite (measurableSet_lt measurable_const
              ((measurable_pi_apply (u + Δ)).sub (measurable_pi_apply u)))
              measurable_const measurable_const)))))
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind_u
      (fun a => ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul (hm_pad a u))))]
    calc ∏ a : Fin m, ∫⁻ ω, ENNReal.ofReal (Real.exp (s * paddedInc1 (X a ω) Δ u)) ∂P
        ≤ ∏ a : Fin m,
            ENNReal.ofReal (Real.exp (lam a * Δ * (Real.exp (s * Δ) * M_f a - 1))) :=
          Finset.prod_le_prod fun a _ => hmgf_gen a u s (M_f a) (hsub_f a)
      _ = ENNReal.ofReal (∏ a : Fin m,
            Real.exp (lam a * Δ * (Real.exp (s * Δ) * M_f a - 1))) :=
          (ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le).symm
      _ = ENNReal.ofReal (Real.exp (ψ_fwd * Δ)) := by
          rw [← Real.exp_sum]; congr 2; dsimp only [ψ_fwd]; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by ring
  -- Independence of increments across `ℤ` for each process, then across processes via induction
  let incAt : Fin m → ℤ → Ω → ℝ := fun a z ω =>
    X a ω (t₀ + ((z + 1 : ℤ) : ℝ) * Δ) - X a ω (t₀ + (z : ℝ) * Δ)
  have hm_inc : ∀ (a : Fin m) (z : ℤ), Measurable (incAt a z) := fun a z =>
    ((measurable_pi_apply _).comp (hmX a)).sub ((measurable_pi_apply _).comp (hmX a))
  have hinc_indep_per_proc : ∀ a : Fin m, iIndepFun (incAt a) P := by
    intro a
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    by_cases hSne : S.Nonempty
    · let lo : ℤ := S.min' hSne
      let hi : ℤ := S.max' hSne
      let K : ℕ := (hi - lo + 1).toNat
      have hK_eq : (K : ℤ) = hi - lo + 1 := Int.toNat_of_nonneg (by
        have := Finset.min'_le S hi (Finset.max'_mem S hSne); omega)
      let tGrid : Fin (K + 1) → Time := fun i => t₀ + ((lo + (i.1 : ℤ) : ℤ) : ℝ) * Δ
      have htGrid_mono : Monotone tGrid := fun i j hij => by
        dsimp only [tGrid]
        have h1 : ((lo + (i.1 : ℤ) : ℤ) : ℝ) ≤ ((lo + (j.1 : ℤ) : ℤ) : ℝ) := by
          exact_mod_cast (by omega : lo + (i.1 : ℤ) ≤ lo + (j.1 : ℤ))
        nlinarith
      have hgrid_ind := (hEp a).increments K tGrid htGrid_mono
      have hmem_map : ∀ z ∈ S, ∃ i : Fin K, lo + (i.1 : ℤ) = z := fun z hz => by
        have h1 : lo ≤ z := Finset.min'_le S z hz
        have h2 : z ≤ hi := Finset.le_max' S z hz
        refine ⟨⟨(z - lo).toNat, by omega⟩, ?_⟩
        dsimp only; have := Int.toNat_of_nonneg (show 0 ≤ z - lo by omega); omega
      let emb : S → Fin K := fun z => (hmem_map z.1 z.2).choose
      have hemb_eq : ∀ z : S, lo + ((emb z).1 : ℤ) = z.1 := fun z => (hmem_map z.1 z.2).choose_spec
      have hemb_inj : Function.Injective emb := fun z₁ z₂ h => Subtype.ext (by
        rw [← hemb_eq z₁, ← hemb_eq z₂, h])
      have hinc_match : ∀ z : S,
          (fun ω => X a ω (tGrid (emb z).succ) - X a ω (tGrid (emb z).castSucc)) = incAt a z.1 := by
        intro z; funext ω; dsimp only [tGrid, incAt, Fin.val_succ, Fin.val_castSucc]
        have he1 : lo + ((emb z).1 : ℤ) = z.1 := hemb_eq z
        have he2 : lo + (((emb z).1 + 1 : ℕ) : ℤ) = z.1 + 1 := by omega
        push_cast at he1 he2 ⊢
        rw [show ((lo : ℝ) + ((emb z).1 : ℝ)) = (z.1 : ℝ) by exact_mod_cast he1,
          show ((lo : ℝ) + (((emb z).1 : ℝ) + 1)) = ((z.1 : ℝ) + 1) by exact_mod_cast he2]
      have hind_S : iIndepFun (fun z : S => incAt a z.1) P := by
        have h1 := hgrid_ind.precomp hemb_inj
        convert h1 using 1; funext z; exact (hinc_match z).symm
      have hres := (iIndepFun_iff_measure_inter_preimage_eq_mul.1 hind_S) Finset.univ
        (sets := fun z : S => sets z.1) (fun z _ => hsets z.1 z.2)
      have h1 : (⋂ z ∈ (Finset.univ : Finset S), incAt a z.1 ⁻¹' sets z.1)
          = ⋂ z ∈ S, incAt a z ⁻¹' sets z := by ext ω; simp
      have h2 : ∏ z ∈ (Finset.univ : Finset S), P (incAt a z.1 ⁻¹' sets z.1)
          = ∏ z ∈ S, P (incAt a z ⁻¹' sets z) := by
        simpa using Finset.prod_attach S (fun z => P (incAt a z ⁻¹' sets z))
      rwa [h1, h2] at hres
    · rw [Finset.not_nonempty_iff_eq_empty.1 hSne]; simp
  let pad1 : ℝ → ℝ := fun dx => dx + if 0 < dx then Δ else 0
  have hm_p1 : Measurable pad1 :=
    measurable_id.add (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
  let Z : ℤ → Ω → ℝ := fun z ω =>
    ∑ a : Fin m, (if z < 0 then w a else 1) * pad1 (incAt a z ω)
  have hmZ : ∀ z, Measurable (Z z) := fun z =>
    Finset.measurable_sum _ fun a _ => measurable_const.mul (hm_p1.comp (hm_inc a z))
  have hindZ_sub : ∀ A : Finset (Fin m),
      iIndepFun (fun z ω => ∑ a ∈ A, (if z < 0 then w a else 1) * pad1 (incAt a z ω)) P := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
      intro S sets _
      by_cases h : ∀ i ∈ S, (0 : ℝ) ∈ sets i
      · have h1 : (⋂ i ∈ S, (fun _ : Ω => (0 : ℝ)) ⁻¹' sets i) = Set.univ := by
          ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]; exact h
        have h2 : ∀ i ∈ S, P ((fun _ : Ω => (0 : ℝ)) ⁻¹' sets i) = 1 := fun i hi => by
          have : ((fun _ : Ω => (0 : ℝ)) ⁻¹' sets i) = Set.univ := by ext ω; simp [h i hi]
          rw [this, measure_univ]
        rw [h1, measure_univ, Finset.prod_eq_one h2]
      · push Not at h
        obtain ⟨i₀, hi₀, hnot⟩ := h
        have h0 : ((fun _ : Ω => (0 : ℝ)) ⁻¹' sets i₀) = ∅ := by ext ω; simp [hnot]
        have h1 : (⋂ i ∈ S, (fun _ : Ω => (0 : ℝ)) ⁻¹' sets i) = ∅ :=
          Set.eq_empty_of_subset (Set.biInter_subset_of_mem hi₀) h0
        rw [h1, measure_empty]
        exact (Finset.prod_eq_zero hi₀ (by rw [h0, measure_empty])).symm
    | @insert a A ha ih =>
      let U : ℤ → Ω → ℝ := fun z ω => (if z < 0 then w a else 1) * pad1 (incAt a z ω)
      let V : ℤ → Ω → ℝ := fun z ω =>
        ∑ b ∈ A, (if z < 0 then w b else 1) * pad1 (incAt b z ω)
      have hmU : ∀ z, Measurable (U z) := fun z => measurable_const.mul (hm_p1.comp (hm_inc a z))
      have hmV : ∀ z, Measurable (V z) := fun z =>
        Finset.measurable_sum _ fun b _ => measurable_const.mul (hm_p1.comp (hm_inc b z))
      have hUi : iIndepFun U P :=
        (hinc_indep_per_proc a).comp (fun z dx => (if z < 0 then w a else 1) * pad1 dx)
          (fun _ => measurable_const.mul hm_p1)
      have hUV : IndepFun (fun ω z => U z ω) (fun ω z => V z ω) P := by
        have hdisj : Disjoint ({a} : Set (Fin m)) (A : Set (Fin m)) :=
          Set.disjoint_singleton_left.2 ha
        have hsup := indep_iSup_of_disjoint (fun b => (hmX b).comap_le)
          ((iIndepFun_iff_iIndep _ _ _).1 hind_proc) hdisj
        have hUle : MeasurableSpace.comap (fun ω z => U z ω) inferInstance
            ≤ ⨆ b ∈ ({a} : Set (Fin m)), MeasurableSpace.comap (X b) inferInstance := by
          let mU : MeasurableSpace Ω :=
            ⨆ b ∈ ({a} : Set (Fin m)), MeasurableSpace.comap (X b) inferInstance
          have hmU' : @Measurable Ω (ℤ → ℝ) mU _ (fun ω z => U z ω) :=
            (@measurable_pi_iff _ _ _ mU _).2 fun z => by
              have hmXa : @Measurable Ω (Time → ℝ) mU _ (X a) :=
                Measurable.of_comap_le (le_iSup₂_of_le a rfl le_rfl)
              exact measurable_const.mul (hm_p1.comp (((measurable_pi_apply _).comp hmXa).sub
                ((measurable_pi_apply _).comp hmXa)))
          exact measurable_iff_comap_le.1 hmU'
        have hVle : MeasurableSpace.comap (fun ω z => V z ω) inferInstance
            ≤ ⨆ b ∈ (A : Set (Fin m)), MeasurableSpace.comap (X b) inferInstance := by
          let mV : MeasurableSpace Ω :=
            ⨆ b ∈ (A : Set (Fin m)), MeasurableSpace.comap (X b) inferInstance
          have hmV' : @Measurable Ω (ℤ → ℝ) mV _ (fun ω z => V z ω) :=
            (@measurable_pi_iff _ _ _ mV _).2 fun z => by
              let _ : MeasurableSpace Ω := mV
              exact Finset.measurable_sum A fun b hb => by
                have hmXb : @Measurable Ω (Time → ℝ) mV _ (X b) :=
                  Measurable.of_comap_le (le_iSup₂_of_le b hb le_rfl)
                exact measurable_const.mul (hm_p1.comp (((measurable_pi_apply _).comp hmXb).sub
                  ((measurable_pi_apply _).comp hmXb)))
          exact measurable_iff_comap_le.1 hmV'
        exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hsup hUle) hVle
      have hprod := iIndepFun_prodMk (fun z => (hmU z).aemeasurable)
        (fun z => (hmV z).aemeasurable) hUi ih hUV
      have hadd := hprod.comp (fun _ (p : ℝ × ℝ) => p.1 + p.2)
        (fun _ => measurable_fst.add measurable_snd)
      convert hadd using 1; funext z ω; exact Finset.sum_insert ha
  have hindZ : iIndepFun Z P := hindZ_sub Finset.univ
  have hYb_eq : ∀ k : ℕ, Y_back k = Z (-((k + 1 : ℕ) : ℤ)) := fun k => by
    funext ω; dsimp only [Y_back, Z, pad1, incAt, paddedInc1]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hneg : -((k + 1 : ℕ) : ℤ) < 0 := by omega
    rw [ite_eq_left hneg]
    have h1 : t₀ - ((k + 1 : ℕ) : ℝ) * Δ + Δ = t₀ + (((-((k + 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ)) * Δ := by
      push_cast; ring
    have h2 : t₀ - ((k + 1 : ℕ) : ℝ) * Δ = t₀ + (((-((k + 1 : ℕ) : ℤ) : ℤ) : ℝ)) * Δ := by
      push_cast; ring
    rw [h1, h2]
  have hYf_eq : ∀ j : ℕ, Y_fwd j = Z (j : ℤ) := fun j => by
    funext ω; dsimp only [Y_fwd, Z, pad1, incAt, paddedInc1]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hnn : ¬ ((j : ℤ) < 0) := by omega
    rw [ite_eq_right hnn, one_mul]
    have h1 : t₀ + (j : ℝ) * Δ + Δ = t₀ + (((j : ℤ) + 1 : ℤ) : ℝ) * Δ := by push_cast; ring
    have h2 : ((j : ℤ) : ℝ) = (j : ℝ) := Int.cast_natCast j
    rw [h1, h2]
  have hind_Yb : iIndepFun Y_back P := by
    have hinj : Function.Injective (fun k : ℕ => -((k + 1 : ℕ) : ℤ)) :=
      fun a b h => by dsimp only at h; omega
    have h1 := hindZ.precomp hinj
    convert h1 using 1; funext k; exact hYb_eq k
  let Q_past : Ω → ℝ := fun ω => ⨆ r : ℕ, ∑ k ∈ Finset.range r, (Y_back k ω - β * Δ)
  let W_fut : Ω → ℝ := fun ω => ∑ j ∈ Finset.range M_fwd, Y_fwd j ω
  have hm_Q : Measurable Q_past :=
    Measurable.iSup fun r => Finset.measurable_sum _ fun k _ => (hmYb k).sub measurable_const
  have hm_W : Measurable W_fut := Finset.measurable_sum _ fun j _ => hmYf j
  have hind_QW : IndepFun Q_past W_fut P := by
    have hdisj : Disjoint ({z : ℤ | z < 0} : Set ℤ) ({z : ℤ | 0 ≤ z} : Set ℤ) :=
      Set.disjoint_left.2 fun z (h1 : z < 0) (h2 : 0 ≤ z) => not_le.2 h1 h2
    have hsup := indep_iSup_of_disjoint (fun z => (hmZ z).comap_le)
      ((iIndepFun_iff_iIndep _ _ _).1 hindZ) hdisj
    have hQ_le : MeasurableSpace.comap Q_past inferInstance
        ≤ ⨆ z ∈ ({z : ℤ | z < 0} : Set ℤ), MeasurableSpace.comap (Z z) inferInstance := by
      have hQ_eq : Q_past = fun ω => ⨆ r : ℕ,
          ∑ k ∈ Finset.range r, (Z (-((k + 1 : ℕ) : ℤ)) ω - β * Δ) := by
        funext ω; dsimp only [Q_past]; simp_rw [hYb_eq]
      rw [hQ_eq]
      refine measurable_iff_comap_le.1 (Measurable.iSup fun r => Finset.measurable_sum _ fun k _ =>
        (Measurable.of_comap_le (le_iSup₂_of_le (-((k + 1 : ℕ) : ℤ))
          (show (-((k + 1 : ℕ) : ℤ)) ∈ {z : ℤ | z < 0} by simp only [Set.mem_ofPred_eq]; omega)
          le_rfl)).sub measurable_const)
    have hW_le : MeasurableSpace.comap W_fut inferInstance
        ≤ ⨆ z ∈ ({z : ℤ | 0 ≤ z} : Set ℤ), MeasurableSpace.comap (Z z) inferInstance := by
      have hW_eq : W_fut = fun ω => ∑ j ∈ Finset.range M_fwd, Z (j : ℤ) ω := by
        funext ω; dsimp only [W_fut]; simp_rw [hYf_eq]
      rw [hW_eq]
      refine measurable_iff_comap_le.1 (Finset.measurable_sum _ fun j _ =>
        Measurable.of_comap_le (le_iSup₂_of_le (j : ℤ)
          (show (j : ℤ) ∈ {z : ℤ | 0 ≤ z} by simp only [Set.mem_ofPred_eq]; omega) le_rfl))
    exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hsup hQ_le) hW_le
  have hQ_tail : ∀ x : ℝ, P {ω | x < Q_past ω} ≤ ENNReal.ofReal (Real.exp (-s * x)) := fun x => by
    by_cases hx0 : x ≤ 0
    · refine prob_le_one.trans ?_
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by nlinarith))
    · push Not at hx0
      have hcov : {ω | x < Q_past ω}
          ⊆ {ω | ∃ r ≥ 1, x < ∑ k ∈ Finset.range r, (Y_back k ω - β * Δ)} := fun ω hω => by
        obtain ⟨r, hr⟩ := exists_lt_of_lt_ciSup (show x < ⨆ r : ℕ,
          ∑ k ∈ Finset.range r, (Y_back k ω - β * Δ) from hω)
        rcases Nat.eq_zero_or_pos r with rfl | hrpos
        · simp only [Finset.range_zero, Finset.sum_empty] at hr; linarith
        · exact ⟨r, hrpos, hr⟩
      refine (measure_mono hcov).trans (measure_exists_partialSum_gt_le hind_Yb hmYb hs ?_ x)
      intro k
      refine (hmgf_back k).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith)))
  have hW_mgf : ∫⁻ ω, ENNReal.ofReal (Real.exp (s * W_fut ω)) ∂P
      ≤ ENNReal.ofReal (Real.exp (ψ_fwd * ((M_fwd : ℝ) * Δ))) := by
    have hinj : Function.Injective (fun j : ℕ => (j : ℤ)) :=
      fun a b h => by dsimp only at h; omega
    have hind_Yf : iIndepFun (fun j ω => ENNReal.ofReal (Real.exp (s * Y_fwd j ω))) P := by
      have h1 := (hindZ.precomp hinj).comp
        (fun _ y => ENNReal.ofReal (Real.exp (s * y)))
        (fun _ => ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (measurable_const.mul measurable_id)))
      convert h1 using 1; funext j ω
      exact congrArg (fun f => ENNReal.ofReal (Real.exp (s * f ω))) (hYf_eq j)
    have hprod_W : ∀ ω, ENNReal.ofReal (Real.exp (s * W_fut ω))
        = ∏ j ∈ Finset.range M_fwd, ENNReal.ofReal (Real.exp (s * Y_fwd j ω)) := fun ω => by
      dsimp only [W_fut]
      rw [Finset.mul_sum, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
    simp_rw [hprod_W]
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range M_fwd) _ hind_Yf
      (fun j => ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul (hmYf j))))]
    calc ∏ j ∈ Finset.range M_fwd, ∫⁻ ω, ENNReal.ofReal (Real.exp (s * Y_fwd j ω)) ∂P
        ≤ ∏ _j ∈ Finset.range M_fwd, ENNReal.ofReal (Real.exp (ψ_fwd * Δ)) :=
          Finset.prod_le_prod fun j _ => hmgf_fwd j
      _ = ENNReal.ofReal (Real.exp (ψ_fwd * Δ)) ^ M_fwd := by
          rw [Finset.prod_const, Finset.card_range]
      _ = ENNReal.ofReal (Real.exp (ψ_fwd * ((M_fwd : ℝ) * Δ))) := by
          rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul]
          congr 2; ring
  have hQ_bdd : ∀ᵐ ω ∂P, BddAbove (Set.range fun r : ℕ =>
      ∑ k ∈ Finset.range r, (Y_back k ω - β * Δ)) := by
    have hnb : P {ω | ¬ BddAbove (Set.range fun r : ℕ =>
        ∑ k ∈ Finset.range r, (Y_back k ω - β * Δ))} = 0 := by
      refine le_antisymm ?_ bot_le
      have hsub2 : {ω | ¬ BddAbove (Set.range fun r : ℕ =>
            ∑ k ∈ Finset.range r, (Y_back k ω - β * Δ))}
          ⊆ ⋂ N : ℕ, {ω | ∃ r ≥ 1, ((N + 1 : ℕ) : ℝ)
              < ∑ k ∈ Finset.range r, (Y_back k ω - β * Δ)} := by
        intro ω hω
        refine Set.mem_iInter.2 fun N => ?_
        have hnot : ¬ BddAbove (Set.range fun r : ℕ =>
            ∑ k ∈ Finset.range r, (Y_back k ω - β * Δ)) := hω
        rw [bddAbove_def] at hnot; push Not at hnot
        obtain ⟨_, ⟨r, rfl⟩, hgt⟩ := hnot ((N + 1 : ℕ) : ℝ)
        rcases Nat.eq_zero_or_pos r with rfl | hr
        · simp only [Finset.range_zero, Finset.sum_empty] at hgt
          exact absurd hgt (not_lt.2 (by positivity))
        · exact ⟨r, hr, hgt⟩
      refine (measure_mono hsub2).trans (le_of_forall_pos_le_add fun ε hε => ?_)
      rw [zero_add]
      have htend : Tendsto (fun N : ℕ => ENNReal.ofReal (Real.exp (-s * ((N + 1 : ℕ) : ℝ))))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun N : ℕ => Real.exp (-s * ((N + 1 : ℕ) : ℝ))) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp
            (((tendsto_natCast_atTop_atTop (R := ℝ)).comp
              (tendsto_add_atTop_nat 1)).const_mul_atTop_of_neg (show -s < 0 by linarith))
        simpa [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h1
      obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.1 htend ε hε
      refine (measure_mono (Set.iInter_subset _ N)).trans ?_
      refine (measure_exists_partialSum_gt_le hind_Yb hmYb hs (fun k => ?_) _).trans (hN N le_rfl)
      exact (hmgf_back k).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith)))
    exact ae_iff.2 hnb
  have hcov : {ω | ∃ m_back : ℕ,
        T + β * ((m_back : ℝ) * Δ)
          < (∑ a : Fin m, w a * ∑ k ∈ Finset.range m_back,
                pointActiveDur (X a ω) Δ (t₀ - (m_back : ℝ) * Δ + (k : ℝ) * Δ))
            + ∑ a : Fin m, ∑ j ∈ Finset.range M_fwd,
                pointActiveDur (X a ω) Δ (t₀ + (j : ℝ) * Δ)}
      ≤ᵐ[P] {ω | T - Δ < Q_past ω + W_fut ω} := by
    filter_upwards [hQ_bdd] with ω hbddQ ⟨m_back, hgt⟩
    have hsum_le : (∑ a : Fin m, w a * ∑ k ∈ Finset.range m_back,
            pointActiveDur (X a ω) Δ (t₀ - (m_back : ℝ) * Δ + (k : ℝ) * Δ))
          + (∑ a : Fin m, ∑ j ∈ Finset.range M_fwd,
            pointActiveDur (X a ω) Δ (t₀ + (j : ℝ) * Δ))
        ≤ (∑ a : Fin m, w a * backlogPot (X a ω) Δ (t₀ - (m_back : ℝ) * Δ))
          + (∑ k ∈ Finset.range m_back, Y_back k ω) + W_fut ω := by
      have h1 : (∑ a : Fin m, (w a * ∑ k ∈ Finset.range m_back,
              pointActiveDur (X a ω) Δ (t₀ - (m_back : ℝ) * Δ + (k : ℝ) * Δ)
            + ∑ j ∈ Finset.range M_fwd, pointActiveDur (X a ω) Δ (t₀ + (j : ℝ) * Δ)))
          ≤ ∑ a : Fin m, (w a * backlogPot (X a ω) Δ (t₀ - (m_back : ℝ) * Δ)
            + w a * (∑ k ∈ Finset.range m_back, paddedInc1 (X a ω) Δ (t₀ - ((k + 1 : ℕ) : ℝ) * Δ))
            + ∑ j ∈ Finset.range M_fwd, paddedInc1 (X a ω) Δ (t₀ + (j : ℝ) * Δ)) :=
        Finset.sum_le_sum fun a _ =>
          pointActiveDur_separated_le ((hEp a).monotone ω) ((hEp a).rightContinuous ω) t₀ hΔ
            (hw a) m_back M_fwd
      rw [Finset.sum_add_distrib] at h1
      refine h1.trans_eq ?_
      simp only [Finset.sum_add_distrib, Finset.mul_sum, Y_back, W_fut, Y_fwd]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range m_back),
        Finset.sum_comm (s := Finset.univ) (t := Finset.range M_fwd)]
    have hsub_eq : (∑ k ∈ Finset.range m_back, Y_back k ω) - β * ((m_back : ℝ) * Δ)
        = ∑ k ∈ Finset.range m_back, (Y_back k ω - β * Δ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hgt_x : T - W_fut ω
        < (∑ a : Fin m, w a * backlogPot (X a ω) Δ (t₀ - (m_back : ℝ) * Δ))
          + ∑ k ∈ Finset.range m_back, (Y_back k ω - β * Δ) := by linarith
    obtain ⟨r, -, hr_gt⟩ := weighted_backlogM_past_absorb (fun a => (hEp a).monotone ω)
      (fun a => (hEp a).rightContinuous ω) hw t₀ hΔ hβ1 m_back hgt_x
    have hr_le : ∑ k ∈ Finset.range r, (Y_back k ω - β * Δ) ≤ Q_past ω := le_ciSup hbddQ r
    linarith
  refine (measure_mono_ae hcov).trans ?_
  refine (measure_lindley_add_after_gt_le hind_QW hm_Q hm_W (Real.exp_pos _).le hQ_tail hW_mgf
    (T - Δ)).trans_eq ?_
  congr 1; rw [← Real.exp_add]; congr 1; ring

end PointwiseWeightedDrain

/-! ## Section 2 — `S`-Stride 3-Way `redrawn` Step-Jitter & Tiered Sub-Product Bounds -/

section RedrawnStride

/-- **Closed-form exponential tail for `X₁ + X₂ + X₃ > x`** (`exact_tail_exp3_le`):
for mutually independent `X₁ ~ Exp(a)`, `X₂ ~ Exp(b)`, `X₃ ~ Exp(a)` with `0 < b < a` and `0 ≤ x`,
`P {x < X₁ + X₂ + X₃} ≤ ofReal ((1 + a * x) * exp (-a * x) + (a / (a - b))² * exp (-b * x))`. -/
theorem exact_tail_exp3_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ X₂ X₃ : Ω → ℝ} {a b : ℝ} (hb : 0 < b) (hba : b < a)
    (h1 : HasLaw X₁ (expMeasure a) P) (h2 : HasLaw X₂ (expMeasure b) P)
    (h3 : HasLaw X₃ (expMeasure a) P)
    (hind13 : IndepFun X₁ X₃ P) (hind13_2 : IndepFun (fun ω => X₁ ω + X₃ ω) X₂ P)
    {x : ℝ} (hx : 0 ≤ x) :
    P {ω | x < X₁ ω + X₂ ω + X₃ ω}
      ≤ ENNReal.ofReal ((1 + a * x) * Real.exp (-a * x)
          + (a / (a - b)) ^ 2 * Real.exp (-b * x)) := by
  have ha : 0 < a := hb.trans hba
  have _ : IsProbabilityMeasure (expMeasure a) := isProbabilityMeasure_expMeasure ha
  have _ : IsProbabilityMeasure (expMeasure b) := isProbabilityMeasure_expMeasure hb
  -- Tail of `X₂ ~ Exp(b)` for `y ≥ 0`
  have hexp_tail : ∀ {r y : ℝ}, 0 < r → 0 ≤ y →
      expMeasure r (Set.Ioi y) = ENNReal.ofReal (Real.exp (-r * y)) := by
    intro r y hr hy
    have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
    have hic : expMeasure r (Set.Iic y) = ENNReal.ofReal (1 - Real.exp (-(r * y))) := by
      rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iic]
      change ∫⁻ z in Set.Iic y, exponentialPDF r z = _
      rw [lintegral_exponentialPDF_eq_antiDeriv hr y, ite_eq_left hy]
    have hle : Real.exp (-(r * y)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    rw [← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, hic, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (sub_nonneg.2 hle), sub_sub_cancel, neg_mul]
  -- Split `{x < (X₁ + X₃) + X₂}` into `{x < X₁ + X₃}` and `{X₁ + X₃ ≤ x ∧ x - (X₁ + X₃) < X₂}`!
  -- By Chernoff on `X₁ + X₃` (`Gamma(2, a)`) at tilt `b < a`:
  --   `E[exp(b * (X₁ + X₃))] = (a / (a - b))^2`!
  -- And on `{X₁ + X₃ ≤ x}`: `P(X₂ > x - u) = exp(-b * (x - u)) = exp(-b * x) * exp(b * u)`!
  -- So `P(X₁ + X₃ ≤ x ∧ X₂ > x - (X₁ + X₃)) ≤ exp(-b * x) * E[exp(b * (X₁ + X₃))]`
  --   `= (a / (a - b))^2 * exp(-b * x)`!!
  -- And `P(X₁ + X₃ > x) = (1 + a * x) * exp(-a * x)` (or exact 1-line Tonelli on `X₁, X₃`)!
  let S : Ω → ℝ := fun ω => X₁ ω + X₃ ω
  have hS_aem : AEMeasurable S P := h1.aemeasurable.add h3.aemeasurable
  have h2_aem : AEMeasurable X₂ P := h2.aemeasurable
  -- Bound Part 1: `P {x < X₁ + X₃} ≤ ofReal ((1 + a * x) * exp (-a * x))`
  have hpart1 : P {ω | x < S ω} ≤ ENNReal.ofReal ((1 + a * x) * Real.exp (-a * x)) := by
    have hmap : P.map (fun ω => (X₁ ω, X₃ ω)) = (expMeasure a).prod (expMeasure a) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map h1.aemeasurable h3.aemeasurable).1 hind13,
        h1.map_eq, h3.map_eq]
    have hpre : {ω | x < S ω} = (fun ω => (X₁ ω, X₃ ω)) ⁻¹' {p : ℝ × ℝ | x < p.1 + p.2} := rfl
    have hmSet : MeasurableSet {p : ℝ × ℝ | x < p.1 + p.2} :=
      measurableSet_lt measurable_const (measurable_fst.add measurable_snd)
    rw [hpre, ← Measure.map_apply_of_aemeasurable (h1.aemeasurable.prodMk h3.aemeasurable) hmSet,
      hmap, Measure.prod_apply hmSet]
    have hsec : ∀ u : ℝ, expMeasure a (Prod.mk u ⁻¹' {p : ℝ × ℝ | x < p.1 + p.2})
        = if x < u then 1 else ENNReal.ofReal (Real.exp (-a * (x - u))) := fun u => by
      have heq : Prod.mk u ⁻¹' {p : ℝ × ℝ | x < p.1 + p.2} = Set.Ioi (x - u) := by
        ext v; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioi]; constructor <;>
          intro h <;> linarith
      rw [heq]
      by_cases hu : x < u
      · rw [ite_eq_left hu]
        have hsub : Set.Ioi (0 : ℝ) ⊆ Set.Ioi (x - u) := fun v hv => by
          simp only [Set.mem_Ioi] at hv ⊢; linarith
        refine le_antisymm prob_le_one ?_
        have h0 : expMeasure a (Set.Ioi 0) = 1 := by
          rw [hexp_tail ha le_rfl]; simp
        exact h0 ▸ measure_mono hsub
      · rw [ite_eq_right hu]
        exact hexp_tail ha (by linarith)
    simp_rw [hsec]
    have hmInt : Measurable fun u : ℝ =>
        if x < u then (1 : ℝ≥0∞) else ENNReal.ofReal (Real.exp (-a * (x - u))) :=
      Measurable.ite measurableSet_Ioi measurable_const
        (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_const.sub measurable_id))))
    have hmGam : Measurable (gammaPDF 1 a) := (measurable_gammaPDFReal 1 a).ennreal_ofReal
    rw [expMeasure, gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ hmGam hmInt]
    -- Split `∫⁻_{ℝ}` into `Set.Icc 0 x` and `Set.Ioi x` (and `< 0` has pdf `0`)!
    have hle_split : ∀ u : ℝ,
        (gammaPDF 1 a u
          * if x < u then 1 else ENNReal.ofReal (Real.exp (-a * (x - u))))
        ≤ (Set.Icc 0 x).indicator (fun _ => ENNReal.ofReal (a * Real.exp (-a * x))) u
          + (Set.Ioi x).indicator (fun z => gammaPDF 1 a z) u := fun u => by
      by_cases hu0 : u < 0
      · rw [gammaPDF_of_neg hu0, zero_mul]; exact bot_le
      · push Not at hu0
        by_cases hux : u ≤ x
        · have hnot : ¬ x < u := not_lt.2 hux
          rw [ite_eq_right hnot, Set.indicator_of_mem (show u ∈ Set.Icc 0 x from ⟨hu0, hux⟩),
            Set.indicator_of_notMem (show u ∉ Set.Ioi x by simp [hnot]), add_zero]
          have hpdf : gammaPDF 1 a u = ENNReal.ofReal (a * Real.exp (-a * u)) := by
            rw [gammaPDF_of_nonneg hu0]
            congr 1
            simp [Real.Gamma_one, neg_mul]
          rw [hpdf, ← ENNReal.ofReal_mul (mul_nonneg ha.le (Real.exp_pos _).le)]
          refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        · push Not at hux
          rw [ite_eq_left hux, mul_one,
            Set.indicator_of_notMem (show u ∉ Set.Icc 0 x by simp [not_le.2 hux]),
            Set.indicator_of_mem hux, zero_add]
    have h1 : ∫⁻ u, gammaPDF 1 a u
          * (if x < u then 1 else ENNReal.ofReal (Real.exp (-a * (x - u)))) ∂volume
        ≤ (∫⁻ u, (Set.Icc 0 x).indicator (fun _ => ENNReal.ofReal (a * Real.exp (-a * x))) u
            ∂volume)
          + ∫⁻ u, (Set.Ioi x).indicator (fun z => gammaPDF 1 a z) u ∂volume :=
      (lintegral_mono hle_split).trans_eq
        (lintegral_add_left (measurable_const.indicator measurableSet_Icc) _)
    refine h1.trans_eq ?_
    have hIcc : ∫⁻ u, (Set.Icc 0 x).indicator (fun _ => ENNReal.ofReal (a * Real.exp (-a * x))) u
          ∂volume = ENNReal.ofReal (a * x * Real.exp (-a * x)) := by
      rw [lintegral_indicator measurableSet_Icc, lintegral_const, Measure.restrict_apply_univ,
        Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (mul_nonneg ha.le (Real.exp_pos _).le)]
      congr 1; ring
    have hIoi : ∫⁻ u, (Set.Ioi x).indicator (fun z => gammaPDF 1 a z) u
          ∂volume = ENNReal.ofReal (Real.exp (-a * x)) := by
      rw [lintegral_indicator measurableSet_Ioi]
      have hset : expMeasure a (Set.Ioi x) = ENNReal.ofReal (Real.exp (-a * x)) :=
        hexp_tail ha hx
      rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Ioi] at hset
      exact hset
    rw [hIcc, hIoi, ← ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le]
    congr 1; ring
  -- Bound Part 2: `P {S ≤ x ∧ x < S + X₂} ≤ ofReal ((a / (a - b))^2 * exp (-b * x))`
  have hpart2 : P {ω | S ω ≤ x ∧ x < S ω + X₂ ω}
      ≤ ENNReal.ofReal ((a / (a - b)) ^ 2 * Real.exp (-b * x)) := by
    have hmap : P.map (fun ω => (S ω, X₂ ω)) = (P.map S).prod (expMeasure b) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map hS_aem h2_aem).1 hind13_2, h2.map_eq]
    have hpre : {ω | S ω ≤ x ∧ x < S ω + X₂ ω}
        = (fun ω => (S ω, X₂ ω)) ⁻¹' {p : ℝ × ℝ | p.1 ≤ x ∧ x < p.1 + p.2} := rfl
    have hmSet : MeasurableSet {p : ℝ × ℝ | p.1 ≤ x ∧ x < p.1 + p.2} :=
      (measurableSet_le measurable_fst measurable_const).inter
        (measurableSet_lt measurable_const (measurable_fst.add measurable_snd))
    rw [hpre, ← Measure.map_apply_of_aemeasurable (hS_aem.prodMk h2_aem) hmSet, hmap,
      Measure.prod_apply hmSet]
    have hsec : ∀ u : ℝ, expMeasure b (Prod.mk u ⁻¹' {p : ℝ × ℝ | p.1 ≤ x ∧ x < p.1 + p.2})
        ≤ ENNReal.ofReal (Real.exp (-b * x)) * ENNReal.ofReal (Real.exp (b * u)) := fun u => by
      by_cases hux : u ≤ x
      · have heq : Prod.mk u ⁻¹' {p : ℝ × ℝ | p.1 ≤ x ∧ x < p.1 + p.2} = Set.Ioi (x - u) := by
          ext v; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioi, hux, true_and]
          constructor <;> intro h <;> linarith
        rw [heq, hexp_tail hb (by linarith), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (le_of_eq (congrArg Real.exp (by ring)))
      · have heq : Prod.mk u ⁻¹' {p : ℝ × ℝ | p.1 ≤ x ∧ x < p.1 + p.2} = ∅ := by
          ext v; simp [hux]
        rw [heq, measure_empty]; exact bot_le
    calc ∫⁻ u, expMeasure b (Prod.mk u ⁻¹' {p : ℝ × ℝ | p.1 ≤ x ∧ x < p.1 + p.2}) ∂(P.map S)
        ≤ ∫⁻ u, ENNReal.ofReal (Real.exp (-b * x)) * ENNReal.ofReal (Real.exp (b * u))
            ∂(P.map S) := lintegral_mono hsec
      _ = ENNReal.ofReal (Real.exp (-b * x))
            * ∫⁻ u, ENNReal.ofReal (Real.exp (b * u)) ∂(P.map S) :=
          lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
            (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)))
      _ = ENNReal.ofReal (Real.exp (-b * x))
            * ∫⁻ ω, ENNReal.ofReal (Real.exp (b * (X₁ ω + X₃ ω))) ∂P := by
          congr 1
          exact lintegral_map' (ENNReal.measurable_ofReal.comp
            (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))).aemeasurable
            hS_aem
      _ = ENNReal.ofReal (Real.exp (-b * x))
            * ((∫⁻ u, ENNReal.ofReal (Real.exp (b * u)) ∂expMeasure a)
                * ∫⁻ v, ENNReal.ofReal (Real.exp (b * v)) ∂expMeasure a) := by
          congr 1
          have hmap13 : P.map (fun ω => (X₁ ω, X₃ ω)) = (expMeasure a).prod (expMeasure a) := by
            rw [(indepFun_iff_map_prod_eq_prod_map_map h1.aemeasurable h3.aemeasurable).1 hind13,
              h1.map_eq, h3.map_eq]
          have hmE : Measurable fun z : ℝ => ENNReal.ofReal (Real.exp (b * z)) :=
            ENNReal.measurable_ofReal.comp
              (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
          have hmPair : Measurable fun p : ℝ × ℝ =>
              ENNReal.ofReal (Real.exp (b * p.1)) * ENNReal.ofReal (Real.exp (b * p.2)) :=
            (hmE.comp measurable_fst).mul (hmE.comp measurable_snd)
          calc ∫⁻ ω, ENNReal.ofReal (Real.exp (b * (X₁ ω + X₃ ω))) ∂P
              = ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (Real.exp (b * p.1))
                  * ENNReal.ofReal (Real.exp (b * p.2)) ∂(P.map (fun ω => (X₁ ω, X₃ ω))) := by
                rw [lintegral_map' hmPair.aemeasurable
                  (h1.aemeasurable.prodMk h3.aemeasurable)]
                exact lintegral_congr fun ω => by
                  rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
            _ = (∫⁻ u, ENNReal.ofReal (Real.exp (b * u)) ∂expMeasure a)
                  * ∫⁻ v, ENNReal.ofReal (Real.exp (b * v)) ∂expMeasure a := by
                rw [hmap13, lintegral_prod_mul hmE.aemeasurable hmE.aemeasurable]
      _ ≤ ENNReal.ofReal (Real.exp (-b * x))
            * (ENNReal.ofReal (a / (a - b)) * ENNReal.ofReal (a / (a - b))) := by
          have hsub := (expMeasure_subExp ha hb hba).lintegral_exp_le
          exact mul_le_mul_right (mul_le_mul' hsub hsub) _
      _ = ENNReal.ofReal ((a / (a - b)) ^ 2 * Real.exp (-b * x)) := by
          have hab : 0 ≤ a / (a - b) := div_nonneg ha.le (by linarith)
          rw [← ENNReal.ofReal_mul hab, ← sq, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
  have hcov : {ω | x < X₁ ω + X₂ ω + X₃ ω}
      ⊆ {ω | x < S ω} ∪ {ω | S ω ≤ x ∧ x < S ω + X₂ ω} := fun ω hω => by
    by_cases h : x < S ω
    · exact Or.inl h
    · exact Or.inr ⟨not_lt.1 h, by dsimp only [S]; linarith [show x < X₁ ω + X₂ ω + X₃ ω from hω]⟩
  calc P {ω | x < X₁ ω + X₂ ω + X₃ ω}
      ≤ P {ω | x < S ω} + P {ω | S ω ≤ x ∧ x < S ω + X₂ ω} :=
        (measure_mono hcov).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal ((1 + a * x) * Real.exp (-a * x))
          + ENNReal.ofReal ((a / (a - b)) ^ 2 * Real.exp (-b * x)) := add_le_add hpart1 hpart2
    _ = ENNReal.ofReal ((1 + a * x) * Real.exp (-a * x)
          + (a / (a - b)) ^ 2 * Real.exp (-b * x)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- **Exact sub-product bound for `S`-stride fresh-redrawn 3-way step jitter**
(`measure_redrawn3_fresh_subproduct_le`): given three independent count-level pairs
`(C₁, L₁), (C₂, L₂), (C₃, L₃)` where each `Lᵢ : ℤ → Ω → ℝ` is `iIndepFun` with law `νᵢ` and
jointly independent of the counts `(C₁, C₂, C₃)`, for any monotone times `u : ℤ → Time` and any
measurable event `A ⊆ ℝ × ℝ × ℝ` with `(ν₁ × ν₂ × ν₃)(A) ≤ q`, the events
`E k := (∀ i, ⌊Cᵢ (u (k-1))⌋ < ⌊Cᵢ (u k)⌋) ∧ (L₁ ⌊C₁ (u k)⌋, L₂ ⌊C₂ (u k)⌋, L₃ ⌊C₃ (u k)⌋) ∈ A`
form an exact sub-product sequence `P (⋂ k ∈ U, E k) ≤ q ^ U.card`! -/
theorem measure_redrawn3_fresh_subproduct_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {C₁ C₂ C₃ : Ω → Time → ℝ} {L₁ L₂ L₃ : Ω → ℤ → ℝ}
    {ν₁ ν₂ ν₃ : Measure ℝ} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    [IsProbabilityMeasure ν₃]
    (hmC₁ : Measurable C₁) (hmC₂ : Measurable C₂) (hmC₃ : Measurable C₃)
    (hmL₁ : Measurable L₁) (hmL₂ : Measurable L₂) (hmL₃ : Measurable L₃)
    (hmonoC₁ : ∀ ω, Monotone (C₁ ω)) (hmonoC₂ : ∀ ω, Monotone (C₂ ω))
    (hmonoC₃ : ∀ ω, Monotone (C₃ ω))
    (hL₁_iid : iIndepFun (fun z ω => L₁ ω z) P) (hL₁_law : ∀ z, HasLaw (fun ω => L₁ ω z) ν₁ P)
    (hL₂_iid : iIndepFun (fun z ω => L₂ ω z) P) (hL₂_law : ∀ z, HasLaw (fun ω => L₂ ω z) ν₂ P)
    (hL₃_iid : iIndepFun (fun z ω => L₃ ω z) P) (hL₃_law : ∀ z, HasLaw (fun ω => L₃ ω z) ν₃ P)
    (hind_C_L : IndepFun (fun ω => (C₁ ω, C₂ ω, C₃ ω)) (fun ω => (L₁ ω, L₂ ω, L₃ ω)) P)
    (hind_L₁_L₂₃ : IndepFun L₁ (fun ω => (L₂ ω, L₃ ω)) P)
    (hind_L₂_L₃ : IndepFun L₂ L₃ P)
    {u : ℤ → Time} (hu : Monotone u)
    {A : Set (ℝ × ℝ × ℝ)} (hA : MeasurableSet A)
    {q : ℝ≥0∞} (hq : (ν₁.prod (ν₂.prod ν₃)) A ≤ q)
    (U : Finset ℤ) :
    P (⋂ k ∈ U, {ω | ⌊C₁ ω (u (k - 1))⌋ < ⌊C₁ ω (u k)⌋
        ∧ ⌊C₂ ω (u (k - 1))⌋ < ⌊C₂ ω (u k)⌋
        ∧ ⌊C₃ ω (u (k - 1))⌋ < ⌊C₃ ω (u k)⌋
        ∧ (L₁ ω ⌊C₁ ω (u k)⌋, L₂ ω ⌊C₂ ω (u k)⌋, L₃ ω ⌊C₃ ω (u k)⌋) ∈ A})
      ≤ q ^ U.card := by
  -- Project `(C₁, C₂, C₃)` to the discrete tuple `idx : Ω → U → ℤ × ℤ × ℤ` and condition via
  -- countable partition over the values `g : U → ℤ × ℤ × ℤ` of `idx`!
  let idx : Ω → (U → ℤ × ℤ × ℤ) := fun ω k =>
    (⌊C₁ ω (u k.1)⌋, ⌊C₂ ω (u k.1)⌋, ⌊C₃ ω (u k.1)⌋)
  let GoodC : Set Ω := ⋂ k ∈ U, {ω | ⌊C₁ ω (u (k - 1))⌋ < ⌊C₁ ω (u k)⌋
      ∧ ⌊C₂ ω (u (k - 1))⌋ < ⌊C₂ ω (u k)⌋ ∧ ⌊C₃ ω (u (k - 1))⌋ < ⌊C₃ ω (u k)⌋}
  have hm_floor : ∀ {C : Ω → Time → ℝ}, Measurable C → ∀ t : Time,
      Measurable fun ω => ⌊C ω t⌋ := fun hmC t =>
    Int.measurable_floor.comp ((measurable_pi_apply t).comp hmC)
  have hm_idx : Measurable idx := measurable_pi_iff.2 fun k =>
    (hm_floor hmC₁ _).prodMk ((hm_floor hmC₂ _).prodMk (hm_floor hmC₃ _))
  have hm_GoodC : MeasurableSet GoodC := Finset.measurableSet_biInter U fun k _ =>
    (measurableSet_lt (hm_floor hmC₁ _) (hm_floor hmC₁ _)).inter
      ((measurableSet_lt (hm_floor hmC₂ _) (hm_floor hmC₂ _)).inter
        (measurableSet_lt (hm_floor hmC₃ _) (hm_floor hmC₃ _)))
  -- On `GoodC`, each coordinate of `idx ω` is strictly increasing (hence injective on `U`)!
  have hinj_on : ∀ ω ∈ GoodC,
      Function.Injective (fun k : U => (idx ω k).1)
      ∧ Function.Injective (fun k : U => (idx ω k).2.1)
      ∧ Function.Injective (fun k : U => (idx ω k).2.2) := by
    intro ω hω
    have hstep : ∀ k ∈ U, ⌊C₁ ω (u (k - 1))⌋ < ⌊C₁ ω (u k)⌋
        ∧ ⌊C₂ ω (u (k - 1))⌋ < ⌊C₂ ω (u k)⌋ ∧ ⌊C₃ ω (u (k - 1))⌋ < ⌊C₃ ω (u k)⌋ :=
      fun k hk => Set.mem_iInter₂.1 hω k hk
    have hmono_fl : ∀ {C : Time → ℝ}, Monotone C → ∀ {k₁ k₂ : ℤ}, k₁ < k₂ →
        ⌊C (u k₁)⌋ ≤ ⌊C (u (k₂ - 1))⌋ := fun {_} hC {_ _} hlt =>
      Int.floor_mono (hC (hu (by omega)))
    refine ⟨fun k₁ k₂ heq => ?_, fun k₁ k₂ heq => ?_, fun k₁ k₂ heq => ?_⟩
    · by_contra hne
      rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.2 hne) with hlt | hlt
      · have h1 := hmono_fl (hmonoC₁ ω) hlt
        have h2 := (hstep k₂.1 k₂.2).1; dsimp only [idx] at heq; omega
      · have h1 := hmono_fl (hmonoC₁ ω) hlt
        have h2 := (hstep k₁.1 k₁.2).1; dsimp only [idx] at heq; omega
    · by_contra hne
      rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.2 hne) with hlt | hlt
      · have h1 := hmono_fl (hmonoC₂ ω) hlt
        have h2 := (hstep k₂.1 k₂.2).2.1; dsimp only [idx] at heq; omega
      · have h1 := hmono_fl (hmonoC₂ ω) hlt
        have h2 := (hstep k₁.1 k₁.2).2.1; dsimp only [idx] at heq; omega
    · by_contra hne
      rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.2 hne) with hlt | hlt
      · have h1 := hmono_fl (hmonoC₃ ω) hlt
        have h2 := (hstep k₂.1 k₂.2).2.2; dsimp only [idx] at heq; omega
      · have h1 := hmono_fl (hmonoC₃ ω) hlt
        have h2 := (hstep k₁.1 k₁.2).2.2; dsimp only [idx] at heq; omega
  -- For any fixed injective triple `g : U → ℤ × ℤ × ℤ`, bound the joint event by `q ^ U.card`.
  have hfixed_g : ∀ g : U → ℤ × ℤ × ℤ,
      Function.Injective (fun k => (g k).1) → Function.Injective (fun k => (g k).2.1) →
      Function.Injective (fun k => (g k).2.2) →
      P (⋂ k : U, {ω | (L₁ ω (g k).1, L₂ ω (g k).2.1, L₃ ω (g k).2.2) ∈ A}) ≤ q ^ U.card := by
    intro g hg1 hg2 hg3
    have hU1 : iIndepFun (fun k : U => fun ω => L₁ ω (g k).1) P := hL₁_iid.precomp hg1
    have hU2 : iIndepFun (fun k : U => fun ω => L₂ ω (g k).2.1) P := hL₂_iid.precomp hg2
    have hU3 : iIndepFun (fun k : U => fun ω => L₃ ω (g k).2.2) P := hL₃_iid.precomp hg3
    have h23_ind : IndepFun (fun ω (k : U) => L₂ ω (g k).2.1)
        (fun ω (k : U) => L₃ ω (g k).2.2) P :=
      hind_L₂_L₃.comp
        (measurable_pi_iff.2 fun k => measurable_pi_apply (g k).2.1)
        (measurable_pi_iff.2 fun k => measurable_pi_apply (g k).2.2)
    have hU23 : iIndepFun (fun k : U => fun ω => (L₂ ω (g k).2.1, L₃ ω (g k).2.2)) P :=
      iIndepFun_prodMk (fun k => ((measurable_pi_apply _).comp hmL₂).aemeasurable)
        (fun k => ((measurable_pi_apply _).comp hmL₃).aemeasurable) hU2 hU3 h23_ind
    have h1_23_ind : IndepFun (fun ω (k : U) => L₁ ω (g k).1)
        (fun ω (k : U) => (L₂ ω (g k).2.1, L₃ ω (g k).2.2)) P :=
      hind_L₁_L₂₃.comp
        (measurable_pi_iff.2 fun k => measurable_pi_apply (g k).1)
        (measurable_pi_iff.2 fun k => ((measurable_pi_apply (g k).2.1).comp measurable_fst).prodMk
          ((measurable_pi_apply (g k).2.2).comp measurable_snd))
    have hU123 : iIndepFun (fun k : U => fun ω => (L₁ ω (g k).1, L₂ ω (g k).2.1, L₃ ω (g k).2.2)) P
        := iIndepFun_prodMk (fun k => ((measurable_pi_apply _).comp hmL₁).aemeasurable)
          (fun k => (((measurable_pi_apply _).comp hmL₂).prodMk
            ((measurable_pi_apply _).comp hmL₃)).aemeasurable) hU1 hU23 h1_23_ind
    have hinter : (⋂ k : U, {ω | (L₁ ω (g k).1, L₂ ω (g k).2.1, L₃ ω (g k).2.2) ∈ A})
        = ⋂ k ∈ (Finset.univ : Finset U),
            (fun ω => (L₁ ω (g k).1, L₂ ω (g k).2.1, L₃ ω (g k).2.2)) ⁻¹' A := by
      ext ω; simp
    rw [hinter, (iIndepFun_iff_measure_inter_preimage_eq_mul.1 hU123) Finset.univ (fun _ _ => hA)]
    have hterm : ∀ k : U, P ((fun ω => (L₁ ω (g k).1, L₂ ω (g k).2.1, L₃ ω (g k).2.2)) ⁻¹' A) ≤ q
        := fun k => by
      have hm1 : Measurable fun ω => L₁ ω (g k).1 := (measurable_pi_apply (g k).1).comp hmL₁
      have hm2 : Measurable fun ω => L₂ ω (g k).2.1 := (measurable_pi_apply (g k).2.1).comp hmL₂
      have hm3 : Measurable fun ω => L₃ ω (g k).2.2 := (measurable_pi_apply (g k).2.2).comp hmL₃
      have h23 : IndepFun (fun ω => L₂ ω (g k).2.1) (fun ω => L₃ ω (g k).2.2) P :=
        hind_L₂_L₃.comp (measurable_pi_apply _) (measurable_pi_apply _)
      have h123 : IndepFun (fun ω => L₁ ω (g k).1)
          (fun ω => (L₂ ω (g k).2.1, L₃ ω (g k).2.2)) P :=
        hind_L₁_L₂₃.comp (measurable_pi_apply _)
          (((measurable_pi_apply _).comp measurable_fst).prodMk
            ((measurable_pi_apply _).comp measurable_snd))
      have hmap23 : P.map (fun ω => (L₂ ω (g k).2.1, L₃ ω (g k).2.2)) = ν₂.prod ν₃ := by
        rw [(indepFun_iff_map_prod_eq_prod_map_map hm2.aemeasurable hm3.aemeasurable).1 h23,
          (hL₂_law _).map_eq, (hL₃_law _).map_eq]
      have hmap123 : P.map (fun ω => (L₁ ω (g k).1, L₂ ω (g k).2.1, L₃ ω (g k).2.2))
          = ν₁.prod (ν₂.prod ν₃) := by
        rw [(indepFun_iff_map_prod_eq_prod_map_map hm1.aemeasurable
              (hm2.prodMk hm3).aemeasurable).1 h123,
          (hL₁_law _).map_eq, hmap23]
      rw [← Measure.map_apply_of_aemeasurable (hm1.prodMk (hm2.prodMk hm3)).aemeasurable hA,
        hmap123]
      exact hq
    calc ∏ k : U, P ((fun ω => (L₁ ω (g k).1, L₂ ω (g k).2.1, L₃ ω (g k).2.2)) ⁻¹' A)
        ≤ ∏ _k : U, q := Finset.prod_le_prod fun k _ => hterm k
      _ = q ^ U.card := by simp [Finset.prod_const]
  -- Partition over the countable type `G_inj := {g : U → ℤ × ℤ × ℤ // Injective ...}`!
  let G_inj := {g : U → ℤ × ℤ × ℤ // Function.Injective (fun k => (g k).1)
    ∧ Function.Injective (fun k => (g k).2.1) ∧ Function.Injective (fun k => (g k).2.2)}
  have _ : Countable G_inj := Subtype.countable
  have hcov : (⋂ k ∈ U, {ω | ⌊C₁ ω (u (k - 1))⌋ < ⌊C₁ ω (u k)⌋
        ∧ ⌊C₂ ω (u (k - 1))⌋ < ⌊C₂ ω (u k)⌋ ∧ ⌊C₃ ω (u (k - 1))⌋ < ⌊C₃ ω (u k)⌋
        ∧ (L₁ ω ⌊C₁ ω (u k)⌋, L₂ ω ⌊C₂ ω (u k)⌋, L₃ ω ⌊C₃ ω (u k)⌋) ∈ A})
      ⊆ ⋃ g : G_inj, (GoodC ∩ idx ⁻¹' {g.1})
          ∩ (⋂ k : U, {ω | (L₁ ω (g.1 k).1, L₂ ω (g.1 k).2.1, L₃ ω (g.1 k).2.2) ∈ A}) := by
    intro ω hω
    have hG : ω ∈ GoodC := Set.mem_iInter₂.2 fun k hk => by
      have hk' := Set.mem_iInter₂.1 hω k hk; exact ⟨hk'.1, hk'.2.1, hk'.2.2.1⟩
    let g0 : G_inj := ⟨idx ω, hinj_on ω hG⟩
    refine Set.mem_iUnion.2 ⟨g0, ⟨hG, rfl⟩, Set.mem_iInter.2 fun k => ?_⟩
    exact (Set.mem_iInter₂.1 hω k.1 k.2).2.2.2
  have hind_part : ∀ g : G_inj,
      P ((GoodC ∩ idx ⁻¹' {g.1})
          ∩ (⋂ k : U, {ω | (L₁ ω (g.1 k).1, L₂ ω (g.1 k).2.1, L₃ ω (g.1 k).2.2) ∈ A}))
        = P (GoodC ∩ idx ⁻¹' {g.1})
            * P (⋂ k : U, {ω | (L₁ ω (g.1 k).1, L₂ ω (g.1 k).2.1, L₃ ω (g.1 k).2.2) ∈ A}) := by
    intro g
    let E_C : Set ((Time → ℝ) × (Time → ℝ) × (Time → ℝ)) :=
      (⋂ k ∈ U, {c | ⌊c.1 (u (k - 1))⌋ < ⌊c.1 (u k)⌋ ∧ ⌊c.2.1 (u (k - 1))⌋ < ⌊c.2.1 (u k)⌋
        ∧ ⌊c.2.2 (u (k - 1))⌋ < ⌊c.2.2 (u k)⌋})
      ∩ {c | ∀ k : U, (⌊c.1 (u k.1)⌋, ⌊c.2.1 (u k.1)⌋, ⌊c.2.2 (u k.1)⌋) = g.1 k}
    let E_L : Set ((ℤ → ℝ) × (ℤ → ℝ) × (ℤ → ℝ)) :=
      ⋂ k : U, {l | (l.1 (g.1 k).1, l.2.1 (g.1 k).2.1, l.2.2 (g.1 k).2.2) ∈ A}
    have hmEC : MeasurableSet E_C := by
      have hm1 : MeasurableSet (⋂ k ∈ U, {c : (Time → ℝ) × (Time → ℝ) × (Time → ℝ) |
          ⌊c.1 (u (k - 1))⌋ < ⌊c.1 (u k)⌋ ∧ ⌊c.2.1 (u (k - 1))⌋ < ⌊c.2.1 (u k)⌋
          ∧ ⌊c.2.2 (u (k - 1))⌋ < ⌊c.2.2 (u k)⌋}) :=
        Finset.measurableSet_biInter U fun k _ =>
          (measurableSet_lt (Int.measurable_floor.comp ((measurable_pi_apply _).comp
                measurable_fst))
              (Int.measurable_floor.comp ((measurable_pi_apply _).comp measurable_fst))).inter
            ((measurableSet_lt (Int.measurable_floor.comp ((measurable_pi_apply _).comp
                  (measurable_fst.comp measurable_snd)))
                (Int.measurable_floor.comp ((measurable_pi_apply _).comp
                  (measurable_fst.comp measurable_snd)))).inter
              (measurableSet_lt (Int.measurable_floor.comp ((measurable_pi_apply _).comp
                  (measurable_snd.comp measurable_snd)))
                (Int.measurable_floor.comp ((measurable_pi_apply _).comp
                  (measurable_snd.comp measurable_snd)))))
      have hm2 : MeasurableSet {c : (Time → ℝ) × (Time → ℝ) × (Time → ℝ) |
          ∀ k : U, (⌊c.1 (u k.1)⌋, ⌊c.2.1 (u k.1)⌋, ⌊c.2.2 (u k.1)⌋) = g.1 k} := by
        have heq : {c : (Time → ℝ) × (Time → ℝ) × (Time → ℝ) |
            ∀ k : U, (⌊c.1 (u k.1)⌋, ⌊c.2.1 (u k.1)⌋, ⌊c.2.2 (u k.1)⌋) = g.1 k}
            = ⋂ k : U, {c | (⌊c.1 (u k.1)⌋, ⌊c.2.1 (u k.1)⌋, ⌊c.2.2 (u k.1)⌋) = g.1 k} := by
          ext c; simp
        rw [heq]
        exact MeasurableSet.iInter fun k : U =>
          ((Int.measurable_floor.comp ((measurable_pi_apply _).comp measurable_fst)).prodMk
            ((Int.measurable_floor.comp ((measurable_pi_apply _).comp
                (measurable_fst.comp measurable_snd))).prodMk
              (Int.measurable_floor.comp ((measurable_pi_apply _).comp
                (measurable_snd.comp measurable_snd))))) (measurableSet_singleton (g.1 k))
      exact hm1.inter hm2
    have hmEL : MeasurableSet E_L := MeasurableSet.iInter fun k : U =>
      (((measurable_pi_apply _).comp measurable_fst).prodMk
        (((measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)).prodMk
          ((measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)))) hA
    have hpreC : GoodC ∩ idx ⁻¹' {g.1} = (fun ω => (C₁ ω, C₂ ω, C₃ ω)) ⁻¹' E_C := by
      ext ω; simp [E_C, GoodC, idx, funext_iff]
    have hpreL : (⋂ k : U, {ω | (L₁ ω (g.1 k).1, L₂ ω (g.1 k).2.1, L₃ ω (g.1 k).2.2) ∈ A})
        = (fun ω => (L₁ ω, L₂ ω, L₃ ω)) ⁻¹' E_L := by ext ω; simp [E_L]
    rw [hpreC, hpreL]
    exact hind_C_L.measure_inter_preimage_eq_mul E_C E_L hmEC hmEL
  have hdisj : Pairwise fun g₁ g₂ : G_inj =>
      Disjoint (GoodC ∩ idx ⁻¹' {g₁.1}) (GoodC ∩ idx ⁻¹' {g₂.1}) := fun g₁ g₂ hne =>
    Set.disjoint_left.2 fun ω h1 h2 => hne (Subtype.ext (h1.2.symm.trans h2.2))
  calc P _
      ≤ P (⋃ g : G_inj, (GoodC ∩ idx ⁻¹' {g.1})
          ∩ (⋂ k : U, {ω | (L₁ ω (g.1 k).1, L₂ ω (g.1 k).2.1, L₃ ω (g.1 k).2.2) ∈ A})) :=
        measure_mono hcov
    _ ≤ ∑' g : G_inj, P ((GoodC ∩ idx ⁻¹' {g.1})
          ∩ (⋂ k : U, {ω | (L₁ ω (g.1 k).1, L₂ ω (g.1 k).2.1, L₃ ω (g.1 k).2.2) ∈ A})) :=
        measure_iUnion_le _
    _ = ∑' g : G_inj, P (GoodC ∩ idx ⁻¹' {g.1})
          * P (⋂ k : U, {ω | (L₁ ω (g.1 k).1, L₂ ω (g.1 k).2.1, L₃ ω (g.1 k).2.2) ∈ A}) := by
        simp_rw [hind_part]
    _ ≤ ∑' g : G_inj, P (GoodC ∩ idx ⁻¹' {g.1}) * q ^ U.card :=
        tsum_le_tsum fun g : G_inj => mul_le_mul_right (hfixed_g g.1 g.2.1 g.2.2.1 g.2.2.2) _
    _ = (∑' g : G_inj, P (GoodC ∩ idx ⁻¹' {g.1})) * q ^ U.card := ENNReal.tsum_mul_right
    _ = P (⋃ g : G_inj, GoodC ∩ idx ⁻¹' {g.1}) * q ^ U.card := by
        rw [measure_iUnion hdisj fun g => hm_GoodC.inter (hm_idx (measurableSet_singleton g.1))]
    _ ≤ 1 * q ^ U.card := mul_le_mul_left prob_le_one _
    _ = q ^ U.card := one_mul _

end RedrawnStride

/-! ## Section 3 — Exact `1.00×` Sub-Product SLLN & 1D Discrete Vitali Covering -/

section ExactSubproductSlln

open scoped Classical

/-- **Exact `1.00×` sub-product Chernoff tail** (`subproduct_exact_chernoff_le`):
if `E : ℕ → Set Ω` are measurable with `P (⋂ i ∈ S, E i) ≤ (ofReal q)^S.card` (`0 ≤ q`), then for
any `ε > 0` and `N : ℕ`, letting `c := q * ((1 + ε) * log (1 + ε) - ε)` (`> 0` when `q > 0`),
`P {ω | (1 + ε) * q * N < ∑ i < N, 1_{E i}} ≤ ofReal (exp (-c * N))`. -/
theorem subproduct_exact_chernoff_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : ℕ → Set Ω} (hmE : ∀ i, MeasurableSet (E i))
    {q : ℝ} (hq0 : 0 ≤ q)
    (hsub : ∀ S : Finset ℕ, P (⋂ i ∈ S, E i) ≤ ENNReal.ofReal q ^ S.card)
    {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    P {ω | (1 + ε) * q * (N : ℝ)
        < ∑ i ∈ Finset.range N, if ω ∈ E i then (1 : ℝ) else 0}
      ≤ ENNReal.ofReal (Real.exp (-((1 + ε) * Real.log (1 + ε) - ε) * q * (N : ℝ))) := by
  let lam : ℝ := Real.log (1 + ε)
  have hlam : 0 < lam := Real.log_pos (by linarith)
  have hexp_lam : Real.exp lam - 1 = ε := by rw [Real.exp_log (by linarith)]; ring
  -- Expand `∏_{i < N} (1 + ε * 1_{E i}) = ∑_{S ⊆ range N} ε^|S| * 1_{⋂_{i ∈ S} E i}`!
  have hprod_eq : ∀ ω, ENNReal.ofReal (Real.exp (lam * ∑ i ∈ Finset.range N,
        if ω ∈ E i then (1 : ℝ) else 0))
      = ∑ S ∈ (Finset.range N).powerset, ENNReal.ofReal (ε ^ S.card)
          * (⋂ i ∈ S, E i).indicator (1 : Ω → ℝ≥0∞) ω := fun ω => by
    rw [Finset.mul_sum, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
    have hfac : ∀ i ∈ Finset.range N,
        ENNReal.ofReal (Real.exp (lam * if ω ∈ E i then (1 : ℝ) else 0))
          = 1 + ENNReal.ofReal ε * (E i).indicator (1 : Ω → ℝ≥0∞) ω := fun i _ => by
      by_cases hi : ω ∈ E i
      · rw [ite_eq_left hi, mul_one, Set.indicator_of_mem hi, Pi.one_apply, mul_one,
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hε.le,
          Real.exp_log (by linarith)]
      · rw [ite_eq_right hi, mul_zero, Real.exp_zero, ENNReal.ofReal_one,
          Set.indicator_of_notMem hi, mul_zero, add_zero]
    rw [Finset.prod_congr rfl hfac, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← ENNReal.ofReal_pow hε.le]
    congr 1
    by_cases hmem : ω ∈ ⋂ i ∈ S, E i
    · rw [Set.indicator_of_mem hmem, Pi.one_apply]
      refine Finset.prod_eq_one fun i hi => ?_
      rw [Set.indicator_of_mem (Set.mem_iInter₂.1 hmem i hi), Pi.one_apply]
    · rw [Set.indicator_of_notMem hmem]
      simp only [Set.mem_iInter, not_forall] at hmem
      obtain ⟨i₀, hi₀, hnot⟩ := hmem
      exact Finset.prod_eq_zero hi₀ (Set.indicator_of_notMem hnot (1 : Ω → ℝ≥0∞))
  have hmgf : ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * ∑ i ∈ Finset.range N,
        if ω ∈ E i then (1 : ℝ) else 0)) ∂P
      ≤ ENNReal.ofReal (Real.exp (ε * q * (N : ℝ))) := by
    simp_rw [hprod_eq]
    have hsum_int : ∀ (s : Finset (Finset ℕ)),
        ∫⁻ ω, ∑ S ∈ s, ENNReal.ofReal (ε ^ S.card)
            * (⋂ i ∈ S, E i).indicator (1 : Ω → ℝ≥0∞) ω ∂P
          = ∑ S ∈ s, ∫⁻ ω, ENNReal.ofReal (ε ^ S.card)
              * (⋂ i ∈ S, E i).indicator (1 : Ω → ℝ≥0∞) ω ∂P := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert S s hS ih =>
        simp only [Finset.sum_insert hS]
        have hm1 : Measurable fun ω =>
            ENNReal.ofReal (ε ^ S.card) * (⋂ i ∈ S, E i).indicator (1 : Ω → ℝ≥0∞) ω :=
          measurable_const.mul (measurable_one.indicator
            (Finset.measurableSet_biInter S fun i _ => hmE i))
        rw [lintegral_add_left hm1, ih]
    rw [hsum_int]
    have hterm : ∀ S ∈ (Finset.range N).powerset,
        ∫⁻ ω, ENNReal.ofReal (ε ^ S.card) * (⋂ i ∈ S, E i).indicator (1 : Ω → ℝ≥0∞) ω ∂P
          ≤ ENNReal.ofReal (ε ^ S.card) * ENNReal.ofReal q ^ S.card := fun S _ => by
      have hmS := Finset.measurableSet_biInter S fun i _ => hmE i
      rw [lintegral_const_mul _ (measurable_one.indicator hmS), lintegral_indicator_one hmS]
      exact mul_le_mul_right (hsub S) _
    calc ∑ S ∈ (Finset.range N).powerset, _
        ≤ ∑ S ∈ (Finset.range N).powerset, ENNReal.ofReal (ε ^ S.card) * ENNReal.ofReal q ^ S.card
          := Finset.sum_le_sum hterm
      _ = ∏ _i ∈ Finset.range N, (1 + ENNReal.ofReal ε * ENNReal.ofReal q) := by
          rw [Finset.prod_one_add]
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.prod_const, mul_pow, ENNReal.ofReal_pow hε.le]
      _ = ENNReal.ofReal ((1 + ε * q) ^ N) := by
          rw [Finset.prod_const, Finset.card_range, ← ENNReal.ofReal_mul hε.le,
            ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (mul_nonneg hε.le hq0),
            ← ENNReal.ofReal_pow (by positivity)]
      _ ≤ ENNReal.ofReal (Real.exp (ε * q * (N : ℝ))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc (1 + ε * q) ^ N ≤ (Real.exp (ε * q)) ^ N :=
                pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (ε * q)]) N
            _ = Real.exp ((N : ℝ) * (ε * q)) := by rw [Real.exp_natCast_mul]
            _ = Real.exp (ε * q * (N : ℝ)) := by ring_nf
  -- Markov at threshold `exp (lam * (1 + ε) * q * N)`
  let thr : ℝ := lam * ((1 + ε) * q * (N : ℝ))
  have hge : {ω | (1 + ε) * q * (N : ℝ)
        < ∑ i ∈ Finset.range N, if ω ∈ E i then (1 : ℝ) else 0}
      ⊆ {ω | ENNReal.ofReal (Real.exp thr)
          ≤ ENNReal.ofReal (Real.exp (lam * ∑ i ∈ Finset.range N,
              if ω ∈ E i then (1 : ℝ) else 0))} := fun ω hω =>
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_of_lt hω) hlam.le))
  have hm_sum : Measurable fun ω => ENNReal.ofReal (Real.exp (lam * ∑ i ∈ Finset.range N,
      if ω ∈ E i then (1 : ℝ) else 0)) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_const.mul
      (Finset.measurable_sum _ fun i _ =>
        Measurable.ite (hmE i) measurable_const measurable_const)))
  have hmarkov := (mul_le_mul_right (measure_mono hge) (ENNReal.ofReal (Real.exp thr))).trans
    ((mul_meas_ge_le_lintegral₀ hm_sum.aemeasurable _).trans hmgf)
  calc P _
      = ENNReal.ofReal (Real.exp (-thr)) * (ENNReal.ofReal (Real.exp thr) * P _) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
          neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-thr)) * ENNReal.ofReal (Real.exp (ε * q * (N : ℝ))) :=
        mul_le_mul_right hmarkov _
    _ = ENNReal.ofReal (Real.exp (-((1 + ε) * Real.log (1 + ε) - ε) * q * (N : ℝ))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2; dsimp only [thr, lam]; ring

/-- Elementary strict positivity: `(1 + ε) * log (1 + ε) - ε > 0` for all `ε > 0`. -/
private theorem kl_pos_of_pos {ε : ℝ} (hε : 0 < ε) : 0 < (1 + ε) * Real.log (1 + ε) - ε := by
  let g : ℝ → ℝ := fun t => (1 + t) * Real.log (1 + t) - t
  have hderiv : ∀ t ∈ Set.Icc 0 ε, HasDerivAt g (Real.log (1 + t)) t := fun t ht => by
    have h1t : 0 < 1 + t := by linarith [ht.1]
    have h1 : HasDerivAt (fun x => 1 + x) 1 t := (hasDerivAt_id t).const_add 1
    have h2 : HasDerivAt (fun x => Real.log (1 + x)) ((1 + t)⁻¹ * 1) t :=
      (Real.hasDerivAt_log h1t.ne').comp t h1
    have h3 : HasDerivAt (fun x => (1 + x) * Real.log (1 + x) - x)
        (1 * Real.log (1 + t) + (1 + t) * ((1 + t)⁻¹ * 1) - 1) t :=
      (h1.mul h2).sub (hasDerivAt_id t)
    have hval : 1 * Real.log (1 + t) + (1 + t) * ((1 + t)⁻¹ * 1) - 1 = Real.log (1 + t) := by
      field_simp [h1t.ne']; ring
    rw [hval] at h3
    exact h3
  have hg0 : g 0 = 0 := by simp [g]
  have hpos : g 0 < g ε := by
    have hcont : ContinuousOn g (Set.Icc 0 ε) := fun t ht =>
      (hderiv t ht).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope g (fun t => Real.log (1 + t)) hε hcont
      (fun t ht => hderiv t ⟨ht.1.le, ht.2.le⟩)
    have hlogc : 0 < Real.log (1 + c) := Real.log_pos (by linarith [hc.1])
    have hdiv : 0 < (g ε - g 0) / (ε - 0) := hmv ▸ hlogc
    rw [sub_zero, div_pos_iff_of_pos_right hε] at hdiv
    linarith
  rwa [hg0] at hpos

/-- **Exact `1.00×` almost-sure Cesàro `limsup` for any sub-product sequence**
(`ae_limsup_avg_le_of_subproduct`): if `E : ℕ → Set Ω` are measurable with
`P (⋂ i ∈ S, E i) ≤ (ofReal q)^S.card` (`0 ≤ q`), then almost surely
`limsup_N ((∑ i < N, 1_{E i}) / N) ≤ ofReal q`. -/
theorem ae_limsup_avg_le_of_subproduct {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : ℕ → Set Ω} (hmE : ∀ i, MeasurableSet (E i))
    {q : ℝ} (hq0 : 0 ≤ q)
    (hsub : ∀ S : Finset ℕ, P (⋂ i ∈ S, E i) ≤ ENNReal.ofReal q ^ S.card) :
    ∀ᵐ ω ∂P, limsup (fun N : ℕ =>
      (∑ i ∈ Finset.range N, (E i).indicator (1 : Ω → ℝ≥0∞) ω) / (N : ℝ≥0∞)) atTop
      ≤ ENNReal.ofReal q := by
  by_cases hq_zero : q = 0
  · subst hq_zero
    have hnull : ∀ i, P (E i) = 0 := fun i => by
      have h1 := hsub {i}
      simp only [Finset.mem_singleton, Set.iInter_iInter_eq_left, Finset.card_singleton, pow_one,
        ENNReal.ofReal_zero] at h1
      exact le_antisymm h1 bot_le
    have hae : ∀ᵐ ω ∂P, ∀ i, ω ∉ E i := ae_all_iff.2 fun i => by rw [ae_iff]; simpa using hnull i
    filter_upwards [hae] with ω hω
    have h0 : (fun N : ℕ => (∑ i ∈ Finset.range N, (E i).indicator (1 : Ω → ℝ≥0∞) ω) / (N : ℝ≥0∞))
        = fun _ => 0 := by
      funext N
      have hsum0 : ∑ i ∈ Finset.range N, (E i).indicator (1 : Ω → ℝ≥0∞) ω = 0 :=
        Finset.sum_eq_zero fun i _ => Set.indicator_of_notMem (hω i) (1 : Ω → ℝ≥0∞)
      rw [hsum0, ENNReal.zero_div]
    rw [h0, limsup_const]; exact bot_le
  have hqpos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq_zero)
  -- For each `m : ℕ`, let `ε_m = 1 / (m + 1)`. By Borel–Cantelli, a.s. limsup ≤ (1 + ε_m) * q!
  have hstep : ∀ m : ℕ, ∀ᵐ ω ∂P, limsup (fun N : ℕ =>
      (∑ i ∈ Finset.range N, (E i).indicator (1 : Ω → ℝ≥0∞) ω) / (N : ℝ≥0∞)) atTop
      ≤ ENNReal.ofReal ((1 + 1 / ((m + 1 : ℕ) : ℝ)) * q) := by
    intro m
    let ε : ℝ := 1 / ((m + 1 : ℕ) : ℝ)
    have hε : 0 < ε := by positivity
    let c : ℝ := ((1 + ε) * Real.log (1 + ε) - ε) * q
    have hc : 0 < c := mul_pos (kl_pos_of_pos hε) hqpos
    let Bad : ℕ → Set Ω := fun N => {ω | (1 + ε) * q * (N : ℝ)
      < ∑ i ∈ Finset.range N, if ω ∈ E i then (1 : ℝ) else 0}
    have hsum_ne_top : (∑' N : ℕ, P (Bad N)) ≠ ⊤ := by
      have hle : ∀ N : ℕ, P (Bad N) ≤ ENNReal.ofReal (Real.exp (-c)) ^ N := fun N => by
        refine (subproduct_exact_chernoff_le hmE hq0 hsub hε N).trans_eq ?_
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul]
        congr 2; dsimp only [c]; ring
      have hr : ENNReal.ofReal (Real.exp (-c)) < 1 := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.2 (Real.exp_lt_one_iff.2 (by linarith))
      have hgeo_ne_top : (∑' N : ℕ, ENNReal.ofReal (Real.exp (-c)) ^ N) ≠ ⊤ := by
        rw [ENNReal.tsum_geometric]
        exact ENNReal.inv_ne_top.2 (tsub_pos_of_lt hr).ne'
      exact ne_top_of_le_ne_top hgeo_ne_top (tsum_le_tsum hle)
    filter_upwards [ae_eventually_notMem hsum_ne_top] with ω hω
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hω
    refine limsup_le_of_le ⟨0, fun _ _ => bot_le⟩ ?_
    refine eventually_atTop.2 ⟨max N₀ 1, fun N hN => ?_⟩
    have hN0 : N₀ ≤ N := (le_max_left _ _).trans hN
    have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hle_real : (∑ i ∈ Finset.range N, if ω ∈ E i then (1 : ℝ) else 0)
        ≤ (1 + ε) * q * (N : ℝ) := not_lt.1 (hN₀ N hN0)
    have hsum_eq : (∑ i ∈ Finset.range N, (E i).indicator (1 : Ω → ℝ≥0∞) ω)
        = ENNReal.ofReal (∑ i ∈ Finset.range N, if ω ∈ E i then (1 : ℝ) else 0) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by split_ifs <;> norm_num]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : ω ∈ E i
      · simp [hi]
      · simp [hi]
    rw [hsum_eq, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hNpos]
    refine ENNReal.ofReal_le_ofReal ?_
    rwa [div_le_iff₀ hNpos]
  filter_upwards [ae_all_iff.2 hstep] with ω hω
  have htend : Tendsto (fun m : ℕ => ENNReal.ofReal ((1 + 1 / ((m + 1 : ℕ) : ℝ)) * q))
      atTop (𝓝 (ENNReal.ofReal q)) := by
    have h1 : Tendsto (fun m : ℕ => (1 + 1 / ((m + 1 : ℕ) : ℝ)) * q) atTop (𝓝 q) := by
      have hinv : Tendsto (fun m : ℕ => 1 / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
        simpa [Nat.cast_add, Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hinv).mul_const q
    exact ENNReal.tendsto_ofReal h1
  exact ge_of_tendsto' htend hω

/-- **Exact `1.00×` almost-sure Cesàro `limsup` for `L`-spaced sub-product events**
(`ae_limsup_avg_le_of_spaced_subproduct`): splits into `L` residue classes (`L ≥ 1`). -/
theorem ae_limsup_avg_le_of_spaced_subproduct {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L : ℕ} (hL : 1 ≤ L) {E : ℕ → Set Ω}
    (hmE : ∀ i, MeasurableSet (E i)) {q : ℝ} (hq0 : 0 ≤ q)
    (hsub : ∀ (r : Fin L) (S : Finset ℕ),
      P (⋂ k ∈ S, E (k * L + r.1)) ≤ ENNReal.ofReal q ^ S.card) :
    ∀ᵐ ω ∂P, limsup (fun N : ℕ =>
      (∑ i ∈ Finset.range N, (E i).indicator (1 : Ω → ℝ≥0∞) ω) / (N : ℝ≥0∞)) atTop
      ≤ ENNReal.ofReal q := by
  have hr_ae : ∀ r : Fin L, ∀ᵐ ω ∂P, limsup (fun K : ℕ =>
      (∑ k ∈ Finset.range K, (E (k * L + r.1)).indicator (1 : Ω → ℝ≥0∞) ω) / (K : ℝ≥0∞)) atTop
      ≤ ENNReal.ofReal q := fun r =>
    ae_limsup_avg_le_of_subproduct (fun k => hmE (k * L + r.1)) hq0 (hsub r)
  filter_upwards [ae_all_iff.2 hr_ae] with ω hω
  -- For each `N ≥ 1`, let `K = N / L + 1`, so `range N ⊆ ⋃ r : Fin L, (range K).image (· * L + r)`
  -- and `K / N → 1 / L`!
  have hLpos : (0 : ℝ≥0∞) < (L : ℝ≥0∞) := by exact_mod_cast hL
  have hLne0 : (L : ℝ≥0∞) ≠ 0 := hLpos.ne'
  have hLnet : (L : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top L
  have hbound : ∀ N ≥ 1,
      (∑ i ∈ Finset.range N, (E i).indicator (1 : Ω → ℝ≥0∞) ω) / (N : ℝ≥0∞)
        ≤ (((N / L + 1 : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞))
          * ∑ r : Fin L,
              ((∑ k ∈ Finset.range (N / L + 1), (E (k * L + r.1)).indicator (1 : Ω → ℝ≥0∞) ω)
                / ((N / L + 1 : ℕ) : ℝ≥0∞)) := by
    intro N hN
    let K := N / L + 1
    have hKpos : (K : ℝ≥0∞) ≠ 0 := by positivity
    have hKnet : (K : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top K
    have hsub_idx : Finset.range N ⊆ Finset.univ.biUnion fun r : Fin L =>
        (Finset.range K).image fun k => k * L + r.1 := by
      intro i hi
      have hilt := Finset.mem_range.1 hi
      refine Finset.mem_biUnion.2 ⟨⟨i % L, Nat.mod_lt i hL⟩, Finset.mem_univ _,
        Finset.mem_image.2 ⟨i / L, Finset.mem_range.2 ?_, ?_⟩⟩
      · have := Nat.div_le_div_right (c := L) hilt.le; omega
      · exact Nat.div_add_mod' i L
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin L)) : Set (Fin L))
        fun r : Fin L => (Finset.range K).image fun k => k * L + r.1 := fun r₁ _ r₂ _ hne => by
      refine Finset.disjoint_left.2 fun x hx1 hx2 => ?_
      obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.1 hx1
      obtain ⟨k₂, _, heq⟩ := Finset.mem_image.1 hx2
      have hmod : (k₁ * L + r₁.1) % L = (k₂ * L + r₂.1) % L := congrArg (· % L) heq.symm
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt r₁.2, Nat.mod_eq_of_lt r₂.2] at hmod
      exact hne (Fin.ext hmod)
    have hsum_le : ∑ i ∈ Finset.range N, (E i).indicator (1 : Ω → ℝ≥0∞) ω
        ≤ ∑ r : Fin L, ∑ k ∈ Finset.range K, (E (k * L + r.1)).indicator (1 : Ω → ℝ≥0∞) ω := by
      calc ∑ i ∈ Finset.range N, (E i).indicator (1 : Ω → ℝ≥0∞) ω
          ≤ ∑ i ∈ Finset.univ.biUnion
                (fun r : Fin L => (Finset.range K).image fun k => k * L + r.1),
              (E i).indicator (1 : Ω → ℝ≥0∞) ω :=
            Finset.sum_le_sum_of_subset hsub_idx
        _ = ∑ r : Fin L, ∑ i ∈ (Finset.range K).image (fun k => k * L + r.1),
              (E i).indicator (1 : Ω → ℝ≥0∞) ω := Finset.sum_biUnion hdisj
        _ = ∑ r : Fin L, ∑ k ∈ Finset.range K, (E (k * L + r.1)).indicator (1 : Ω → ℝ≥0∞) ω := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_image fun a _ b _ h => by
              have : a * L = b * L := by omega
              exact Nat.eq_of_mul_eq_mul_right hL this
    calc (∑ i ∈ Finset.range N, (E i).indicator (1 : Ω → ℝ≥0∞) ω) / (N : ℝ≥0∞)
        ≤ (∑ r : Fin L, ∑ k ∈ Finset.range K, (E (k * L + r.1)).indicator (1 : Ω → ℝ≥0∞) ω)
            / (N : ℝ≥0∞) := ENNReal.div_le_div_right hsum_le _
      _ = ((K : ℝ≥0∞) / (N : ℝ≥0∞))
            * ∑ r : Fin L, ((∑ k ∈ Finset.range K, (E (k * L + r.1)).indicator (1 : Ω → ℝ≥0∞) ω)
                / (K : ℝ≥0∞)) := by
          have hrhs : ∑ r : Fin L,
                ((∑ k ∈ Finset.range K, (E (k * L + r.1)).indicator (1 : Ω → ℝ≥0∞) ω)
                  / (K : ℝ≥0∞))
              = (∑ r : Fin L, ∑ k ∈ Finset.range K, (E (k * L + r.1)).indicator (1 : Ω → ℝ≥0∞) ω)
                  / (K : ℝ≥0∞) := by
            simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
          rw [hrhs, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
          calc (∑ r : Fin L, ∑ k ∈ Finset.range K, (E (k * L + r.1)).indicator (1 : Ω → ℝ≥0∞) ω)
                * (N : ℝ≥0∞)⁻¹
              = (∑ r : Fin L, ∑ k ∈ Finset.range K, (E (k * L + r.1)).indicator (1 : Ω → ℝ≥0∞) ω)
                  * ((K : ℝ≥0∞) * (K : ℝ≥0∞)⁻¹) * (N : ℝ≥0∞)⁻¹ := by
                rw [ENNReal.mul_inv_cancel hKpos hKnet, mul_one]
            _ = (K : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ * ((∑ r : Fin L, ∑ k ∈ Finset.range K,
                  (E (k * L + r.1)).indicator (1 : Ω → ℝ≥0∞) ω) * (K : ℝ≥0∞)⁻¹) := by ring
  have hK_tend : Tendsto (fun N : ℕ => N / L + 1) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b * L, fun N hN => by
      have := Nat.div_le_div_right (c := L) hN
      rw [Nat.mul_div_cancel b hL] at this; omega⟩
  have hsum_ls : limsup (fun N : ℕ => ∑ r : Fin L,
        ((∑ k ∈ Finset.range (N / L + 1), (E (k * L + r.1)).indicator (1 : Ω → ℝ≥0∞) ω)
          / ((N / L + 1 : ℕ) : ℝ≥0∞))) atTop ≤ (L : ℝ≥0∞) * ENNReal.ofReal q := by
    calc limsup _ atTop
        ≤ ∑ r : Fin L, limsup (fun N : ℕ =>
            (∑ k ∈ Finset.range (N / L + 1), (E (k * L + r.1)).indicator (1 : Ω → ℝ≥0∞) ω)
              / ((N / L + 1 : ℕ) : ℝ≥0∞)) atTop := limsup_sum_le_nat Finset.univ _
      _ ≤ ∑ _r : Fin L, ENNReal.ofReal q :=
          Finset.sum_le_sum fun r _ => (hK_tend.limsup_comp_le_limsup).trans (hω r)
      _ = (L : ℝ≥0∞) * ENNReal.ofReal q := by simp [Finset.sum_const, nsmul_eq_mul]
  have hrat_tend : Tendsto (fun N : ℕ => (((N / L + 1 : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞))) atTop
      (𝓝 ((L : ℝ≥0∞)⁻¹)) := by
    have hr : Tendsto (fun N : ℕ => (((N / L + 1 : ℕ) : ℝ) / (N : ℝ))) atTop (𝓝 ((L : ℝ)⁻¹)) := by
      have hLreal : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
      have hupper : Tendsto (fun N : ℕ => (L : ℝ)⁻¹ + 1 / (N : ℝ)) atTop (𝓝 ((L : ℝ)⁻¹)) := by
        simpa using (tendsto_const_nhds (x := (L : ℝ)⁻¹)).add
          (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => (L : ℝ)⁻¹)
        (h := fun N : ℕ => (L : ℝ)⁻¹ + 1 / (N : ℝ)) tendsto_const_nhds hupper ?_ ?_
      · refine eventually_atTop.2 ⟨1, fun N hN => ?_⟩
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
        rw [inv_eq_one_div, div_le_div_iff₀ hLreal hNpos, one_mul]
        have : N ≤ (N / L + 1) * L := by
          have := Nat.lt_div_mul_add (a := N) (b := L) hL
          have hmul : (N / L + 1) * L = N / L * L + L := by ring
          omega
        exact_mod_cast this
      · refine eventually_atTop.2 ⟨1, fun N hN => ?_⟩
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
        have hdiv : ((N / L : ℕ) : ℝ) * (L : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self N L
        have h1 : ((N / L : ℕ) : ℝ) / (N : ℝ) ≤ (L : ℝ)⁻¹ := by
          rw [inv_eq_one_div, div_le_div_iff₀ hNpos hLreal, one_mul]; exact hdiv
        push_cast; rw [add_div]; linarith
    have hev : ∀ᶠ N : ℕ in atTop,
        (((N / L + 1 : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞)) = ENNReal.ofReal (((N / L + 1 : ℕ) : ℝ) / (N : ℝ))
        := eventually_atTop.2 ⟨1, fun N hN => by
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      rw [ENNReal.ofReal_div_of_pos hNpos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]⟩
    have hinv_eq : ENNReal.ofReal ((L : ℝ)⁻¹) = (L : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast hL), ENNReal.ofReal_natCast]
    rw [← hinv_eq]
    exact (ENNReal.tendsto_ofReal hr).congr' (hev.mono fun _ h => h.symm)
  calc limsup (fun N : ℕ =>
        (∑ i ∈ Finset.range N, (E i).indicator (1 : Ω → ℝ≥0∞) ω) / (N : ℝ≥0∞)) atTop
      ≤ limsup (fun N : ℕ => (((N / L + 1 : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞))
          * ∑ r : Fin L, ((∑ k ∈ Finset.range (N / L + 1),
              (E (k * L + r.1)).indicator (1 : Ω → ℝ≥0∞) ω) / ((N / L + 1 : ℕ) : ℝ≥0∞))) atTop :=
        limsup_le_limsup (eventually_atTop.2 ⟨1, hbound⟩)
    _ ≤ limsup (fun N : ℕ => (((N / L + 1 : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞))) atTop
          * limsup (fun N : ℕ => ∑ r : Fin L, ((∑ k ∈ Finset.range (N / L + 1),
              (E (k * L + r.1)).indicator (1 : Ω → ℝ≥0∞) ω) / ((N / L + 1 : ℕ) : ℝ≥0∞))) atTop :=
        ENNReal.limsup_mul_le'
          (Or.inl (by rw [hrat_tend.limsup_eq]; exact ENNReal.inv_ne_zero.2 hLnet))
          (Or.inl (by rw [hrat_tend.limsup_eq]; exact ENNReal.inv_ne_top.2 hLne0))
    _ ≤ (L : ℝ≥0∞)⁻¹ * ((L : ℝ≥0∞) * ENNReal.ofReal q) := by
        rw [hrat_tend.limsup_eq]; exact mul_le_mul_right hsum_ls _
    _ = ENNReal.ofReal q := by rw [← mul_assoc, ENNReal.inv_mul_cancel hLne0 hLnet, one_mul]

/-- **1D discrete Vitali / greedy multiplicity-≤-2 covering (`vitali_1d_card_le`):**
for any finite set `M : ℕ`, any nonnegative weights `f : ℕ → ℝ`, and any threshold `α > 0`, let
`G := {b ∈ range M | ∃ l ≤ b, ∃ r < M, b ≤ r ∧ α * (r + 1 - l) < ∑ c ∈ Icc l r, f c}`.
Then `α * G.card ≤ 2 * ∑ c ∈ range M, f c`. -/
theorem vitali_1d_card_le {M : ℕ} {f : ℕ → ℝ} (hf : ∀ c, 0 ≤ f c) {α : ℝ} (hα : 0 < α) :
    let G := (Finset.range M).filter fun b =>
      ∃ l r, l ≤ b ∧ b ≤ r ∧ r < M ∧ α * ((r + 1 - l : ℕ) : ℝ) < ∑ c ∈ Finset.Icc l r, f c
    α * (G.card : ℝ) ≤ 2 * ∑ c ∈ Finset.range M, f c := by
  intro G
  -- Construct a greedy family of intervals `I_k = [l_k, r_k]` covering `G` with multiplicity ≤ 2:
  -- For every `b ∈ G`, let `rMax b` be the max `r < M` with some `l ≤ b` witnessing `b ∈ G`,
  -- and let `lOf b` be the witnessing `l ≤ b`. Actually even simpler: induction on `k` over
  -- `G_k = G.filter (· < k)`? No, induction on `n` = `#` of intervals in any finite family `ℐ`!
  -- General 10-line lemma: for ANY `ℐ : List (ℕ × ℕ)` of intervals `[l, r]` (`l ≤ r`), there is a
  -- sublist `𝒥` covering the SAME union `⋃ I ∈ ℐ, Icc I.1 I.2` where EVERY `x : ℕ` lies in at
  -- most 2 intervals of `𝒥`!
  have hcov_mult2 : ∀ (L : List (ℕ × ℕ)),
      ∃ J : List (ℕ × ℕ),
        (∀ p ∈ J, p ∈ L)
        ∧ (∀ x : ℕ, (∃ p ∈ L, p.1 ≤ x ∧ x ≤ p.2) → ∃ p ∈ J, p.1 ≤ x ∧ x ≤ p.2)
        ∧ (∀ x : ℕ, (J.filter fun p => decide (p.1 ≤ x ∧ x ≤ p.2)).length ≤ 2) := by
    intro L
    -- Pick a minimum-length sublist `J` of `L` with the same union.
    have hex_min : ∃ J : List (ℕ × ℕ),
        (∀ p ∈ J, p ∈ L)
        ∧ (∀ x : ℕ, (∃ p ∈ L, p.1 ≤ x ∧ x ≤ p.2) → ∃ p ∈ J, p.1 ≤ x ∧ x ≤ p.2)
        ∧ ∀ J' : List (ℕ × ℕ), (∀ p ∈ J', p ∈ L) →
            (∀ x : ℕ, (∃ p ∈ L, p.1 ≤ x ∧ x ≤ p.2) → ∃ p ∈ J', p.1 ≤ x ∧ x ≤ p.2) →
            J.length ≤ J'.length := by
      let P_len : ℕ → Prop := fun k => ∃ J : List (ℕ × ℕ), J.length = k ∧ (∀ p ∈ J, p ∈ L)
        ∧ (∀ x : ℕ, (∃ p ∈ L, p.1 ≤ x ∧ x ≤ p.2) → ∃ p ∈ J, p.1 ≤ x ∧ x ≤ p.2)
      have hne : ∃ k, P_len k := ⟨L.length, L, rfl, fun _ h => h, fun _ h => h⟩
      let k₀ := Nat.find hne
      obtain ⟨J, hJlen, hJsub, hJcov⟩ := Nat.find_spec hne
      exact ⟨J, hJsub, hJcov, fun J' h1 h2 => hJlen ▸ Nat.find_min' hne ⟨J', rfl, h1, h2⟩⟩
    obtain ⟨J, hJsub, hJcov, hJmin⟩ := hex_min
    refine ⟨J, hJsub, hJcov, fun x => ?_⟩
    by_contra hgt; push Not at hgt
    -- Three distinct indices `i < j < k` in `J` all cover `x`: one of their intervals lies inside
    -- the union of the other two, contradicting minimality of `J.length`!
    let F := (List.finRange J.length).filter fun idx =>
      decide ((J[idx.1]).1 ≤ x ∧ x ≤ (J[idx.1]).2)
    have hF_len : 3 ≤ F.length := by
      have hmap : F.map (fun idx : Fin J.length => J[idx.1])
          = J.filter (fun p => decide (p.1 ≤ x ∧ x ≤ p.2)) := by
        have hfin : (List.finRange J.length).map (fun idx : Fin J.length => J[idx.1]) = J :=
          List.map_getElem_finRange J
        have hfilt := congrArg (List.filter (fun p => decide (p.1 ≤ x ∧ x ≤ p.2))) hfin
        rw [List.filter_map] at hfilt
        simpa [F, Function.comp_def] using hfilt
      rw [← hmap, List.length_map] at hgt; omega
    let i₁ := F[0]'(by omega)
    let i₂ := F[1]'(by omega)
    let i₃ := F[2]'(by omega)
    have hF_nd : F.Nodup := (List.nodup_finRange J.length).filter _
    have hne12 : i₁ ≠ i₂ := fun h => by
      have := (List.pairwise_iff_getElem.1 hF_nd) 0 1 (by omega) (by omega) (by omega); exact this h
    have hne13 : i₁ ≠ i₃ := fun h => by
      have := (List.pairwise_iff_getElem.1 hF_nd) 0 2 (by omega) (by omega) (by omega); exact this h
    have hne23 : i₂ ≠ i₃ := fun h => by
      have := (List.pairwise_iff_getElem.1 hF_nd) 1 2 (by omega) (by omega) (by omega); exact this h
    have hx1 : (J[i₁.1]).1 ≤ x ∧ x ≤ (J[i₁.1]).2 := by
      have hm : i₁ ∈ F := List.getElem_mem (l := F) (by omega)
      exact of_decide_eq_true (List.mem_filter.1 hm).2
    have hx2 : (J[i₂.1]).1 ≤ x ∧ x ≤ (J[i₂.1]).2 := by
      have hm : i₂ ∈ F := List.getElem_mem (l := F) (by omega)
      exact of_decide_eq_true (List.mem_filter.1 hm).2
    have hx3 : (J[i₃.1]).1 ≤ x ∧ x ≤ (J[i₃.1]).2 := by
      have hm : i₃ ∈ F := List.getElem_mem (l := F) (by omega)
      exact of_decide_eq_true (List.mem_filter.1 hm).2
    -- Among 3 intervals containing `x`, pick one with min left endpoint `iL` and one with max right
    -- endpoint `iR`: the third `iM` has `iM ≠ iL`, `iM ≠ iR`, and `I(iM) ⊆ I(iL) ∪ I(iR)`!
    have hex_drop : ∃ i_drop : Fin J.length, ∀ y : ℕ,
        (J[i_drop.1]).1 ≤ y ∧ y ≤ (J[i_drop.1]).2 →
        ∃ i_keep : Fin J.length, i_keep ≠ i_drop ∧ (J[i_keep.1]).1 ≤ y ∧ y ≤ (J[i_keep.1]).2 := by
      -- Check which of `i₁, i₂, i₃` is covered by the other two:
      by_cases h1 : (J[i₂.1]).1 ≤ (J[i₁.1]).1 ∧ (J[i₁.1]).2 ≤ (J[i₃.1]).2
      · exact ⟨i₁, fun y hy => if hyx : y ≤ x then ⟨i₂, hne12.symm, by omega, by omega⟩
          else ⟨i₃, hne13.symm, by omega, by omega⟩⟩
      by_cases h2 : (J[i₃.1]).1 ≤ (J[i₁.1]).1 ∧ (J[i₁.1]).2 ≤ (J[i₂.1]).2
      · exact ⟨i₁, fun y hy => if hyx : y ≤ x then ⟨i₃, hne13.symm, by omega, by omega⟩
          else ⟨i₂, hne12.symm, by omega, by omega⟩⟩
      by_cases h3 : (J[i₁.1]).1 ≤ (J[i₂.1]).1 ∧ (J[i₂.1]).2 ≤ (J[i₃.1]).2
      · exact ⟨i₂, fun y hy => if hyx : y ≤ x then ⟨i₁, hne12, by omega, by omega⟩
          else ⟨i₃, hne23.symm, by omega, by omega⟩⟩
      by_cases h4 : (J[i₃.1]).1 ≤ (J[i₂.1]).1 ∧ (J[i₂.1]).2 ≤ (J[i₁.1]).2
      · exact ⟨i₂, fun y hy => if hyx : y ≤ x then ⟨i₃, hne23.symm, by omega, by omega⟩
          else ⟨i₁, hne12, by omega, by omega⟩⟩
      by_cases h5 : (J[i₁.1]).1 ≤ (J[i₃.1]).1 ∧ (J[i₃.1]).2 ≤ (J[i₂.1]).2
      · exact ⟨i₃, fun y hy => if hyx : y ≤ x then ⟨i₁, hne13, by omega, by omega⟩
          else ⟨i₂, hne23, by omega, by omega⟩⟩
      · have h6 : (J[i₂.1]).1 ≤ (J[i₃.1]).1 ∧ (J[i₃.1]).2 ≤ (J[i₁.1]).2 := by omega
        exact ⟨i₃, fun y hy => if hyx : y ≤ x then ⟨i₂, hne23, by omega, by omega⟩
          else ⟨i₁, hne13, by omega, by omega⟩⟩
    obtain ⟨i_drop, hdrop⟩ := hex_drop
    let J' := J.eraseIdx i_drop.1
    have hJ'_sub : ∀ p ∈ J', p ∈ L := fun p hp => hJsub p (List.mem_of_mem_eraseIdx hp)
    have hmem_erase : ∀ k' : Fin J.length, k' ≠ i_drop → J[k'.1] ∈ J' := by
      intro k' hk'ne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk'ne) with hlt | hlt
      · have hlt' : k'.1 < J'.length := by rw [List.length_eraseIdx_of_lt i_drop.2]; omega
        have heq : J'[k'.1]'hlt' = J[k'.1] := List.getElem_eraseIdx_of_lt hlt' hlt
        rw [← heq]; exact List.getElem_mem hlt'
      · have hlt' : k'.1 - 1 < J'.length := by rw [List.length_eraseIdx_of_lt i_drop.2]; omega
        have hge : i_drop.1 ≤ k'.1 - 1 := by omega
        have heq : J'[k'.1 - 1]'hlt' = J[k'.1 - 1 + 1] := List.getElem_eraseIdx_of_ge hlt' hge
        have hidx : k'.1 - 1 + 1 = k'.1 := by omega
        simp only [hidx] at heq
        rw [← heq]; exact List.getElem_mem hlt'
    have hJ'_cov : ∀ y : ℕ, (∃ p ∈ L, p.1 ≤ y ∧ y ≤ p.2) → ∃ p ∈ J', p.1 ≤ y ∧ y ≤ p.2 := by
      intro y hy
      obtain ⟨p, hpJ, hpy⟩ := hJcov y hy
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hpJ
      by_cases hkeq : (⟨k, hk⟩ : Fin J.length) = i_drop
      · have hpy' : (J[i_drop.1]).1 ≤ y ∧ y ≤ (J[i_drop.1]).2 := by
          have hkval : k = i_drop.1 := congrArg Fin.val hkeq
          simpa [hkval] using hpy
        obtain ⟨k', hk'ne, hk'y⟩ := hdrop y hpy'
        exact ⟨J[k'.1], hmem_erase k' hk'ne, hk'y⟩
      · exact ⟨J[k], hmem_erase ⟨k, hk⟩ hkeq, hpy⟩
    have hle := hJmin J' hJ'_sub hJ'_cov
    have hlen' : J'.length = J.length - 1 := List.length_eraseIdx_of_lt i_drop.2
    have hpos : 0 < J.length := Fin.pos i_drop
    omega
  -- Collect one witnessing interval `(l, r)` for each `b ∈ G`!
  have hwit : ∀ b : ℕ, b ∈ G → ∃ p : ℕ × ℕ,
      p.1 ≤ b ∧ b ≤ p.2 ∧ p.2 < M
      ∧ α * ((p.2 + 1 - p.1 : ℕ) : ℝ) < ∑ c ∈ Finset.Icc p.1 p.2, f c := fun b hb => by
    dsimp only [G] at hb
    obtain ⟨l, r, hlb, hbr, hrM, hgt⟩ := (Finset.mem_filter.1 hb).2
    exact ⟨(l, r), hlb, hbr, hrM, hgt⟩
  let L_iv : List (ℕ × ℕ) := G.toList.attach.map fun b =>
    (hwit b.1 (Finset.mem_toList.1 b.2)).choose
  have hL_spec : ∀ p ∈ L_iv, p.1 ≤ p.2 ∧ p.2 < M
      ∧ α * ((p.2 + 1 - p.1 : ℕ) : ℝ) < ∑ c ∈ Finset.Icc p.1 p.2, f c := fun p hp => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hp
    have h := (hwit b.1 (Finset.mem_toList.1 b.2)).choose_spec
    exact ⟨h.1.trans h.2.1, h.2.2.1, h.2.2.2⟩
  obtain ⟨J, hJsub, hJcov, hJmult⟩ := hcov_mult2 L_iv
  have hG_cov : ∀ b ∈ G, ∃ p ∈ J, p.1 ≤ b ∧ b ≤ p.2 := fun b hb => by
    refine hJcov b ?_
    have hbL : b ∈ G.toList := Finset.mem_toList.2 hb
    let p0 := (hwit b hb).choose
    have hp0_mem : p0 ∈ L_iv :=
      List.mem_map.2 ⟨⟨b, hbL⟩, List.mem_attach _ _, rfl⟩
    have hp0_sp := (hwit b hb).choose_spec
    exact ⟨p0, hp0_mem, hp0_sp.1, hp0_sp.2.1⟩
  -- Count `G.card ≤ ∑_{p ∈ J} (p.2 + 1 - p.1)`!
  have hG_card_le : (G.card : ℝ) ≤ (J.map fun p => ((p.2 + 1 - p.1 : ℕ) : ℝ)).sum := by
    have hnat : G.card ≤ (J.map fun p => p.2 + 1 - p.1).sum := by
      have hsub_bi : G ⊆ J.toFinset.biUnion fun p => Finset.Icc p.1 p.2 := by
        intro b hb
        obtain ⟨p, hpJ, h1, h2⟩ := hG_cov b hb
        exact Finset.mem_biUnion.2 ⟨p, List.mem_toFinset.2 hpJ, Finset.mem_Icc.2 ⟨h1, h2⟩⟩
      calc G.card ≤ (J.toFinset.biUnion fun p => Finset.Icc p.1 p.2).card :=
            Finset.card_le_card hsub_bi
        _ ≤ ∑ p ∈ J.toFinset, (Finset.Icc p.1 p.2).card := Finset.card_biUnion_le
        _ = ∑ p ∈ J.toFinset, (p.2 + 1 - p.1) := by simp [Nat.card_Icc]
        _ ≤ (J.map fun p => p.2 + 1 - p.1).sum := by
            clear hsub_bi hG_cov hJcov hJmult hJsub
            induction J with
            | nil => simp
            | cons p rest ih =>
              simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
              by_cases hp : p ∈ rest.toFinset
              · rw [Finset.insert_eq_of_mem hp]; omega
              · rw [Finset.sum_insert hp]; omega
    have hcast : ∀ K : List (ℕ × ℕ), (((K.map fun p => p.2 + 1 - p.1).sum : ℕ) : ℝ)
        = (K.map fun p => ((p.2 + 1 - p.1 : ℕ) : ℝ)).sum := by
      intro K; induction K with
      | nil => simp
      | cons p rest ih => simp [ih]
    rw [← hcast J]; exact_mod_cast hnat
  -- Multiply by `α > 0` and apply `(hL_spec _ (hJsub _ _)).2.2` to each `p ∈ J`!
  have hα_sum : α * (J.map fun p => ((p.2 + 1 - p.1 : ℕ) : ℝ)).sum
      ≤ (J.map fun p => ∑ c ∈ Finset.Icc p.1 p.2, f c).sum := by
    have hmul_list : ∀ K : List (ℕ × ℕ), (∀ p ∈ K, p ∈ L_iv) →
        α * (K.map fun p => ((p.2 + 1 - p.1 : ℕ) : ℝ)).sum
          ≤ (K.map fun p => ∑ c ∈ Finset.Icc p.1 p.2, f c).sum := by
      intro K hK
      induction K with
      | nil => simp
      | cons p rest ih =>
        simp only [List.map_cons, List.sum_cons, mul_add]
        have h1 := (hL_spec p (hK p (List.mem_cons_self ..))).2.2.le
        have h2 := ih fun q hq => hK q (List.mem_cons_of_mem p hq)
        linarith
    exact hmul_list J hJsub
  -- Swap sums over `p ∈ J` and `c ∈ range M`, using `hJmult c ≤ 2`!
  have hswap : (J.map fun p => ∑ c ∈ Finset.Icc p.1 p.2, f c).sum
      ≤ 2 * ∑ c ∈ Finset.range M, f c := by
    have heq : (J.map fun p => ∑ c ∈ Finset.Icc p.1 p.2, f c).sum
        = ∑ c ∈ Finset.range M,
            ((J.filter fun p => decide (p.1 ≤ c ∧ c ≤ p.2)).length : ℝ) * f c := by
      have hsub_M : ∀ p ∈ J, Finset.Icc p.1 p.2 ⊆ Finset.range M := fun p hp c hc => by
        have h2 := (hL_spec p (hJsub p hp)).2.1
        have hc2 := (Finset.mem_Icc.1 hc).2
        exact Finset.mem_range.2 (by omega)
      have haux : ∀ K : List (ℕ × ℕ), (∀ p ∈ K, Finset.Icc p.1 p.2 ⊆ Finset.range M) →
          (K.map fun p => ∑ c ∈ Finset.Icc p.1 p.2, f c).sum
            = ∑ c ∈ Finset.range M,
                ((K.filter fun p => decide (p.1 ≤ c ∧ c ≤ p.2)).length : ℝ) * f c := by
        intro K hK
        induction K with
        | nil => simp
        | cons p rest ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [ih fun q hq => hK q (List.mem_cons_of_mem p hq)]
          have hp_eq : ∑ c ∈ Finset.Icc p.1 p.2, f c
              = ∑ c ∈ Finset.range M, if p.1 ≤ c ∧ c ≤ p.2 then f c else 0 := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext c; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
            exact ⟨fun h => ⟨Finset.mem_range.1 (hK p (List.mem_cons_self ..) (Finset.mem_Icc.2 h)),
              h⟩, fun h => h.2⟩
          rw [hp_eq, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [List.filter_cons]
          by_cases hc : p.1 ≤ c ∧ c ≤ p.2
          · simp only [hc.1, hc.2, and_self, decide_true, ↓reduceIte, List.length_cons,
              Nat.cast_add, Nat.cast_one]
            ring
          · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
      exact haux J hsub_M
    rw [heq, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    have h2 : ((J.filter fun p => decide (p.1 ≤ c ∧ c ≤ p.2)).length : ℝ) ≤ 2 := by
      exact_mod_cast hJmult c
    exact mul_le_mul_of_nonneg_right h2 (hf c)
  calc α * (G.card : ℝ)
      ≤ α * (J.map fun p => ((p.2 + 1 - p.1 : ℕ) : ℝ)).sum :=
        mul_le_mul_of_nonneg_left hG_card_le hα.le
    _ ≤ (J.map fun p => ∑ c ∈ Finset.Icc p.1 p.2, f c).sum := hα_sum
    _ ≤ 2 * ∑ c ∈ Finset.range M, f c := hswap

end ExactSubproductSlln

end Unisono.Solutions.Adaptive

