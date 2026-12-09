/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunArqDrainFlush

/-!
# Free-`β` Multi-Episode Drain and Spaced Active-Point Counting

Spaced active-point counting (`card_spaced_active_le_flush`) and the free-`β`
rescaled multi-episode drain tail (`measure_freeBeta_multiEpisode_drain_le`).
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-! ## Section 2 — Spaced Active-Point Counting & Free-`β` Multi-Episode Drain -/

section SpacedActiveAndFreeBeta

/-- **Active-point counting on `δ`-grid cells (`card_spaced_active_le_flush`):**
let `X : Time → ℝ` be monotone right-continuous, `δ > 0`, `m_step ≥ 1`, and let `S : Finset ι` be
points `t : ι → Time` in `[a, a + N * δ)` whose pairwise spacing is at least `m_step * δ` and
satisfying `0 < backlogM X (t i)`. Then `m_step * δ * S.card` is bounded by the `flushActiveDur`
sum (with flush parameter `m_step + 1`) plus `m_step` extra jump cells on
`[a, a + (N + m_step) * δ)`.
Every active point `t i ∈ [a + k * δ, a + (k + 1) * δ)` owns `m_step` disjoint grid cells
`k, k + 1, ..., k + m_step - 1`, on each of which either `flushActiveDur` equals `δ` or a jump
occurred in `[a + k * δ, a + (k + 1) * δ)`. -/
theorem card_spaced_active_le_flush {ι : Type*} {X : Time → ℝ} (hmono : Monotone X)
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) {a δ : ℝ} (hδ : 0 < δ)
    {m_step N : ℕ} (hm : 1 ≤ m_step) {S : Finset ι} {t : ι → Time}
    (hmem : ∀ i ∈ S, a ≤ t i ∧ t i < a + (N : ℝ) * δ)
    (hact : ∀ i ∈ S, 0 < backlogM X (t i))
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      (m_step : ℝ) * δ ≤ |t i - t j|) :
    (m_step : ℝ) * δ * (S.card : ℝ)
      ≤ ∑ k ∈ Finset.range (N + m_step),
          (flushActiveDur X δ (m_step + 1) (a + (k : ℝ) * δ)
            + if 0 < X (a + ((k + 1 : ℕ) : ℝ) * δ) - X (a + (k : ℝ) * δ)
              then (m_step : ℝ) * δ else 0) := by
  classical
  let idx : ι → ℕ := fun i => Nat.floor ((t i - a) / δ)
  have hidx_bounds : ∀ i ∈ S,
      idx i < N ∧ a + (idx i : ℝ) * δ ≤ t i ∧ t i < a + ((idx i + 1 : ℕ) : ℝ) * δ := by
    intro i hi
    obtain ⟨hlo, hhi⟩ := hmem i hi
    have hnn : 0 ≤ (t i - a) / δ := div_nonneg (sub_nonneg.2 hlo) hδ.le
    have h1 := (le_div_iff₀ hδ).1 (Nat.floor_le hnn)
    have h2 := (div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one ((t i - a) / δ))
    have hlt_N : idx i < N := by
      have : (t i - a) / δ < (N : ℝ) := (div_lt_iff₀ hδ).2 (by linarith)
      exact (Nat.floor_lt hnn).2 this
    exact ⟨hlt_N, by linarith, by push_cast; linarith⟩
  let blk : ι → Finset ℕ := fun i => Finset.Ico (idx i) (idx i + m_step)
  have hdisj : Set.PairwiseDisjoint (S : Set ι) blk := by
    intro i hi j hj hne
    rw [Function.onFun, Finset.disjoint_left]
    intro k hk1 hk2
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hk1
    obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.1 hk2
    obtain ⟨-, hti1, hti2⟩ := hidx_bounds i hi
    obtain ⟨-, htj1, htj2⟩ := hidx_bounds j hj
    have hsp := hsep i hi j hj hne
    have hdiff_lt : |t i - t j| < (m_step : ℝ) * δ := by
      rw [abs_lt]
      have h1 : (idx i : ℝ) + 1 ≤ (idx j : ℝ) + (m_step : ℝ) := by
        exact_mod_cast (by omega : idx i + 1 ≤ idx j + m_step)
      have h2 : (idx j : ℝ) + 1 ≤ (idx i : ℝ) + (m_step : ℝ) := by
        exact_mod_cast (by omega : idx j + 1 ≤ idx i + m_step)
      push_cast at hti2 htj2
      constructor <;> nlinarith
    linarith
  have hsub : S.biUnion blk ⊆ Finset.range (N + m_step) := by
    intro k hk
    obtain ⟨i, hi, hki⟩ := Finset.mem_biUnion.1 hk
    have hlt := (hidx_bounds i hi).1
    have hle := (Finset.mem_Ico.1 hki).2
    exact Finset.mem_range.2 (by omega)
  have hterm : ∀ i ∈ S,
      (m_step : ℝ) * δ
        ≤ ∑ k ∈ blk i,
            (flushActiveDur X δ (m_step + 1) (a + (k : ℝ) * δ)
              + if 0 < X (a + ((k + 1 : ℕ) : ℝ) * δ) - X (a + (k : ℝ) * δ)
                then (m_step : ℝ) * δ else 0) := by
    intro i hi
    obtain ⟨-, hti1, hti2⟩ := hidx_bounds i hi
    have hdx_nn : 0 ≤ X (a + ((idx i + 1 : ℕ) : ℝ) * δ) - X (a + (idx i : ℝ) * δ) :=
      sub_nonneg.2 (hmono (by push_cast; linarith))
    by_cases hdx : 0 < X (a + ((idx i + 1 : ℕ) : ℝ) * δ) - X (a + (idx i : ℝ) * δ)
    · have hmem0 : idx i ∈ blk i := Finset.mem_Ico.2 ⟨le_rfl, by omega⟩
      have hnonneg : ∀ k ∈ blk i,
          0 ≤ flushActiveDur X δ (m_step + 1) (a + (k : ℝ) * δ)
            + if 0 < X (a + ((k + 1 : ℕ) : ℝ) * δ) - X (a + (k : ℝ) * δ)
              then (m_step : ℝ) * δ else 0 := fun k _ => by
        have hfl0 : 0 ≤ flushActiveDur X δ (m_step + 1) (a + (k : ℝ) * δ) := by
          unfold flushActiveDur; split_ifs <;> linarith
        split_ifs <;> positivity
      have h1 := Finset.single_le_sum hnonneg hmem0
      rw [ite_eq_left hdx] at h1
      have hfl0 : 0 ≤ flushActiveDur X δ (m_step + 1) (a + (idx i : ℝ) * δ) := by
        unfold flushActiveDur; split_ifs <;> linarith
      linarith
    · have hdx0 : X (a + ((idx i + 1 : ℕ) : ℝ) * δ) - X (a + (idx i : ℝ) * δ) = 0 :=
        le_antisymm (not_lt.1 hdx) hdx_nn
      -- Since no jump occurred in `[u_{idx i}, u_{idx i + 1}]` and `0 < backlogM X (t i)`,
      -- we must have `0 < backlogM X (u_{idx i})`!
      have hpos0 : 0 < backlogM X (a + (idx i : ℝ) * δ) := by
        have hrec := backlogM_add_le hmono hright (a + (idx i : ℝ) * δ) (sub_nonneg.2 hti1)
        have heq : a + (idx i : ℝ) * δ + (t i - (a + (idx i : ℝ) * δ)) = t i := by ring
        rw [heq] at hrec
        have hXle : X (t i) ≤ X (a + ((idx i + 1 : ℕ) : ℝ) * δ) := hmono hti2.le
        have hXeq : X (t i) - X (a + (idx i : ℝ) * δ) ≤ 0 := by linarith
        have hbt := hact i hi
        by_contra hle0
        have hb0 : backlogM X (a + (idx i : ℝ) * δ) = 0 :=
          le_antisymm (not_lt.1 hle0) (backlogM_nonneg hright _)
        rw [hb0] at hrec
        have hm0 : max (0 : ℝ) (0 - (t i - (a + (idx i : ℝ) * δ))) = 0 :=
          max_eq_left (by linarith)
        linarith
      -- Therefore `flushActiveDur X δ (m_step + 1)` equals `δ` on ALL `k ∈ blk i`!
      have hall : ∀ k ∈ blk i, flushActiveDur X δ (m_step + 1) (a + (k : ℝ) * δ) = δ := by
        intro k hk
        obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.1 hk
        unfold flushActiveDur
        refine ite_eq_left ⟨k - idx i, by omega, ?_⟩
        have hpt : a + (k : ℝ) * δ - ((k - idx i : ℕ) : ℝ) * δ = a + (idx i : ℝ) * δ := by
          rw [Nat.cast_sub hk1]; ring
        rwa [hpt]
      have hsum_ge : ∑ k ∈ blk i, δ
          ≤ ∑ k ∈ blk i,
              (flushActiveDur X δ (m_step + 1) (a + (k : ℝ) * δ)
                + if 0 < X (a + ((k + 1 : ℕ) : ℝ) * δ) - X (a + (k : ℝ) * δ)
                  then (m_step : ℝ) * δ else 0) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [hall k hk]; split_ifs <;> linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m_step) hδ.le]
      rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul] at hsum_ge
      exact hsum_ge
  have hnonneg_all : ∀ k ∈ Finset.range (N + m_step),
      0 ≤ flushActiveDur X δ (m_step + 1) (a + (k : ℝ) * δ)
        + if 0 < X (a + ((k + 1 : ℕ) : ℝ) * δ) - X (a + (k : ℝ) * δ)
          then (m_step : ℝ) * δ else 0 := fun k _ => by
    have hfl0 : 0 ≤ flushActiveDur X δ (m_step + 1) (a + (k : ℝ) * δ) := by
      unfold flushActiveDur; split_ifs <;> linarith
    split_ifs <;> positivity
  calc (m_step : ℝ) * δ * (S.card : ℝ)
      = ∑ _i ∈ S, ((m_step : ℝ) * δ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ S, ∑ k ∈ blk i,
          (flushActiveDur X δ (m_step + 1) (a + (k : ℝ) * δ)
            + if 0 < X (a + ((k + 1 : ℕ) : ℝ) * δ) - X (a + (k : ℝ) * δ)
              then (m_step : ℝ) * δ else 0) := Finset.sum_le_sum hterm
    _ = ∑ k ∈ S.biUnion blk,
          (flushActiveDur X δ (m_step + 1) (a + (k : ℝ) * δ)
            + if 0 < X (a + ((k + 1 : ℕ) : ℝ) * δ) - X (a + (k : ℝ) * δ)
              then (m_step : ℝ) * δ else 0) := (Finset.sum_biUnion hdisj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => hnonneg_all k hk

/-- Telescoping form of `flushActiveDur_sum_le` retaining the endpoint potential
`flushPot X Δ p (t₀ + M * Δ)`. -/
private theorem flushActiveDur_sum_add_pot_le {X : Time → ℝ} (hmono : Monotone X)
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) (t₀ : Time) {Δ : ℝ} (hΔ : 0 < Δ)
    (p M : ℕ) :
    (∑ j ∈ Finset.range M, flushActiveDur X Δ p (t₀ + (j : ℝ) * Δ))
        + flushPot X Δ p (t₀ + (M : ℝ) * Δ)
      ≤ flushPot X Δ p t₀ + ∑ j ∈ Finset.range M, paddedIncK X Δ p (t₀ + (j : ℝ) * Δ) := by
  let t : ℕ → Time := fun j => t₀ + (j : ℝ) * Δ
  have hstep : ∀ j, flushActiveDur X Δ p (t j) + flushPot X Δ p (t (j + 1))
      ≤ flushPot X Δ p (t j) + paddedIncK X Δ p (t j) := fun j => by
    have ht1 : t j + Δ = t (j + 1) := by dsimp only [t]; push_cast; ring
    rw [← ht1]; exact flushActiveDur_step_le hmono hright hΔ p (t j)
  have hsum := Finset.sum_le_sum (s := Finset.range M) fun j _ => hstep j
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have htel : ∑ j ∈ Finset.range M, flushPot X Δ p (t (j + 1))
        - ∑ j ∈ Finset.range M, flushPot X Δ p (t j)
      = flushPot X Δ p (t M) - flushPot X Δ p (t 0) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_range_sub (fun j => flushPot X Δ p (t j)) M]
  have ht0 : t 0 = t₀ := by simp [t]
  dsimp only [t] at hsum htel ht0
  rw [ht0] at htel
  linarith

/-- **Free-`β` rescaled multi-episode padded drain (`measure_freeBeta_multiEpisode_drain_le`):**
allows arbitrary `β ∈ (0, 1]` and per-process backward weights `w a ≥ β`, forward weights
`0 ≤ w_f a ≤ w a`, and padding counts `pad_b a ≥ 1`, `pad_f a : ℕ`, cancelling the boundary
potential at `t₀` cleanly. -/
theorem measure_freeBeta_multiEpisode_drain_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {lam : Fin m → ℝ} {μ : Fin m → Measure ℝ}
    {X : Fin m → Ω → Time → ℝ}
    (hEp : ∀ a, EpisodeProcess (lam a) (μ a) (X a) P)
    (hind_proc : iIndepFun X P) (hmX : ∀ a, Measurable (X a))
    {w w_f : Fin m → ℝ} {β : ℝ} (hβ : 0 < β) (hw : ∀ a, β ≤ w a)
    (hwf0 : ∀ a, 0 ≤ w_f a) (hwf_le : ∀ a, w_f a ≤ w a)
    (pad_b pad_f : Fin m → ℕ) (hpad_b : ∀ a, 1 ≤ pad_b a) {s : ℝ} (hs : 0 < s)
    {M_b M_f : Fin m → ℝ}
    (hsub_b : ∀ a, SubExpLaw (μ a) (s * w a) (M_b a))
    (hsub_f : ∀ a, pad_f a ≠ 0 → 0 < w_f a → SubExpLaw (μ a) (s * w_f a) (M_f a))
    (t₀ : Time) {Δ : ℝ} (hΔ : 0 < Δ)
    (hstab : ∑ a : Fin m,
        lam a * (Real.exp (s * w a * ((pad_b a : ℝ) * Δ)) * M_b a - 1) ≤ s * β)
    (M_fwd : ℕ) {R_extra : Ω → ℝ} (hmR : Measurable R_extra)
    (hind_R : IndepFun (fun ω a => X a ω) R_extra P)
    {M_extra : ℝ} (hM_extra : 0 ≤ M_extra)
    (hR_mgf : ∫⁻ ω, ENNReal.ofReal (Real.exp (s * R_extra ω)) ∂P ≤ ENNReal.ofReal M_extra)
    (T : ℝ) :
    let ψ_fwd : ℝ := ∑ a : Fin m,
      if pad_f a = 0 ∨ w_f a = 0 then 0
      else lam a * (Real.exp (s * w_f a * ((pad_f a : ℝ) * Δ)) * M_f a - 1)
    let padOh : ℝ := β * Δ + ∑ a : Fin m,
      (if pad_f a = 0 then 0 else w_f a * ((pad_f a - 1 : ℕ) : ℝ) * Δ)
        + ∑ a : Fin m, w a * ((pad_b a - 1 : ℕ) : ℝ) * Δ
    P {ω | ∃ m_back : ℕ,
        T + β * ((m_back : ℝ) * Δ)
          < (∑ a : Fin m, w a * ∑ k ∈ Finset.range m_back,
                flushActiveDur (X a ω) Δ (pad_b a) (t₀ - (m_back : ℝ) * Δ + (k : ℝ) * Δ))
            + (∑ a : Fin m, w_f a * ∑ j ∈ Finset.range M_fwd,
                flushActiveDur (X a ω) Δ (pad_f a) (t₀ + (j : ℝ) * Δ))
            + R_extra ω}
      ≤ ENNReal.ofReal (M_extra * Real.exp (ψ_fwd * ((M_fwd : ℝ) * Δ) - s * (T - padOh))) := by
  intro ψ_fwd padOh
  let Y_back : ℕ → Ω → ℝ := fun k ω =>
    ∑ a : Fin m, w a * paddedIncK (X a ω) Δ (pad_b a) (t₀ - ((k + 1 : ℕ) : ℝ) * Δ)
  let Y_fwd : ℕ → Ω → ℝ := fun j ω =>
    ∑ a : Fin m,
      if pad_f a = 0 ∨ w_f a = 0 then 0
      else w_f a * paddedIncK (X a ω) Δ (pad_f a) (t₀ + (j : ℝ) * Δ)
  have hm_padK : ∀ (a : Fin m) (p : ℕ) (u : Time),
      Measurable fun ω => paddedIncK (X a ω) Δ p u := fun a p u => by
    have hm1 : Measurable fun ω => X a ω (u + Δ) - X a ω u :=
      ((measurable_pi_apply (u + Δ)).comp (hmX a)).sub ((measurable_pi_apply u).comp (hmX a))
    exact hm1.add (Measurable.ite (measurableSet_lt measurable_const hm1) measurable_const
      measurable_const)
  have hmYb : ∀ k, Measurable (Y_back k) := fun k =>
    Finset.measurable_sum _ fun a _ => measurable_const.mul (hm_padK a (pad_b a) _)
  have hmYf : ∀ j, Measurable (Y_fwd j) := fun j =>
    Finset.measurable_sum _ fun a _ => by
      split_ifs
      · exact measurable_const
      · exact measurable_const.mul (hm_padK a (pad_f a) _)
  have hmgf_proc : ∀ (a : Fin m) (c : ℝ) (p : ℕ) (u : Time) {Ma : ℝ},
      0 < c → SubExpLaw (μ a) (s * c) Ma →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (s * (c * paddedIncK (X a ω) Δ p u))) ∂P
        ≤ ENNReal.ofReal (Real.exp (lam a * Δ * (Real.exp (s * c * ((p : ℝ) * Δ)) * Ma - 1))) := by
    intro a c p u Ma hc hsub
    have hlaw := (hEp a).law u (u + Δ) (by linarith)
    have hdiff : u + Δ - u = Δ := by ring
    have hcnt : (lam a * (u + Δ - u)).toNNReal
        = ⟨lam a * Δ, mul_nonneg (hEp a).rate_nonneg hΔ.le⟩ := by
      ext; rw [hdiff, Real.coe_toNNReal _ (mul_nonneg (hEp a).rate_nonneg hΔ.le)]; rfl
    rw [hcnt] at hlaw
    let g : ℝ → ℝ≥0∞ := fun x =>
      ENNReal.ofReal (Real.exp ((s * c) * (x + if 0 < x then (p : ℝ) * Δ else 0)))
    have hmg : Measurable g := ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_id.add
        (Measurable.ite measurableSet_Ioi measurable_const measurable_const))))
    have heq : (fun ω => ENNReal.ofReal (Real.exp (s * (c * paddedIncK (X a ω) Δ p u))))
        = fun ω => g (X a ω (u + Δ) - X a ω u) := by
      funext ω; dsimp only [g, paddedIncK]; congr 2; ring
    rw [heq, ← lintegral_map' hmg.aemeasurable hlaw.aemeasurable, hlaw.map_eq]
    exact pauseLaw_padded_lintegral_exp_le
      ⟨lam a * Δ, mul_nonneg (hEp a).rate_nonneg hΔ.le⟩ hsub (by positivity)
  have hmgf_back : ∀ k : ℕ,
      ∫⁻ ω, ENNReal.ofReal (Real.exp (s * Y_back k ω)) ∂P
        ≤ ENNReal.ofReal (Real.exp (s * (β * Δ))) := by
    intro k
    set u : Time := t₀ - ((k + 1 : ℕ) : ℝ) * Δ
    have hprod : ∀ ω, ENNReal.ofReal (Real.exp (s * Y_back k ω))
        = ∏ a : Fin m,
            ENNReal.ofReal (Real.exp (s * (w a * paddedIncK (X a ω) Δ (pad_b a) u))) := by
      intro ω; dsimp only [Y_back]
      rw [Finset.mul_sum, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
    simp_rw [hprod]
    have hind_u : iIndepFun (fun a ω =>
        ENNReal.ofReal (Real.exp (s * (w a * paddedIncK (X a ω) Δ (pad_b a) u)))) P :=
      hind_proc.comp (fun a x => ENNReal.ofReal (Real.exp (s * (w a * paddedIncK x Δ (pad_b a) u))))
        fun a => ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_const.mul
            (((measurable_pi_apply (u + Δ)).sub (measurable_pi_apply u)).add
              (Measurable.ite (measurableSet_lt measurable_const
                ((measurable_pi_apply (u + Δ)).sub (measurable_pi_apply u)))
                measurable_const measurable_const)))))
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind_u (fun a =>
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_const.mul (hm_padK a (pad_b a) u)))))]
    calc ∏ a : Fin m, ∫⁻ ω, ENNReal.ofReal
            (Real.exp (s * (w a * paddedIncK (X a ω) Δ (pad_b a) u))) ∂P
        ≤ ∏ a : Fin m, ENNReal.ofReal (Real.exp
            (lam a * Δ * (Real.exp (s * w a * ((pad_b a : ℝ) * Δ)) * M_b a - 1))) :=
          Finset.prod_le_prod fun a _ =>
            hmgf_proc a (w a) (pad_b a) u (lt_of_lt_of_le hβ (hw a)) (hsub_b a)
      _ = ENNReal.ofReal (Real.exp ((∑ a : Fin m,
            lam a * (Real.exp (s * w a * ((pad_b a : ℝ) * Δ)) * M_b a - 1)) * Δ)) := by
          rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum,
            Finset.sum_mul]
          congr 2; refine Finset.sum_congr rfl fun a _ => by ring
      _ ≤ ENNReal.ofReal (Real.exp (s * (β * Δ))) :=
          ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith))
  have hmgf_fwd : ∀ j : ℕ,
      ∫⁻ ω, ENNReal.ofReal (Real.exp (s * Y_fwd j ω)) ∂P
        ≤ ENNReal.ofReal (Real.exp (ψ_fwd * Δ)) := by
    intro j
    set u : Time := t₀ + (j : ℝ) * Δ
    have hprod : ∀ ω, ENNReal.ofReal (Real.exp (s * Y_fwd j ω))
        = ∏ a : Fin m, ENNReal.ofReal (Real.exp (s *
            (if pad_f a = 0 ∨ w_f a = 0 then 0
             else w_f a * paddedIncK (X a ω) Δ (pad_f a) u))) := by
      intro ω; dsimp only [Y_fwd]
      rw [Finset.mul_sum, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
    simp_rw [hprod]
    have hind_u : iIndepFun (fun a ω => ENNReal.ofReal (Real.exp (s *
        (if pad_f a = 0 ∨ w_f a = 0 then 0 else w_f a * paddedIncK (X a ω) Δ (pad_f a) u)))) P :=
      hind_proc.comp (fun a x => ENNReal.ofReal (Real.exp (s *
          (if pad_f a = 0 ∨ w_f a = 0 then 0 else w_f a * paddedIncK x Δ (pad_f a) u))))
        fun a => by
          by_cases h0 : pad_f a = 0 ∨ w_f a = 0
          · simp only [h0, ↓reduceIte]; exact measurable_const
          · simp only [h0, ↓reduceIte]
            exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
              (measurable_const.mul (measurable_const.mul
                (((measurable_pi_apply (u + Δ)).sub (measurable_pi_apply u)).add
                  (Measurable.ite (measurableSet_lt measurable_const
                    ((measurable_pi_apply (u + Δ)).sub (measurable_pi_apply u)))
                    measurable_const measurable_const)))))
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind_u (fun a => by
      by_cases h0 : pad_f a = 0 ∨ w_f a = 0
      · simp only [h0, ↓reduceIte]; exact measurable_const
      · simp only [h0, ↓reduceIte]
        exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_const.mul (hm_padK a (pad_f a) u)))))]
    calc ∏ a : Fin m, ∫⁻ ω, ENNReal.ofReal (Real.exp (s *
            (if pad_f a = 0 ∨ w_f a = 0 then 0
              else w_f a * paddedIncK (X a ω) Δ (pad_f a) u))) ∂P
        ≤ ∏ a : Fin m, ENNReal.ofReal (Real.exp ((if pad_f a = 0 ∨ w_f a = 0 then 0
            else lam a * (Real.exp (s * w_f a * ((pad_f a : ℝ) * Δ)) * M_f a - 1)) * Δ)) := by
          refine Finset.prod_le_prod fun a _ => ?_
          by_cases h0 : pad_f a = 0 ∨ w_f a = 0
          · simp [h0]
          · simp only [h0, ↓reduceIte]
            push Not at h0
            have hwf_pos : 0 < w_f a := lt_of_le_of_ne (hwf0 a) (Ne.symm h0.2)
            refine (hmgf_proc a (w_f a) (pad_f a) u hwf_pos (hsub_f a h0.1 hwf_pos)).trans_eq ?_
            congr 2; ring
      _ = ENNReal.ofReal (Real.exp (ψ_fwd * Δ)) := by
          rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum,
            ← Finset.sum_mul]
  let incAt : Fin m → ℤ → Ω → ℝ := fun a z ω =>
    X a ω (t₀ + ((z + 1 : ℤ) : ℝ) * Δ) - X a ω (t₀ + (z : ℝ) * Δ)
  let padK : ℕ → ℝ → ℝ := fun p dx => dx + if 0 < dx then (p : ℝ) * Δ else 0
  let termAt : Fin m → ℤ → Ω → ℝ := fun a z ω =>
    if z < 0 then w a * padK (pad_b a) (incAt a z ω)
    else if pad_f a = 0 ∨ w_f a = 0 then 0 else w_f a * padK (pad_f a) (incAt a z ω)
  let Z : ℤ → Ω → ℝ := fun z ω => ∑ a : Fin m, termAt a z ω
  have hm_pK : ∀ p : ℕ, Measurable (padK p) := fun p =>
    measurable_id.add (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
  have hm_inc : ∀ a z, Measurable (incAt a z) := fun a z =>
    ((measurable_pi_apply _).comp (hmX a)).sub ((measurable_pi_apply _).comp (hmX a))
  have hmZ : ∀ z, Measurable (Z z) := fun z => Finset.measurable_sum _ fun a _ => by
    dsimp only [termAt]; split_ifs
    · exact measurable_const.mul ((hm_pK _).comp (hm_inc a z))
    · exact measurable_const
    · exact measurable_const.mul ((hm_pK _).comp (hm_inc a z))
  have hinc_indep : ∀ a : Fin m, iIndepFun (incAt a) P := fun a => by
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
      have hgrid := (hEp a).increments K tGrid htGrid_mono
      have hmem : ∀ z ∈ S, ∃ i : Fin K, lo + (i.1 : ℤ) = z := fun z hz => by
        have h1 := Finset.min'_le S z hz; have h2 := Finset.le_max' S z hz
        refine ⟨⟨(z - lo).toNat, by omega⟩, ?_⟩
        dsimp only; have := Int.toNat_of_nonneg (show 0 ≤ z - lo by omega); omega
      let emb : S → Fin K := fun z => (hmem z.1 z.2).choose
      have hemb_eq : ∀ z : S, lo + ((emb z).1 : ℤ) = z.1 := fun z => (hmem z.1 z.2).choose_spec
      have hemb_inj : Function.Injective emb := fun z₁ z₂ h => Subtype.ext (by
        rw [← hemb_eq z₁, ← hemb_eq z₂, h])
      have hmatch : ∀ z : S,
          (fun ω => X a ω (tGrid (emb z).succ) - X a ω (tGrid (emb z).castSucc)) = incAt a z.1 := by
        intro z; funext ω; dsimp only [tGrid, incAt, Fin.val_succ, Fin.val_castSucc]
        have he1 := hemb_eq z
        have h1 : ((lo + (((emb z).1 + 1 : ℕ) : ℤ) : ℤ) : ℝ) = ((z.1 + 1 : ℤ) : ℝ) := by
          exact_mod_cast (by omega : lo + (((emb z).1 + 1 : ℕ) : ℤ) = z.1 + 1)
        have h2 : ((lo + ((emb z).1 : ℤ) : ℤ) : ℝ) = (z.1 : ℝ) := by exact_mod_cast he1
        rw [h1, h2]
      have hsub_ind : iIndepFun (fun z : S => incAt a z.1) P := by
        have h1 := hgrid.precomp hemb_inj; convert h1 using 1; funext z; exact (hmatch z).symm
      have hmul := (iIndepFun_iff_measure_inter_preimage_eq_mul.1 hsub_ind) Finset.univ
        (sets := fun z : S => sets z.1) (fun z _ => hsets z.1 z.2)
      have hL : (⋂ z ∈ S, incAt a z ⁻¹' sets z) = ⋂ z ∈ (Finset.univ : Finset S),
          incAt a z.1 ⁻¹' sets z.1 := by ext ω; simp
      rw [hL, hmul]
      exact Finset.prod_attach S (fun z => P (incAt a z ⁻¹' sets z))
    · rw [Finset.not_nonempty_iff_eq_empty.1 hSne]; simp
  have hindZ : iIndepFun Z P := by
    have hsub : ∀ A : Finset (Fin m), iIndepFun (fun z ω => ∑ a ∈ A, termAt a z ω) P := by
      intro A
      induction A using Finset.induction_on with
      | empty =>
        rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
        intro S sets _; simp only [Finset.sum_empty]
        by_cases h0 : ∀ z ∈ S, (0 : ℝ) ∈ sets z
        · have hL : (⋂ z ∈ S, (fun _ : Ω => (0 : ℝ)) ⁻¹' sets z) = Set.univ :=
            Set.eq_univ_iff_forall.2 fun _ => Set.mem_iInter₂.2 fun z hz => h0 z hz
          rw [hL, measure_univ]
          exact (Finset.prod_eq_one fun z hz => by
            have : (fun _ : Ω => (0 : ℝ)) ⁻¹' sets z = Set.univ :=
              Set.eq_univ_iff_forall.2 fun _ => h0 z hz
            rw [this, measure_univ]).symm
        · push Not at h0; obtain ⟨z₀, hz₀, hnot⟩ := h0
          have hL : (⋂ z ∈ S, (fun _ : Ω => (0 : ℝ)) ⁻¹' sets z) = ∅ :=
            Set.eq_empty_of_forall_notMem fun ω hω => hnot (Set.mem_iInter₂.1 hω z₀ hz₀)
          rw [hL, measure_empty]
          exact (Finset.prod_eq_zero hz₀ (by
            have : (fun _ : Ω => (0 : ℝ)) ⁻¹' sets z₀ = ∅ :=
              Set.eq_empty_of_forall_notMem fun _ h => hnot h
            rw [this, measure_empty])).symm
      | @insert a A ha ih =>
        let U : ℤ → Ω → ℝ := termAt a
        let V : ℤ → Ω → ℝ := fun z ω => ∑ b ∈ A, termAt b z ω
        have hmU : ∀ z, Measurable (U z) := fun z => by
          dsimp only [U, termAt]; split_ifs
          · exact measurable_const.mul ((hm_pK _).comp (hm_inc a z))
          · exact measurable_const
          · exact measurable_const.mul ((hm_pK _).comp (hm_inc a z))
        have hmV : ∀ z, Measurable (V z) := fun z => Finset.measurable_sum A fun b _ => by
          dsimp only [termAt]; split_ifs
          · exact measurable_const.mul ((hm_pK _).comp (hm_inc b z))
          · exact measurable_const
          · exact measurable_const.mul ((hm_pK _).comp (hm_inc b z))
        have hUi : iIndepFun U P := (hinc_indep a).comp
          (fun z dx => if z < 0 then w a * padK (pad_b a) dx
            else if pad_f a = 0 ∨ w_f a = 0 then 0 else w_f a * padK (pad_f a) dx)
          fun z => by
            split_ifs
            · exact measurable_const.mul (hm_pK _)
            · exact measurable_const
            · exact measurable_const.mul (hm_pK _)
        have hUV : IndepFun (fun ω z => U z ω) (fun ω z => V z ω) P := by
          have hdisj : Disjoint ({a} : Set (Fin m)) (A : Set (Fin m)) :=
            Set.disjoint_singleton_left.2 ha
          have hsup := indep_iSup_of_disjoint (fun b => (hmX b).comap_le)
            ((iIndepFun_iff_iIndep _ _ _).1 hind_proc) hdisj
          have hUle : MeasurableSpace.comap (fun ω z => U z ω) inferInstance
              ≤ ⨆ b ∈ ({a} : Set (Fin m)), MeasurableSpace.comap (X b) inferInstance := by
            let mU : MeasurableSpace Ω :=
              ⨆ b ∈ ({a} : Set (Fin m)), MeasurableSpace.comap (X b) inferInstance
            refine measurable_iff_comap_le.1 ((@measurable_pi_iff _ _ _ mU _).2 fun z => ?_)
            have hmXa : @Measurable Ω (Time → ℝ) mU _ (X a) :=
              Measurable.of_comap_le (le_iSup₂_of_le a rfl le_rfl)
            have hmi : @Measurable Ω ℝ mU _ (incAt a z) :=
              ((measurable_pi_apply _).comp hmXa).sub ((measurable_pi_apply _).comp hmXa)
            dsimp only [U, termAt]; split_ifs
            · exact measurable_const.mul ((hm_pK _).comp hmi)
            · exact measurable_const
            · exact measurable_const.mul ((hm_pK _).comp hmi)
          have hVle : MeasurableSpace.comap (fun ω z => V z ω) inferInstance
              ≤ ⨆ b ∈ (A : Set (Fin m)), MeasurableSpace.comap (X b) inferInstance := by
            let mV : MeasurableSpace Ω :=
              ⨆ b ∈ (A : Set (Fin m)), MeasurableSpace.comap (X b) inferInstance
            refine measurable_iff_comap_le.1 ((@measurable_pi_iff _ _ _ mV _).2 fun z => ?_)
            let _ : MeasurableSpace Ω := mV
            exact Finset.measurable_sum A fun b hb => by
              have hmXb : @Measurable Ω (Time → ℝ) mV _ (X b) :=
                Measurable.of_comap_le (le_iSup₂_of_le b hb le_rfl)
              have hmi : @Measurable Ω ℝ mV _ (incAt b z) :=
                ((measurable_pi_apply _).comp hmXb).sub ((measurable_pi_apply _).comp hmXb)
              dsimp only [termAt]; split_ifs
              · exact measurable_const.mul ((hm_pK _).comp hmi)
              · exact measurable_const
              · exact measurable_const.mul ((hm_pK _).comp hmi)
          exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hsup hUle) hVle
        have hprod := iIndepFun_prodMk (fun z => (hmU z).aemeasurable)
          (fun z => (hmV z).aemeasurable) hUi ih hUV
        have hadd := hprod.comp (fun _ (p : ℝ × ℝ) => p.1 + p.2)
          (fun _ => measurable_fst.add measurable_snd)
        convert hadd using 1; funext z ω; exact Finset.sum_insert ha
    exact hsub Finset.univ
  have hYb_eq : ∀ k : ℕ, Y_back k = Z (-((k + 1 : ℕ) : ℤ)) := fun k => by
    funext ω; dsimp only [Y_back, Z, termAt, padK, incAt, paddedIncK]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hneg : -((k + 1 : ℕ) : ℤ) < 0 := by omega
    rw [ite_eq_left hneg]
    have h1 : t₀ - ((k + 1 : ℕ) : ℝ) * Δ + Δ
        = t₀ + (((-((k + 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ)) * Δ := by push_cast; ring
    have h2 : t₀ - ((k + 1 : ℕ) : ℝ) * Δ
        = t₀ + (((-((k + 1 : ℕ) : ℤ) : ℤ) : ℝ)) * Δ := by push_cast; ring
    rw [h1, h2]
  have hYf_eq : ∀ j : ℕ, Y_fwd j = Z (j : ℤ) := fun j => by
    funext ω; dsimp only [Y_fwd, Z, termAt, padK, incAt, paddedIncK]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hnn : ¬ ((j : ℤ) < 0) := by omega
    rw [ite_eq_right hnn]
    by_cases h0 : pad_f a = 0 ∨ w_f a = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have h1 : t₀ + (j : ℝ) * Δ + Δ = t₀ + (((j : ℤ) + 1 : ℤ) : ℝ) * Δ := by push_cast; ring
      have h2 : ((j : ℤ) : ℝ) = (j : ℝ) := Int.cast_natCast j
      rw [h1, h2]
  have hind_Yb : iIndepFun Y_back P := by
    have hinj : Function.Injective (fun k : ℕ => -((k + 1 : ℕ) : ℤ)) :=
      fun a b h => by dsimp only at h; omega
    have h1 := hindZ.precomp hinj; convert h1 using 1; funext k; exact hYb_eq k
  let Q : Ω → ℝ := fun ω => ⨆ n : ℕ, ∑ k ∈ Finset.range n, (Y_back k ω - β * Δ)
  let W_ep : Ω → ℝ := fun ω => ∑ j ∈ Finset.range M_fwd, Y_fwd j ω
  let W : Ω → ℝ := fun ω => W_ep ω + R_extra ω
  have hmQ : Measurable Q := Measurable.iSup fun n =>
    Finset.measurable_sum _ fun k _ => (hmYb k).sub measurable_const
  have hmW_ep : Measurable W_ep := Finset.measurable_sum _ fun j _ => hmYf j
  have hmW : Measurable W := hmW_ep.add hmR
  have hQ_Wep : IndepFun Q W_ep P := by
    have hdisj : Disjoint ({z : ℤ | z < 0} : Set ℤ) ({z : ℤ | 0 ≤ z} : Set ℤ) :=
      Set.disjoint_left.2 fun z (h1 : z < 0) (h2 : 0 ≤ z) => not_le.2 h1 h2
    have hsup := indep_iSup_of_disjoint (fun z => (hmZ z).comap_le)
      ((iIndepFun_iff_iIndep _ _ _).1 hindZ) hdisj
    have hQ_le : MeasurableSpace.comap Q inferInstance
        ≤ ⨆ z ∈ ({z : ℤ | z < 0} : Set ℤ), MeasurableSpace.comap (Z z) inferInstance := by
      have hQ_eq : Q = fun ω => ⨆ r : ℕ,
          ∑ k ∈ Finset.range r, (Z (-((k + 1 : ℕ) : ℤ)) ω - β * Δ) := by
        funext ω; dsimp only [Q]; simp_rw [hYb_eq]
      rw [hQ_eq]
      refine measurable_iff_comap_le.1 (Measurable.iSup fun r => Finset.measurable_sum _ fun k _ =>
        (Measurable.of_comap_le (le_iSup₂_of_le (-((k + 1 : ℕ) : ℤ))
          (show (-((k + 1 : ℕ) : ℤ)) ∈ {z : ℤ | z < 0} by simp only [Set.mem_ofPred_eq]; omega)
          le_rfl)).sub measurable_const)
    have hW_le : MeasurableSpace.comap W_ep inferInstance
        ≤ ⨆ z ∈ ({z : ℤ | 0 ≤ z} : Set ℤ), MeasurableSpace.comap (Z z) inferInstance := by
      have hW_eq : W_ep = fun ω => ∑ j ∈ Finset.range M_fwd, Z (j : ℤ) ω := by
        funext ω; dsimp only [W_ep]; simp_rw [hYf_eq]
      rw [hW_eq]
      refine measurable_iff_comap_le.1 (Finset.measurable_sum _ fun j _ =>
        Measurable.of_comap_le (le_iSup₂_of_le (j : ℤ)
          (show (j : ℤ) ∈ {z : ℤ | 0 ≤ z} by simp only [Set.mem_ofPred_eq]; omega) le_rfl))
    exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hsup hQ_le) hW_le
  have hQ_tail : ∀ x : ℝ, P {ω | x < Q ω} ≤ ENNReal.ofReal (Real.exp (-s * x)) := fun x => by
    by_cases hx0 : x ≤ 0
    · refine prob_le_one.trans ?_
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by nlinarith))
    · push Not at hx0
      have hcovQ : {ω | x < Q ω}
          ⊆ {ω | ∃ r ≥ 1, x < ∑ k ∈ Finset.range r, (Y_back k ω - β * Δ)} := fun ω hω => by
        obtain ⟨r, hr⟩ := exists_lt_of_lt_ciSup (show x < ⨆ r : ℕ,
          ∑ k ∈ Finset.range r, (Y_back k ω - β * Δ) from hω)
        rcases Nat.eq_zero_or_pos r with rfl | hrpos
        · simp only [Finset.range_zero, Finset.sum_empty] at hr; linarith
        · exact ⟨r, hrpos, hr⟩
      exact (measure_mono hcovQ).trans (measure_exists_partialSum_gt_le hind_Yb hmYb hs hmgf_back x)
  have hW_ep_mgf : ∫⁻ ω, ENNReal.ofReal (Real.exp (s * W_ep ω)) ∂P
      ≤ ENNReal.ofReal (Real.exp (ψ_fwd * ((M_fwd : ℝ) * Δ))) := by
    have hinj : Function.Injective (fun j : ℕ => (j : ℤ)) := fun a b h => by dsimp only at h; omega
    have hind_Yf : iIndepFun (fun j ω => ENNReal.ofReal (Real.exp (s * Y_fwd j ω))) P := by
      have h1 := (hindZ.precomp hinj).comp (fun _ y => ENNReal.ofReal (Real.exp (s * y)))
        (fun _ => ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (measurable_const.mul measurable_id)))
      convert h1 using 1; funext j ω
      exact congrArg (fun f => ENNReal.ofReal (Real.exp (s * f ω))) (hYf_eq j)
    have hprod_W : ∀ ω, ENNReal.ofReal (Real.exp (s * W_ep ω))
        = ∏ j ∈ Finset.range M_fwd, ENNReal.ofReal (Real.exp (s * Y_fwd j ω)) := fun ω => by
      dsimp only [W_ep]
      rw [Finset.mul_sum, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
    simp_rw [hprod_W]
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range M_fwd) _ hind_Yf
      (fun j => ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul (hmYf j))))]
    calc ∏ j ∈ Finset.range M_fwd, ∫⁻ ω, ENNReal.ofReal (Real.exp (s * Y_fwd j ω)) ∂P
        ≤ ∏ _j ∈ Finset.range M_fwd, ENNReal.ofReal (Real.exp (ψ_fwd * Δ)) :=
          Finset.prod_le_prod fun j _ => hmgf_fwd j
      _ = ENNReal.ofReal (Real.exp (ψ_fwd * ((M_fwd : ℝ) * Δ))) := by
          rw [Finset.prod_const, Finset.card_range, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
            ← Real.exp_natCast_mul]; congr 2; ring
  have hm_pi_padK : ∀ (a : Fin m) (p : ℕ) (u : Time),
      Measurable fun x : Fin m → Time → ℝ => paddedIncK (x a) Δ p u := fun a p u => by
    have hpa : Measurable fun x : Fin m → Time → ℝ => x a := measurable_pi_apply a
    have h1 : Measurable fun x : Fin m → Time → ℝ => x a (u + Δ) - x a u :=
      ((measurable_pi_apply (u + Δ)).comp hpa).sub ((measurable_pi_apply u).comp hpa)
    exact h1.add (Measurable.ite (measurableSet_lt measurable_const h1) measurable_const
      measurable_const)
  let φQ : (Fin m → Time → ℝ) → ℝ := fun x =>
    ⨆ n : ℕ, ∑ k ∈ Finset.range n,
      ((∑ a : Fin m, w a * paddedIncK (x a) Δ (pad_b a) (t₀ - ((k + 1 : ℕ) : ℝ) * Δ)) - β * Δ)
  let φW : (Fin m → Time → ℝ) → ℝ := fun x =>
    ∑ j ∈ Finset.range M_fwd, ∑ a : Fin m,
      if pad_f a = 0 ∨ w_f a = 0 then 0 else w_f a * paddedIncK (x a) Δ (pad_f a) (t₀ + (j : ℝ) * Δ)
  have hmφQ : Measurable φQ := Measurable.iSup fun n => Finset.measurable_sum _ fun k _ =>
    (Finset.measurable_sum _ fun a _ =>
      measurable_const.mul (hm_pi_padK a (pad_b a) _)).sub measurable_const
  have hmφW : Measurable φW := Finset.measurable_sum _ fun j _ =>
    Finset.measurable_sum _ fun a _ => by
      split_ifs
      · exact measurable_const
      · exact measurable_const.mul (hm_pi_padK a (pad_f a) _)
  have hind_Wep_R : IndepFun W_ep R_extra P := hind_R.comp hmφW measurable_id
  have hW_mgf : ∫⁻ ω, ENNReal.ofReal (Real.exp (s * W ω)) ∂P
      ≤ ENNReal.ofReal (M_extra * Real.exp (ψ_fwd * ((M_fwd : ℝ) * Δ))) := by
    have hmul : ∀ ω, ENNReal.ofReal (Real.exp (s * W ω))
        = ENNReal.ofReal (Real.exp (s * W_ep ω)) * ENNReal.ofReal (Real.exp (s * R_extra ω)) := by
      intro ω; dsimp only [W]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
    simp_rw [hmul]
    have hm_e : Measurable fun z : ℝ => ENNReal.ofReal (Real.exp (s * z)) :=
      ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
    have hsplit := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
      (hm_e.comp hmW_ep) (hm_e.comp hmR) (hind_Wep_R.comp hm_e hm_e)
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (s * W_ep ω))
            * ENNReal.ofReal (Real.exp (s * R_extra ω)) ∂P
        = (∫⁻ ω, ENNReal.ofReal (Real.exp (s * W_ep ω)) ∂P)
            * ∫⁻ ω, ENNReal.ofReal (Real.exp (s * R_extra ω)) ∂P := hsplit
      _ ≤ ENNReal.ofReal (Real.exp (ψ_fwd * ((M_fwd : ℝ) * Δ))) * ENNReal.ofReal M_extra :=
          mul_le_mul' hW_ep_mgf hR_mgf
      _ = ENNReal.ofReal (M_extra * Real.exp (ψ_fwd * ((M_fwd : ℝ) * Δ))) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
  have hind_QW : IndepFun Q W P := by
    have hQWep_R : IndepFun (fun ω => (Q ω, W_ep ω)) R_extra P :=
      hind_R.comp (hmφQ.prodMk hmφW) measurable_id
    have hQ_WepR : IndepFun Q (fun ω => (W_ep ω, R_extra ω)) P := by
      refine indepFun_iff_measure_inter_preimage_eq_mul.2 fun s1 u1 hs1 hu1 => ?_
      have _ : IsProbabilityMeasure (P.map Q) :=
        (Measure.isProbabilityMeasure_map_iff hmQ.aemeasurable).mpr inferInstance
      have _ : IsProbabilityMeasure (P.map W_ep) :=
        (Measure.isProbabilityMeasure_map_iff hmW_ep.aemeasurable).mpr inferInstance
      have _ : IsProbabilityMeasure (P.map R_extra) :=
        (Measure.isProbabilityMeasure_map_iff hmR.aemeasurable).mpr inferInstance
      have h1 := (indepFun_iff_map_prod_eq_prod_map_map (hmQ.prodMk hmW_ep).aemeasurable
        hmR.aemeasurable).1 hQWep_R
      have h2 := (indepFun_iff_map_prod_eq_prod_map_map hmQ.aemeasurable hmW_ep.aemeasurable).1
        hQ_Wep
      have h3 := (indepFun_iff_map_prod_eq_prod_map_map hmW_ep.aemeasurable hmR.aemeasurable).1
        hind_Wep_R
      let S3 : Set ((ℝ × ℝ) × ℝ) := {p | p.1.1 ∈ s1 ∧ (p.1.2, p.2) ∈ u1}
      have hmS3 : MeasurableSet S3 :=
        (hs1.preimage (measurable_fst.comp measurable_fst)).inter
          (hu1.preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      have hpre1 : Q ⁻¹' s1 ∩ (fun ω => (W_ep ω, R_extra ω)) ⁻¹' u1
          = (fun ω => ((Q ω, W_ep ω), R_extra ω)) ⁻¹' S3 := rfl
      rw [hpre1, ← Measure.map_apply ((hmQ.prodMk hmW_ep).prodMk hmR) hmS3, h1, h2,
        Measure.prod_apply hmS3]
      have hsec : ∀ p : ℝ × ℝ, P.map R_extra (Prod.mk p ⁻¹' S3)
          = s1.indicator (fun _ => (1 : ℝ≥0∞)) p.1 * P.map R_extra (Prod.mk p.2 ⁻¹' u1) := by
        intro p
        by_cases hp : p.1 ∈ s1
        · rw [Set.indicator_of_mem hp, one_mul]; congr 1; ext r; simp [S3, hp]
        · rw [Set.indicator_of_notMem hp, zero_mul]
          have : Prod.mk p ⁻¹' S3 = ∅ := Set.eq_empty_of_forall_notMem fun r hr => hp hr.1
          rw [this, measure_empty]
      simp_rw [hsec]
      rw [lintegral_prod_mul (measurable_const.indicator hs1).aemeasurable
          (measurable_measure_prodMk_left hu1).aemeasurable,
        lintegral_indicator_const hs1, one_mul, ← Measure.prod_apply hu1, ← h3,
        Measure.map_apply hmQ hs1, Measure.map_apply (hmW_ep.prodMk hmR) hu1]
    exact hQ_WepR.comp measurable_id (measurable_fst.add measurable_snd)
  have hQ_bdd : ∀ᵐ ω ∂P, BddAbove (Set.range fun r : ℕ =>
      ∑ k ∈ Finset.range r, (Y_back k ω - β * Δ)) := by
    have hnb : P {ω | ¬ BddAbove (Set.range fun r : ℕ =>
        ∑ k ∈ Finset.range r, (Y_back k ω - β * Δ))} = 0 := by
      refine le_antisymm ?_ bot_le
      have hsub2 : {ω | ¬ BddAbove (Set.range fun r : ℕ =>
            ∑ k ∈ Finset.range r, (Y_back k ω - β * Δ))}
          ⊆ ⋂ N : ℕ, {ω | ∃ r ≥ 1, ((N + 1 : ℕ) : ℝ)
              < ∑ k ∈ Finset.range r, (Y_back k ω - β * Δ)} := by
        intro ω hω; refine Set.mem_iInter.2 fun N => ?_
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
      exact (measure_mono (Set.iInter_subset _ N)).trans
        ((measure_exists_partialSum_gt_le hind_Yb hmYb hs hmgf_back _).trans (hN N le_rfl))
    exact ae_iff.2 hnb
  have hcov : {ω | ∃ m_back : ℕ,
        T + β * ((m_back : ℝ) * Δ)
          < (∑ a : Fin m, w a * ∑ k ∈ Finset.range m_back,
                flushActiveDur (X a ω) Δ (pad_b a) (t₀ - (m_back : ℝ) * Δ + (k : ℝ) * Δ))
            + (∑ a : Fin m, w_f a * ∑ j ∈ Finset.range M_fwd,
                flushActiveDur (X a ω) Δ (pad_f a) (t₀ + (j : ℝ) * Δ))
            + R_extra ω}
      ≤ᵐ[P] {ω | T - padOh < Q ω + W ω} := by
    filter_upwards [hQ_bdd] with ω hbdd ⟨m_back, hlt⟩
    have hsep_a : ∀ a : Fin m,
        w a * (∑ k ∈ Finset.range m_back,
            flushActiveDur (X a ω) Δ (pad_b a) (t₀ - (m_back : ℝ) * Δ + (k : ℝ) * Δ))
          + w_f a * (∑ j ∈ Finset.range M_fwd,
            flushActiveDur (X a ω) Δ (pad_f a) (t₀ + (j : ℝ) * Δ))
        ≤ w a * backlogPot (X a ω) Δ (t₀ - (m_back : ℝ) * Δ)
          + w a * (∑ k ∈ Finset.range m_back,
              paddedIncK (X a ω) Δ (pad_b a) (t₀ - ((k + 1 : ℕ) : ℝ) * Δ))
          + (if pad_f a = 0 ∨ w_f a = 0 then 0 else w_f a * ∑ j ∈ Finset.range M_fwd,
              paddedIncK (X a ω) Δ (pad_f a) (t₀ + (j : ℝ) * Δ))
          + (if pad_f a = 0 then 0 else w_f a * ((pad_f a - 1 : ℕ) : ℝ) * Δ)
          + w a * ((pad_b a - 1 : ℕ) : ℝ) * Δ := fun a => by
      have hw0 : 0 ≤ w a := by linarith [hw a]
      have hback_eq : ∑ k ∈ Finset.range m_back,
            paddedIncK (X a ω) Δ (pad_b a) (t₀ - (m_back : ℝ) * Δ + (k : ℝ) * Δ)
          = ∑ k ∈ Finset.range m_back,
              paddedIncK (X a ω) Δ (pad_b a) (t₀ - ((k + 1 : ℕ) : ℝ) * Δ) := by
        rw [← Finset.sum_range_reflect
          (fun k => paddedIncK (X a ω) Δ (pad_b a) (t₀ - ((k + 1 : ℕ) : ℝ) * Δ)) m_back]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := Finset.mem_range.1 hk
        congr 1; have hsub : m_back - 1 - k + 1 = m_back - k := by omega
        rw [hsub, Nat.cast_sub hk'.le]; ring
      have hb_sum := flushActiveDur_sum_add_pot_le ((hEp a).monotone ω) ((hEp a).rightContinuous ω)
        (t₀ - (m_back : ℝ) * Δ) hΔ (pad_b a) m_back
      have ht0 : t₀ - (m_back : ℝ) * Δ + (m_back : ℝ) * Δ = t₀ := by ring
      rw [ht0, hback_eq] at hb_sum
      have hb_pot_le : flushPot (X a ω) Δ (pad_b a) (t₀ - (m_back : ℝ) * Δ)
          ≤ backlogPot (X a ω) Δ (t₀ - (m_back : ℝ) * Δ) + ((pad_b a - 1 : ℕ) : ℝ) * Δ := by
        unfold flushPot backlogPot
        by_cases hbm : 0 < backlogM (X a ω) (t₀ - (m_back : ℝ) * Δ)
        · rw [ite_eq_left hbm]
          have hrc :
              (remFlush (X a ω) Δ (pad_b a) (t₀ - (m_back : ℝ) * Δ) : ℝ) ≤ (pad_b a : ℝ) := by
            exact_mod_cast remFlush_le _ _ _ _
          have h1 : (remFlush (X a ω) Δ (pad_b a) (t₀ - (m_back : ℝ) * Δ) : ℝ) * Δ
              ≤ (pad_b a : ℝ) * Δ := mul_le_mul_of_nonneg_right hrc hΔ.le
          have hp1 : ((pad_b a - 1 : ℕ) : ℝ) + 1 = (pad_b a : ℝ) := by
            exact_mod_cast Nat.sub_add_cancel (hpad_b a)
          nlinarith
        · rw [ite_eq_right hbm, add_zero]
          have hrc_nat : remFlush (X a ω) Δ (pad_b a) (t₀ - (m_back : ℝ) * Δ) ≤ pad_b a - 1 := by
            unfold remFlush
            refine Finset.sup_le fun r hr => ?_
            have hrp := (Finset.mem_filter.1 hr).2
            have hr0 : r ≠ 0 := fun h0 => by
              subst h0; simp only [Nat.cast_zero, zero_mul, sub_zero] at hrp; exact hbm hrp
            omega
          have hrc : (remFlush (X a ω) Δ (pad_b a) (t₀ - (m_back : ℝ) * Δ) : ℝ)
              ≤ ((pad_b a - 1 : ℕ) : ℝ) := by exact_mod_cast hrc_nat
          linarith [mul_le_mul_of_nonneg_right hrc hΔ.le]
      have hfp_t0_ge : backlogM (X a ω) t₀ ≤ flushPot (X a ω) Δ (pad_b a) t₀ := by
        unfold flushPot
        have : (0 : ℝ) ≤ (remFlush (X a ω) Δ (pad_b a) t₀ : ℝ) * Δ := by positivity
        linarith
      have hwb_sum := mul_le_mul_of_nonneg_left hb_sum hw0
      have hbm0 : 0 ≤ backlogM (X a ω) t₀ := backlogM_nonneg ((hEp a).rightContinuous ω) t₀
      have hfp0 : 0 ≤ flushPot (X a ω) Δ (pad_b a) t₀ := hbm0.trans hfp_t0_ge
      by_cases hpf0 : pad_f a = 0
      · have hfl0 : ∀ j, flushActiveDur (X a ω) Δ 0 (t₀ + (j : ℝ) * Δ) = 0 := fun j => by
          unfold flushActiveDur; simp
        simp only [hpf0, true_or, ↓reduceIte, hfl0, Finset.sum_const_zero, mul_zero, add_zero]
        nlinarith [mul_le_mul_of_nonneg_left hb_pot_le hw0]
      · by_cases hwfz : w_f a = 0
        · simp only [hpf0, hwfz, or_true, ↓reduceIte, zero_mul, add_zero]
          nlinarith [mul_le_mul_of_nonneg_left hb_pot_le hw0]
        · simp only [hpf0, hwfz, or_self, ↓reduceIte]
          have hf_sum := flushActiveDur_sum_le ((hEp a).monotone ω) ((hEp a).rightContinuous ω)
            t₀ hΔ (pad_f a) M_fwd
          have hwf_sum := mul_le_mul_of_nonneg_left hf_sum (hwf0 a)
          have hcancel : w_f a * flushPot (X a ω) Δ (pad_f a) t₀
              ≤ w a * flushPot (X a ω) Δ (pad_b a) t₀ + w_f a * ((pad_f a - 1 : ℕ) : ℝ) * Δ := by
            by_cases hbm_t0 : 0 < backlogM (X a ω) t₀
            · have hrf_b : remFlush (X a ω) Δ (pad_b a) t₀ = pad_b a := by
                refine le_antisymm (remFlush_le _ _ _ _) ?_
                unfold remFlush
                have h0m : 0 ∈ (Finset.range (pad_b a)).filter
                    fun r : ℕ => 0 < backlogM (X a ω) (t₀ - (r : ℝ) * Δ) :=
                  Finset.mem_filter.2 ⟨Finset.mem_range.2 (hpad_b a), by simpa using hbm_t0⟩
                simpa using Finset.le_sup (f := fun r => pad_b a - r) h0m
              have hrf_f : (remFlush (X a ω) Δ (pad_f a) t₀ : ℝ) ≤ (pad_f a : ℝ) := by
                exact_mod_cast remFlush_le _ _ _ _
              have hpf_ge1 : 1 ≤ pad_f a := Nat.pos_of_ne_zero hpf0
              have hpf_eq : ((pad_f a - 1 : ℕ) : ℝ) + 1 = (pad_f a : ℝ) := by
                exact_mod_cast Nat.sub_add_cancel hpf_ge1
              have hpb_ge1 : (1 : ℝ) ≤ (pad_b a : ℝ) := by exact_mod_cast hpad_b a
              have h1 : flushPot (X a ω) Δ (pad_f a) t₀
                  ≤ backlogM (X a ω) t₀ + (pad_f a : ℝ) * Δ := by
                unfold flushPot; linarith [mul_le_mul_of_nonneg_right hrf_f hΔ.le]
              have h2 : flushPot (X a ω) Δ (pad_b a) t₀
                  = backlogM (X a ω) t₀ + (pad_b a : ℝ) * Δ := by
                unfold flushPot; rw [hrf_b]
              have h3 := mul_le_mul_of_nonneg_left h1 (hwf0 a)
              have h4 : w_f a * backlogM (X a ω) t₀ ≤ w a * backlogM (X a ω) t₀ :=
                mul_le_mul_of_nonneg_right (hwf_le a) hbm0
              have h5 : w_f a * Δ ≤ w a * ((pad_b a : ℝ) * Δ) := by
                calc w_f a * Δ ≤ w a * Δ := mul_le_mul_of_nonneg_right (hwf_le a) hΔ.le
                  _ ≤ w a * ((pad_b a : ℝ) * Δ) :=
                      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hΔ.le hpb_ge1) hw0
              rw [← hpf_eq] at h3
              rw [h2]
              linarith [h3, h4, h5]
            · have hbm_eq0 : backlogM (X a ω) t₀ = 0 := le_antisymm (not_lt.1 hbm_t0) hbm0
              have hrf_f_nat : remFlush (X a ω) Δ (pad_f a) t₀ ≤ pad_f a - 1 := by
                unfold remFlush
                refine Finset.sup_le fun r hr => ?_
                have hrp := (Finset.mem_filter.1 hr).2
                have hr0 : r ≠ 0 := fun h0 => by
                  subst h0; simp only [Nat.cast_zero, zero_mul, sub_zero] at hrp; exact hbm_t0 hrp
                omega
              have hrf_f : (remFlush (X a ω) Δ (pad_f a) t₀ : ℝ) ≤ ((pad_f a - 1 : ℕ) : ℝ) := by
                exact_mod_cast hrf_f_nat
              have hfp_f_le : flushPot (X a ω) Δ (pad_f a) t₀
                  ≤ ((pad_f a - 1 : ℕ) : ℝ) * Δ := by
                unfold flushPot; rw [hbm_eq0, zero_add]
                exact mul_le_mul_of_nonneg_right hrf_f hΔ.le
              have h1 := mul_le_mul_of_nonneg_left hfp_f_le (hwf0 a)
              have h2 : 0 ≤ w a * flushPot (X a ω) Δ (pad_b a) t₀ := mul_nonneg hw0 hfp0
              nlinarith
          nlinarith [mul_le_mul_of_nonneg_left hb_pot_le hw0]
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun a _ => hsep_a a
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    have hYb_eq' : ∑ a : Fin m, w a * ∑ k ∈ Finset.range m_back,
          paddedIncK (X a ω) Δ (pad_b a) (t₀ - ((k + 1 : ℕ) : ℝ) * Δ)
        = ∑ k ∈ Finset.range m_back, Y_back k ω := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    have hYf_eq' : ∑ a : Fin m, (if pad_f a = 0 ∨ w_f a = 0 then 0
          else w_f a * ∑ j ∈ Finset.range M_fwd,
            paddedIncK (X a ω) Δ (pad_f a) (t₀ + (j : ℝ) * Δ))
        = W_ep ω := by
      dsimp only [W_ep, Y_fwd]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs
      · simp
      · rw [Finset.mul_sum]
    rw [hYb_eq', hYf_eq'] at hsum
    -- Rescale `weighted_backlogM_past_absorb` by `1 / β` using `pad_b a ≥ 1`.
    have hpad_ge1 : ∀ (a : Fin m) (u : Time),
        paddedInc1 (X a ω) Δ u ≤ paddedIncK (X a ω) Δ (pad_b a) u := fun a u => by
      unfold paddedInc1 paddedIncK
      split_ifs
      · have h1 : (1 : ℝ) ≤ (pad_b a : ℝ) := by exact_mod_cast hpad_b a
        nlinarith
      · exact le_rfl
    have hY_ge : ∀ k : ℕ,
        ∑ a : Fin m, (w a / β) * paddedInc1 (X a ω) Δ (t₀ - ((k + 1 : ℕ) : ℝ) * Δ) - 1 * Δ
          ≤ (Y_back k ω - β * Δ) / β := fun k => by
      have h1 : ∑ a : Fin m, (w a / β) * paddedInc1 (X a ω) Δ (t₀ - ((k + 1 : ℕ) : ℝ) * Δ)
          ≤ Y_back k ω / β := by
        dsimp only [Y_back]; rw [Finset.sum_div]
        refine Finset.sum_le_sum fun a _ => ?_
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hpad_ge1 a _) (by linarith [hw a])) hβ.le
      rw [sub_div, mul_div_cancel_left₀ _ hβ.ne']; linarith
    have hβsum : ∑ k ∈ Finset.range m_back, (Y_back k ω - β * Δ)
        = (∑ k ∈ Finset.range m_back, Y_back k ω) - β * ((m_back : ℝ) * Δ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hgt_raw : T - (∑ a : Fin m, if pad_f a = 0 then 0 else w_f a * ((pad_f a - 1 : ℕ) : ℝ) * Δ)
          - (∑ a : Fin m, w a * ((pad_b a - 1 : ℕ) : ℝ) * Δ) - W ω
        < (∑ a : Fin m, w a * backlogPot (X a ω) Δ (t₀ - (m_back : ℝ) * Δ))
          + ∑ k ∈ Finset.range m_back, (Y_back k ω - β * Δ) := by
      dsimp only [W]; linarith
    -- Absorb via `weighted_backlogM_past_absorb` on `w' a = w a / β ≥ 1`, `β' = 1`.
    let Y1 : ℕ → ℝ := fun k =>
      ∑ a : Fin m, (w a / β) * paddedInc1 (X a ω) Δ (t₀ - ((k + 1 : ℕ) : ℝ) * Δ)
    have hdiff_nn : ∀ k : ℕ, 0 ≤ Y_back k ω - β * Y1 k := fun k => by
      dsimp only [Y_back, Y1]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_nonneg fun a _ => ?_
      rw [← mul_assoc, mul_div_cancel₀ _ hβ.ne']
      exact sub_nonneg.2 (mul_le_mul_of_nonneg_left (hpad_ge1 a _) (by linarith [hw a]))
    set D_m : ℝ := ∑ k ∈ Finset.range m_back, (Y_back k ω - β * Y1 k)
    have hD_eq : ∑ k ∈ Finset.range m_back, (Y_back k ω - β * Δ)
        = D_m + β * ∑ k ∈ Finset.range m_back, (Y1 k - 1 * Δ) := by
      dsimp only [D_m]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    set lhs : ℝ := T - (∑ a : Fin m, if pad_f a = 0 then 0 else w_f a * ((pad_f a - 1 : ℕ) : ℝ) * Δ)
      - (∑ a : Fin m, w a * ((pad_b a - 1 : ℕ) : ℝ) * Δ) - W ω
    have hgt_div : (lhs - D_m) / β
        < (∑ a : Fin m, (w a / β) * backlogPot (X a ω) Δ (t₀ - (m_back : ℝ) * Δ))
          + ∑ k ∈ Finset.range m_back, (Y1 k - 1 * Δ) := by
      rw [div_lt_iff₀ hβ]
      have hpot_eq : (∑ a : Fin m, (w a / β) * backlogPot (X a ω) Δ (t₀ - (m_back : ℝ) * Δ)) * β
          = ∑ a : Fin m, w a * backlogPot (X a ω) Δ (t₀ - (m_back : ℝ) * Δ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => by field_simp [hβ.ne']
      rw [add_mul, hpot_eq, mul_comm _ β]
      linarith
    have hw_div : ∀ a : Fin m, 1 ≤ w a / β := fun a => (one_le_div hβ).2 (hw a)
    by_cases hpot_pos : 0 < ∑ a : Fin m, w a * backlogPot (X a ω) Δ (t₀ - (m_back : ℝ) * Δ)
    · by_cases halready : lhs ≤ ∑ k ∈ Finset.range m_back, (Y_back k ω - β * Δ)
      · have hle : ∑ k ∈ Finset.range m_back, (Y_back k ω - β * Δ) ≤ Q ω := le_ciSup hbdd m_back
        dsimp only [lhs, padOh] at halready ⊢; linarith [mul_pos hβ hΔ]
      · push Not at halready
        -- Apply `weighted_backlogM_past_absorb` with `m_back' := 0` at `t_s := t₀ - m_back * Δ`.
        set t_s : Time := t₀ - (m_back : ℝ) * Δ
        have hgt_ts : (lhs - ∑ k ∈ Finset.range m_back, (Y_back k ω - β * Δ)) / β
            < (∑ a : Fin m, (w a / β) * backlogPot (X a ω) Δ (t_s - (0 : ℕ) * Δ))
              + ∑ k ∈ Finset.range 0,
                  ((∑ a : Fin m, (w a / β) * paddedInc1 (X a ω) Δ (t_s - ((k + 1 : ℕ) : ℝ) * Δ))
                    - 1 * Δ) := by
          simp only [Nat.cast_zero, zero_mul, sub_zero, Finset.range_zero, Finset.sum_empty,
            add_zero]
          rw [div_lt_iff₀ hβ]
          have hpot_eq : (∑ a : Fin m, (w a / β) * backlogPot (X a ω) Δ t_s) * β
              = ∑ a : Fin m, w a * backlogPot (X a ω) Δ t_s := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by field_simp [hβ.ne']
          rw [hpot_eq]; exact sub_lt_iff_lt_add.2 hgt_raw
        obtain ⟨n', -, hn'_gt⟩ := weighted_backlogM_past_absorb (fun a => (hEp a).monotone ω)
          (fun a => (hEp a).rightContinuous ω) hw_div t_s hΔ le_rfl 0 hgt_ts
        have htail_le : β * ∑ k ∈ Finset.range n',
              ((∑ a : Fin m, (w a / β) * paddedInc1 (X a ω) Δ (t_s - ((k + 1 : ℕ) : ℝ) * Δ))
                - 1 * Δ)
            ≤ ∑ k ∈ Finset.Ico m_back (m_back + n'), (Y_back k ω - β * Δ) := by
          have hshift : ∑ k ∈ Finset.Ico m_back (m_back + n'), (Y_back k ω - β * Δ)
              = ∑ k ∈ Finset.range n', (Y_back (m_back + k) ω - β * Δ) := by
            rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
          rw [hshift, Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ => ?_
          have hpt_eq : t_s - ((k + 1 : ℕ) : ℝ) * Δ = t₀ - ((m_back + k + 1 : ℕ) : ℝ) * Δ := by
            dsimp only [t_s]; push_cast; ring
          rw [hpt_eq]
          have hle_k := hY_ge (m_back + k)
          have hmul := mul_le_mul_of_nonneg_left hle_k hβ.le
          rwa [mul_div_cancel₀ _ hβ.ne'] at hmul
        have hmul_gt := mul_lt_mul_of_pos_left hn'_gt hβ
        rw [mul_sub, mul_div_cancel₀ _ hβ.ne'] at hmul_gt
        have hjoin : ∑ k ∈ Finset.range (m_back + n'), (Y_back k ω - β * Δ)
            = (∑ k ∈ Finset.range m_back, (Y_back k ω - β * Δ))
              + ∑ k ∈ Finset.Ico m_back (m_back + n'), (Y_back k ω - β * Δ) :=
          (Finset.sum_range_add_sum_Ico _ (Nat.le_add_right m_back n')).symm
        have hle_Q : ∑ k ∈ Finset.range (m_back + n'), (Y_back k ω - β * Δ) ≤ Q ω :=
          le_ciSup hbdd (m_back + n')
        dsimp only [lhs, padOh] at hmul_gt ⊢
        linarith
    · have hpot_le0 : ∑ a : Fin m, w a * backlogPot (X a ω) Δ (t₀ - (m_back : ℝ) * Δ) ≤ 0 :=
        not_lt.1 hpot_pos
      have hle_Q : ∑ k ∈ Finset.range m_back, (Y_back k ω - β * Δ) ≤ Q ω := le_ciSup hbdd m_back
      dsimp only [lhs, padOh] at hgt_raw ⊢
      have : 0 ≤ β * Δ := mul_nonneg hβ.le hΔ.le
      linarith
  refine (measure_mono_ae hcov).trans ?_
  refine (measure_lindley_add_after_gt_le hind_QW hmQ hmW (by positivity) hQ_tail hW_mgf
    (T - padOh)).trans_eq ?_
  congr 1; rw [mul_assoc, ← Real.exp_add]; congr 2; ring

end SpacedActiveAndFreeBeta

end Unisono.Solutions.Adaptive
