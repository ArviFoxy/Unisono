/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunArqDrainStep

/-!
# Per-Process Flush-Padded Weighted Multi-Episode Drain

Generalizes `RunArqDrainStep.measure_weighted_multiEpisode_drain_le` to:
* per-process forward flush pads `pad_f : Fin m → ℕ` (`pad_f a = 0` omits backward-only processes
  such as storm-gated losses from the forward window with zero forward MGF contribution, while
  `pad_f a ≥ 1` charges `Δ` whenever `backlogM (X a) (u - r * Δ) > 0` for any `r < pad_f a`), and
* an independent forward excess random variable `R_extra : Ω → ℝ` with exponential moment bound
  `∫⁻ ω, ofReal (exp (s * R_extra ω)) ∂P ≤ ofReal M_extra`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
open Unisono.Spec Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

section FlushPaddedDrain

/-- Flush-padded active-tick duration: for `p = 0`, identically `0` (used for backward-only
processes such as storm-gated losses); for `p ≥ 1`, `Δ` if `0 < backlogM X (u - r * Δ)` for
some `r < p`, else `0`. -/
def flushActiveDur (X : Time → ℝ) (Δ : ℝ) (p : ℕ) (u : Time) : ℝ :=
  if ∃ r < p, 0 < backlogM X (u - (r : ℝ) * Δ) then Δ else 0

/-- `p`-`Δ` padded increment: `dx + p * Δ` if `0 < dx`, else `0`. -/
def paddedIncK (X : Time → ℝ) (Δ : ℝ) (p : ℕ) (u : Time) : ℝ :=
  (X (u + Δ) - X u) + if 0 < X (u + Δ) - X u then (p : ℝ) * Δ else 0

open Classical in
/-- Remaining flush ticks at time `u`: `0` if `p = 0`, else the largest `k ≤ p` such that
`0 < backlogM X (u - (p - k) * Δ)` (so `p` when `0 < backlogM X u`, decaying by `1` per empty
tick). -/
def remFlush (X : Time → ℝ) (Δ : ℝ) (p : ℕ) (u : Time) : ℕ :=
  ((Finset.range p).filter fun r : ℕ => 0 < backlogM X (u - (r : ℝ) * Δ)).sup (fun r => p - r)

/-- Flush-padded potential: `backlogM X u + (remFlush X Δ p u : ℝ) * Δ`. -/
def flushPot (X : Time → ℝ) (Δ : ℝ) (p : ℕ) (u : Time) : ℝ :=
  backlogM X u + (remFlush X Δ p u : ℝ) * Δ

open Classical in
theorem remFlush_le (X : Time → ℝ) (Δ : ℝ) (p : ℕ) (u : Time) :
    remFlush X Δ p u ≤ p :=
  Finset.sup_le fun _ _ => Nat.sub_le _ _

open Classical in
theorem remFlush_pos_iff (X : Time → ℝ) (Δ : ℝ) (p : ℕ) (u : Time) :
    0 < remFlush X Δ p u ↔ ∃ r < p, 0 < backlogM X (u - (r : ℝ) * Δ) := by
  unfold remFlush
  constructor
  · intro hpos
    by_contra hnone
    have hempty : ((Finset.range p).filter fun r : ℕ => 0 < backlogM X (u - (r : ℝ) * Δ)) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun r hr hb => hnone ⟨r, Finset.mem_range.1 hr, hb⟩
    rw [hempty, Finset.sup_empty] at hpos; simp at hpos
  · rintro ⟨r, hr, hb⟩
    have hmem : r ∈ (Finset.range p).filter fun r : ℕ => 0 < backlogM X (u - (r : ℝ) * Δ) :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 hr, hb⟩
    have hle : p - r ≤ ((Finset.range p).filter fun r : ℕ =>
        0 < backlogM X (u - (r : ℝ) * Δ)).sup (fun r => p - r) :=
      Finset.le_sup (f := fun r => p - r) hmem
    omega

open Classical in
theorem remFlush_eq_self_of_pos {X : Time → ℝ} {Δ : ℝ} {p : ℕ} {u : Time} (hp : 1 ≤ p)
    (hb : 0 < backlogM X u) : remFlush X Δ p u = p := by
  refine le_antisymm (remFlush_le X Δ p u) ?_
  have hmem : 0 ∈ (Finset.range p).filter fun r : ℕ => 0 < backlogM X (u - (r : ℝ) * Δ) :=
    Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by simpa using hb⟩
  simpa [remFlush] using Finset.le_sup (f := fun r => p - r) hmem

open Classical in
theorem remFlush_step_of_zero {X : Time → ℝ} {Δ : ℝ} {p : ℕ} {u : Time}
    (hb : ¬ 0 < backlogM X (u + Δ)) :
    remFlush X Δ p (u + Δ) ≤ remFlush X Δ p u - 1 := by
  unfold remFlush
  refine Finset.sup_le fun r hr => ?_
  obtain ⟨hrp, hbr⟩ := Finset.mem_filter.1 hr
  have hrp' := Finset.mem_range.1 hrp
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · simp only [Nat.cast_zero, zero_mul, sub_zero] at hbr; exact absurd hbr hb
  · have hmem : r - 1 ∈ (Finset.range p).filter fun r : ℕ =>
        0 < backlogM X (u - (r : ℝ) * Δ) := by
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩
      have harg : u - ((r - 1 : ℕ) : ℝ) * Δ = u + Δ - (r : ℝ) * Δ := by
        rw [Nat.cast_sub hrpos, Nat.cast_one]; ring
      rwa [harg]
    have hle : p - (r - 1) ≤ ((Finset.range p).filter fun r : ℕ =>
        0 < backlogM X (u - (r : ℝ) * Δ)).sup (fun r => p - r) :=
      Finset.le_sup (f := fun r => p - r) hmem
    omega

open Classical in
/-- One-step telescoping for `flushActiveDur` and `flushPot` at any `p : ℕ`. -/
theorem flushActiveDur_step_le {X : Time → ℝ} (hmono : Monotone X)
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) {Δ : ℝ} (hΔ : 0 < Δ) (p : ℕ) (u : Time) :
    flushActiveDur X Δ p u + flushPot X Δ p (u + Δ)
      ≤ flushPot X Δ p u + paddedIncK X Δ p u := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · unfold flushActiveDur flushPot paddedIncK remFlush
    simp only [Nat.not_lt_zero, false_and, exists_false, ↓reduceIte, zero_add, Finset.range_zero,
      Finset.filter_empty, Finset.sup_empty, Nat.cast_zero, zero_mul, add_zero, ite_self]
    have hrec := backlogM_add_le hmono hright u hΔ.le
    have hb0 := backlogM_nonneg hright u
    have hmax : max 0 (backlogM X u - Δ) ≤ backlogM X u := max_le hb0 (by linarith)
    linarith
  · have hb0 : 0 ≤ backlogM X u := backlogM_nonneg hright u
    have hb1 : 0 ≤ backlogM X (u + Δ) := backlogM_nonneg hright (u + Δ)
    have hdx_nn : 0 ≤ X (u + Δ) - X u := sub_nonneg.2 (hmono (by linarith))
    have hrec := backlogM_add_le hmono hright u hΔ.le
    unfold flushActiveDur flushPot paddedIncK
    by_cases hdx : 0 < X (u + Δ) - X u
    · rw [ite_eq_left hdx]
      have hmax : max 0 (backlogM X u - Δ) ≤ backlogM X u := max_le hb0 (by linarith)
      have hrf1 : (remFlush X Δ p (u + Δ) : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast remFlush_le X Δ p _
      by_cases hrem : 0 < remFlush X Δ p u
      · rw [ite_eq_left ((remFlush_pos_iff X Δ p u).1 hrem)]
        have h1le : (1 : ℝ) ≤ (remFlush X Δ p u : ℝ) := by exact_mod_cast hrem
        nlinarith
      · rw [ite_eq_right (fun h => hrem ((remFlush_pos_iff X Δ p u).2 h))]
        have hrf0 : 0 ≤ (remFlush X Δ p u : ℝ) := Nat.cast_nonneg _
        nlinarith
    · have hdx0 : X (u + Δ) - X u = 0 := le_antisymm (not_lt.1 hdx) hdx_nn
      rw [hdx0] at hrec ⊢
      simp only [lt_irrefl, ↓reduceIte, add_zero, zero_add] at hrec ⊢
      by_cases hb1p : 0 < backlogM X (u + Δ)
      · have hbig : Δ < backlogM X u := by
          by_contra hle; push Not at hle
          have : max 0 (backlogM X u - Δ) = 0 := max_eq_left (by linarith)
          rw [this] at hrec; linarith
        have hb0p : 0 < backlogM X u := by linarith
        have hrf0 : remFlush X Δ p u = p := remFlush_eq_self_of_pos hp hb0p
        have hrf1 : remFlush X Δ p (u + Δ) = p := remFlush_eq_self_of_pos hp hb1p
        have hdec : backlogM X (u + Δ) ≤ backlogM X u - Δ := by
          rwa [max_eq_right (by linarith)] at hrec
        rw [ite_eq_left ((remFlush_pos_iff X Δ p u).1 (by omega)), hrf0, hrf1]
        linarith
      · have hb1z : backlogM X (u + Δ) = 0 := le_antisymm (not_lt.1 hb1p) hb1
        rw [hb1z, zero_add]
        have hstep := remFlush_step_of_zero (X := X) (Δ := Δ) (p := p) (u := u) hb1p
        by_cases hrem : 0 < remFlush X Δ p u
        · rw [ite_eq_left ((remFlush_pos_iff X Δ p u).1 hrem)]
          have hcast : ((remFlush X Δ p (u + Δ) : ℝ) + 1) ≤ (remFlush X Δ p u : ℝ) := by
            have : remFlush X Δ p (u + Δ) + 1 ≤ remFlush X Δ p u := by omega
            exact_mod_cast this
          nlinarith
        · rw [ite_eq_right (fun h => hrem ((remFlush_pos_iff X Δ p u).2 h))]
          have hrz : remFlush X Δ p (u + Δ) = 0 := by omega
          rw [hrz, Nat.cast_zero, zero_mul, zero_add]
          have : 0 ≤ (remFlush X Δ p u : ℝ) * Δ := by positivity
          linarith

/-- Telescoping of `flushActiveDur` over `[t₀, t₀ + M * Δ)`:
`∑ j < M, flushActiveDur X Δ p (t₀ + j * Δ) ≤ flushPot X Δ p t₀ + ∑ j < M, paddedIncK X Δ p ...`. -/
theorem flushActiveDur_sum_le {X : Time → ℝ} (hmono : Monotone X)
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) (t₀ : Time) {Δ : ℝ} (hΔ : 0 < Δ)
    (p M : ℕ) :
    ∑ j ∈ Finset.range M, flushActiveDur X Δ p (t₀ + (j : ℝ) * Δ)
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
  have hpot_end : 0 ≤ flushPot X Δ p (t M) := by
    unfold flushPot; exact add_nonneg (backlogM_nonneg hright _) (by positivity)
  dsimp only [t] at hsum htel ht0 hpot_end
  rw [ht0] at htel
  linarith

open Classical in
/-- Separated backward (`w ≥ 1`, `pointActiveDur`) and forward (`pad_f : ℕ`, `flushActiveDur`)
telescoping across `t₀` for one process `X`:
the boundary difference `flushPot X Δ pad_f t₀ - w * backlogPot X Δ t₀` is bounded deterministically
by `((pad_f - 1 : ℕ) : ℝ) * Δ` (exact `0` for `pad_f = 0` or `pad_f = 1`). -/
theorem flushActiveDur_separated_le {X : Time → ℝ} (hmono : Monotone X)
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) (t₀ : Time) {Δ w : ℝ} (hΔ : 0 < Δ)
    (hw : 1 ≤ w) (pad_f m_back M_fwd : ℕ) :
    w * (∑ k ∈ Finset.range m_back, pointActiveDur X Δ (t₀ - (m_back : ℝ) * Δ + (k : ℝ) * Δ))
        + (∑ j ∈ Finset.range M_fwd, flushActiveDur X Δ pad_f (t₀ + (j : ℝ) * Δ))
      ≤ w * backlogPot X Δ (t₀ - (m_back : ℝ) * Δ)
        + w * (∑ k ∈ Finset.range m_back, paddedInc1 X Δ (t₀ - ((k + 1 : ℕ) : ℝ) * Δ))
        + (∑ j ∈ Finset.range M_fwd, paddedIncK X Δ pad_f (t₀ + (j : ℝ) * Δ))
        + ((pad_f - 1 : ℕ) : ℝ) * Δ := by
  have hb := pointActiveDur_sum_add_pot_le hmono hright (t₀ - (m_back : ℝ) * Δ) hΔ m_back
  have hf := flushActiveDur_sum_le hmono hright t₀ hΔ pad_f M_fwd
  have ht0 : t₀ - (m_back : ℝ) * Δ + (m_back : ℝ) * Δ = t₀ := by ring
  rw [ht0] at hb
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
  have hpot_diff : flushPot X Δ pad_f t₀
      ≤ w * backlogPot X Δ t₀ + ((pad_f - 1 : ℕ) : ℝ) * Δ := by
    unfold flushPot backlogPot
    have hbm := backlogM_nonneg hright t₀
    by_cases hpos : 0 < backlogM X t₀
    · rw [ite_eq_left hpos]
      have hrf : (remFlush X Δ pad_f t₀ : ℝ) ≤ (pad_f : ℝ) := by
        exact_mod_cast remFlush_le X Δ pad_f t₀
      rcases Nat.eq_zero_or_pos pad_f with rfl | hp
      · simp only [Nat.cast_zero, zero_mul, add_zero, Nat.zero_sub] at hrf ⊢
        have hrf0 : (remFlush X Δ 0 t₀ : ℝ) = 0 := by unfold remFlush; simp
        rw [hrf0, zero_mul, add_zero]; nlinarith
      · have hcast : (pad_f : ℝ) = 1 + ((pad_f - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub hp, Nat.cast_one]; ring
        nlinarith
    · rw [ite_eq_right hpos, add_zero]
      have hbm0 : backlogM X t₀ = 0 := le_antisymm (not_lt.1 hpos) hbm
      rw [hbm0, zero_add, mul_zero, zero_add]
      have hrf_lt : remFlush X Δ pad_f t₀ ≤ pad_f - 1 := by
        unfold remFlush
        refine Finset.sup_le fun r hr => ?_
        obtain ⟨_, hbr⟩ := Finset.mem_filter.1 hr
        rcases Nat.eq_zero_or_pos r with rfl | hrp
        · simp only [Nat.cast_zero, zero_mul, sub_zero] at hbr; exact absurd hbr hpos
        · omega
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hrf_lt) hΔ.le
  linarith

open Classical in
private theorem iIndepFun_episode_grid_inc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam : ℝ} {μ : Measure ℝ} {X : Ω → Time → ℝ}
    (hEp : EpisodeProcess lam μ X P) (t₀ : Time) {Δ : ℝ} (hΔ : 0 < Δ) :
    iIndepFun (fun (z : ℤ) ω =>
      X ω (t₀ + ((z + 1 : ℤ) : ℝ) * Δ) - X ω (t₀ + (z : ℝ) * Δ)) P := by
  let incAt : ℤ → Ω → ℝ := fun z ω =>
    X ω (t₀ + ((z + 1 : ℤ) : ℝ) * Δ) - X ω (t₀ + (z : ℝ) * Δ)
  refine iIndepFun_iff_measure_inter_preimage_eq_mul.2 fun S sets hsets => ?_
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  · let zMin : ℤ := S.min' hSne
    let zMax : ℤ := S.max' hSne
    let n : ℕ := (zMax - zMin + 1).toNat
    have hn : (n : ℤ) = zMax - zMin + 1 :=
      Int.toNat_of_nonneg (by have := Finset.min'_le S zMax (Finset.max'_mem S hSne); omega)
    let pts : Fin (n + 1) → Time := fun k => t₀ + ((zMin + (k.1 : ℤ) : ℤ) : ℝ) * Δ
    have hpts_mono : Monotone pts := fun i j hij => by
      dsimp only [pts]
      have hij' : (i.1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast hij
      push_cast; nlinarith
    have hind_n := hEp.increments n pts hpts_mono
    let toIdx : S → Fin n := fun z =>
      ⟨(z.1 - zMin).toNat, by
        have hlo := Finset.min'_le S z.1 z.2
        have hhi := Finset.le_max' S z.1 z.2
        omega⟩
    have htoIdx_inj : Function.Injective toIdx := fun z₁ z₂ heq => by
      have h1 := congrArg Fin.val heq
      have hlo1 := Finset.min'_le S z₁.1 z₁.2
      have hlo2 := Finset.min'_le S z₂.1 z₂.2
      apply Subtype.ext; dsimp only [toIdx] at h1; omega
    have hmatch : ∀ (z : S) ω,
        incAt z.1 ω = X ω (pts (toIdx z).succ) - X ω (pts (toIdx z).castSucc) := by
      intro z ω; dsimp only [incAt, pts, toIdx]
      have hlo := Finset.min'_le S z.1 z.2
      have hsub : zMin + (((z.1 - zMin).toNat : ℕ) : ℤ) = z.1 := by omega
      have hsub1 : zMin + (((z.1 - zMin).toNat + 1 : ℕ) : ℤ) = z.1 + 1 := by omega
      simp only [Fin.val_succ, Fin.val_castSucc, hsub, hsub1]
    let T : Finset (Fin n) := S.attach.image toIdx
    let sets' : Fin n → Set ℝ := fun k =>
      if h : ∃ z : S, toIdx z = k then sets h.choose.1 else Set.univ
    have hsets' : ∀ k ∈ T, MeasurableSet (sets' k) := fun k hk => by
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.1 hk
      have hex : ∃ z' : S, toIdx z' = toIdx z := ⟨z, rfl⟩
      dsimp only [sets']; rw [dite_eq_left hex]; exact hsets _ hex.choose.2
    have hsets'_eq : ∀ z : S, sets' (toIdx z) = sets z.1 := fun z => by
      have hex : ∃ z' : S, toIdx z' = toIdx z := ⟨z, rfl⟩
      dsimp only [sets']; rw [dite_eq_left hex, htoIdx_inj hex.choose_spec]
    have hinter_eq : (⋂ z ∈ S, incAt z ⁻¹' sets z)
        = ⋂ k ∈ T, (fun ω => X ω (pts k.succ) - X ω (pts k.castSucc)) ⁻¹' sets' k := by
      ext ω; simp only [Set.mem_iInter, Set.mem_preimage, T, Finset.mem_image, Finset.mem_attach,
        true_and]
      constructor
      · rintro h k ⟨z, rfl⟩
        rw [hsets'_eq z, ← hmatch z ω]; exact h z.1 z.2
      · intro h z hz
        have h1 := h (toIdx ⟨z, hz⟩) ⟨⟨z, hz⟩, rfl⟩
        rwa [hsets'_eq ⟨z, hz⟩, ← hmatch ⟨z, hz⟩ ω] at h1
    rw [hinter_eq, (iIndepFun_iff_measure_inter_preimage_eq_mul.1 hind_n) T hsets']
    refine (Finset.prod_bij (fun z (hz : z ∈ S) => toIdx ⟨z, hz⟩)
      (fun z hz => Finset.mem_image.2 ⟨⟨z, hz⟩, Finset.mem_attach _ _, rfl⟩)
      (fun z₁ hz₁ z₂ hz₂ h => congrArg Subtype.val (htoIdx_inj h))
      (fun k hk => by
        obtain ⟨⟨z, hz⟩, _, rfl⟩ := Finset.mem_image.1 hk; exact ⟨z, hz, rfl⟩)
      (fun z hz => by
        rw [hsets'_eq ⟨z, hz⟩]
        congr 1; ext ω; simp only [Set.mem_preimage]
        change incAt z ω ∈ sets z ↔ _
        rw [hmatch ⟨z, hz⟩ ω])).symm

private theorem iIndepFun_sum_padded_grid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {lam : Fin m → ℝ} {μ : Fin m → Measure ℝ}
    {X : Fin m → Ω → Time → ℝ} (hEp : ∀ a, EpisodeProcess (lam a) (μ a) (X a) P)
    (hind_proc : iIndepFun X P) (hmX : ∀ a, Measurable (X a))
    (w : Fin m → ℝ) (pad_f : Fin m → ℕ) (t₀ : Time) {Δ : ℝ} (hΔ : 0 < Δ) :
    let padK : ℕ → ℝ → ℝ := fun p dx => dx + if 0 < dx then (p : ℝ) * Δ else 0
    let incAt : Fin m → ℤ → Ω → ℝ := fun a z ω =>
      X a ω (t₀ + ((z + 1 : ℤ) : ℝ) * Δ) - X a ω (t₀ + (z : ℝ) * Δ)
    let termAt : Fin m → ℤ → Ω → ℝ := fun a z ω =>
      if z < 0 then w a * padK 1 (incAt a z ω)
      else if pad_f a = 0 then 0 else padK (pad_f a) (incAt a z ω)
    iIndepFun (fun z ω => ∑ a : Fin m, termAt a z ω) P := by
  intro padK incAt termAt
  have hm_pK : ∀ p : ℕ, Measurable (padK p) := fun p =>
    measurable_id.add (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
  have hm_inc : ∀ a z, Measurable (incAt a z) := fun a z =>
    ((measurable_pi_apply _).comp (hmX a)).sub ((measurable_pi_apply _).comp (hmX a))
  have hm_term : ∀ a z, Measurable (termAt a z) := fun a z => by
    dsimp only [termAt]
    split_ifs
    · exact measurable_const.mul ((hm_pK 1).comp (hm_inc a z))
    · exact measurable_const
    · exact (hm_pK (pad_f a)).comp (hm_inc a z)
  have hind_sub : ∀ A : Finset (Fin m), iIndepFun (fun z ω => ∑ a ∈ A, termAt a z ω) P := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      refine iIndepFun_iff_measure_inter_preimage_eq_mul.2 fun S sets _ => ?_
      by_cases hall : ∀ i ∈ S, (0 : ℝ) ∈ sets i
      · have h1 : (⋂ i ∈ S, (fun _ : Ω => (0 : ℝ)) ⁻¹' sets i) = Set.univ :=
          Set.eq_univ_of_forall fun _ => Set.mem_iInter₂.2 fun i hi => hall i hi
        have h0 : ∀ i ∈ S, ((fun _ : Ω => (0 : ℝ)) ⁻¹' sets i) = Set.univ :=
          fun i hi => Set.eq_univ_of_forall fun _ => hall i hi
        rw [h1, measure_univ]
        exact (Finset.prod_eq_one fun i hi => by rw [h0 i hi, measure_univ]).symm
      · push Not at hall; obtain ⟨i₀, hi₀, hnot⟩ := hall
        have h1 : (⋂ i ∈ S, (fun _ : Ω => (0 : ℝ)) ⁻¹' sets i) = ∅ :=
          Set.eq_empty_of_forall_notMem fun _ h => hnot (Set.mem_iInter₂.1 h i₀ hi₀)
        have h0 : ((fun _ : Ω => (0 : ℝ)) ⁻¹' sets i₀) = ∅ :=
          Set.eq_empty_of_forall_notMem fun _ h => hnot h
        rw [h1, measure_empty]
        exact (Finset.prod_eq_zero hi₀ (by rw [h0, measure_empty])).symm
    | @insert a A ha ih =>
      let U : ℤ → Ω → ℝ := termAt a
      let V : ℤ → Ω → ℝ := fun z ω => ∑ b ∈ A, termAt b z ω
      have hmU : ∀ z, Measurable (U z) := hm_term a
      have hmV : ∀ z, Measurable (V z) := fun z =>
        Finset.measurable_sum _ fun b _ => hm_term b z
      have hUi : iIndepFun U P :=
        (iIndepFun_episode_grid_inc (hEp a) t₀ hΔ).comp (fun z dx =>
          if z < 0 then w a * padK 1 dx else if pad_f a = 0 then 0 else padK (pad_f a) dx)
          (fun z => by
            split_ifs
            · exact measurable_const.mul (hm_pK 1)
            · exact measurable_const
            · exact hm_pK (pad_f a))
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
              let _ : MeasurableSpace Ω := mU
              dsimp only [U, termAt, incAt]
              split_ifs
              · exact measurable_const.mul ((hm_pK 1).comp
                  (((measurable_pi_apply _).comp hmXa).sub ((measurable_pi_apply _).comp hmXa)))
              · exact measurable_const
              · exact (hm_pK (pad_f a)).comp
                  (((measurable_pi_apply _).comp hmXa).sub ((measurable_pi_apply _).comp hmXa))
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
                dsimp only [termAt, incAt]
                split_ifs
                · exact measurable_const.mul ((hm_pK 1).comp
                    (((measurable_pi_apply _).comp hmXb).sub ((measurable_pi_apply _).comp hmXb)))
                · exact measurable_const
                · exact (hm_pK (pad_f b)).comp
                    (((measurable_pi_apply _).comp hmXb).sub ((measurable_pi_apply _).comp hmXb))
          exact measurable_iff_comap_le.1 hmV'
        exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hsup hUle) hVle
      have hprod := iIndepFun_prodMk (fun z => (hmU z).aemeasurable)
        (fun z => (hmV z).aemeasurable) hUi ih hUV
      have hadd := hprod.comp (fun _ (p : ℝ × ℝ) => p.1 + p.2)
        (fun _ => measurable_fst.add measurable_snd)
      convert hadd using 1; funext z ω; exact Finset.sum_insert ha
  exact hind_sub Finset.univ

private theorem episode_paddedInc_mgf_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam : ℝ} {μ : Measure ℝ} {X : Ω → Time → ℝ}
    (hEp : EpisodeProcess lam μ X P) {Δ θ Ma pad : ℝ} (hΔ : 0 < Δ) (hpad : 0 ≤ pad)
    (hsub : SubExpLaw μ θ Ma) (u : Time) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * ((X ω (u + Δ) - X ω u)
        + if 0 < X ω (u + Δ) - X ω u then pad else 0))) ∂P
      ≤ ENNReal.ofReal (Real.exp (lam * Δ * (Real.exp (θ * pad) * Ma - 1))) := by
  have hlaw := hEp.law u (u + Δ) (by linarith)
  have hdiff : u + Δ - u = Δ := by ring
  have hcnt : (lam * (u + Δ - u)).toNNReal
      = ⟨lam * Δ, mul_nonneg hEp.rate_nonneg hΔ.le⟩ := by
    ext; rw [hdiff, Real.coe_toNNReal _ (mul_nonneg hEp.rate_nonneg hΔ.le)]; rfl
  rw [hcnt] at hlaw
  let g : ℝ → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (Real.exp (θ * (x + if 0 < x then pad else 0)))
  have hmg : Measurable g := ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
    (measurable_const.mul (measurable_id.add
      (Measurable.ite measurableSet_Ioi measurable_const measurable_const))))
  change ∫⁻ ω, g (X ω (u + Δ) - X ω u) ∂P ≤ _
  rw [← lintegral_map' hmg.aemeasurable hlaw.aemeasurable, hlaw.map_eq]
  exact pauseLaw_padded_lintegral_exp_le ⟨lam * Δ, mul_nonneg hEp.rate_nonneg hΔ.le⟩ hsub hpad

/-- **Per-process flush-padded weighted multi-episode drain with independent forward excess**
(`measure_weighted_multiEpisode_padded_drain_le`):
generalizes `measure_weighted_multiEpisode_drain_le` to:
- per-process forward flush pads `pad_f : Fin m → ℕ` (`pad_f a = 0` omits process `a` from the
  forward window completely, with zero forward MGF contribution), and
- an independent forward excess random variable `R_extra : Ω → ℝ` with exponential moment bound
  `∫⁻ ω, ofReal (exp (s * R_extra ω)) ∂P ≤ ofReal M_extra`.
Total deterministic overhead is `(1 + ∑ a, (pad_f a - 1)) * Δ`. -/
theorem measure_weighted_multiEpisode_padded_drain_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} {lam : Fin m → ℝ} {μ : Fin m → Measure ℝ}
    {X : Fin m → Ω → Time → ℝ}
    (hEp : ∀ a, EpisodeProcess (lam a) (μ a) (X a) P)
    (hind_proc : iIndepFun X P) (hmX : ∀ a, Measurable (X a))
    {w : Fin m → ℝ} (hw : ∀ a, 1 ≤ w a) (pad_f : Fin m → ℕ)
    {s : ℝ} (hs : 0 < s) {M_b M_f : Fin m → ℝ}
    (hsub_b : ∀ a, SubExpLaw (μ a) (w a * s) (M_b a))
    (hsub_f : ∀ a, pad_f a ≠ 0 → SubExpLaw (μ a) s (M_f a))
    (t₀ : Time) {Δ β : ℝ} (hΔ : 0 < Δ) (hβ1 : β ≤ 1)
    (hstab : ∑ a : Fin m, lam a * (Real.exp (w a * s * Δ) * M_b a - 1) ≤ s * β)
    {R_extra : Ω → ℝ} (hmR : Measurable R_extra)
    (hind_R : IndepFun (fun ω a => X a ω) R_extra P)
    {M_extra : ℝ} (hME0 : 0 ≤ M_extra)
    (hR_mgf : ∫⁻ ω, ENNReal.ofReal (Real.exp (s * R_extra ω)) ∂P ≤ ENNReal.ofReal M_extra)
    (M_fwd : ℕ) (T : ℝ) :
    let ψ_fwd : ℝ := ∑ a : Fin m,
      if pad_f a = 0 then 0 else lam a * (Real.exp (s * ((pad_f a : ℝ) * Δ)) * M_f a - 1)
    let padOh : ℝ := ((1 + ∑ a : Fin m, (pad_f a - 1) : ℕ) : ℝ) * Δ
    P {ω | ∃ m_back : ℕ,
        T + β * ((m_back : ℝ) * Δ)
          < (∑ a : Fin m, w a * ∑ k ∈ Finset.range m_back,
                pointActiveDur (X a ω) Δ (t₀ - (m_back : ℝ) * Δ + (k : ℝ) * Δ))
            + (∑ a : Fin m, ∑ j ∈ Finset.range M_fwd,
                flushActiveDur (X a ω) Δ (pad_f a) (t₀ + (j : ℝ) * Δ))
            + R_extra ω}
      ≤ ENNReal.ofReal (M_extra * Real.exp (ψ_fwd * ((M_fwd : ℝ) * Δ) - s * (T - padOh))) := by
  intro ψ_fwd padOh
  let ψ_b : ℝ := ∑ a : Fin m, lam a * (Real.exp (w a * s * Δ) * M_b a - 1)
  let Y_back : ℕ → Ω → ℝ := fun k ω =>
    ∑ a : Fin m, w a * paddedInc1 (X a ω) Δ (t₀ - ((k + 1 : ℕ) : ℝ) * Δ)
  let Y_fwd : ℕ → Ω → ℝ := fun j ω =>
    ∑ a : Fin m, if pad_f a = 0 then 0 else paddedIncK (X a ω) Δ (pad_f a) (t₀ + (j : ℝ) * Δ)
  have hm_pad1 : ∀ (a : Fin m) (u : Time), Measurable fun ω => paddedInc1 (X a ω) Δ u :=
    fun a u => by
      have hm1 : Measurable fun ω => X a ω (u + Δ) - X a ω u :=
        ((measurable_pi_apply (u + Δ)).comp (hmX a)).sub ((measurable_pi_apply u).comp (hmX a))
      exact hm1.add (Measurable.ite (measurableSet_lt measurable_const hm1) measurable_const
        measurable_const)
  have hm_padK : ∀ (a : Fin m) (u : Time),
      Measurable fun ω => paddedIncK (X a ω) Δ (pad_f a) u := fun a u => by
    have hm1 : Measurable fun ω => X a ω (u + Δ) - X a ω u :=
      ((measurable_pi_apply (u + Δ)).comp (hmX a)).sub ((measurable_pi_apply u).comp (hmX a))
    exact hm1.add (Measurable.ite (measurableSet_lt measurable_const hm1) measurable_const
      measurable_const)
  have hmYb : ∀ k, Measurable (Y_back k) := fun k =>
    Finset.measurable_sum _ fun a _ => measurable_const.mul (hm_pad1 a _)
  have hmYf : ∀ j, Measurable (Y_fwd j) := fun j =>
    Finset.measurable_sum _ fun a _ => by
      split_ifs
      · exact measurable_const
      · exact hm_padK a _
  have hmgf_back : ∀ k : ℕ,
      ∫⁻ ω, ENNReal.ofReal (Real.exp (s * Y_back k ω)) ∂P
        ≤ ENNReal.ofReal (Real.exp (ψ_b * Δ)) := fun k => by
    let u := t₀ - ((k + 1 : ℕ) : ℝ) * Δ
    have hprod_eq : ∀ ω, ENNReal.ofReal (Real.exp (s * Y_back k ω))
        = ∏ a : Fin m, ENNReal.ofReal (Real.exp ((w a * s) * paddedInc1 (X a ω) Δ u)) :=
      fun ω => by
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
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind_u fun a =>
      ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp (measurable_const.mul (hm_pad1 a u)))]
    calc ∏ a : Fin m, ∫⁻ ω, ENNReal.ofReal (Real.exp ((w a * s) * paddedInc1 (X a ω) Δ u)) ∂P
        ≤ ∏ a : Fin m, ENNReal.ofReal (Real.exp (lam a * Δ * (Real.exp (w a * s * Δ) * M_b a - 1)))
          := Finset.prod_le_prod fun a _ =>
              episode_paddedInc_mgf_le (hEp a) hΔ hΔ.le (hsub_b a) u
      _ = ENNReal.ofReal (Real.exp (ψ_b * Δ)) := by
          rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum]
          congr 2; dsimp only [ψ_b]; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by ring
  have hmgf_fwd : ∀ j : ℕ,
      ∫⁻ ω, ENNReal.ofReal (Real.exp (s * Y_fwd j ω)) ∂P
        ≤ ENNReal.ofReal (Real.exp (ψ_fwd * Δ)) := fun j => by
    let u := t₀ + (j : ℝ) * Δ
    have hprod_eq : ∀ ω, ENNReal.ofReal (Real.exp (s * Y_fwd j ω))
        = ∏ a : Fin m, ENNReal.ofReal (Real.exp (s *
            (if pad_f a = 0 then 0 else paddedIncK (X a ω) Δ (pad_f a) u))) := fun ω => by
      dsimp only [Y_fwd, u]
      rw [Finset.mul_sum, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
    simp_rw [hprod_eq]
    have hind_u : iIndepFun (fun a ω => ENNReal.ofReal (Real.exp (s *
        (if pad_f a = 0 then 0 else paddedIncK (X a ω) Δ (pad_f a) u)))) P :=
      hind_proc.comp
        (fun a x => ENNReal.ofReal (Real.exp (s *
          (if pad_f a = 0 then 0 else paddedIncK x Δ (pad_f a) u))))
        (fun a => ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (measurable_const.mul (by
            split_ifs
            · exact measurable_const
            · exact ((measurable_pi_apply (u + Δ)).sub (measurable_pi_apply u)).add
                (Measurable.ite (measurableSet_lt measurable_const
                  ((measurable_pi_apply (u + Δ)).sub (measurable_pi_apply u)))
                  measurable_const measurable_const)))))
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind_u fun a =>
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_const.mul
        (by split_ifs; exacts [measurable_const, hm_padK a u])))]
    calc ∏ a : Fin m, ∫⁻ ω, ENNReal.ofReal (Real.exp (s *
            (if pad_f a = 0 then 0 else paddedIncK (X a ω) Δ (pad_f a) u))) ∂P
        ≤ ∏ a : Fin m, ENNReal.ofReal (Real.exp (
            if pad_f a = 0 then 0
            else lam a * Δ * (Real.exp (s * ((pad_f a : ℝ) * Δ)) * M_f a - 1))) := by
          refine Finset.prod_le_prod fun a _ => ?_
          by_cases hp0 : pad_f a = 0
          · simp [hp0]
          · simp only [ite_eq_right hp0]
            exact episode_paddedInc_mgf_le (hEp a) hΔ (by positivity) (hsub_f a hp0) u
      _ = ENNReal.ofReal (Real.exp (ψ_fwd * Δ)) := by
          rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum]
          congr 2; dsimp only [ψ_fwd]; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
  let padK : ℕ → ℝ → ℝ := fun p dx => dx + if 0 < dx then (p : ℝ) * Δ else 0
  let incAt : Fin m → ℤ → Ω → ℝ := fun a z ω =>
    X a ω (t₀ + ((z + 1 : ℤ) : ℝ) * Δ) - X a ω (t₀ + (z : ℝ) * Δ)
  let termAt : Fin m → ℤ → Ω → ℝ := fun a z ω =>
    if z < 0 then w a * padK 1 (incAt a z ω)
    else if pad_f a = 0 then 0 else padK (pad_f a) (incAt a z ω)
  let Z : ℤ → Ω → ℝ := fun z ω => ∑ a : Fin m, termAt a z ω
  have hm_pK : ∀ p : ℕ, Measurable (padK p) := fun p =>
    measurable_id.add (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
  have hmZ : ∀ z, Measurable (Z z) := fun z => Finset.measurable_sum _ fun a _ => by
    dsimp only [termAt, incAt]
    have hmi : Measurable fun ω =>
        X a ω (t₀ + ((z + 1 : ℤ) : ℝ) * Δ) - X a ω (t₀ + (z : ℝ) * Δ) :=
      ((measurable_pi_apply _).comp (hmX a)).sub ((measurable_pi_apply _).comp (hmX a))
    split_ifs
    · exact measurable_const.mul ((hm_pK 1).comp hmi)
    · exact measurable_const
    · exact (hm_pK (pad_f a)).comp hmi
  have hindZ : iIndepFun Z P := iIndepFun_sum_padded_grid hEp hind_proc hmX w pad_f t₀ hΔ
  have hYb_eq : ∀ k : ℕ, Y_back k = Z (-((k + 1 : ℕ) : ℤ)) := fun k => by
    funext ω; dsimp only [Y_back, Z, termAt, padK, incAt, paddedInc1]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hneg : -((k + 1 : ℕ) : ℤ) < 0 := by omega
    rw [ite_eq_left hneg, Nat.cast_one, one_mul]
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
    by_cases hp0 : pad_f a = 0
    · simp only [hp0, ↓reduceIte]
    · simp only [hp0, ↓reduceIte]
      have h1 : t₀ + (j : ℝ) * Δ + Δ = t₀ + (((j : ℤ) + 1 : ℤ) : ℝ) * Δ := by push_cast; ring
      have h2 : ((j : ℤ) : ℝ) = (j : ℝ) := Int.cast_natCast j
      rw [h1, h2]
  have hind_Yb : iIndepFun Y_back P := by
    have hinj : Function.Injective (fun k : ℕ => -((k + 1 : ℕ) : ℤ)) :=
      fun a b h => by dsimp only at h; omega
    have h1 := hindZ.precomp hinj
    convert h1 using 1; funext k; exact hYb_eq k
  let Q : Ω → ℝ := fun ω => ⨆ n : ℕ, (∑ k ∈ Finset.range n, (Y_back k ω - β * Δ))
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
      refine (measure_mono hcovQ).trans (measure_exists_partialSum_gt_le hind_Yb hmYb hs ?_ x)
      intro k
      exact (hmgf_back k).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith)))
  have hW_ep_mgf : ∫⁻ ω, ENNReal.ofReal (Real.exp (s * W_ep ω)) ∂P
      ≤ ENNReal.ofReal (Real.exp (ψ_fwd * ((M_fwd : ℝ) * Δ))) := by
    have hinj : Function.Injective (fun j : ℕ => (j : ℤ)) :=
      fun a b h => by dsimp only at h; omega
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
      _ = ENNReal.ofReal (Real.exp (ψ_fwd * Δ)) ^ M_fwd := by
          rw [Finset.prod_const, Finset.card_range]
      _ = ENNReal.ofReal (Real.exp (ψ_fwd * ((M_fwd : ℝ) * Δ))) := by
          rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul]
          congr 2; ring
  have hind_Wep_R : IndepFun W_ep R_extra P := by
    let φW : (Fin m → Time → ℝ) → ℝ := fun x =>
      ∑ j ∈ Finset.range M_fwd, ∑ a : Fin m,
        if pad_f a = 0 then 0 else paddedIncK (x a) Δ (pad_f a) (t₀ + (j : ℝ) * Δ)
    have hmφW : Measurable φW := Finset.measurable_sum _ fun j _ =>
      Finset.measurable_sum _ fun a _ => by
        split_ifs
        · exact measurable_const
        · have h1 : Measurable fun x : Fin m → Time → ℝ =>
              x a (t₀ + (j : ℝ) * Δ + Δ) - x a (t₀ + (j : ℝ) * Δ) := by
            have hpa : Measurable fun x : Fin m → Time → ℝ => x a := measurable_pi_apply a
            exact ((measurable_pi_apply (t₀ + (j : ℝ) * Δ + Δ)).comp hpa).sub
              ((measurable_pi_apply (t₀ + (j : ℝ) * Δ)).comp hpa)
          exact h1.add (Measurable.ite (measurableSet_lt measurable_const h1) measurable_const
            measurable_const)
    exact hind_R.comp hmφW measurable_id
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
    have hQWep_R : IndepFun (fun ω => (Q ω, W_ep ω)) R_extra P := by
      let φQ : (Fin m → Time → ℝ) → ℝ := fun x =>
        ⨆ n : ℕ, ∑ k ∈ Finset.range n,
          ((∑ a : Fin m, w a * paddedInc1 (x a) Δ (t₀ - ((k + 1 : ℕ) : ℝ) * Δ)) - β * Δ)
      let φW : (Fin m → Time → ℝ) → ℝ := fun x =>
        ∑ j ∈ Finset.range M_fwd, ∑ a : Fin m,
          if pad_f a = 0 then 0 else paddedIncK (x a) Δ (pad_f a) (t₀ + (j : ℝ) * Δ)
      have hm_pi_pad1 : ∀ (a : Fin m) (u : Time),
          Measurable fun x : Fin m → Time → ℝ => paddedInc1 (x a) Δ u := fun a u => by
        have hpa : Measurable fun x : Fin m → Time → ℝ => x a := measurable_pi_apply a
        have h1 : Measurable fun x : Fin m → Time → ℝ => x a (u + Δ) - x a u :=
          ((measurable_pi_apply (u + Δ)).comp hpa).sub ((measurable_pi_apply u).comp hpa)
        exact h1.add (Measurable.ite (measurableSet_lt measurable_const h1) measurable_const
          measurable_const)
      have hm_pi_padK : ∀ (a : Fin m) (u : Time),
          Measurable fun x : Fin m → Time → ℝ => paddedIncK (x a) Δ (pad_f a) u := fun a u => by
        have hpa : Measurable fun x : Fin m → Time → ℝ => x a := measurable_pi_apply a
        have h1 : Measurable fun x : Fin m → Time → ℝ => x a (u + Δ) - x a u :=
          ((measurable_pi_apply (u + Δ)).comp hpa).sub ((measurable_pi_apply u).comp hpa)
        exact h1.add (Measurable.ite (measurableSet_lt measurable_const h1) measurable_const
          measurable_const)
      have hmφQ : Measurable φQ := Measurable.iSup fun n => Finset.measurable_sum _ fun k _ =>
        (Finset.measurable_sum _ fun a _ =>
          measurable_const.mul (hm_pi_pad1 a _)).sub measurable_const
      have hmφW : Measurable φW := Finset.measurable_sum _ fun j _ =>
        Finset.measurable_sum _ fun a _ => by
          split_ifs
          · exact measurable_const
          · exact hm_pi_padK a _
      exact hind_R.comp (hmφQ.prodMk hmφW) measurable_id
    have hQ_WepR : IndepFun Q (fun ω => (W_ep ω, R_extra ω)) P := by
      refine indepFun_iff_measure_inter_preimage_eq_mul.2 fun s u hs hu => ?_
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
      let S3 : Set ((ℝ × ℝ) × ℝ) := {p | p.1.1 ∈ s ∧ (p.1.2, p.2) ∈ u}
      have hmS3 : MeasurableSet S3 :=
        (hs.preimage (measurable_fst.comp measurable_fst)).inter
          (hu.preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      have hpre1 : Q ⁻¹' s ∩ (fun ω => (W_ep ω, R_extra ω)) ⁻¹' u
          = (fun ω => ((Q ω, W_ep ω), R_extra ω)) ⁻¹' S3 := rfl
      rw [hpre1, ← Measure.map_apply ((hmQ.prodMk hmW_ep).prodMk hmR) hmS3, h1, h2,
        Measure.prod_apply hmS3]
      have hsec : ∀ p : ℝ × ℝ, P.map R_extra (Prod.mk p ⁻¹' S3)
          = s.indicator (fun _ => (1 : ℝ≥0∞)) p.1 * P.map R_extra (Prod.mk p.2 ⁻¹' u) := by
        intro p
        by_cases hp : p.1 ∈ s
        · rw [Set.indicator_of_mem hp, one_mul]
          congr 1; ext r; simp [S3, hp]
        · rw [Set.indicator_of_notMem hp, zero_mul]
          have hempty : Prod.mk p ⁻¹' S3 = ∅ := Set.eq_empty_of_forall_notMem fun r hr => hp hr.1
          rw [hempty, measure_empty]
      simp_rw [hsec]
      rw [lintegral_prod_mul (measurable_const.indicator hs).aemeasurable
          (measurable_measure_prodMk_left hu).aemeasurable,
        lintegral_indicator_const hs, one_mul, ← Measure.prod_apply hu, ← h3,
        Measure.map_apply hmQ hs, Measure.map_apply (hmW_ep.prodMk hmR) hu]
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
            + (∑ a : Fin m, ∑ j ∈ Finset.range M_fwd,
                flushActiveDur (X a ω) Δ (pad_f a) (t₀ + (j : ℝ) * Δ))
            + R_extra ω}
      ≤ᵐ[P] {ω | T - padOh < Q ω + W ω} := by
    filter_upwards [hQ_bdd] with ω hbdd ⟨m_back, hlt⟩
    have hsep_sum :
        (∑ a : Fin m, w a * ∑ k ∈ Finset.range m_back,
            pointActiveDur (X a ω) Δ (t₀ - (m_back : ℝ) * Δ + (k : ℝ) * Δ))
          + (∑ a : Fin m, ∑ j ∈ Finset.range M_fwd,
            flushActiveDur (X a ω) Δ (pad_f a) (t₀ + (j : ℝ) * Δ))
        ≤ (∑ a : Fin m, w a * backlogPot (X a ω) Δ (t₀ - (m_back : ℝ) * Δ))
          + (∑ k ∈ Finset.range m_back, Y_back k ω)
          + W_ep ω
          + (∑ a : Fin m, ((pad_f a - 1 : ℕ) : ℝ)) * Δ := by
      have h1 : ∀ a : Fin m,
          w a * (∑ k ∈ Finset.range m_back,
              pointActiveDur (X a ω) Δ (t₀ - (m_back : ℝ) * Δ + (k : ℝ) * Δ))
            + (∑ j ∈ Finset.range M_fwd, flushActiveDur (X a ω) Δ (pad_f a) (t₀ + (j : ℝ) * Δ))
          ≤ w a * backlogPot (X a ω) Δ (t₀ - (m_back : ℝ) * Δ)
            + w a * (∑ k ∈ Finset.range m_back,
                paddedInc1 (X a ω) Δ (t₀ - ((k + 1 : ℕ) : ℝ) * Δ))
            + (∑ j ∈ Finset.range M_fwd,
                if pad_f a = 0 then 0 else paddedIncK (X a ω) Δ (pad_f a) (t₀ + (j : ℝ) * Δ))
            + ((pad_f a - 1 : ℕ) : ℝ) * Δ := fun a => by
        by_cases hp0 : pad_f a = 0
        · have hfl0 : ∀ j, flushActiveDur (X a ω) Δ 0 (t₀ + (j : ℝ) * Δ) = 0 := fun j => by
            unfold flushActiveDur; simp
          simp only [hp0, hfl0, ↓reduceIte, Finset.sum_const_zero, add_zero, Nat.zero_sub,
            Nat.cast_zero, zero_mul]
          have hb := pointActiveDur_sum_add_pot_le ((hEp a).monotone ω) ((hEp a).rightContinuous ω)
            (t₀ - (m_back : ℝ) * Δ) hΔ m_back
          have ht0 : t₀ - (m_back : ℝ) * Δ + (m_back : ℝ) * Δ = t₀ := by ring
          rw [ht0] at hb
          have hback_eq : ∑ k ∈ Finset.range m_back,
                paddedInc1 (X a ω) Δ (t₀ - (m_back : ℝ) * Δ + (k : ℝ) * Δ)
              = ∑ k ∈ Finset.range m_back,
                  paddedInc1 (X a ω) Δ (t₀ - ((k + 1 : ℕ) : ℝ) * Δ) := by
            rw [← Finset.sum_range_reflect
              (fun k => paddedInc1 (X a ω) Δ (t₀ - ((k + 1 : ℕ) : ℝ) * Δ)) m_back]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hk' := Finset.mem_range.1 hk
            congr 1; have hsub : m_back - 1 - k + 1 = m_back - k := by omega
            rw [hsub, Nat.cast_sub hk'.le]; ring
          rw [hback_eq] at hb
          have hpot0 := backlogPot_nonneg ((hEp a).rightContinuous ω) hΔ t₀
          have hw0 : 0 ≤ w a := by linarith [hw a]
          have hwb := mul_le_mul_of_nonneg_left hb hw0
          nlinarith
        · simp only [ite_eq_right hp0]
          exact flushActiveDur_separated_le ((hEp a).monotone ω) ((hEp a).rightContinuous ω)
            t₀ hΔ (hw a) (pad_f a) m_back M_fwd
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun a _ => h1 a
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, ← Finset.sum_mul] at hsum
      have hYb_eq' : ∑ a : Fin m, w a * ∑ k ∈ Finset.range m_back,
            paddedInc1 (X a ω) Δ (t₀ - ((k + 1 : ℕ) : ℝ) * Δ)
          = ∑ k ∈ Finset.range m_back, Y_back k ω := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      have hYf_eq' : ∑ a : Fin m, ∑ j ∈ Finset.range M_fwd,
            (if pad_f a = 0 then 0 else paddedIncK (X a ω) Δ (pad_f a) (t₀ + (j : ℝ) * Δ))
          = W_ep ω := by
        rw [Finset.sum_comm]
      rw [hYb_eq', hYf_eq'] at hsum
      exact hsum
    have hgt : T - ((∑ a : Fin m, (pad_f a - 1) : ℕ) : ℝ) * Δ - W ω
        < (∑ a : Fin m, w a * backlogPot (X a ω) Δ (t₀ - (m_back : ℝ) * Δ))
          + ∑ k ∈ Finset.range m_back, (Y_back k ω - β * Δ) := by
      have hβsum : ∑ k ∈ Finset.range m_back, (Y_back k ω - β * Δ)
          = (∑ k ∈ Finset.range m_back, Y_back k ω) - β * ((m_back : ℝ) * Δ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      have hcast : ((∑ a : Fin m, (pad_f a - 1) : ℕ) : ℝ)
          = ∑ a : Fin m, ((pad_f a - 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [hβsum, hcast]; dsimp only [W]; linarith
    obtain ⟨r, -, hr_gt⟩ := weighted_backlogM_past_absorb (fun a => (hEp a).monotone ω)
      (fun a => (hEp a).rightContinuous ω) hw t₀ hΔ hβ1 m_back hgt
    have hpad_eq : padOh = Δ + ((∑ a : Fin m, (pad_f a - 1) : ℕ) : ℝ) * Δ := by
      dsimp only [padOh]; push_cast; ring
    have hle : ∑ k ∈ Finset.range r, (Y_back k ω - β * Δ) ≤ Q ω := le_ciSup hbdd r
    linarith
  refine (measure_mono_ae hcov).trans ?_
  refine (measure_lindley_add_after_gt_le hind_QW hmQ hmW (by positivity) hQ_tail hW_mgf
    (T - padOh)).trans_eq ?_
  congr 1
  calc M_extra * Real.exp (ψ_fwd * ((M_fwd : ℝ) * Δ)) * Real.exp (-s * (T - padOh))
      = M_extra * (Real.exp (ψ_fwd * ((M_fwd : ℝ) * Δ)) * Real.exp (-s * (T - padOh))) := by ring
    _ = M_extra * Real.exp (ψ_fwd * ((M_fwd : ℝ) * Δ) - s * (T - padOh)) := by
        rw [← Real.exp_add]; congr 2; ring

end FlushPaddedDrain

end Unisono.Solutions.Adaptive
