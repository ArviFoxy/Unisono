/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedSliceNoise

/-!
# Static-Slice Aggregate ARQ, Interval-Sup, Target, and Device-Window Bounds on `UnifiedWorld`

Assembles the Cox (`UnifiedSliceDisturbances`) and device/packet (`UnifiedSliceNoise`) tail bounds
into the exact aggregate `condMeasure` theorems consumed by end-to-end separation proofs:

1. **Jittered-release ARQ escape (`Section 1`):**
   - `backlog_add_mono`, `backlog_add_sub_le`, `backlog_eq_zero_on_Icc`,
     `backlog_jittered_all_pos_dichotomy` (exact deterministic dichotomy accounting for random
     monotone FIFO `linkPaused` release times AND up to `m_drop` dropped probes).
   - `condMeasure_linkPaused_backlog_add_inc_gt_le` and `condMeasure_outage_jittered_escape_le`.
2. **Uniform interval-sup pause, storm, and jitter bounds (`Section 2`):**
   - `condMeasure_hostPaused_interval_pos_le`, `condMeasure_mediumStorm_interval_pos_le`,
     `condMeasure_channelStorm_interval_pos_le`.
   - `pauseLaw_dirac1_Ici_le` (Poisson Chernoff at `t = 1`) and uniform interval-sup tails
     `condMeasure_txJitter_interval_gt_le`, `condMeasure_rxJitter_interval_gt_le`,
     `condMeasure_ownJitter_interval_gt_le`, `condMeasure_dynBaseDelay_interval_gt_le`,
     `condMeasure_pktJitter_interval_gt_le`, `condMeasure_macRetryDelay_interval_gt_le`.
3. **Target latency, deterministic static NIC/RTT bounds, and device median-L2 (`Section 3`):**
   - `txNicBase_le`, `rxNicBase_le`, `baseSplit_mul_baseRtt_le`.
   - `condMeasure_targetLatency_interval_gt_le` and `condMeasure_targetLatency_interval_lt_le`.
   - `condMeasure_devReport_median_sq_le` (Young-inequality tightened median-of-131 L2 bound
     `≤ (131 / 11) * ((21 / 20) * (6 / 10 ^ 8) + 21 * (qStep / 2) ^ 2)` on the good event).
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.GenerativeWorld (Cells cellsLaw pauseLaw sumLaw pausedPath pausedPath_zero
  pausedPath_monotone pausedPath_rightContinuous measurable_pausedPath hasLaw_pausedPath_sub
  Tame backlog)
open Unisono.Spec.StreamingWorld (backlog_nonneg continuous_tanh)
open Unisono.Solutions.Adaptive

variable {H : Type} {R : ℕ}

private theorem exp_log_mul_ag {c b : ℝ} (hc : 0 < c) :
    c * Real.exp b = Real.exp (Real.log c + b) := by
  rw [Real.exp_add, Real.exp_log hc]

private theorem sum_union_le_nonneg {ι : Type*} [DecidableEq ι] {f : ι → ℝ}
    (hf : ∀ x, 0 ≤ f x) (A B : Finset ι) :
    ∑ x ∈ A ∪ B, f x ≤ ∑ x ∈ A, f x + ∑ x ∈ B, f x := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  linarith [Finset.sum_nonneg fun x (_ : x ∈ A ∩ B) => hf x]

private theorem switchedCoxRaw_twoPhase_monotone
    {sw : Time → ℝ} (hsw0 : sw 0 = 0) (hswm : Monotone sw) {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {w mean₁ mean₂ : ℤ → ℝ} {load : ℤ → Time → ℝ}
    (hw0 : ∀ m, 0 < w m) (hw1 : ∀ m, w m < 1)
    (hm1 : ∀ m, 0 < mean₁ m) (hm2 : ∀ m, 0 < mean₂ m)
    (hcont : ∀ m, Continuous (load m)) (hnn : ∀ m u, 0 ≤ load m u)
    {ρ : ℝ} (hload_le : ∀ m u, load m u ≤ ρ)
    {p₁ p₂ : ℤ → Time → ℝ}
    (hp₁0 : ∀ m, p₁ m 0 = 0) (hp₂0 : ∀ m, p₂ m 0 = 0)
    (hp₁m : ∀ m, Monotone (p₁ m)) (hp₂m : ∀ m, Monotone (p₂ m)) :
    let rate₁ : ℤ → Time → ℝ := fun m u =>
      w m * load m u / (w m * mean₁ m + (1 - w m) * mean₂ m)
    let rate₂ : ℤ → Time → ℝ := fun m u =>
      (1 - w m) * load m u / (w m * mean₁ m + (1 - w m) * mean₂ m)
    Monotone (switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂ p₁ p₂) := by
  intro rate₁ rate₂
  have hμ_pos : ∀ m, 0 < w m * mean₁ m + (1 - w m) * mean₂ m := fun m => by
    have h1 := mul_pos (hw0 m) (hm1 m)
    have h2 := mul_pos (sub_pos.mpr (hw1 m)) (hm2 m)
    linarith
  exact switchedCoxRaw_monotone hsw0 hswm hlam
    (fun m => ((hcont m).const_mul _).div_const _)
    (fun m => ((hcont m).const_mul _).div_const _)
    (fun m u => div_nonneg (mul_nonneg (hw0 m).le (hnn m u)) (hμ_pos m).le)
    (fun m u => div_nonneg (mul_nonneg (sub_nonneg.mpr (hw1 m).le) (hnn m u)) (hμ_pos m).le)
    (M₁ := fun m => w m * ρ / (w m * mean₁ m + (1 - w m) * mean₂ m))
    (M₂ := fun m => (1 - w m) * ρ / (w m * mean₁ m + (1 - w m) * mean₂ m))
    (fun m u => div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hload_le m u) (hw0 m).le) (hμ_pos m).le)
    (fun m u => div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hload_le m u) (sub_nonneg.mpr (hw1 m).le)) (hμ_pos m).le)
    (fun m => (hm1 m).le) (fun m => (hm2 m).le) hp₁0 hp₂0 hp₁m hp₂m

private theorem backlog_switchedCox_eq_zero_of_raw
    {sw : Time → ℝ} {lamSw : ℝ} {rate₁ rate₂ : ℤ → Time → ℝ}
    {mean₁ mean₂ : ℤ → ℝ} {p₁ p₂ : ℤ → Time → ℝ} {t : Time}
    (h0 : backlog (switchedCoxRaw sw lamSw rate₁ rate₂ mean₁ mean₂ p₁ p₂) t = 0) :
    backlog (switchedCox sw lamSw rate₁ rate₂ mean₁ mean₂ p₁ p₂) t = 0 := by
  unfold switchedCox; dsimp only
  split_ifs with h
  · exact h0
  · refine le_antisymm ?_ (backlog_nonneg _ _)
    unfold backlog
    refine csSup_le ⟨0, t, le_rfl, by ring⟩ ?_
    rintro y ⟨u, hu, rfl⟩; linarith

private theorem sum_biUnion_le_nonneg {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {f : ι → ℝ} (hf : ∀ x, 0 ≤ f x) (S : Finset κ) (g : κ → Finset ι) :
    ∑ x ∈ S.biUnion g, f x ≤ ∑ k ∈ S, ∑ x ∈ g k, f x := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_nonneg hf (g a) (s.biUnion g)).trans (add_le_add le_rfl ih)

/-! ## Section 1: Monotone jittered-release ARQ escape (`linkPaused` + `outage`) -/

section JitteredArqEscape

/-- For any tame monotone workload `X`, `s ↦ s + backlog X s` is monotone (FIFO release order). -/
theorem backlog_add_mono {X : Time → ℝ} (ht : Tame X) (hm : Monotone X) :
    Monotone fun s : Time => s + backlog X s := by
  intro a b hab
  unfold backlog
  have hbdd_b : BddAbove {y : ℝ | ∃ u ≤ b, y = X b - X u - (b - u)} := ht.bddAbove hm b
  have hne_a : ({y : ℝ | ∃ u ≤ a, y = X a - X u - (a - u)}).Nonempty := ⟨0, a, le_rfl, by ring⟩
  have hle : sSup {y : ℝ | ∃ u ≤ a, y = X a - X u - (a - u)}
      ≤ (b - a) + sSup {y : ℝ | ∃ u ≤ b, y = X b - X u - (b - u)} := by
    refine csSup_le hne_a ?_
    rintro y ⟨u, hu, rfl⟩
    have hmem : X b - X u - (b - u) ∈ {y : ℝ | ∃ v ≤ b, y = X b - X v - (b - v)} :=
      ⟨u, hu.trans hab, rfl⟩
    have hsup := le_csSup hbdd_b hmem
    have hX : X a ≤ X b := hm hab
    linarith
  linarith

/-- For any tame monotone workload `X` and `a ≤ b`,
`backlog X b ≤ backlog X a + (X b - X a)`. -/
theorem backlog_le_backlog_add_sub {X : Time → ℝ} (ht : Tame X) (hm : Monotone X)
    {a b : Time} (hab : a ≤ b) :
    backlog X b ≤ backlog X a + (X b - X a) := by
  have h := backlog_le_max_sub_add ht hm hab
  have hmax : max (backlog X a - (b - a)) 0 ≤ backlog X a :=
    max_le (by linarith) (backlog_nonneg X a)
  linarith

/-- For any tame monotone workload `X` and `a ≤ b`,
`(b + backlog X b) - (a + backlog X a) ≤ (b - a) + (X b - X a)`. -/
theorem backlog_add_sub_le {X : Time → ℝ} (ht : Tame X) (hm : Monotone X)
    {a b : Time} (hab : a ≤ b) :
    (b + backlog X b) - (a + backlog X a) ≤ (b - a) + (X b - X a) := by
  linarith [backlog_le_backlog_add_sub ht hm hab]

/-- If `backlog X a ≤ 0` and `X b - X a ≤ 0`, then `backlog X t = 0` for all `t ∈ [a, b]`. -/
theorem backlog_eq_zero_on_Icc {X : Time → ℝ} (ht : Tame X) (hm : Monotone X)
    {a b t : Time} (hat : a ≤ t) (htb : t ≤ b)
    (h0 : backlog X a ≤ 0) (hinc : X b - X a ≤ 0) :
    backlog X t = 0 := by
  have hle := backlog_le_max_sub_add ht hm hat
  have hmax : max (backlog X a - (t - a)) 0 = 0 := max_eq_right (by linarith)
  have hXt : X t ≤ X b := hm htb
  linarith [backlog_nonneg X t]

/-- If `Monotone Y` is constant on every `δ`-slot overlapping `(a, b]`, then `Y b ≤ Y a`. -/
private theorem mono_le_of_slots_const {Y : Time → ℝ} (hm : Monotone Y)
    (t₀ : Time) {δ : ℝ} (_hδ : 0 < δ) :
    ∀ (M : ℕ) {a b : Time}, t₀ ≤ a → a ≤ b → b ≤ t₀ + (M : ℝ) * δ →
      (∀ j ∈ Finset.range M,
        a < t₀ + ((j + 1 : ℕ) : ℝ) * δ → t₀ + (j : ℝ) * δ < b →
        Y (t₀ + ((j + 1 : ℕ) : ℝ) * δ) ≤ Y (t₀ + (j : ℝ) * δ)) →
      Y b ≤ Y a := by
  intro M
  induction M with
  | zero =>
    intro a b ha hab hb _
    simp only [Nat.cast_zero, zero_mul, add_zero] at hb
    rw [show b = a by linarith]
  | succ m ih =>
    intro a b ha hab hb hslot
    rcases eq_or_lt_of_le hab with rfl | hab_lt
    · exact le_rfl
    have hb' : b ≤ t₀ + (m : ℝ) * δ + δ := by push_cast at hb; linarith
    by_cases hbm : b ≤ t₀ + (m : ℝ) * δ
    · refine ih ha hab hbm fun j hj h1 h2 =>
        hslot j (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))) h1 h2
    · push Not at hbm
      have hjm : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
      have ha_lt : a < t₀ + ((m + 1 : ℕ) : ℝ) * δ := lt_of_lt_of_le hab_lt hb
      have htop : Y b ≤ Y (t₀ + (m : ℝ) * δ) :=
        (hm hb).trans (hslot m hjm ha_lt hbm)
      by_cases ham : t₀ + (m : ℝ) * δ ≤ a
      · exact htop.trans (hm ham)
      · push Not at ham
        have hlo : Y (t₀ + (m : ℝ) * δ) ≤ Y a :=
          ih ha ham.le le_rfl fun j hj h1 h2 =>
            hslot j (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
              h1 (lt_trans h2 hbm)
        exact htop.trans hlo

/-- Sum of monotone increments over any `Finset ℕ` whose steps lie in `[a, b]` is at most `b - a`.
-/
private theorem sum_mono_diff_le_of_mem_Icc {f : ℕ → ℝ} (hf : Monotone f)
    {a b : ℝ} (hab : a ≤ b) :
    ∀ (U : Finset ℕ), (∀ idx ∈ U, a ≤ f idx ∧ f (idx + 1) ≤ b) →
      ∑ idx ∈ U, (f (idx + 1) - f idx) ≤ b - a := by
  intro U
  induction hcard : U.card using Nat.strong_induction_on generalizing U b with
  | ind n ih =>
    intro hU
    by_cases hne : U.Nonempty
    · let m := U.max' hne
      have hm_mem : m ∈ U := Finset.max'_mem U hne
      let U' := U.erase m
      have hU'_card : U'.card < n := by
        rw [← hcard]; exact Finset.card_erase_lt_of_mem hm_mem
      have ha_fm : a ≤ f m := (hU m hm_mem).1
      have hfm_b : f (m + 1) ≤ b := (hU m hm_mem).2
      have hU'_sub : ∀ idx ∈ U', a ≤ f idx ∧ f (idx + 1) ≤ f m := fun idx hidx => by
        have hmem := Finset.mem_of_mem_erase hidx
        have hne_m : idx ≠ m := Finset.ne_of_mem_erase hidx
        have hle_m : idx ≤ m := Finset.le_max' U idx hmem
        have hlt_m : idx + 1 ≤ m := Nat.lt_of_le_of_ne hle_m hne_m
        exact ⟨(hU idx hmem).1, hf hlt_m⟩
      have hih := ih U'.card hU'_card ha_fm U' rfl hU'_sub
      rw [← Finset.add_sum_erase U (fun idx => f (idx + 1) - f idx) hm_mem]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; linarith

/-- At most one index `idx` of a monotone sequence `f : ℕ → ℝ` can straddle a point `c`
(`f idx < c ∧ c < f (idx + 1)`). -/
private theorem card_filter_straddle_le_one {f : ℕ → ℝ} (hf : Monotone f)
    (T : Finset ℕ) (c : ℝ) :
    (T.filter fun idx => f idx < c ∧ c < f (idx + 1)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro i hi j hj
  rcases (Finset.mem_filter.mp hi).2 with ⟨hi1, hi2⟩
  rcases (Finset.mem_filter.mp hj).2 with ⟨hj1, hj2⟩
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have : f (i + 1) ≤ f j := hf hlt; linarith
  · have : f (j + 1) ≤ f i := hf hgt; linarith

/-- **Deterministic jittered-release ARQ escape dichotomy:**
for tame monotone `L` (`linkPaused`) and `Y` (`outage`), `N` ARQ probes at
`s idx = t₀ + (idx + 1) * h` released at `rel idx = s idx + backlog L (s idx)`, and a fixed grid
of `M` slots of width `δ` covering `[t₀, t₀ + N * h + B_L]`:
if `backlog L t₀ + (L (t₀ + N * h) - L t₀) ≤ B_L`, at least `N - m_drop` probes hit
`0 < backlog Y (rel idx)`, and strictly fewer than `k` fixed `δ`-slots see a jump of `Y`, then
`((N - 1 : ℕ) : ℝ) * h - B_L - ((k - 1 : ℕ) : ℝ) * δ - ((2 * (k - 1) + 2 * m_drop : ℕ) : ℝ) * h`
`≤ backlog Y t₀ + (Y (t₀ + M * δ) - Y t₀)`. -/
theorem backlog_jittered_all_pos_dichotomy {L Y : Time → ℝ}
    (htL : Tame L) (hmL : Monotone L) (htY : Tame Y) (hmY : Monotone Y)
    (t₀ : Time) {h δ B_L : ℝ} (hh : 0 < h) (hδ : 0 < δ) (_hBL0 : 0 ≤ B_L)
    {N M k m_drop : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k)
    (hcover : (N : ℝ) * h + B_L ≤ (M : ℝ) * δ)
    (hBL : backlog L t₀ + (L (t₀ + (N : ℝ) * h) - L t₀) ≤ B_L)
    {S_good : Finset ℕ} (hSsub : S_good ⊆ Finset.range N) (hScard : N - m_drop ≤ S_good.card)
    (hpos : ∀ idx ∈ S_good,
      0 < backlog Y ((t₀ + ((idx + 1 : ℕ) : ℝ) * h)
        + backlog L (t₀ + ((idx + 1 : ℕ) : ℝ) * h)))
    (hJ : ((Finset.range M).filter fun j =>
      0 < Y (t₀ + ((j + 1 : ℕ) : ℝ) * δ) - Y (t₀ + (j : ℝ) * δ)).card < k) :
    ((N - 1 : ℕ) : ℝ) * h - B_L - ((k - 1 : ℕ) : ℝ) * δ
        - ((2 * (k - 1) + 2 * m_drop : ℕ) : ℝ) * h
      ≤ backlog Y t₀ + (Y (t₀ + (M : ℝ) * δ) - Y t₀) := by
  classical
  let s : ℕ → Time := fun idx => t₀ + ((idx + 1 : ℕ) : ℝ) * h
  let rel : ℕ → Time := fun idx => s idx + backlog L (s idx)
  have hs_mono : Monotone s := fun a b hab => by
    dsimp only [s]
    have hle : ((a + 1 : ℕ) : ℝ) ≤ ((b + 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.add_le_add_right hab 1)
    nlinarith
  have hrel_mono : Monotone rel := (backlog_add_mono htL hmL).comp hs_mono
  have hrel_bounds : ∀ idx < N, t₀ ≤ rel idx ∧ rel idx ≤ t₀ + (M : ℝ) * δ := fun idx hidx => by
    have h1 : t₀ ≤ s idx := by
      dsimp only [s]
      have hpos_term : 0 ≤ ((idx + 1 : ℕ) : ℝ) * h := by positivity
      linarith
    have h2 : s idx ≤ t₀ + (N : ℝ) * h := by
      dsimp only [s]
      have : ((idx + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hidx)
      nlinarith
    have hbl : backlog L (s idx) ≤ B_L := by
      have := backlog_le_backlog_add_sub htL hmL h1
      have hLm := hmL h2
      linarith
    exact ⟨by dsimp only [rel]; linarith [backlog_nonneg L (s idx)],
      by dsimp only [rel]; linarith⟩
  let Rng := Finset.range (N - 1)
  let J := (Finset.range M).filter fun j =>
    0 < Y (t₀ + ((j + 1 : ℕ) : ℝ) * δ) - Y (t₀ + (j : ℝ) * δ)
  have hJcard : J.card ≤ k - 1 := by
    have hJ' : J.card < k := hJ
    omega
  let G := Rng.filter fun idx => idx ∈ S_good ∧ idx + 1 ∈ S_good ∧ Y (rel (idx + 1)) ≤ Y (rel idx)
  let B_drop := Rng.filter fun idx => idx ∉ S_good ∨ idx + 1 ∉ S_good
  let Hit : ℕ → Finset ℕ := fun j =>
    Rng.filter fun idx =>
      rel idx < t₀ + ((j + 1 : ℕ) : ℝ) * δ ∧ t₀ + (j : ℝ) * δ < rel (idx + 1)
  let IntHit : ℕ → Finset ℕ := fun j =>
    (Hit j).filter fun idx =>
      t₀ + (j : ℝ) * δ ≤ rel idx ∧ rel (idx + 1) ≤ t₀ + ((j + 1 : ℕ) : ℝ) * δ
  let BdyHit : ℕ → Finset ℕ := fun j => (Hit j) \ IntHit j
  let BdyAll : Finset ℕ := B_drop ∪ J.biUnion BdyHit
  let IntAll : Finset ℕ := J.biUnion IntHit
  -- Step 1: Every `idx ∈ Rng` belongs to `G ∪ BdyAll ∪ IntAll`.
  have hcover_rng : Rng ⊆ G ∪ (BdyAll ∪ IntAll) := by
    intro idx hidx
    by_cases hdrop : idx ∉ S_good ∨ idx + 1 ∉ S_good
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hidx, hdrop⟩)))
    · push Not at hdrop
      by_cases hYle : Y (rel (idx + 1)) ≤ Y (rel idx)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hidx, hdrop.1, hdrop.2, hYle⟩)
      · push Not at hYle
        have hidx_lt : idx < N := by
          have := Finset.mem_range.mp hidx; omega
        have hidx1_lt : idx + 1 < N := by
          have := Finset.mem_range.mp hidx; omega
        have hex : ∃ j ∈ J, idx ∈ Hit j := by
          by_contra hno
          push Not at hno
          have hle := mono_le_of_slots_const hmY t₀ hδ M
            (hrel_bounds idx hidx_lt).1 (hrel_mono (Nat.le_succ idx))
            (hrel_bounds (idx + 1) hidx1_lt).2 fun j hj h1 h2 => by
              by_contra hgt; push Not at hgt
              have hjJ : j ∈ J := Finset.mem_filter.mpr ⟨hj, sub_pos.mpr hgt⟩
              exact hno j hjJ (Finset.mem_filter.mpr ⟨hidx, h1, h2⟩)
          linarith
        rcases hex with ⟨j, hjJ, hHit⟩
        by_cases hint : idx ∈ IntHit j
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨j, hjJ, hint⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨j, hjJ, Finset.mem_sdiff.mpr ⟨hHit, hint⟩⟩)))
  -- Step 2: Telescoping bound on `∑ idx ∈ G, (rel (idx + 1) - rel idx)`.
  have hG_sum : ∑ idx ∈ G, (rel (idx + 1) - rel idx)
      ≤ backlog Y t₀ + (Y (t₀ + (M : ℝ) * δ) - Y t₀) := by
    have hterm_le : ∀ idx ∈ Rng,
        (if idx ∈ G then rel (idx + 1) - rel idx else 0)
          ≤ backlog Y (rel idx) - backlog Y (rel (idx + 1))
            + (Y (rel (idx + 1)) - Y (rel idx)) := fun idx _ => by
      have hstep := backlog_le_max_sub_add htY hmY (hrel_mono (Nat.le_succ idx))
      by_cases hg : idx ∈ G
      · simp only [hg, ↓reduceIte]
        rcases (Finset.mem_filter.mp hg).2 with ⟨_, hg1, hYle⟩
        have hpos1 : 0 < backlog Y (rel (idx + 1)) := hpos (idx + 1) hg1
        have hYeq : Y (rel (idx + 1)) - Y (rel idx) = 0 :=
          le_antisymm (sub_nonpos.mpr hYle) (sub_nonneg.mpr (hmY (hrel_mono (Nat.le_succ idx))))
        rw [hYeq, add_zero] at hstep ⊢
        have hpos_sub : 0 < backlog Y (rel idx) - (rel (idx + 1) - rel idx) := by
          by_contra hle; push Not at hle
          rw [max_eq_right hle] at hstep; linarith
        rw [max_eq_left hpos_sub.le] at hstep; linarith
      · simp only [hg, ↓reduceIte]
        have hmax : max (backlog Y (rel idx) - (rel (idx + 1) - rel idx)) 0 ≤ backlog Y (rel idx) :=
          max_le (by linarith [hrel_mono (Nat.le_succ idx)]) (backlog_nonneg Y (rel idx))
        linarith
    have htel : ∑ idx ∈ Rng,
          (backlog Y (rel idx) - backlog Y (rel (idx + 1))
            + (Y (rel (idx + 1)) - Y (rel idx)))
        = backlog Y (rel 0) - backlog Y (rel (N - 1))
          + (Y (rel (N - 1)) - Y (rel 0)) := by
      have h1 : ∀ n : ℕ,
          ∑ idx ∈ Finset.range n,
            (backlog Y (rel idx) - backlog Y (rel (idx + 1))
              + (Y (rel (idx + 1)) - Y (rel idx)))
          = backlog Y (rel 0) - backlog Y (rel n) + (Y (rel n) - Y (rel 0)) := by
        intro n; induction n with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih]; ring
      exact h1 (N - 1)
    have hGsub : G ⊆ Rng := Finset.filter_subset _ _
    have hsum_G : ∑ idx ∈ G, (rel (idx + 1) - rel idx)
        = ∑ idx ∈ Rng, if idx ∈ G then rel (idx + 1) - rel idx else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hGsub]
    have h0_lt : 0 < N := hN
    have hN1_lt : N - 1 < N := by omega
    have hbl0 := backlog_le_backlog_add_sub htY hmY (hrel_bounds 0 h0_lt).1
    have hYN1 := hmY (hrel_bounds (N - 1) hN1_lt).2
    have hblN1 := backlog_nonneg Y (rel (N - 1))
    calc ∑ idx ∈ G, (rel (idx + 1) - rel idx)
        = ∑ idx ∈ Rng, if idx ∈ G then rel (idx + 1) - rel idx else 0 := hsum_G
      _ ≤ ∑ idx ∈ Rng, (backlog Y (rel idx) - backlog Y (rel (idx + 1))
            + (Y (rel (idx + 1)) - Y (rel idx))) := Finset.sum_le_sum hterm_le
      _ = backlog Y (rel 0) - backlog Y (rel (N - 1))
            + (Y (rel (N - 1)) - Y (rel 0)) := htel
      _ ≤ backlog Y t₀ + (Y (t₀ + (M : ℝ) * δ) - Y t₀) := by linarith
  -- Step 3: Bound `∑ idx ∈ IntAll, (rel (idx + 1) - rel idx) ≤ (k - 1) * δ`.
  have hInt_sum : ∑ idx ∈ IntAll, (rel (idx + 1) - rel idx) ≤ ((k - 1 : ℕ) : ℝ) * δ := by
    have hnn : ∀ idx, 0 ≤ rel (idx + 1) - rel idx := fun idx =>
      sub_nonneg.mpr (hrel_mono (Nat.le_succ idx))
    calc ∑ idx ∈ IntAll, (rel (idx + 1) - rel idx)
        ≤ ∑ j ∈ J, ∑ idx ∈ IntHit j, (rel (idx + 1) - rel idx) :=
          sum_biUnion_le_nonneg hnn J IntHit
      _ ≤ ∑ _j ∈ J, δ := Finset.sum_le_sum fun j _ => by
          have hlen : (t₀ + ((j + 1 : ℕ) : ℝ) * δ) - (t₀ + (j : ℝ) * δ) = δ := by push_cast; ring
          rw [← hlen]
          exact sum_mono_diff_le_of_mem_Icc hrel_mono (by push_cast; linarith) (IntHit j)
            fun idx hidx => (Finset.mem_filter.mp hidx).2
      _ = (J.card : ℝ) * δ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((k - 1 : ℕ) : ℝ) * δ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hJcard) hδ.le
  -- Step 4: Bound `BdyAll.card ≤ 2 * (k - 1) + 2 * m_drop` and its sum.
  have hBdrop_card : B_drop.card ≤ 2 * m_drop := by
    let Miss := (Finset.range N) \ S_good
    have hMiss_card : Miss.card ≤ m_drop := by
      have hsd : Miss.card = (Finset.range N).card - S_good.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSsub]
      rw [Finset.card_range] at hsd; omega
    have hsub : B_drop ⊆ Miss ∪ Miss.image (fun u => u - 1) := by
      intro idx hidx
      rcases Finset.mem_filter.mp hidx with ⟨hr, hnot | hnot1⟩
      · have hlt : idx < N := by have := Finset.mem_range.mp hr; omega
        exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hlt, hnot⟩)
      · have hlt1 : idx + 1 < N := by have := Finset.mem_range.mp hr; omega
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨idx + 1, ?_, by omega⟩)
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hlt1, hnot1⟩
    calc B_drop.card ≤ (Miss ∪ Miss.image (fun u => u - 1)).card := Finset.card_le_card hsub
      _ ≤ Miss.card + (Miss.image (fun u => u - 1)).card := Finset.card_union_le _ _
      _ ≤ Miss.card + Miss.card := add_le_add le_rfl Finset.card_image_le
      _ ≤ 2 * m_drop := by omega
  have hBdyHit_card : ∀ j ∈ J, (BdyHit j).card ≤ 2 := fun j _ => by
    let C₁ := Rng.filter fun idx => rel idx < t₀ + (j : ℝ) * δ ∧ t₀ + (j : ℝ) * δ < rel (idx + 1)
    let C₂ := Rng.filter fun idx =>
      rel idx < t₀ + ((j + 1 : ℕ) : ℝ) * δ ∧ t₀ + ((j + 1 : ℕ) : ℝ) * δ < rel (idx + 1)
    have hsub : BdyHit j ⊆ C₁ ∪ C₂ := by
      intro idx hidx
      rcases Finset.mem_sdiff.mp hidx with ⟨hH, hnotI⟩
      rcases Finset.mem_filter.mp hH with ⟨hr, h1, h2⟩
      have hbad : ¬ (t₀ + (j : ℝ) * δ ≤ rel idx ∧ rel (idx + 1) ≤ t₀ + ((j + 1 : ℕ) : ℝ) * δ) :=
        fun hok => hnotI (Finset.mem_filter.mpr ⟨hH, hok⟩)
      rw [not_and_or, not_le, not_le] at hbad
      rcases hbad with hlt1 | hgt2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr, hlt1, h2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr, h1, hgt2⟩)
    calc (BdyHit j).card ≤ (C₁ ∪ C₂).card := Finset.card_le_card hsub
      _ ≤ C₁.card + C₂.card := Finset.card_union_le _ _
      _ ≤ 1 + 1 := add_le_add (card_filter_straddle_le_one hrel_mono Rng _)
          (card_filter_straddle_le_one hrel_mono Rng _)
      _ = 2 := rfl
  have hBdyAll_card : BdyAll.card ≤ 2 * (k - 1) + 2 * m_drop := by
    have hbi : (J.biUnion BdyHit).card ≤ 2 * (k - 1) := by
      calc (J.biUnion BdyHit).card
          ≤ ∑ j ∈ J, (BdyHit j).card := Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ J, 2 := Finset.sum_le_sum hBdyHit_card
        _ = J.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 2 * (k - 1) := by omega
    calc BdyAll.card ≤ B_drop.card + (J.biUnion BdyHit).card := Finset.card_union_le _ _
      _ ≤ 2 * (k - 1) + 2 * m_drop := by omega
  have hBdyAll_sub : BdyAll ⊆ Rng := by
    refine Finset.union_subset (Finset.filter_subset _ _) ?_
    refine Finset.biUnion_subset.mpr fun j _ =>
      Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  have hBdy_sum : ∑ idx ∈ BdyAll, (rel (idx + 1) - rel idx)
      ≤ ((2 * (k - 1) + 2 * m_drop : ℕ) : ℝ) * h + (L (s (N - 1)) - L (s 0)) := by
    have hpt : ∀ idx ∈ BdyAll, rel (idx + 1) - rel idx ≤ h + (L (s (idx + 1)) - L (s idx)) := by
      intro idx _
      have hsdiff : s (idx + 1) - s idx = h := by dsimp only [s]; push_cast; ring
      have := backlog_add_sub_le htL hmL (hs_mono (Nat.le_succ idx))
      dsimp only [rel]; linarith
    have hLsum : ∑ idx ∈ BdyAll, (L (s (idx + 1)) - L (s idx)) ≤ L (s (N - 1)) - L (s 0) :=
      sum_mono_diff_le_of_mem_Icc (hmL.comp hs_mono) (hmL (hs_mono (Nat.zero_le _))) BdyAll
        fun idx hidx => by
          have hlt : idx < N - 1 := Finset.mem_range.mp (hBdyAll_sub hidx)
          exact ⟨hmL (hs_mono (Nat.zero_le _)), hmL (hs_mono (by omega))⟩
    calc ∑ idx ∈ BdyAll, (rel (idx + 1) - rel idx)
        ≤ ∑ idx ∈ BdyAll, (h + (L (s (idx + 1)) - L (s idx))) := Finset.sum_le_sum hpt
      _ = (BdyAll.card : ℝ) * h + ∑ idx ∈ BdyAll, (L (s (idx + 1)) - L (s idx)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * (k - 1) + 2 * m_drop : ℕ) : ℝ) * h + (L (s (N - 1)) - L (s 0)) :=
          add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hBdyAll_card) hh.le) hLsum
  -- Step 5: Combine `rel (N - 1) - rel 0 = ∑ idx ∈ Rng, (rel (idx + 1) - rel idx)`.
  have hrel_tel : rel (N - 1) - rel 0 = ∑ idx ∈ Rng, (rel (idx + 1) - rel idx) := by
    have h1 : ∀ n : ℕ, ∑ idx ∈ Finset.range n, (rel (idx + 1) - rel idx) = rel n - rel 0 := by
      intro n; induction n with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; ring
    exact (h1 (N - 1)).symm
  have hnn : ∀ idx, 0 ≤ rel (idx + 1) - rel idx := fun idx =>
    sub_nonneg.mpr (hrel_mono (Nat.le_succ idx))
  have htot : rel (N - 1) - rel 0
      ≤ ∑ idx ∈ G, (rel (idx + 1) - rel idx)
        + ∑ idx ∈ BdyAll, (rel (idx + 1) - rel idx)
        + ∑ idx ∈ IntAll, (rel (idx + 1) - rel idx) := by
    rw [hrel_tel]
    calc ∑ idx ∈ Rng, (rel (idx + 1) - rel idx)
        ≤ ∑ idx ∈ G ∪ (BdyAll ∪ IntAll), (rel (idx + 1) - rel idx) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover_rng fun idx _ _ => hnn idx
      _ ≤ ∑ idx ∈ G, (rel (idx + 1) - rel idx)
            + ∑ idx ∈ BdyAll ∪ IntAll, (rel (idx + 1) - rel idx) :=
          sum_union_le_nonneg hnn G (BdyAll ∪ IntAll)
      _ ≤ ∑ idx ∈ G, (rel (idx + 1) - rel idx)
            + (∑ idx ∈ BdyAll, (rel (idx + 1) - rel idx)
              + ∑ idx ∈ IntAll, (rel (idx + 1) - rel idx)) :=
          add_le_add le_rfl (sum_union_le_nonneg hnn BdyAll IntAll)
      _ = _ := by ring
  have hs_N1 : s (N - 1) = t₀ + (N : ℝ) * h := by
    dsimp only [s]
    have hcast : ((N - 1 + 1 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast (show N - 1 + 1 = N by omega)
    rw [hcast]
  have hs_diff : s (N - 1) - s 0 = ((N - 1 : ℕ) : ℝ) * h := by
    rw [hs_N1]; dsimp only [s]
    have hNcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
      exact_mod_cast (show N - 1 + 1 = N by omega)
    have h01 : ((0 + 1 : ℕ) : ℝ) = 1 := by norm_num
    rw [h01]; nlinarith
  have hBL_s0 : backlog L (s 0) + (L (s (N - 1)) - L (s 0)) ≤ B_L := by
    have h1 : backlog L (s 0) ≤ backlog L t₀ + (L (s 0) - L t₀) :=
      backlog_le_backlog_add_sub htL hmL (by dsimp only [s]; norm_num; linarith)
    rw [hs_N1]; linarith
  have hrel_lb : ((N - 1 : ℕ) : ℝ) * h - backlog L (s 0) ≤ rel (N - 1) - rel 0 := by
    dsimp only [rel]; linarith [backlog_nonneg L (s (N - 1)), hs_diff]
  linarith

/-- Generic two-phase Cox 4-band backlog-plus-increment tail bound (with `W ≥ 0`, `scale ≥ 1`). -/
theorem condMeasure_twoPhase_backlog_add_inc_gt_le
    {swCells : DynHyperSpace H R → Cells}
    (hsw_law : MeasurePreserving swCells dynHyperMeasure (cellsLaw 1 (Measure.dirac 1)))
    {swPath : DynHyperSpace H R → Time → ℝ}
    (hsw_eq : ∀ θ_d, swPath θ_d = pausedPath (swCells θ_d))
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {w mean₁ mean₂ : DynHyperSpace H R → ℤ → ℝ}
    {load : DynHyperSpace H R → ℤ → Time → ℝ}
    (hw0 : ∀ θ_d m, 0 < w θ_d m) (hw1 : ∀ θ_d m, w θ_d m < 1)
    (hm1_pos : ∀ θ_d m, 0 < mean₁ θ_d m) (hm2_pos : ∀ θ_d m, 0 < mean₂ θ_d m)
    (hload_cont : ∀ θ_d m, Continuous (load θ_d m))
    (hload_nn : ∀ θ_d m u, 0 ≤ load θ_d m u)
    (hw_m : ∀ m, Measurable fun θ_d => w θ_d m)
    (hm1_m : ∀ m, Measurable fun θ_d => mean₁ θ_d m)
    (hm2_m : ∀ m, Measurable fun θ_d => mean₂ θ_d m)
    (hload_m : ∀ m, Measurable fun p : DynHyperSpace H R × Time => load p.1 m p.2)
    {cell₁ cell₂ : DynSpace H R → ℤ → Cells}
    (hcell₁_m : ∀ m, Measurable fun ω => cell₁ ω m)
    (hcell₂_m : ∀ m, Measurable fun ω => cell₂ ω m)
    (hind : iIndepFun (fun (k : Fin 2 × ℤ) ω => if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2)
      dynMeasure)
    (hlaw₁ : ∀ m, MeasurePreserving (fun ω => cell₁ ω m) dynMeasure (cellsLaw 1 unitExp))
    (hlaw₂ : ∀ m, MeasurePreserving (fun ω => cell₂ ω m) dynMeasure (cellsLaw 1 unitExp))
    {ρ_unif M_bar c_ld σ_ld c_m σ_m : ℝ}
    (hρ0 : 0 < ρ_unif) (hρ4 : ρ_unif ≤ 1 / 4) (hMbar : 0 < M_bar)
    (hload_unif : ∀ θ_d m u, load θ_d m u ≤ ρ_unif)
    (hcld : 0 < c_ld) (hσld : 0 < σ_ld) (hcm : 0 < c_m) (hσm : 0 < σ_m)
    {Z_ld Z_m1 Z_m2 : DynHyperSpace H R → ℤ → ℝ}
    (hload_bound : ∀ θ_d m u, load θ_d m u ≤ c_ld * Real.exp (σ_ld * Z_ld θ_d m))
    (hmean_bound : ∀ θ_d m,
      mean₁ θ_d m ≤ c_m * Real.exp (σ_m * Z_m1 θ_d m)
      ∧ mean₂ θ_d m ≤ c_m * Real.exp (σ_m * Z_m2 θ_d m))
    (P_m : DynHyperCoord H R → Prop) [DecidablePred P_m]
    (hsw_no_m : ∀ u v u',
      swPath ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v))
        = swPath ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u', v)))
    (hmean_only_m : ∀ m u v v',
      (mean₁ ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v)) m
        + mean₂ ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v)) m)
      = (mean₁ ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v')) m
        + mean₂ ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v')) m))
    (hZm1_only_m : ∀ m u v v',
      Z_m1 ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v)) m
        = Z_m1 ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v')) m)
    (hZm2_only_m : ∀ m u v v',
      Z_m2 ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v)) m
        = Z_m2 ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v')) m)
    (hmean_int : ∀ m,
      ∫⁻ θ_d, ENNReal.ofReal (mean₁ θ_d m + mean₂ θ_d m) ∂dynHyperMeasure
        ≤ ENNReal.ofReal M_bar)
    (hZm1_law : ∀ m, MeasurePreserving (fun θ_d => Z_m1 θ_d m) dynHyperMeasure (gaussianReal 0 1))
    (hZm2_law : ∀ m, MeasurePreserving (fun θ_d => Z_m2 θ_d m) dynHyperMeasure (gaussianReal 0 1))
    (P_ld : DynHyperCoord H R → Prop) [DecidablePred P_ld]
    (hsw_no_ld : ∀ u v u',
      swPath ((splitPiEquiv P_ld (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v))
        = swPath ((splitPiEquiv P_ld (fun c : DynHyperCoord H R => c.1.Val)).symm (u', v)))
    (hZm1_no_ld : ∀ m u v u',
      Z_m1 ((splitPiEquiv P_ld (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v)) m
        = Z_m1 ((splitPiEquiv P_ld (fun c : DynHyperCoord H R => c.1.Val)).symm (u', v)) m)
    (hZm2_no_ld : ∀ m u v u',
      Z_m2 ((splitPiEquiv P_ld (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v)) m
        = Z_m2 ((splitPiEquiv P_ld (fun c : DynHyperCoord H R => c.1.Val)).symm (u', v)) m)
    (hld_only_ld : ∀ m u v v',
      Z_ld ((splitPiEquiv P_ld (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v)) m
        = Z_ld ((splitPiEquiv P_ld (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v')) m)
    (hld_law : ∀ m, MeasurePreserving (fun θ_d => Z_ld θ_d m) dynHyperMeasure (gaussianReal 0 1))
    {t₀ W T₁ A scale z_ld z₁ z₂ z₃ z₄ : ℝ}
    (hW : 0 ≤ W) (hT₁ : 0 < T₁) (hscale : 1 ≤ scale)
    (hzld : 0 ≤ z_ld) (hz1 : 0 ≤ z₁) (hz12 : z₁ ≤ z₂) (hz23 : z₂ ≤ z₃) (hz34 : z₃ ≤ z₄)
    (hρ64 : scale * (c_ld * Real.exp (σ_ld * z_ld)) ≤ 1 / 64)
    (haM4 : 2 * (c_m * Real.exp (σ_m * z₄)) ≤ A - W / scale) :
    let rate₁ : DynHyperSpace H R → ℤ → Time → ℝ := fun θ_d m u =>
      w θ_d m * load θ_d m u / (w θ_d m * mean₁ θ_d m + (1 - w θ_d m) * mean₂ θ_d m)
    let rate₂ : DynHyperSpace H R → ℤ → Time → ℝ := fun θ_d m u =>
      (1 - w θ_d m) * load θ_d m u / (w θ_d m * mean₁ θ_d m + (1 - w θ_d m) * mean₂ θ_d m)
    let raw : DynHyperSpace H R → DynSpace H R → Time → ℝ := fun θ_d ω =>
      switchedCoxRaw (swPath θ_d) lamSw (rate₁ θ_d) (rate₂ θ_d)
        (mean₁ θ_d) (mean₂ θ_d) (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
    let M₁_b := c_m * Real.exp (σ_m * z₁)
    let M₂_b := c_m * Real.exp (σ_m * z₂)
    let M₃_b := c_m * Real.exp (σ_m * z₃)
    let M₄_b := c_m * Real.exp (σ_m * z₄)
    let a' := A - W / scale
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        Tame (raw q.1 q.2) ∧ A < backlog (raw q.1 q.2) t₀
          + (raw q.1 q.2 (t₀ + W) - raw q.1 q.2 t₀)}
      ≤ ENNReal.ofReal (
          32 * ρ_unif * M_bar / T₁
          + lamSw * (T₁ + W + scale * M₄_b)
          + Real.exp (-(z_ld ^ 2 / 2))
          + 2 * Real.exp (-(z₄ ^ 2 / 2))
          + (scale * c_ld * Real.exp (σ_ld ^ 2 / 2)) * 75 * (
              Real.exp (-(7 / 8 : ℝ) * a' / M₁_b)
              + 2 * Real.exp (-(z₁ ^ 2 / 2)) * Real.exp (-(7 / 8 : ℝ) * a' / M₂_b)
              + 2 * Real.exp (-(z₂ ^ 2 / 2)) * Real.exp (-(7 / 8 : ℝ) * a' / M₃_b)
              + 2 * Real.exp (-(z₃ ^ 2 / 2)) * Real.exp (-(7 / 8 : ℝ) * a' / M₄_b))) := by
  intro rate₁ rate₂ raw M₁_b M₂_b M₃_b M₄_b a'
  have hμ_pos : ∀ θ_d m, 0 < w θ_d m * mean₁ θ_d m + (1 - w θ_d m) * mean₂ θ_d m := fun θ_d m =>
    add_pos (mul_pos (hw0 θ_d m) (hm1_pos θ_d m))
      (mul_pos (sub_pos.mpr (hw1 θ_d m)) (hm2_pos θ_d m))
  have hsw_m : ∀ u, Measurable fun θ_d => swPath θ_d u := fun u => by
    simp_rw [hsw_eq]; exact (measurable_pausedPath u).comp hsw_law.measurable
  have hsw_rc : ∀ θ_d u, ContinuousWithinAt (swPath θ_d) (Set.Ici u) u := fun θ_d u => by
    rw [hsw_eq]; exact pausedPath_rightContinuous _ u
  have hr1_m : ∀ m, Measurable fun p : DynHyperSpace H R × Time => rate₁ p.1 m p.2 := fun m =>
    (((hw_m m).comp measurable_fst).mul (hload_m m)).div
      ((((hw_m m).comp measurable_fst).mul ((hm1_m m).comp measurable_fst)).add
        ((measurable_const.sub ((hw_m m).comp measurable_fst)).mul
          ((hm2_m m).comp measurable_fst)))
  have hr2_m : ∀ m, Measurable fun p : DynHyperSpace H R × Time => rate₂ p.1 m p.2 := fun m =>
    ((measurable_const.sub ((hw_m m).comp measurable_fst)).mul (hload_m m)).div
      ((((hw_m m).comp measurable_fst).mul ((hm1_m m).comp measurable_fst)).add
        ((measurable_const.sub ((hw_m m).comp measurable_fst)).mul
          ((hm2_m m).comp measurable_fst)))
  have hraw_m : ∀ u : Time, Measurable fun q : DynHyperSpace H R × DynSpace H R => raw q.1 q.2 u :=
    fun u => measurable_switchedCoxRaw_all hsw_m hsw_rc measurable_const hr1_m hr2_m hm1_m hm2_m
      hcell₁_m hcell₂_m u
  exact condMeasure_cox_backlog_add_inc_gt_4band_le hsw_law hsw_eq hlam
    (fun θ_d m => ((hload_cont θ_d m).const_mul _).div_const _)
    (fun θ_d m => ((hload_cont θ_d m).const_mul _).div_const _)
    (fun θ_d m u => div_nonneg (mul_nonneg (hw0 θ_d m).le (hload_nn θ_d m u)) (hμ_pos θ_d m).le)
    (fun θ_d m u => div_nonneg (mul_nonneg (sub_nonneg.mpr (hw1 θ_d m).le) (hload_nn θ_d m u))
      (hμ_pos θ_d m).le)
    (fun θ_d m u => div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hload_unif θ_d m u) (hw0 θ_d m).le) (hμ_pos θ_d m).le)
    (fun θ_d m u => div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hload_unif θ_d m u) (sub_nonneg.mpr (hw1 θ_d m).le))
      (hμ_pos θ_d m).le)
    (fun θ_d m => (hm1_pos θ_d m).le) (fun θ_d m => (hm2_pos θ_d m).le)
    hind (fun m => ⟨(hlaw₁ m).measurable.aemeasurable, (hlaw₁ m).map_eq⟩)
    (fun m => ⟨(hlaw₂ m).measurable.aemeasurable, (hlaw₂ m).map_eq⟩) hρ0.le hρ4 hMbar.le
    (fun θ_d m u => by
      rw [twoPhase_load_identity (hw0 θ_d m) (hw1 θ_d m) (hm1_pos θ_d m) (hm2_pos θ_d m)]
      exact hload_unif θ_d m u)
    hcld hσld.le hcm hσm
    (fun θ_d m u => by
      rw [twoPhase_load_identity (hw0 θ_d m) (hw1 θ_d m) (hm1_pos θ_d m) (hm2_pos θ_d m)]
      exact hload_bound θ_d m u)
    hmean_bound P_m hsw_no_m hmean_only_m hZm1_only_m hZm2_only_m
    (fun m => ((hm1_m m).add (hm2_m m)).ennreal_ofReal) hmean_int hZm1_law hZm2_law
    P_ld hsw_no_ld hZm1_no_ld hZm2_no_ld hld_only_ld hld_law
    (fun s u => (hraw_m u).sub (hraw_m s))
    (t₀ := t₀) (W := W) (T₁ := T₁) (A := A) (scale := scale)
    hW hT₁ hscale hzld hz1 hz12 hz23 hz34 (by rwa [mul_assoc])
    (by have := mul_pos hcm (Real.exp_pos (σ_m * z₄)); linarith)

/-- Closed-form 4-band backlog-plus-increment upper bound for `linkPaused`. -/
def linkPausedAddIncUB (wn_hi lam_hi T₁ W A scale z_ld z₁ z₂ z₃ z₄ : ℝ) : ℝ :=
  let c_ld := (1 / 4 : ℝ) * Real.exp (-5 + (7 / 5 : ℝ) * wn_hi)
  let c_m := (1 / 20 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi)
  let M_bar := (3 / 50 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi + 2 / 25)
  let M₁_b := c_m * Real.exp ((2 / 5 : ℝ) * z₁)
  let M₂_b := c_m * Real.exp ((2 / 5 : ℝ) * z₂)
  let M₃_b := c_m * Real.exp ((2 / 5 : ℝ) * z₃)
  let M₄_b := c_m * Real.exp ((2 / 5 : ℝ) * z₄)
  let a' := A - W / scale
  32 * (1 / 4 : ℝ) * M_bar / T₁
    + lam_hi * (T₁ + W + scale * M₄_b)
    + Real.exp (-(z_ld ^ 2 / 2))
    + 2 * Real.exp (-(z₄ ^ 2 / 2))
    + (scale * c_ld * Real.exp ((2 / 5 : ℝ) ^ 2 / 2)) * 75 * (
        Real.exp (-(7 / 8 : ℝ) * a' / M₁_b)
        + 2 * Real.exp (-(z₁ ^ 2 / 2)) * Real.exp (-(7 / 8 : ℝ) * a' / M₂_b)
        + 2 * Real.exp (-(z₂ ^ 2 / 2)) * Real.exp (-(7 / 8 : ℝ) * a' / M₃_b)
        + 2 * Real.exp (-(z₃ ^ 2 / 2)) * Real.exp (-(7 / 8 : ℝ) * a' / M₄_b))

private theorem measurable_linkBlockLoad_ag [DecidableEq H] (θ_s : StaticHyperSpace H R)
    (i j : H) (m : ℤ) (k : Fin 2) :
    Measurable fun p : DynHyperSpace H R × Time =>
      PathSample.linkBlockLoad (sliceHyper θ_s p.1) i j m p.2 k := by
  have hgp : ∀ idx : Fin 7,
      Measurable fun p : DynHyperSpace H R × Time =>
        PathSample.linkGP (sliceHyper θ_s p.1) i j idx p.2 := fun idx => by
    have hcomp : (fun p : DynHyperSpace H R × Time =>
          PathSample.linkGP (sliceHyper θ_s p.1) i j idx p.2)
        = (fun q : (ℝ≥0 → ℝ) × Time => stationaryPath 1 1 q.1 q.2)
          ∘ fun p : DynHyperSpace H R × Time =>
            (p.1 ⟨.linkModGP i j idx, rfl⟩,
              p.2 / PathSample.logNorm (Real.log 120) (3 / 5) (θ_s ⟨.linkModTimeG i j idx, rfl⟩)) :=
      rfl
    rw [hcomp]
    exact (measurable_stationaryPath_uncurry 1 1).comp
      (((mp_dynHyper_coord ⟨.linkModGP i j idx, rfl⟩).measurable.comp measurable_fst).prodMk
        (measurable_snd.div_const _))
  have ha : ∀ l : Fin 2, Measurable fun p : DynHyperSpace H R × Time =>
      if l = 0 then
        (-6 + (7 / 5) * staticXiPairNet θ_s i j
          + (2 / 5) * p.1 ⟨.linkRegimeParam i j 0 m, rfl⟩)
          + sigmoid ((1 / 2) * p.1 ⟨.linkRegimeParam i j 1 m, rfl⟩)
            * Real.tanh (PathSample.linkGP (sliceHyper θ_s p.1) i j 0 p.2)
      else
        (-7 + 2 * staticXiPairNet θ_s i j
          + (2 / 5) * p.1 ⟨.linkRegimeParam i j 2 m, rfl⟩)
          + sigmoid ((1 / 2) * p.1 ⟨.linkRegimeParam i j 3 m, rfl⟩)
            * Real.tanh (PathSample.linkGP (sliceHyper θ_s p.1) i j 1 p.2) := fun l => by
    fin_cases l
    · exact ((measurable_const.add (measurable_const.mul
        ((mp_dynHyper_coord ⟨.linkRegimeParam i j 0 m, rfl⟩).measurable.comp measurable_fst))).add
        ((measurable_sigmoid.comp (measurable_const.mul
          ((mp_dynHyper_coord ⟨.linkRegimeParam i j 1 m, rfl⟩).measurable.comp
            measurable_fst))).mul (continuous_tanh.measurable.comp (hgp 0))))
    · exact ((measurable_const.add (measurable_const.mul
        ((mp_dynHyper_coord ⟨.linkRegimeParam i j 2 m, rfl⟩).measurable.comp measurable_fst))).add
        ((measurable_sigmoid.comp (measurable_const.mul
          ((mp_dynHyper_coord ⟨.linkRegimeParam i j 3 m, rfl⟩).measurable.comp
            measurable_fst))).mul (continuous_tanh.measurable.comp (hgp 1))))
  have heq : (fun p : DynHyperSpace H R × Time =>
        PathSample.linkBlockLoad (sliceHyper θ_s p.1) i j m p.2 k)
      = fun p => (1 / 4 : ℝ) * (Real.exp (
          if k = 0 then
            (-6 + (7 / 5) * staticXiPairNet θ_s i j
              + (2 / 5) * p.1 ⟨.linkRegimeParam i j 0 m, rfl⟩)
              + sigmoid ((1 / 2) * p.1 ⟨.linkRegimeParam i j 1 m, rfl⟩)
                * Real.tanh (PathSample.linkGP (sliceHyper θ_s p.1) i j 0 p.2)
          else
            (-7 + 2 * staticXiPairNet θ_s i j
              + (2 / 5) * p.1 ⟨.linkRegimeParam i j 2 m, rfl⟩)
              + sigmoid ((1 / 2) * p.1 ⟨.linkRegimeParam i j 3 m, rfl⟩)
                * Real.tanh (PathSample.linkGP (sliceHyper θ_s p.1) i j 1 p.2))
        / (1 + (Real.exp ((-6 + (7 / 5) * staticXiPairNet θ_s i j
            + (2 / 5) * p.1 ⟨.linkRegimeParam i j 0 m, rfl⟩)
            + sigmoid ((1 / 2) * p.1 ⟨.linkRegimeParam i j 1 m, rfl⟩)
              * Real.tanh (PathSample.linkGP (sliceHyper θ_s p.1) i j 0 p.2))
          + Real.exp ((-7 + 2 * staticXiPairNet θ_s i j
            + (2 / 5) * p.1 ⟨.linkRegimeParam i j 2 m, rfl⟩)
            + sigmoid ((1 / 2) * p.1 ⟨.linkRegimeParam i j 3 m, rfl⟩)
              * Real.tanh (PathSample.linkGP (sliceHyper θ_s p.1) i j 1 p.2))))) := by
    funext p; unfold PathSample.linkBlockLoad softmaxLoad; simp_rw [Fin.sum_univ_two]; rfl
  rw [heq]
  exact measurable_const.mul ((Real.continuous_exp.measurable.comp (ha k)).div
    (measurable_const.add ((Real.continuous_exp.measurable.comp (ha 0)).add
      (Real.continuous_exp.measurable.comp (ha 1)))))

private theorem splitDynHyper_not_ag {P : DynHyperCoord H R → Prop} [DecidablePred P]
    {c : DynHyperCoord H R} (hc : ¬ P c)
    (u u' : (d : {d : DynHyperCoord H R // P d}) → d.1.1.Val)
    (v : (d : {d : DynHyperCoord H R // ¬ P d}) → d.1.1.Val) :
    (splitPiEquiv P (fun d : DynHyperCoord H R => d.1.Val)).symm (u, v) c
      = (splitPiEquiv P (fun d : DynHyperCoord H R => d.1.Val)).symm (u', v) c := by
  have h1 : (splitPiEquiv P (fun d : DynHyperCoord H R => d.1.Val)).symm (u, v) c = v ⟨c, hc⟩ :=
    dite_eq_right hc
  have h2 : (splitPiEquiv P (fun d : DynHyperCoord H R => d.1.Val)).symm (u', v) c = v ⟨c, hc⟩ :=
    dite_eq_right hc
  exact h1.trans h2.symm

private theorem splitDynHyper_yes_ag {P : DynHyperCoord H R → Prop} [DecidablePred P]
    {c : DynHyperCoord H R} (hc : P c)
    (u : (d : {d : DynHyperCoord H R // P d}) → d.1.1.Val)
    (v v' : (d : {d : DynHyperCoord H R // ¬ P d}) → d.1.1.Val) :
    (splitPiEquiv P (fun d : DynHyperCoord H R => d.1.Val)).symm (u, v) c
      = (splitPiEquiv P (fun d : DynHyperCoord H R => d.1.Val)).symm (u, v') c := by
  have h1 : (splitPiEquiv P (fun d : DynHyperCoord H R => d.1.Val)).symm (u, v) c = u ⟨c, hc⟩ :=
    dite_eq_left hc
  have h2 : (splitPiEquiv P (fun d : DynHyperCoord H R => d.1.Val)).symm (u, v') c = u ⟨c, hc⟩ :=
    dite_eq_left hc
  exact h1.trans h2.symm

/-- **Concrete `UnifiedWorld` `linkPaused` backlog-plus-increment 4-band tail bound:**
bounds `P(A < backlog (linkPausedRaw ...) t₀ + (linkPausedRaw ... (t₀ + W) - linkPausedRaw ... t₀))`
on `condMeasure`. -/
theorem condMeasure_linkPaused_backlog_add_inc_gt_le [DecidableEq H] (i j : H)
    (θ_s : StaticHyperSpace H R)
    {wn_hi lam_hi T₁ W A scale z_ld z₁ z₂ z₃ z₄ : ℝ} {t₀ : Time}
    (hwn_hi : staticXiPairNet θ_s i j ≤ wn_hi)
    (hlam_hi : staticLinkSwRate θ_s i j ≤ lam_hi)
    (htame : ∀ᵐ q ∂(condMeasure (H := H) (R := R)),
      Tame (linkPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) i j))
    (hW : 0 ≤ W) (hT₁ : 0 < T₁) (hscale : 1 ≤ scale)
    (hzld : 0 ≤ z_ld) (hz1 : 0 ≤ z₁) (hz12 : z₁ ≤ z₂) (hz23 : z₂ ≤ z₃) (hz34 : z₃ ≤ z₄)
    (hρ64 : scale * (((1 / 4 : ℝ) * Real.exp (-5 + (7 / 5 : ℝ) * wn_hi))
      * Real.exp ((2 / 5 : ℝ) * z_ld)) ≤ 1 / 64)
    (haM4 : 2 * (((1 / 20 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi))
      * Real.exp ((2 / 5 : ℝ) * z₄)) ≤ A - W / scale) :
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        A < backlog (linkPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) i j) t₀
          + (linkPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) i j (t₀ + W)
            - linkPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) i j t₀)}
      ≤ ENNReal.ofReal (linkPausedAddIncUB wn_hi lam_hi T₁ W A scale z_ld z₁ z₂ z₃ z₄) := by
  let θ_of := sliceHyper θ_s
  let c_ld : ℝ := (1 / 4 : ℝ) * Real.exp (-5 + (7 / 5 : ℝ) * wn_hi)
  let c_m : ℝ := (1 / 20 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi)
  let M_bar : ℝ := (3 / 50 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi + 2 / 25)
  let P_m : DynHyperCoord H R → Prop := fun c =>
    ∃ m : ℤ, c = ⟨.linkRegimeParam i j 4 m, rfl⟩ ∨ c = ⟨.linkRegimeParam i j 5 m, rfl⟩
  let P_ld : DynHyperCoord H R → Prop := fun c => ∃ m : ℤ, c = ⟨.linkRegimeParam i j 0 m, rfl⟩
  classical
  have hmain := condMeasure_twoPhase_backlog_add_inc_gt_le
    (swCells := fun θ_d : DynHyperSpace H R => θ_d ⟨.swLinkCells i j, rfl⟩)
    (by simpa [hyperCoordLaw] using mp_dynHyper_coord (H := H) (R := R) ⟨.swLinkCells i j, rfl⟩)
    (swPath := fun θ_d => pausedPath (θ_d ⟨.swLinkCells i j, rfl⟩)) (fun _ => rfl)
    (lamSw := staticLinkSwRate θ_s i j) (PathSample.logNorm_pos _ _ _).le
    (w := fun θ_d m => PathSample.linkPauseWeight (θ_of θ_d) i j m)
    (mean₁ := fun θ_d m => PathSample.linkPauseMean₁ (θ_of θ_d) i j m)
    (mean₂ := fun θ_d m => PathSample.linkPauseMean₂ (θ_of θ_d) i j m)
    (load := fun θ_d m u => PathSample.linkBlockLoad (θ_of θ_d) i j m u 0)
    (fun _ _ => sigmoid_pos _) (fun _ _ => sigmoid_lt_one _)
    (fun _ _ => PathSample.logNorm_pos _ _ _) (fun _ _ => PathSample.logNorm_pos _ _ _)
    (fun θ_d m => continuous_const.mul (continuous_softmaxLoad_fin2 (fun l => by
      fin_cases l
      · exact continuous_const.add (continuous_const.mul (continuous_tanh.comp
          ((continuous_stationaryPath 1 1 _).comp (continuous_id.div_const _))))
      · exact continuous_const.add (continuous_const.mul (continuous_tanh.comp
          ((continuous_stationaryPath 1 1 _).comp (continuous_id.div_const _))))) 0))
    (fun _ _ _ => mul_nonneg (by norm_num) (softmaxLoad_pos _ _).le)
    (fun m => measurable_sigmoid.comp (measurable_const.add (measurable_const.mul
      (mp_dynHyper_coord ⟨.linkRegimeParam i j 6 m, rfl⟩).measurable)))
    (fun m => Real.continuous_exp.measurable.comp (by
      show Measurable fun θ_d : DynHyperSpace H R =>
        Real.log (10 / 1000) + (2 / 5) * staticXiPairNet θ_s i j
          + (2 / 5) * θ_d ⟨.linkRegimeParam i j 4 m, rfl⟩
      exact measurable_const.add (measurable_const.mul
        (mp_dynHyper_coord ⟨.linkRegimeParam i j 4 m, rfl⟩).measurable)))
    (fun m => Real.continuous_exp.measurable.comp (by
      show Measurable fun θ_d : DynHyperSpace H R =>
        Real.log (50 / 1000) + (2 / 5) * staticXiPairNet θ_s i j
          + (2 / 5) * θ_d ⟨.linkRegimeParam i j 5 m, rfl⟩
      exact measurable_const.add (measurable_const.mul
        (mp_dynHyper_coord ⟨.linkRegimeParam i j 5 m, rfl⟩).measurable)))
    (fun m => measurable_linkBlockLoad_ag θ_s i j m 0)
    (cell₁ := fun ω m => ω (.linkPauseCells i j 0 m))
    (cell₂ := fun ω m => ω (.linkPauseCells i j 1 m))
    (fun m => (mp_dyn_coord (.linkPauseCells i j 0 m)).measurable)
    (fun m => (mp_dyn_coord (.linkPauseCells i j 1 m)).measurable)
    (iIndepFun_dynCells_pair_slice (idx := fun ph m => .linkPauseCells i j ph m)
      (fun _ _ => rfl) (fun a b hab => by
        rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; cases hab; rfl)
      _ _ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => measurable_id))
    (fun m => by simpa [dynCoordLaw] using mp_dyn_coord (H := H) (R := R) (.linkPauseCells i j 0 m))
    (fun m => by simpa [dynCoordLaw] using mp_dyn_coord (H := H) (R := R) (.linkPauseCells i j 1 m))
    (ρ_unif := 1 / 4) (M_bar := M_bar) (c_ld := c_ld) (σ_ld := 2 / 5) (c_m := c_m) (σ_m := 2 / 5)
    (by norm_num) le_rfl (by dsimp only [M_bar]; positivity)
    (fun θ_d m u => by
      unfold PathSample.linkBlockLoad
      have h1 := softmaxLoad_le_one (a := fun l : Fin 2 =>
        if l = 0 then
          (-6 + (7 / 5) * PathSample.xiPairNet (θ_of θ_d) i j
              + (2 / 5) * θ_of θ_d (.linkRegimeParam i j 0 m))
            + sigmoid ((1 / 2) * θ_of θ_d (.linkRegimeParam i j 1 m))
              * Real.tanh (PathSample.linkGP (θ_of θ_d) i j 0 u)
        else
          (-7 + 2 * PathSample.xiPairNet (θ_of θ_d) i j
              + (2 / 5) * θ_of θ_d (.linkRegimeParam i j 2 m))
            + sigmoid ((1 / 2) * θ_of θ_d (.linkRegimeParam i j 3 m))
              * Real.tanh (PathSample.linkGP (θ_of θ_d) i j 1 u)) 0
      linarith)
    (by dsimp only [c_ld]; positivity) (by norm_num) (by dsimp only [c_m]; positivity) (by norm_num)
    (Z_ld := fun θ_d m => θ_d ⟨.linkRegimeParam i j 0 m, rfl⟩)
    (Z_m1 := fun θ_d m => θ_d ⟨.linkRegimeParam i j 4 m, rfl⟩)
    (Z_m2 := fun θ_d m => θ_d ⟨.linkRegimeParam i j 5 m, rfl⟩)
    (fun θ_d m u => by
      unfold PathSample.linkBlockLoad
      refine (mul_le_mul_of_nonneg_left (softmaxLoad_le_exp _ 0) (by norm_num)).trans ?_
      simp only [↓reduceIte]
      dsimp only [c_ld]; rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      have hst := sigmoid_mul_tanh_le_one
        ((1 / 2) * θ_of θ_d (.linkRegimeParam i j 1 m)) (PathSample.linkGP (θ_of θ_d) i j 0 u)
      have hwn : PathSample.xiPairNet (θ_of θ_d) i j ≤ wn_hi := hwn_hi
      have hz0 : θ_of θ_d (.linkRegimeParam i j 0 m) = θ_d ⟨.linkRegimeParam i j 0 m, rfl⟩ := rfl
      rw [hz0]; linarith)
    (fun θ_d m => by
      constructor
      · unfold PathSample.linkPauseMean₁ PathSample.logNorm
        dsimp only [c_m]; rw [mul_assoc, ← Real.exp_add, exp_log_mul_ag (by norm_num)]
        refine Real.exp_le_exp.mpr ?_
        have hlog : Real.log (10 / 1000 : ℝ) ≤ Real.log (1 / 20 : ℝ) :=
          Real.log_le_log (by norm_num) (by norm_num)
        change Real.log (10 / 1000) + (2 / 5) * staticXiPairNet θ_s i j
          + (2 / 5) * θ_d ⟨.linkRegimeParam i j 4 m, rfl⟩ ≤ _
        linarith
      · unfold PathSample.linkPauseMean₂ PathSample.logNorm
        dsimp only [c_m]; rw [mul_assoc, ← Real.exp_add, exp_log_mul_ag (by norm_num)]
        refine Real.exp_le_exp.mpr ?_
        have hlog : Real.log (50 / 1000 : ℝ) = Real.log (1 / 20 : ℝ) := by norm_num
        change Real.log (50 / 1000) + (2 / 5) * staticXiPairNet θ_s i j
          + (2 / 5) * θ_d ⟨.linkRegimeParam i j 5 m, rfl⟩ ≤ _
        rw [hlog]; linarith)
    P_m
    (fun u v u' => congrArg pausedPath (splitDynHyper_not_ag (fun ⟨_, h'⟩ => by
      rcases h' with h' | h' <;> exact absurd (congrArg Subtype.val h') (by simp)) u u' v))
    (fun m u v v' => by
      have h1 := splitDynHyper_yes_ag (P := P_m) ⟨m, Or.inl rfl⟩ u v v'
      have h2 := splitDynHyper_yes_ag (P := P_m) ⟨m, Or.inr rfl⟩ u v v'
      unfold PathSample.linkPauseMean₁ PathSample.linkPauseMean₂ PathSample.logNorm
      change Real.exp (Real.log (10 / 1000) + (2 / 5) * staticXiPairNet θ_s i j
          + (2 / 5) * (splitPiEquiv P_m (fun x : DynHyperCoord H R => x.1.Val)).symm (u, v)
              ⟨.linkRegimeParam i j 4 m, rfl⟩)
        + Real.exp (Real.log (50 / 1000) + (2 / 5) * staticXiPairNet θ_s i j
          + (2 / 5) * (splitPiEquiv P_m (fun x : DynHyperCoord H R => x.1.Val)).symm (u, v)
              ⟨.linkRegimeParam i j 5 m, rfl⟩) = _
      rw [h1, h2]; rfl)
    (fun m u v v' => splitDynHyper_yes_ag (P := P_m) ⟨m, Or.inl rfl⟩ u v v')
    (fun m u v v' => splitDynHyper_yes_ag (P := P_m) ⟨m, Or.inr rfl⟩ u v v')
    (fun m => by
      have hpt : ∀ θ_d : DynHyperSpace H R,
          ENNReal.ofReal (PathSample.linkPauseMean₁ (θ_of θ_d) i j m
            + PathSample.linkPauseMean₂ (θ_of θ_d) i j m)
          ≤ ENNReal.ofReal (((1 / 100 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi))
              * Real.exp ((2 / 5 : ℝ) * θ_d ⟨.linkRegimeParam i j 4 m, rfl⟩)
            + ((1 / 20 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi))
              * Real.exp ((2 / 5 : ℝ) * θ_d ⟨.linkRegimeParam i j 5 m, rfl⟩)) := fun θ_d => by
        refine ENNReal.ofReal_le_ofReal (add_le_add ?_ ?_)
        · unfold PathSample.linkPauseMean₁ PathSample.logNorm
          rw [mul_assoc, ← Real.exp_add, exp_log_mul_ag (by norm_num)]
          refine Real.exp_le_exp.mpr ?_
          have hlog : Real.log (10 / 1000 : ℝ) = Real.log (1 / 100 : ℝ) := by norm_num
          change Real.log (10 / 1000) + (2 / 5) * staticXiPairNet θ_s i j
            + (2 / 5) * θ_d ⟨.linkRegimeParam i j 4 m, rfl⟩ ≤ _
          rw [hlog]; linarith
        · unfold PathSample.linkPauseMean₂ PathSample.logNorm
          rw [mul_assoc, ← Real.exp_add, exp_log_mul_ag (by norm_num)]
          refine Real.exp_le_exp.mpr ?_
          have hlog : Real.log (50 / 1000 : ℝ) = Real.log (1 / 20 : ℝ) := by norm_num
          change Real.log (50 / 1000) + (2 / 5) * staticXiPairNet θ_s i j
            + (2 / 5) * θ_d ⟨.linkRegimeParam i j 5 m, rfl⟩ ≤ _
          rw [hlog]; linarith
      refine (lintegral_mono hpt).trans ?_
      refine (lintegral_logNorm_add_le
        (by simpa [hyperCoordLaw] using
          mp_dynHyper_coord (H := H) (R := R) ⟨.linkRegimeParam i j 4 m, rfl⟩)
        (by simpa [hyperCoordLaw] using
          mp_dynHyper_coord (H := H) (R := R) ⟨.linkRegimeParam i j 5 m, rfl⟩)
        (by positivity) (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
      dsimp only [M_bar]
      rw [← add_mul, mul_assoc, ← Real.exp_add]
      refine le_of_eq ?_; congr 1; · norm_num
      · congr 1; ring)
    (fun m => by
      simpa [hyperCoordLaw] using
        mp_dynHyper_coord (H := H) (R := R) ⟨.linkRegimeParam i j 4 m, rfl⟩)
    (fun m => by
      simpa [hyperCoordLaw] using
        mp_dynHyper_coord (H := H) (R := R) ⟨.linkRegimeParam i j 5 m, rfl⟩)
    P_ld
    (fun u v u' => congrArg pausedPath (splitDynHyper_not_ag (fun ⟨_, h'⟩ =>
      absurd (congrArg Subtype.val h') (by simp)) u u' v))
    (fun m u v u' => splitDynHyper_not_ag (fun ⟨_, h'⟩ => by
      have := congrArg Subtype.val h'; simp [HyperCoord.linkRegimeParam.injEq] at this) u u' v)
    (fun m u v u' => splitDynHyper_not_ag (fun ⟨_, h'⟩ => by
      have := congrArg Subtype.val h'; simp [HyperCoord.linkRegimeParam.injEq] at this) u u' v)
    (fun m u v v' => splitDynHyper_yes_ag (P := P_ld) ⟨m, rfl⟩ u v v')
    (fun m => by
      simpa [hyperCoordLaw] using
        mp_dynHyper_coord (H := H) (R := R) ⟨.linkRegimeParam i j 0 m, rfl⟩)
    (t₀ := t₀) hW hT₁ hscale hzld hz1 hz12 hz23 hz34 hρ64 haM4
  have hae : ({q : DynHyperSpace H R × DynSpace H R |
        A < backlog (linkPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) i j) t₀
          + (linkPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) i j (t₀ + W)
            - linkPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) i j t₀)} : Set _)
      ≤ᵐ[condMeasure (H := H) (R := R)]
      {q : DynHyperSpace H R × DynSpace H R |
        Tame (linkPausedRaw (θ_of q.1) (extractDyn q.2) i j)
          ∧ A < backlog (linkPausedRaw (θ_of q.1) (extractDyn q.2) i j) t₀
              + (linkPausedRaw (θ_of q.1) (extractDyn q.2) i j (t₀ + W)
                - linkPausedRaw (θ_of q.1) (extractDyn q.2) i j t₀)} := by
    filter_upwards [htame] with q hq hgt
    rw [sliceHyper_eq θ_s q] at hq hgt
    exact ⟨hq, hgt⟩
  refine (measure_mono_ae hae).trans (hmain.trans (ENNReal.ofReal_le_ofReal ?_))
  unfold linkPausedAddIncUB; dsimp only [c_ld, c_m, M_bar]
  have hM4_pos : 0 < ((1 / 20 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi))
      * Real.exp ((2 / 5 : ℝ) * z₄) := by positivity
  have hterm : staticLinkSwRate θ_s i j * (T₁ + W + scale
        * (((1 / 20 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi)) * Real.exp ((2 / 5 : ℝ) * z₄)))
      ≤ lam_hi * (T₁ + W + scale
        * (((1 / 20 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi)) * Real.exp ((2 / 5 : ℝ) * z₄))) :=
    mul_le_mul_of_nonneg_right hlam_hi (by nlinarith)
  linarith

/-- Generic two-phase Cox union bound for `{≥ k jumps in M δ-slots} ∪ {A < backlog + inc}`. -/
private theorem condMeasure_twoPhase_k_or_4band_le
    {swCells : DynHyperSpace H R → Cells}
    (hsw_law : MeasurePreserving swCells dynHyperMeasure (cellsLaw 1 (Measure.dirac 1)))
    {swPath : DynHyperSpace H R → Time → ℝ}
    (hsw_eq : ∀ θ_d, swPath θ_d = pausedPath (swCells θ_d))
    {lamSw : ℝ} (hlam : 0 ≤ lamSw)
    {w mean₁ mean₂ : DynHyperSpace H R → ℤ → ℝ}
    {load : DynHyperSpace H R → ℤ → Time → ℝ}
    (hw0 : ∀ θ_d m, 0 < w θ_d m) (hw1 : ∀ θ_d m, w θ_d m < 1)
    (hm1_pos : ∀ θ_d m, 0 < mean₁ θ_d m) (hm2_pos : ∀ θ_d m, 0 < mean₂ θ_d m)
    (hload_cont : ∀ θ_d m, Continuous (load θ_d m))
    (hload_nn : ∀ θ_d m u, 0 ≤ load θ_d m u)
    (hw_m : ∀ m, Measurable fun θ_d => w θ_d m)
    (hm1_m : ∀ m, Measurable fun θ_d => mean₁ θ_d m)
    (hm2_m : ∀ m, Measurable fun θ_d => mean₂ θ_d m)
    (hload_m : ∀ m, Measurable fun p : DynHyperSpace H R × Time => load p.1 m p.2)
    {cell₁ cell₂ : DynSpace H R → ℤ → Cells}
    (hcell₁_m : ∀ m, Measurable fun ω => cell₁ ω m)
    (hcell₂_m : ∀ m, Measurable fun ω => cell₂ ω m)
    (hind : iIndepFun (fun (k : Fin 2 × ℤ) ω => if k.1 = 0 then cell₁ ω k.2 else cell₂ ω k.2)
      dynMeasure)
    (hlaw₁ : ∀ m, MeasurePreserving (fun ω => cell₁ ω m) dynMeasure (cellsLaw 1 unitExp))
    (hlaw₂ : ∀ m, MeasurePreserving (fun ω => cell₂ ω m) dynMeasure (cellsLaw 1 unitExp))
    {ρ_unif M_bar c_ld σ_ld c_m_lo c_m σ_m : ℝ}
    (hρ0 : 0 < ρ_unif) (hρ4 : ρ_unif ≤ 1 / 4) (hMbar : 0 < M_bar)
    (hload_unif : ∀ θ_d m u, load θ_d m u ≤ ρ_unif)
    (hcld : 0 < c_ld) (hσld : 0 < σ_ld) (hcmlo : 0 < c_m_lo) (hcm : 0 < c_m) (hσm : 0 < σ_m)
    {Z_ld Z_m1 Z_m2 : DynHyperSpace H R → ℤ → ℝ}
    (hload_bound : ∀ θ_d m u, load θ_d m u ≤ c_ld * Real.exp (σ_ld * Z_ld θ_d m))
    (hmean_lo : ∀ θ_d m,
      c_m_lo * Real.exp (σ_m * Z_m1 θ_d m) ≤ mean₁ θ_d m
      ∧ c_m_lo * Real.exp (σ_m * Z_m2 θ_d m) ≤ mean₂ θ_d m)
    (hmean_bound : ∀ θ_d m,
      mean₁ θ_d m ≤ c_m * Real.exp (σ_m * Z_m1 θ_d m)
      ∧ mean₂ θ_d m ≤ c_m * Real.exp (σ_m * Z_m2 θ_d m))
    (P_m : DynHyperCoord H R → Prop) [DecidablePred P_m]
    (hsw_no_m : ∀ u v u',
      swPath ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v))
        = swPath ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u', v)))
    (hmean_only_m : ∀ m u v v',
      (mean₁ ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v)) m
        + mean₂ ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v)) m)
      = (mean₁ ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v')) m
        + mean₂ ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v')) m))
    (hZm1_only_m : ∀ m u v v',
      Z_m1 ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v)) m
        = Z_m1 ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v')) m)
    (hZm2_only_m : ∀ m u v v',
      Z_m2 ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v)) m
        = Z_m2 ((splitPiEquiv P_m (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v')) m)
    (hmean_int : ∀ m,
      ∫⁻ θ_d, ENNReal.ofReal (mean₁ θ_d m + mean₂ θ_d m) ∂dynHyperMeasure
        ≤ ENNReal.ofReal M_bar)
    (hZm1_law : ∀ m, MeasurePreserving (fun θ_d => Z_m1 θ_d m) dynHyperMeasure (gaussianReal 0 1))
    (hZm2_law : ∀ m, MeasurePreserving (fun θ_d => Z_m2 θ_d m) dynHyperMeasure (gaussianReal 0 1))
    (P_ld : DynHyperCoord H R → Prop) [DecidablePred P_ld]
    (hsw_no_ld : ∀ u v u',
      swPath ((splitPiEquiv P_ld (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v))
        = swPath ((splitPiEquiv P_ld (fun c : DynHyperCoord H R => c.1.Val)).symm (u', v)))
    (hZm1_no_ld : ∀ m u v u',
      Z_m1 ((splitPiEquiv P_ld (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v)) m
        = Z_m1 ((splitPiEquiv P_ld (fun c : DynHyperCoord H R => c.1.Val)).symm (u', v)) m)
    (hZm2_no_ld : ∀ m u v u',
      Z_m2 ((splitPiEquiv P_ld (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v)) m
        = Z_m2 ((splitPiEquiv P_ld (fun c : DynHyperCoord H R => c.1.Val)).symm (u', v)) m)
    (hld_only_ld : ∀ m u v v',
      Z_ld ((splitPiEquiv P_ld (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v)) m
        = Z_ld ((splitPiEquiv P_ld (fun c : DynHyperCoord H R => c.1.Val)).symm (u, v')) m)
    (hld_law : ∀ m, MeasurePreserving (fun θ_d => Z_ld θ_d m) dynHyperMeasure (gaussianReal 0 1))
    {t₀ δ T₁ A scale z_m z_ld z₁ z₂ z₃ z₄ : ℝ} {M k : ℕ}
    (hδ : 0 < δ) (hT₁ : 0 < T₁) (hscale : 1 ≤ scale)
    (hzm : 0 ≤ z_m) (hzld : 0 ≤ z_ld) (hz1 : 0 ≤ z₁) (hz12 : z₁ ≤ z₂)
    (hz23 : z₂ ≤ z₃) (hz34 : z₃ ≤ z₄)
    (hρ64 : scale * (c_ld * Real.exp (σ_ld * z_ld)) ≤ 1 / 64)
    (haM4 : 2 * (c_m * Real.exp (σ_m * z₄)) ≤ A - ((M : ℝ) * δ) / scale) :
    let rate₁ : DynHyperSpace H R → ℤ → Time → ℝ := fun θ_d m u =>
      w θ_d m * load θ_d m u / (w θ_d m * mean₁ θ_d m + (1 - w θ_d m) * mean₂ θ_d m)
    let rate₂ : DynHyperSpace H R → ℤ → Time → ℝ := fun θ_d m u =>
      (1 - w θ_d m) * load θ_d m u / (w θ_d m * mean₁ θ_d m + (1 - w θ_d m) * mean₂ θ_d m)
    let raw : DynHyperSpace H R → DynSpace H R → Time → ℝ := fun θ_d ω =>
      switchedCoxRaw (swPath θ_d) lamSw (rate₁ θ_d) (rate₂ θ_d)
        (mean₁ θ_d) (mean₂ θ_d) (fun m => pausedPath (cell₁ ω m)) (fun m => pausedPath (cell₂ ω m))
    let W := (M : ℝ) * δ
    let μ_min := c_m_lo * Real.exp (-(σ_m * z_m))
    let M₁_b := c_m * Real.exp (σ_m * z₁)
    let M₂_b := c_m * Real.exp (σ_m * z₂)
    let M₃_b := c_m * Real.exp (σ_m * z₃)
    let M₄_b := c_m * Real.exp (σ_m * z₄)
    let a' := A - W / scale
    condMeasure ({q : DynHyperSpace H R × DynSpace H R |
        ∃ S ∈ (Finset.range M).powersetCard k,
          ∀ j ∈ S, 0 < raw q.1 q.2 (t₀ + ((j + 1 : ℕ) : ℝ) * δ) - raw q.1 q.2 (t₀ + (j : ℝ) * δ)}
        ∪ {q : DynHyperSpace H R × DynSpace H R |
          Tame (raw q.1 q.2) ∧ A < backlog (raw q.1 q.2) t₀
            + (raw q.1 q.2 (t₀ + W) - raw q.1 q.2 t₀)})
      ≤ ENNReal.ofReal (
          (lamSw * W + 2 * Real.exp (-(z_m ^ 2 / 2))
            + ((W * c_ld / μ_min) ^ k / (k.factorial : ℝ)) * Real.exp (((k : ℝ) * σ_ld) ^ 2 / 2))
          + (32 * ρ_unif * M_bar / T₁
            + lamSw * (T₁ + W + scale * M₄_b)
            + Real.exp (-(z_ld ^ 2 / 2))
            + 2 * Real.exp (-(z₄ ^ 2 / 2))
            + (scale * c_ld * Real.exp (σ_ld ^ 2 / 2)) * 75 * (
                Real.exp (-(7 / 8 : ℝ) * a' / M₁_b)
                + 2 * Real.exp (-(z₁ ^ 2 / 2)) * Real.exp (-(7 / 8 : ℝ) * a' / M₂_b)
                + 2 * Real.exp (-(z₂ ^ 2 / 2)) * Real.exp (-(7 / 8 : ℝ) * a' / M₃_b)
                + 2 * Real.exp (-(z₃ ^ 2 / 2)) * Real.exp (-(7 / 8 : ℝ) * a' / M₄_b)))) := by
  intro rate₁ rate₂ raw W μ_min M₁_b M₂_b M₃_b M₄_b a'
  have hμ_pos : ∀ θ_d m, 0 < w θ_d m * mean₁ θ_d m + (1 - w θ_d m) * mean₂ θ_d m := fun θ_d m =>
    add_pos (mul_pos (hw0 θ_d m) (hm1_pos θ_d m))
      (mul_pos (sub_pos.mpr (hw1 θ_d m)) (hm2_pos θ_d m))
  have hsw_m : ∀ u, Measurable fun θ_d => swPath θ_d u := fun u => by
    simp_rw [hsw_eq]; exact (measurable_pausedPath u).comp hsw_law.measurable
  have hsw_rc : ∀ θ_d u, ContinuousWithinAt (swPath θ_d) (Set.Ici u) u := fun θ_d u => by
    rw [hsw_eq]; exact pausedPath_rightContinuous _ u
  have hr1_m : ∀ m, Measurable fun p : DynHyperSpace H R × Time => rate₁ p.1 m p.2 := fun m =>
    (((hw_m m).comp measurable_fst).mul (hload_m m)).div
      ((((hw_m m).comp measurable_fst).mul ((hm1_m m).comp measurable_fst)).add
        ((measurable_const.sub ((hw_m m).comp measurable_fst)).mul
          ((hm2_m m).comp measurable_fst)))
  have hr2_m : ∀ m, Measurable fun p : DynHyperSpace H R × Time => rate₂ p.1 m p.2 := fun m =>
    ((measurable_const.sub ((hw_m m).comp measurable_fst)).mul (hload_m m)).div
      ((((hw_m m).comp measurable_fst).mul ((hm1_m m).comp measurable_fst)).add
        ((measurable_const.sub ((hw_m m).comp measurable_fst)).mul
          ((hm2_m m).comp measurable_fst)))
  have hraw_m : ∀ u : Time, Measurable fun q : DynHyperSpace H R × DynSpace H R => raw q.1 q.2 u :=
    fun u => measurable_switchedCoxRaw_all hsw_m hsw_rc measurable_const hr1_m hr2_m hm1_m hm2_m
      hcell₁_m hcell₂_m u
  have hJ := condMeasure_cox_k_slots_jump_le hsw_law hsw_eq hlam
    (fun θ_d m => ((hload_cont θ_d m).const_mul _).div_const _)
    (fun θ_d m => ((hload_cont θ_d m).const_mul _).div_const _)
    (fun θ_d m u => div_nonneg (mul_nonneg (hw0 θ_d m).le (hload_nn θ_d m u)) (hμ_pos θ_d m).le)
    (fun θ_d m u => div_nonneg (mul_nonneg (sub_nonneg.mpr (hw1 θ_d m).le) (hload_nn θ_d m u))
      (hμ_pos θ_d m).le)
    (fun θ_d m u => div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hload_unif θ_d m u) (hw0 θ_d m).le) (hμ_pos θ_d m).le)
    (fun θ_d m u => div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hload_unif θ_d m u) (sub_nonneg.mpr (hw1 θ_d m).le))
      (hμ_pos θ_d m).le)
    hind (fun m => ⟨(hlaw₁ m).measurable.aemeasurable, (hlaw₁ m).map_eq⟩)
    (fun m => ⟨(hlaw₂ m).measurable.aemeasurable, (hlaw₂ m).map_eq⟩) hcld hcmlo hσm.le
    (fun θ_d m u => by
      rw [twoPhase_load_identity (hw0 θ_d m) (hw1 θ_d m) (hm1_pos θ_d m) (hm2_pos θ_d m)]
      exact hload_bound θ_d m u)
    hmean_lo P_m hsw_no_m hZm1_only_m hZm2_only_m hZm1_law hZm2_law
    P_ld hsw_no_ld hld_only_ld hld_law (fun s u => (hraw_m u).sub (hraw_m s))
    (t₀ := t₀) hδ.le hzm M k
  have hCL := condMeasure_twoPhase_backlog_add_inc_gt_le hsw_law hsw_eq hlam hw0 hw1 hm1_pos hm2_pos
    hload_cont hload_nn hw_m hm1_m hm2_m hload_m hcell₁_m hcell₂_m hind hlaw₁ hlaw₂ hρ0 hρ4 hMbar
    hload_unif hcld hσld hcm hσm hload_bound hmean_bound P_m hsw_no_m hmean_only_m hZm1_only_m
    hZm2_only_m hmean_int hZm1_law hZm2_law P_ld hsw_no_ld hZm1_no_ld hZm2_no_ld hld_only_ld
    hld_law (t₀ := t₀) (W := W) (T₁ := T₁) (A := A) (scale := scale)
    (by dsimp only [W]; positivity) hT₁ hscale hzld hz1 hz12 hz23 hz34 hρ64 haM4
  refine (measure_union_le _ _).trans ((add_le_add hJ hCL).trans ?_)
  have hscale_pos : 0 < scale := lt_of_lt_of_le zero_lt_one hscale
  have hM4_pos : 0 < M₄_b := mul_pos hcm (Real.exp_pos _)
  have hμmin_pos : 0 < μ_min := mul_pos hcmlo (Real.exp_pos _)
  have hW_nn : 0 ≤ W := by dsimp only [W]; positivity
  rw [← ENNReal.ofReal_add (by positivity) (by
    have h1 : 0 ≤ 32 * ρ_unif * M_bar / T₁ := by positivity
    have h2 : 0 ≤ lamSw * (T₁ + W + scale * M₄_b) := mul_nonneg hlam (by nlinarith)
    have h3 : 0 ≤ Real.exp (-(z_ld ^ 2 / 2)) := (Real.exp_pos _).le
    have h4 : 0 ≤ 2 * Real.exp (-(z₄ ^ 2 / 2)) := by positivity
    have h5 : 0 ≤ (scale * c_ld * Real.exp (σ_ld ^ 2 / 2)) * 75 * (
        Real.exp (-(7 / 8 : ℝ) * a' / M₁_b)
        + 2 * Real.exp (-(z₁ ^ 2 / 2)) * Real.exp (-(7 / 8 : ℝ) * a' / M₂_b)
        + 2 * Real.exp (-(z₂ ^ 2 / 2)) * Real.exp (-(7 / 8 : ℝ) * a' / M₃_b)
        + 2 * Real.exp (-(z₃ ^ 2 / 2)) * Real.exp (-(7 / 8 : ℝ) * a' / M₄_b)) := by positivity
    linarith)]

/-- **Concrete jittered-release ARQ escape bound on `UnifiedWorld`:**
accounts simultaneously for random monotone FIFO `linkPaused` release times
`rel idx = s idx + backlog (linkPaused) (s idx)` AND up to `m_drop` dropped probes! -/
theorem condMeasure_outage_jittered_escape_le [DecidableEq H] (i j : H)
    (θ_s : StaticHyperSpace H R)
    {wn_lo wn_hi lam_hi T₁ B_L A_out scale_lp scale_out h δ : ℝ} {t₀ : Time}
    {N M k m_drop : ℕ}
    {z_m z_ld z₁ z₂ z₃ z₄ z_ld_lp z₁_lp z₂_lp z₃_lp z₄_lp : ℝ}
    (hwn_lo : wn_lo ≤ staticXiPairNet θ_s i j) (hwn_hi : staticXiPairNet θ_s i j ≤ wn_hi)
    (hlam_hi : staticLinkSwRate θ_s i j ≤ lam_hi)
    (htame_lp : ∀ᵐ q ∂(condMeasure (H := H) (R := R)),
      Tame (linkPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) i j))
    (htame_out : ∀ᵐ q ∂(condMeasure (H := H) (R := R)),
      Tame (outageRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) i j))
    (hh : 0 < h) (hδ : 0 < δ) (hBL0 : 0 ≤ B_L) (hT₁ : 0 < T₁)
    (hN : 1 ≤ N) (hk : 1 ≤ k) (hcover : (N : ℝ) * h + B_L ≤ (M : ℝ) * δ)
    (hA_lt : A_out < ((N - 1 : ℕ) : ℝ) * h - B_L - ((k - 1 : ℕ) : ℝ) * δ
      - ((2 * (k - 1) + 2 * m_drop : ℕ) : ℝ) * h)
    (hscale_lp : 1 ≤ scale_lp) (hscale_out : 1 ≤ scale_out)
    (hzm : 0 ≤ z_m) (hzld : 0 ≤ z_ld) (hz1 : 0 ≤ z₁) (hz12 : z₁ ≤ z₂) (hz23 : z₂ ≤ z₃)
    (hz34 : z₃ ≤ z₄)
    (hzld_lp : 0 ≤ z_ld_lp) (hz1_lp : 0 ≤ z₁_lp) (hz12_lp : z₁_lp ≤ z₂_lp)
    (hz23_lp : z₂_lp ≤ z₃_lp) (hz34_lp : z₃_lp ≤ z₄_lp)
    (hρ64_lp : scale_lp * (((1 / 4 : ℝ) * Real.exp (-5 + (7 / 5 : ℝ) * wn_hi))
      * Real.exp ((2 / 5 : ℝ) * z_ld_lp)) ≤ 1 / 64)
    (haM4_lp : 2 * (((1 / 20 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi))
      * Real.exp ((2 / 5 : ℝ) * z₄_lp)) ≤ B_L - ((N : ℝ) * h) / scale_lp)
    (hρ64_out : scale_out * (((1 / 4 : ℝ) * Real.exp (-6 + 2 * wn_hi))
      * Real.exp ((2 / 5 : ℝ) * z_ld)) ≤ 1 / 64)
    (haM4_out : 2 * (((11 / 50 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi))
      * Real.exp ((2 / 5 : ℝ) * z₄)) ≤ A_out - ((M : ℝ) * δ) / scale_out) :
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        ∃ S_good ⊆ Finset.range N, N - m_drop ≤ S_good.card ∧
          ∀ idx ∈ S_good,
            0 < backlog (outageRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) i j)
              ((t₀ + ((idx + 1 : ℕ) : ℝ) * h)
                + backlog (linkPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) i j)
                    (t₀ + ((idx + 1 : ℕ) : ℝ) * h))}
      ≤ ENNReal.ofReal (
          linkPausedAddIncUB wn_hi lam_hi T₁ ((N : ℝ) * h) B_L scale_lp
            z_ld_lp z₁_lp z₂_lp z₃_lp z₄_lp
          + outageAllPosUB wn_lo wn_hi lam_hi T₁ A_out scale_out δ M k z_m z_ld z₁ z₂ z₃ z₄) := by
  classical
  let θ_of := sliceHyper θ_s
  let c_ld : ℝ := (1 / 4 : ℝ) * Real.exp (-6 + 2 * wn_hi)
  let c_m_lo : ℝ := (3 / 100 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_lo)
  let c_m : ℝ := (11 / 50 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi)
  let M_bar : ℝ := (1 / 4 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi + 2 / 25)
  let P_m : DynHyperCoord H R → Prop := fun c =>
    ∃ m : ℤ, c = ⟨.linkRegimeParam i j 7 m, rfl⟩ ∨ c = ⟨.linkRegimeParam i j 8 m, rfl⟩
  let P_ld : DynHyperCoord H R → Prop := fun c => ∃ m : ℤ, c = ⟨.linkRegimeParam i j 2 m, rfl⟩
  have hlp := condMeasure_linkPaused_backlog_add_inc_gt_le i j θ_s (t₀ := t₀) hwn_hi hlam_hi
    htame_lp (by positivity) hT₁ hscale_lp hzld_lp hz1_lp hz12_lp hz23_lp hz34_lp hρ64_lp haM4_lp
  have hout := condMeasure_twoPhase_k_or_4band_le
    (swCells := fun θ_d : DynHyperSpace H R => θ_d ⟨.swLinkCells i j, rfl⟩)
    (by simpa [hyperCoordLaw] using mp_dynHyper_coord (H := H) (R := R) ⟨.swLinkCells i j, rfl⟩)
    (swPath := fun θ_d => pausedPath (θ_d ⟨.swLinkCells i j, rfl⟩)) (fun _ => rfl)
    (lamSw := staticLinkSwRate θ_s i j) (PathSample.logNorm_pos _ _ _).le
    (w := fun θ_d m => PathSample.outageWeight (θ_of θ_d) i j m)
    (mean₁ := fun θ_d m => PathSample.outageMean₁ (θ_of θ_d) i j m)
    (mean₂ := fun θ_d m => PathSample.outageMean₂ (θ_of θ_d) i j m)
    (load := fun θ_d m u => PathSample.linkBlockLoad (θ_of θ_d) i j m u 1)
    (fun _ _ => sigmoid_pos _) (fun _ _ => sigmoid_lt_one _)
    (fun _ _ => PathSample.logNorm_pos _ _ _) (fun _ _ => PathSample.logNorm_pos _ _ _)
    (fun θ_d m => continuous_const.mul (continuous_softmaxLoad_fin2 (fun l => by
      fin_cases l
      · exact continuous_const.add (continuous_const.mul (continuous_tanh.comp
          ((continuous_stationaryPath 1 1 _).comp (continuous_id.div_const _))))
      · exact continuous_const.add (continuous_const.mul (continuous_tanh.comp
          ((continuous_stationaryPath 1 1 _).comp (continuous_id.div_const _))))) 1))
    (fun _ _ _ => mul_nonneg (by norm_num) (softmaxLoad_pos _ _).le)
    (fun m => measurable_sigmoid.comp (by
      show Measurable fun θ_d : DynHyperSpace H R =>
        3 / 2 - (1 / 3) * staticXiPairNet θ_s i j + (1 / 2) * θ_d ⟨.linkRegimeParam i j 9 m, rfl⟩
      exact measurable_const.add (measurable_const.mul
        (mp_dynHyper_coord ⟨.linkRegimeParam i j 9 m, rfl⟩).measurable)))
    (fun m => Real.continuous_exp.measurable.comp (by
      show Measurable fun θ_d : DynHyperSpace H R =>
        Real.log (30 / 1000) + (2 / 5) * staticXiPairNet θ_s i j
          + (2 / 5) * θ_d ⟨.linkRegimeParam i j 7 m, rfl⟩
      exact measurable_const.add (measurable_const.mul
        (mp_dynHyper_coord ⟨.linkRegimeParam i j 7 m, rfl⟩).measurable)))
    (fun m => Real.continuous_exp.measurable.comp (by
      show Measurable fun θ_d : DynHyperSpace H R =>
        Real.log (220 / 1000) + (2 / 5) * staticXiPairNet θ_s i j
          + (2 / 5) * θ_d ⟨.linkRegimeParam i j 8 m, rfl⟩
      exact measurable_const.add (measurable_const.mul
        (mp_dynHyper_coord ⟨.linkRegimeParam i j 8 m, rfl⟩).measurable)))
    (fun m => measurable_linkBlockLoad_ag θ_s i j m 1)
    (cell₁ := fun ω m => ω (.outageCells i j 0 m))
    (cell₂ := fun ω m => ω (.outageCells i j 1 m))
    (fun m => (mp_dyn_coord (.outageCells i j 0 m)).measurable)
    (fun m => (mp_dyn_coord (.outageCells i j 1 m)).measurable)
    (iIndepFun_dynCells_pair_slice (idx := fun ph m => .outageCells i j ph m)
      (fun _ _ => rfl) (fun a b hab => by
        rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; cases hab; rfl)
      _ _ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => measurable_id))
    (fun m => by simpa [dynCoordLaw] using mp_dyn_coord (H := H) (R := R) (.outageCells i j 0 m))
    (fun m => by simpa [dynCoordLaw] using mp_dyn_coord (H := H) (R := R) (.outageCells i j 1 m))
    (ρ_unif := 1 / 4) (M_bar := M_bar) (c_ld := c_ld) (σ_ld := 2 / 5) (c_m_lo := c_m_lo)
    (c_m := c_m) (σ_m := 2 / 5)
    (by norm_num) le_rfl (by dsimp only [M_bar]; positivity)
    (fun θ_d m u => by
      unfold PathSample.linkBlockLoad
      have h1 := softmaxLoad_le_one (a := fun l : Fin 2 =>
        if l = 0 then
          (-6 + (7 / 5) * PathSample.xiPairNet (θ_of θ_d) i j
              + (2 / 5) * θ_of θ_d (.linkRegimeParam i j 0 m))
            + sigmoid ((1 / 2) * θ_of θ_d (.linkRegimeParam i j 1 m))
              * Real.tanh (PathSample.linkGP (θ_of θ_d) i j 0 u)
        else
          (-7 + 2 * PathSample.xiPairNet (θ_of θ_d) i j
              + (2 / 5) * θ_of θ_d (.linkRegimeParam i j 2 m))
            + sigmoid ((1 / 2) * θ_of θ_d (.linkRegimeParam i j 3 m))
              * Real.tanh (PathSample.linkGP (θ_of θ_d) i j 1 u)) 1
      linarith)
    (by dsimp only [c_ld]; positivity) (by norm_num) (by dsimp only [c_m_lo]; positivity)
    (by dsimp only [c_m]; positivity) (by norm_num)
    (Z_ld := fun θ_d m => θ_d ⟨.linkRegimeParam i j 2 m, rfl⟩)
    (Z_m1 := fun θ_d m => θ_d ⟨.linkRegimeParam i j 7 m, rfl⟩)
    (Z_m2 := fun θ_d m => θ_d ⟨.linkRegimeParam i j 8 m, rfl⟩)
    (fun θ_d m u => by
      unfold PathSample.linkBlockLoad
      refine (mul_le_mul_of_nonneg_left (softmaxLoad_le_exp _ 1) (by norm_num)).trans ?_
      have h10 : ((1 : Fin 2) = 0) = False := by decide
      simp only [h10, ite_false]
      dsimp only [c_ld]; rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      have hst := sigmoid_mul_tanh_le_one
        ((1 / 2) * θ_of θ_d (.linkRegimeParam i j 3 m)) (PathSample.linkGP (θ_of θ_d) i j 1 u)
      have hwn : PathSample.xiPairNet (θ_of θ_d) i j ≤ wn_hi := hwn_hi
      have hz2 : θ_of θ_d (.linkRegimeParam i j 2 m) = θ_d ⟨.linkRegimeParam i j 2 m, rfl⟩ := rfl
      rw [hz2]; linarith)
    (fun θ_d m => by
      constructor
      · unfold PathSample.outageMean₁ PathSample.logNorm
        dsimp only [c_m_lo]; rw [mul_assoc, ← Real.exp_add, exp_log_mul_ag (by norm_num)]
        refine Real.exp_le_exp.mpr ?_
        have hlog : Real.log (3 / 100 : ℝ) = Real.log (30 / 1000 : ℝ) := by norm_num
        change _ ≤ Real.log (30 / 1000) + (2 / 5) * staticXiPairNet θ_s i j
          + (2 / 5) * θ_d ⟨.linkRegimeParam i j 7 m, rfl⟩
        rw [← hlog]; linarith
      · unfold PathSample.outageMean₂ PathSample.logNorm
        dsimp only [c_m_lo]; rw [mul_assoc, ← Real.exp_add, exp_log_mul_ag (by norm_num)]
        refine Real.exp_le_exp.mpr ?_
        have hlog : Real.log (3 / 100 : ℝ) ≤ Real.log (220 / 1000 : ℝ) :=
          Real.log_le_log (by norm_num) (by norm_num)
        change _ ≤ Real.log (220 / 1000) + (2 / 5) * staticXiPairNet θ_s i j
          + (2 / 5) * θ_d ⟨.linkRegimeParam i j 8 m, rfl⟩
        linarith)
    (fun θ_d m => by
      constructor
      · unfold PathSample.outageMean₁ PathSample.logNorm
        dsimp only [c_m]; rw [mul_assoc, ← Real.exp_add, exp_log_mul_ag (by norm_num)]
        refine Real.exp_le_exp.mpr ?_
        have hlog : Real.log (30 / 1000 : ℝ) ≤ Real.log (11 / 50 : ℝ) :=
          Real.log_le_log (by norm_num) (by norm_num)
        change Real.log (30 / 1000) + (2 / 5) * staticXiPairNet θ_s i j
          + (2 / 5) * θ_d ⟨.linkRegimeParam i j 7 m, rfl⟩ ≤ _
        linarith
      · unfold PathSample.outageMean₂ PathSample.logNorm
        dsimp only [c_m]; rw [mul_assoc, ← Real.exp_add, exp_log_mul_ag (by norm_num)]
        refine Real.exp_le_exp.mpr ?_
        have hlog : Real.log (220 / 1000 : ℝ) = Real.log (11 / 50 : ℝ) := by norm_num
        change Real.log (220 / 1000) + (2 / 5) * staticXiPairNet θ_s i j
          + (2 / 5) * θ_d ⟨.linkRegimeParam i j 8 m, rfl⟩ ≤ _
        rw [hlog]; linarith)
    P_m
    (fun u v u' => congrArg pausedPath (splitDynHyper_not_ag (fun ⟨_, h'⟩ => by
      rcases h' with h' | h' <;> exact absurd (congrArg Subtype.val h') (by simp)) u u' v))
    (fun m u v v' => by
      have h1 := splitDynHyper_yes_ag (P := P_m) ⟨m, Or.inl rfl⟩ u v v'
      have h2 := splitDynHyper_yes_ag (P := P_m) ⟨m, Or.inr rfl⟩ u v v'
      unfold PathSample.outageMean₁ PathSample.outageMean₂ PathSample.logNorm
      change Real.exp (Real.log (30 / 1000) + (2 / 5) * staticXiPairNet θ_s i j
          + (2 / 5) * (splitPiEquiv P_m (fun x : DynHyperCoord H R => x.1.Val)).symm (u, v)
              ⟨.linkRegimeParam i j 7 m, rfl⟩)
        + Real.exp (Real.log (220 / 1000) + (2 / 5) * staticXiPairNet θ_s i j
          + (2 / 5) * (splitPiEquiv P_m (fun x : DynHyperCoord H R => x.1.Val)).symm (u, v)
              ⟨.linkRegimeParam i j 8 m, rfl⟩) = _
      rw [h1, h2]; rfl)
    (fun m u v v' => splitDynHyper_yes_ag (P := P_m) ⟨m, Or.inl rfl⟩ u v v')
    (fun m u v v' => splitDynHyper_yes_ag (P := P_m) ⟨m, Or.inr rfl⟩ u v v')
    (fun m => by
      have hpt : ∀ θ_d : DynHyperSpace H R,
          ENNReal.ofReal (PathSample.outageMean₁ (θ_of θ_d) i j m
            + PathSample.outageMean₂ (θ_of θ_d) i j m)
          ≤ ENNReal.ofReal (((3 / 100 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi))
              * Real.exp ((2 / 5 : ℝ) * θ_d ⟨.linkRegimeParam i j 7 m, rfl⟩)
            + ((11 / 50 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi))
              * Real.exp ((2 / 5 : ℝ) * θ_d ⟨.linkRegimeParam i j 8 m, rfl⟩)) := fun θ_d => by
        refine ENNReal.ofReal_le_ofReal (add_le_add ?_ ?_)
        · unfold PathSample.outageMean₁ PathSample.logNorm
          rw [mul_assoc, ← Real.exp_add, exp_log_mul_ag (by norm_num)]
          refine Real.exp_le_exp.mpr ?_
          have hlog : Real.log (30 / 1000 : ℝ) = Real.log (3 / 100 : ℝ) := by norm_num
          change Real.log (30 / 1000) + (2 / 5) * staticXiPairNet θ_s i j
            + (2 / 5) * θ_d ⟨.linkRegimeParam i j 7 m, rfl⟩ ≤ _
          rw [hlog]; linarith
        · unfold PathSample.outageMean₂ PathSample.logNorm
          rw [mul_assoc, ← Real.exp_add, exp_log_mul_ag (by norm_num)]
          refine Real.exp_le_exp.mpr ?_
          have hlog : Real.log (220 / 1000 : ℝ) = Real.log (11 / 50 : ℝ) := by norm_num
          change Real.log (220 / 1000) + (2 / 5) * staticXiPairNet θ_s i j
            + (2 / 5) * θ_d ⟨.linkRegimeParam i j 8 m, rfl⟩ ≤ _
          rw [hlog]; linarith
      refine (lintegral_mono hpt).trans ?_
      refine (lintegral_logNorm_add_le
        (by simpa [hyperCoordLaw] using
          mp_dynHyper_coord (H := H) (R := R) ⟨.linkRegimeParam i j 7 m, rfl⟩)
        (by simpa [hyperCoordLaw] using
          mp_dynHyper_coord (H := H) (R := R) ⟨.linkRegimeParam i j 8 m, rfl⟩)
        (by positivity) (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
      dsimp only [M_bar]
      rw [← add_mul, mul_assoc, ← Real.exp_add]
      refine le_of_eq ?_; congr 1; · norm_num
      · congr 1; ring)
    (fun m => by
      simpa [hyperCoordLaw] using
        mp_dynHyper_coord (H := H) (R := R) ⟨.linkRegimeParam i j 7 m, rfl⟩)
    (fun m => by
      simpa [hyperCoordLaw] using
        mp_dynHyper_coord (H := H) (R := R) ⟨.linkRegimeParam i j 8 m, rfl⟩)
    P_ld
    (fun u v u' => congrArg pausedPath (splitDynHyper_not_ag (fun ⟨_, h'⟩ =>
      absurd (congrArg Subtype.val h') (by simp)) u u' v))
    (fun m u v u' => splitDynHyper_not_ag (fun ⟨_, h'⟩ => by
      have := congrArg Subtype.val h'; simp [HyperCoord.linkRegimeParam.injEq] at this) u u' v)
    (fun m u v u' => splitDynHyper_not_ag (fun ⟨_, h'⟩ => by
      have := congrArg Subtype.val h'; simp [HyperCoord.linkRegimeParam.injEq] at this) u u' v)
    (fun m u v v' => splitDynHyper_yes_ag (P := P_ld) ⟨m, rfl⟩ u v v')
    (fun m => by
      simpa [hyperCoordLaw] using
        mp_dynHyper_coord (H := H) (R := R) ⟨.linkRegimeParam i j 2 m, rfl⟩)
    (t₀ := t₀) (M := M) (k := k) hδ hT₁ hscale_out hzm hzld hz1 hz12 hz23 hz34 hρ64_out haM4_out
  have hmono_lp : ∀ q : DynHyperSpace H R × DynSpace H R,
      Monotone (linkPausedRaw (θ_of q.1) (extractDyn q.2) i j) := fun q =>
    switchedCoxRaw_twoPhase_monotone (pausedPath_zero _) (pausedPath_monotone _)
      (PathSample.logNorm_pos _ _ _).le
      (w := PathSample.linkPauseWeight (θ_of q.1) i j)
      (mean₁ := PathSample.linkPauseMean₁ (θ_of q.1) i j)
      (mean₂ := PathSample.linkPauseMean₂ (θ_of q.1) i j)
      (load := fun m u => PathSample.linkBlockLoad (θ_of q.1) i j m u 0)
      (fun _ => sigmoid_pos _) (fun _ => sigmoid_lt_one _)
      (fun _ => PathSample.logNorm_pos _ _ _) (fun _ => PathSample.logNorm_pos _ _ _)
      (fun m => continuous_const.mul (continuous_softmaxLoad_fin2 (fun l => by
        fin_cases l
        · exact continuous_const.add (continuous_const.mul (continuous_tanh.comp
            ((continuous_stationaryPath 1 1 _).comp (continuous_id.div_const _))))
        · exact continuous_const.add (continuous_const.mul (continuous_tanh.comp
            ((continuous_stationaryPath 1 1 _).comp (continuous_id.div_const _))))) 0))
      (fun _ _ => mul_nonneg (by norm_num) (softmaxLoad_pos _ _).le)
      (ρ := 1 / 4) (fun _ _ => by
        unfold PathSample.linkBlockLoad
        exact (mul_le_mul_of_nonneg_left (softmaxLoad_le_one _ 0) (by norm_num)).trans
          (by norm_num))
      (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
      (fun _ => pausedPath_monotone _) (fun _ => pausedPath_monotone _)
  have hmono_out : ∀ q : DynHyperSpace H R × DynSpace H R,
      Monotone (outageRaw (θ_of q.1) (extractDyn q.2) i j) := fun q =>
    switchedCoxRaw_twoPhase_monotone (pausedPath_zero _) (pausedPath_monotone _)
      (PathSample.logNorm_pos _ _ _).le
      (w := PathSample.outageWeight (θ_of q.1) i j)
      (mean₁ := PathSample.outageMean₁ (θ_of q.1) i j)
      (mean₂ := PathSample.outageMean₂ (θ_of q.1) i j)
      (load := fun m u => PathSample.linkBlockLoad (θ_of q.1) i j m u 1)
      (fun _ => sigmoid_pos _) (fun _ => sigmoid_lt_one _)
      (fun _ => PathSample.logNorm_pos _ _ _) (fun _ => PathSample.logNorm_pos _ _ _)
      (fun m => continuous_const.mul (continuous_softmaxLoad_fin2 (fun l => by
        fin_cases l
        · exact continuous_const.add (continuous_const.mul (continuous_tanh.comp
            ((continuous_stationaryPath 1 1 _).comp (continuous_id.div_const _))))
        · exact continuous_const.add (continuous_const.mul (continuous_tanh.comp
            ((continuous_stationaryPath 1 1 _).comp (continuous_id.div_const _))))) 1))
      (fun _ _ => mul_nonneg (by norm_num) (softmaxLoad_pos _ _).le)
      (ρ := 1 / 4) (fun _ _ => by
        unfold PathSample.linkBlockLoad
        exact (mul_le_mul_of_nonneg_left (softmaxLoad_le_one _ 1) (by norm_num)).trans
          (by norm_num))
      (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
      (fun _ => pausedPath_monotone _) (fun _ => pausedPath_monotone _)
  have hae : ({q : DynHyperSpace H R × DynSpace H R |
        ∃ S_good ⊆ Finset.range N, N - m_drop ≤ S_good.card ∧
          ∀ idx ∈ S_good,
            0 < backlog (outageRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) i j)
              ((t₀ + ((idx + 1 : ℕ) : ℝ) * h)
                + backlog (linkPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) i j)
                    (t₀ + ((idx + 1 : ℕ) : ℝ) * h))} : Set _)
      ≤ᵐ[condMeasure (H := H) (R := R)]
      ({q | B_L < backlog (linkPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) i j)
              t₀ + (linkPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) i j
                (t₀ + (N : ℝ) * h)
                - linkPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) i j t₀)}
        ∪ ({q | ∃ S ∈ (Finset.range M).powersetCard k,
              ∀ idx ∈ S, 0 < outageRaw (θ_of q.1) (extractDyn q.2) i j
                    (t₀ + ((idx + 1 : ℕ) : ℝ) * δ)
                - outageRaw (θ_of q.1) (extractDyn q.2) i j (t₀ + (idx : ℝ) * δ)}
          ∪ {q | Tame (outageRaw (θ_of q.1) (extractDyn q.2) i j)
              ∧ A_out < backlog (outageRaw (θ_of q.1) (extractDyn q.2) i j) t₀
                  + (outageRaw (θ_of q.1) (extractDyn q.2) i j (t₀ + (M : ℝ) * δ)
                    - outageRaw (θ_of q.1) (extractDyn q.2) i j t₀)})) := by
    filter_upwards [htame_lp, htame_out] with q htlp htout ⟨S_good, hSsub, hScard, hpos⟩
    by_cases hlp_gt : B_L < backlog (linkPausedRaw (extractHyper (assembleRaw θ_s q).1)
        (extractDyn q.2) i j) t₀
        + (linkPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) i j
            (t₀ + (N : ℝ) * h)
          - linkPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) i j t₀)
    · exact Or.inl hlp_gt
    · push Not at hlp_gt; right
      let J := (Finset.range M).filter fun idx =>
        0 < outageRaw (θ_of q.1) (extractDyn q.2) i j (t₀ + ((idx + 1 : ℕ) : ℝ) * δ)
          - outageRaw (θ_of q.1) (extractDyn q.2) i j (t₀ + (idx : ℝ) * δ)
      by_cases hJk : k ≤ J.card
      · left
        obtain ⟨S, hSJ, hSc⟩ := Finset.exists_subset_card_eq hJk
        exact ⟨S, Finset.mem_powersetCard.mpr ⟨hSJ.trans (Finset.filter_subset _ _), hSc⟩,
          fun idx hidx => (Finset.mem_filter.mp (hSJ hidx)).2⟩
      · push Not at hJk; right
        rw [sliceHyper_eq θ_s q] at htlp htout hlp_gt hpos
        have hdich := backlog_jittered_all_pos_dichotomy htlp (hmono_lp q) htout (hmono_out q)
          t₀ hh hδ hBL0 hN hk hcover hlp_gt hSsub hScard hpos hJk
        exact ⟨htout, lt_of_lt_of_le hA_lt hdich⟩
  refine (measure_mono_ae hae).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add hlp hout).trans ?_
  have hout_le : (staticLinkSwRate θ_s i j * ((M : ℝ) * δ) + 2 * Real.exp (-(z_m ^ 2 / 2))
        + ((((M : ℝ) * δ) * c_ld / (c_m_lo * Real.exp (-((2 / 5 : ℝ) * z_m)))) ^ k
            / (k.factorial : ℝ)) * Real.exp (((k : ℝ) * (2 / 5 : ℝ)) ^ 2 / 2))
      + (32 * (1 / 4 : ℝ) * M_bar / T₁
        + staticLinkSwRate θ_s i j * (T₁ + (M : ℝ) * δ
            + scale_out * (c_m * Real.exp ((2 / 5 : ℝ) * z₄)))
        + Real.exp (-(z_ld ^ 2 / 2)) + 2 * Real.exp (-(z₄ ^ 2 / 2))
        + (scale_out * c_ld * Real.exp ((2 / 5 : ℝ) ^ 2 / 2)) * 75 * (
            Real.exp (-(7 / 8 : ℝ) * (A_out - (M : ℝ) * δ / scale_out)
              / (c_m * Real.exp ((2 / 5 : ℝ) * z₁)))
            + 2 * Real.exp (-(z₁ ^ 2 / 2))
              * Real.exp (-(7 / 8 : ℝ) * (A_out - (M : ℝ) * δ / scale_out)
                / (c_m * Real.exp ((2 / 5 : ℝ) * z₂)))
            + 2 * Real.exp (-(z₂ ^ 2 / 2))
              * Real.exp (-(7 / 8 : ℝ) * (A_out - (M : ℝ) * δ / scale_out)
                / (c_m * Real.exp ((2 / 5 : ℝ) * z₃)))
            + 2 * Real.exp (-(z₃ ^ 2 / 2))
              * Real.exp (-(7 / 8 : ℝ) * (A_out - (M : ℝ) * δ / scale_out)
                / (c_m * Real.exp ((2 / 5 : ℝ) * z₄)))))
      ≤ outageAllPosUB wn_lo wn_hi lam_hi T₁ A_out scale_out δ M k z_m z_ld z₁ z₂ z₃ z₄ := by
    unfold outageAllPosUB; dsimp only [c_ld, c_m_lo, c_m, M_bar]
    have hM4_nn : 0 ≤ ((11 / 50 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi))
        * Real.exp ((2 / 5 : ℝ) * z₄) := by positivity
    have hsc_nn : 0 ≤ scale_out := le_trans zero_le_one hscale_out
    have h1 := mul_le_mul_of_nonneg_right hlam_hi (mul_nonneg (Nat.cast_nonneg M) hδ.le)
    have h2 := mul_le_mul_of_nonneg_right hlam_hi
      (add_nonneg (add_nonneg hT₁.le (mul_nonneg (Nat.cast_nonneg M) hδ.le))
        (mul_nonneg hsc_nn hM4_nn))
    linarith only [h1, h2]
  have hlp_nn : 0 ≤ linkPausedAddIncUB wn_hi lam_hi T₁ ((N : ℝ) * h) B_L scale_lp
      z_ld_lp z₁_lp z₂_lp z₃_lp z₄_lp := by
    unfold linkPausedAddIncUB; dsimp only
    have hlam0 : 0 ≤ lam_hi := le_trans (PathSample.logNorm_pos _ _ _).le hlam_hi
    have hsc0 : 0 ≤ scale_lp := le_trans zero_le_one hscale_lp
    have hM4_0 : 0 ≤ (1 / 20 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi)
        * Real.exp ((2 / 5 : ℝ) * z₄_lp) := by positivity
    have h1 : 0 ≤ 32 * (1 / 4 : ℝ) * ((3 / 50 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi + 2 / 25))
        / T₁ := by positivity
    have h2 : 0 ≤ lam_hi * (T₁ + (N : ℝ) * h + scale_lp * ((1 / 20 : ℝ)
        * Real.exp ((2 / 5 : ℝ) * wn_hi) * Real.exp ((2 / 5 : ℝ) * z₄_lp))) :=
      mul_nonneg hlam0
        (add_nonneg (add_nonneg hT₁.le (mul_nonneg (Nat.cast_nonneg N) hh.le))
          (mul_nonneg hsc0 hM4_0))
    have h3 : 0 ≤ Real.exp (-(z_ld_lp ^ 2 / 2)) + 2 * Real.exp (-(z₄_lp ^ 2 / 2)) := by positivity
    have h4 : 0 ≤ (scale_lp * ((1 / 4 : ℝ) * Real.exp (-5 + (7 / 5 : ℝ) * wn_hi))
        * Real.exp ((2 / 5 : ℝ) ^ 2 / 2)) * 75 := by positivity
    have h5 : 0 ≤ Real.exp (-(7 / 8 : ℝ) * (B_L - (N : ℝ) * h / scale_lp)
            / ((1 / 20 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi) * Real.exp ((2 / 5 : ℝ) * z₁_lp)))
          + 2 * Real.exp (-(z₁_lp ^ 2 / 2))
            * Real.exp (-(7 / 8 : ℝ) * (B_L - (N : ℝ) * h / scale_lp)
              / ((1 / 20 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi) * Real.exp ((2 / 5 : ℝ) * z₂_lp)))
          + 2 * Real.exp (-(z₂_lp ^ 2 / 2))
            * Real.exp (-(7 / 8 : ℝ) * (B_L - (N : ℝ) * h / scale_lp)
              / ((1 / 20 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi) * Real.exp ((2 / 5 : ℝ) * z₃_lp)))
          + 2 * Real.exp (-(z₃_lp ^ 2 / 2))
            * Real.exp (-(7 / 8 : ℝ) * (B_L - (N : ℝ) * h / scale_lp)
              / ((1 / 20 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi)
                * Real.exp ((2 / 5 : ℝ) * z₄_lp))) :=
      add_nonneg (add_nonneg (add_nonneg (Real.exp_pos _).le (by positivity)) (by positivity))
        (by positivity)
    have h45 := mul_nonneg h4 h5
    linarith only [h1, h2, h3, h45]
  have hout_nn : 0 ≤ outageAllPosUB wn_lo wn_hi lam_hi T₁ A_out scale_out δ M k
      z_m z_ld z₁ z₂ z₃ z₄ := by
    unfold outageAllPosUB; dsimp only
    have hlam0 : 0 ≤ lam_hi := le_trans (PathSample.logNorm_pos _ _ _).le hlam_hi
    have hsc0 : 0 ≤ scale_out := le_trans zero_le_one hscale_out
    have hM4_0 : 0 ≤ (11 / 50 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi)
        * Real.exp ((2 / 5 : ℝ) * z₄) := by positivity
    have h1 : 0 ≤ lam_hi * ((M : ℝ) * δ) :=
      mul_nonneg hlam0 (mul_nonneg (Nat.cast_nonneg M) hδ.le)
    have h2 : 0 ≤ 2 * Real.exp (-(z_m ^ 2 / 2)) := by positivity
    have h3 : 0 ≤ (((M : ℝ) * δ) * ((1 / 4 : ℝ) * Real.exp (-6 + 2 * wn_hi))
        / ((3 / 100 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_lo) * Real.exp (-((2 / 5 : ℝ) * z_m)))) ^ k
        / (k.factorial : ℝ) * Real.exp (((k : ℝ) * (2 / 5 : ℝ)) ^ 2 / 2) := by positivity
    have h4 : 0 ≤ 32 * (1 / 4 : ℝ) * ((1 / 4 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi + 2 / 25))
        / T₁ := by positivity
    have h5 : 0 ≤ lam_hi * (T₁ + (M : ℝ) * δ + scale_out * ((11 / 50 : ℝ)
        * Real.exp ((2 / 5 : ℝ) * wn_hi) * Real.exp ((2 / 5 : ℝ) * z₄))) :=
      mul_nonneg hlam0
        (add_nonneg (add_nonneg hT₁.le (mul_nonneg (Nat.cast_nonneg M) hδ.le))
          (mul_nonneg hsc0 hM4_0))
    have h6 : 0 ≤ Real.exp (-(z_ld ^ 2 / 2)) + 2 * Real.exp (-(z₄ ^ 2 / 2)) := by positivity
    have h7a : 0 ≤ (scale_out * ((1 / 4 : ℝ) * Real.exp (-6 + 2 * wn_hi))
        * Real.exp ((2 / 5 : ℝ) ^ 2 / 2)) * 75 := by positivity
    have h7b : 0 ≤ Real.exp (-(7 / 8 : ℝ) * (A_out - (M : ℝ) * δ / scale_out)
            / ((11 / 50 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi) * Real.exp ((2 / 5 : ℝ) * z₁)))
          + 2 * Real.exp (-(z₁ ^ 2 / 2))
            * Real.exp (-(7 / 8 : ℝ) * (A_out - (M : ℝ) * δ / scale_out)
              / ((11 / 50 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi) * Real.exp ((2 / 5 : ℝ) * z₂)))
          + 2 * Real.exp (-(z₂ ^ 2 / 2))
            * Real.exp (-(7 / 8 : ℝ) * (A_out - (M : ℝ) * δ / scale_out)
              / ((11 / 50 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi) * Real.exp ((2 / 5 : ℝ) * z₃)))
          + 2 * Real.exp (-(z₃ ^ 2 / 2))
            * Real.exp (-(7 / 8 : ℝ) * (A_out - (M : ℝ) * δ / scale_out)
              / ((11 / 50 : ℝ) * Real.exp ((2 / 5 : ℝ) * wn_hi)
                * Real.exp ((2 / 5 : ℝ) * z₄))) :=
      add_nonneg (add_nonneg (add_nonneg (Real.exp_pos _).le (by positivity)) (by positivity))
        (by positivity)
    have h7 := mul_nonneg h7a h7b
    linarith only [h1, h2, h3, h4, h5, h6, h7]
  refine (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hout_le)).trans ?_
  rw [← ENNReal.ofReal_add hlp_nn hout_nn]

end JitteredArqEscape

/-! ## Section 2: Uniform interval-sup pause, storm, and jitter bounds -/

section IntervalSupBounds

/-- Poisson Chernoff tail at `t = 1` for `pauseLaw c (Measure.dirac 1)`:
`pauseLaw c (Measure.dirac 1) (Set.Ici (M : ℝ)) ≤ exp (-M + c * (exp 1 - 1))`. -/
theorem pauseLaw_dirac1_Ici_le (c : ℝ≥0) (M : ℕ) :
    pauseLaw c (Measure.dirac (1 : ℝ)) (Set.Ici (M : ℝ))
      ≤ ENNReal.ofReal (Real.exp (-(M : ℝ) + (c : ℝ) * (Real.exp 1 - 1))) := by
  have hmgf : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp x) ∂(pauseLaw c (Measure.dirac (1 : ℝ)))
      = ENNReal.ofReal (Real.exp ((c : ℝ) * (Real.exp 1 - 1))) := by
    unfold pauseLaw
    rw [lintegral_sum_measure]
    let r : ℝ≥0 := c * ⟨Real.exp 1, (Real.exp_pos 1).le⟩
    have hterm : ∀ n : ℕ,
        ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp x)
            ∂(poissonMeasure c {n} • sumLaw (Measure.dirac (1 : ℝ)) n)
          = ENNReal.ofReal (Real.exp ((c : ℝ) * (Real.exp 1 - 1))
              * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n.factorial)) := by
      intro n
      have hsum_all : IsProbabilityMeasure (sumLaw (Measure.dirac (1 : ℝ)) n)
          ∧ ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp x) ∂(sumLaw (Measure.dirac (1 : ℝ)) n)
            = ENNReal.ofReal (Real.exp (n : ℝ)) := by
        induction n with
        | zero =>
          refine ⟨by unfold sumLaw; infer_instance, ?_⟩
          simp only [sumLaw, Nat.cast_zero]
          rw [lintegral_dirac' _ (Real.continuous_exp.measurable.ennreal_ofReal)]
        | succ m ih =>
          have : IsProbabilityMeasure (sumLaw (Measure.dirac (1 : ℝ)) m) := ih.1
          have hadd : Measurable fun p : ℝ × ℝ => p.1 + p.2 := measurable_fst.add measurable_snd
          have hmeas_prod : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (p.1 + p.2)) :=
            (Real.continuous_exp.measurable.comp hadd).ennreal_ofReal
          refine ⟨⟨by
            change ((sumLaw (Measure.dirac (1 : ℝ)) m).prod (Measure.dirac (1 : ℝ))).map
              (fun p : ℝ × ℝ => p.1 + p.2) Set.univ = 1
            rw [Measure.map_apply hadd MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩, ?_⟩
          change ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp x)
            ∂((sumLaw (Measure.dirac (1 : ℝ)) m).prod (Measure.dirac (1 : ℝ))).map
              (fun p : ℝ × ℝ => p.1 + p.2) = _
          rw [lintegral_map (Real.continuous_exp.measurable.ennreal_ofReal) hadd,
            lintegral_prod _ hmeas_prod.aemeasurable]
          have hinner : ∀ x : ℝ,
              ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (x + y)) ∂(Measure.dirac (1 : ℝ))
                = ENNReal.ofReal (Real.exp x) * ENNReal.ofReal (Real.exp 1) := fun x => by
            have hmy : Measurable fun y : ℝ => ENNReal.ofReal (Real.exp (x + y)) :=
              (Real.continuous_exp.measurable.comp
                (measurable_const.add measurable_id)).ennreal_ofReal
            rw [lintegral_dirac' _ hmy, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
          simp_rw [hinner]
          rw [lintegral_mul_const _ (Real.continuous_exp.measurable.ennreal_ofReal), ih.2,
            ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, Nat.cast_succ]
      rw [lintegral_smul_measure, hsum_all.2, smul_eq_mul, poissonMeasure_singleton]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hr : (r : ℝ) = (c : ℝ) * Real.exp 1 := rfl
      rw [hr, mul_pow, ← Real.exp_natCast_mul, mul_one]
      have hexp : Real.exp ((c : ℝ) * (Real.exp 1 - 1)) * Real.exp (-((c : ℝ) * Real.exp 1))
          = Real.exp (-(c : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (-(c : ℝ)) * (c : ℝ) ^ n / (n.factorial : ℝ) * Real.exp (n : ℝ)
          = (Real.exp (-(c : ℝ)) * ((c : ℝ) ^ n * Real.exp (n : ℝ))) / (n.factorial : ℝ) := by ring
        _ = (Real.exp ((c : ℝ) * (Real.exp 1 - 1)) * Real.exp (-((c : ℝ) * Real.exp 1))
              * ((c : ℝ) ^ n * Real.exp (n : ℝ))) / (n.factorial : ℝ) := by rw [hexp]
        _ = Real.exp ((c : ℝ) * (Real.exp 1 - 1))
              * (Real.exp (-((c : ℝ) * Real.exp 1))
                * ((c : ℝ) ^ n * Real.exp (n : ℝ)) / (n.factorial : ℝ)) := by ring
    simp_rw [hterm]
    have hhas := (hasSum_one_poissonMeasure r).mul_left (Real.exp ((c : ℝ) * (Real.exp 1 - 1)))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hhas.summable,
      hhas.tsum_eq, mul_one]
  have hsub : Set.Ici (M : ℝ) ⊆
      {x : ℝ | ENNReal.ofReal (Real.exp (M : ℝ)) ≤ ENNReal.ofReal (Real.exp x)} :=
    fun x hx => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hx)
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := pauseLaw c (Measure.dirac (1 : ℝ)))
    (Real.continuous_exp.measurable.ennreal_ofReal).aemeasurable
    (ENNReal.ofReal (Real.exp (M : ℝ)))
  have hmul : ENNReal.ofReal (Real.exp (M : ℝ))
        * pauseLaw c (Measure.dirac (1 : ℝ)) (Set.Ici (M : ℝ))
      ≤ ENNReal.ofReal (Real.exp ((c : ℝ) * (Real.exp 1 - 1))) :=
    (mul_le_mul_right (measure_mono hsub) _).trans (hmarkov.trans hmgf.le)
  calc pauseLaw c (Measure.dirac (1 : ℝ)) (Set.Ici (M : ℝ))
      = ENNReal.ofReal (Real.exp (-(M : ℝ)))
          * (ENNReal.ofReal (Real.exp (M : ℝ))
            * pauseLaw c (Measure.dirac (1 : ℝ)) (Set.Ici (M : ℝ))) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
          neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-(M : ℝ)))
          * ENNReal.ofReal (Real.exp ((c : ℝ) * (Real.exp 1 - 1))) :=
        mul_le_mul_right hmul _
    _ = ENNReal.ofReal (Real.exp (-(M : ℝ) + (c : ℝ) * (Real.exp 1 - 1))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]

/-- Generic uniform interval-sup tail for a `unitExp` coordinate indexed by
`⌊pausedPath (valCnt (ω cCnt)) (clk θ_d t)⌋` across all `t ∈ [t₀, t₀ + W]`:
for any deterministic clock-increment cap `C_hi ≥ 0` and integer `M : ℕ`:
`P(∃ t ∈ [t₀, t₀ + W], u < ω (cExp ⌊...⌋))`
`≤ P(clk(t₀+W) - clk t₀ > C_hi) + exp(-M + C_hi*(e-1)) + (M + 1) * exp(-u)`. -/
theorem condMeasure_randomIdx_interval_unitExp_gt_le
    {clk : DynHyperSpace H R → Time → Time}
    (hclk_mono : ∀ θ_d, Monotone (clk θ_d))
    (hclk_m : ∀ t, Measurable fun θ_d => clk θ_d t)
    (cCnt : DynCoord H R) (valCnt : cCnt.Val → Cells) (hCnt_m : Measurable valCnt)
    (hCnt_law : Measure.map valCnt (dynCoordLaw cCnt) = cellsLaw 1 (Measure.dirac (1 : ℝ)))
    (cExp : ℤ → DynCoord H R) (valExp : ∀ k, (cExp k).Val → ℝ)
    (hExp_m : ∀ k, Measurable (valExp k))
    (hExp_law : ∀ k, Measure.map (valExp k) (dynCoordLaw (cExp k)) = unitExp)
    (hdisj : ∀ k, cCnt ≠ cExp k)
    {t₀ W C_hi u : ℝ} (_hW : 0 ≤ W) (hChi : 0 ≤ C_hi) (hu : 0 ≤ u) (M : ℕ) :
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        ∃ t ∈ Set.Icc t₀ (t₀ + W),
          u < valExp ⌊pausedPath (valCnt (q.2 cCnt)) (clk q.1 t)⌋
                (q.2 (cExp ⌊pausedPath (valCnt (q.2 cCnt)) (clk q.1 t)⌋))}
      ≤ dynHyperMeasure {θ_d : DynHyperSpace H R | C_hi < clk θ_d (t₀ + W) - clk θ_d t₀}
        + ENNReal.ofReal (Real.exp (-(M : ℝ) + C_hi * (Real.exp 1 - 1))
            + ((M + 1 : ℕ) : ℝ) * Real.exp (-u)) := by
  let E_clk : Set (DynHyperSpace H R) := {θ_d | C_hi < clk θ_d (t₀ + W) - clk θ_d t₀}
  let E_cnt : Set (DynHyperSpace H R × DynSpace H R) :=
    {q | (M : ℝ) ≤ pausedPath (valCnt (q.2 cCnt)) (clk q.1 t₀ + C_hi)
                   - pausedPath (valCnt (q.2 cCnt)) (clk q.1 t₀)}
  let E_exp : ℕ → Set (DynHyperSpace H R × DynSpace H R) := fun j =>
    {q | u < valExp (⌊pausedPath (valCnt (q.2 cCnt)) (clk q.1 t₀)⌋ + (j : ℤ))
              (q.2 (cExp (⌊pausedPath (valCnt (q.2 cCnt)) (clk q.1 t₀)⌋ + (j : ℤ))))}
  have hsub : {q : DynHyperSpace H R × DynSpace H R |
        ∃ t ∈ Set.Icc t₀ (t₀ + W),
          u < valExp ⌊pausedPath (valCnt (q.2 cCnt)) (clk q.1 t)⌋
                (q.2 (cExp ⌊pausedPath (valCnt (q.2 cCnt)) (clk q.1 t)⌋))}
      ⊆ (E_clk ×ˢ Set.univ) ∪ (E_cnt ∪ ⋃ j ∈ Finset.range (M + 1), E_exp j) := by
    intro q ⟨t, ht, hgt⟩
    by_cases hc : q.1 ∈ E_clk
    · exact Or.inl ⟨hc, Set.mem_univ _⟩
    · right
      by_cases hMge : (M : ℝ) ≤ pausedPath (valCnt (q.2 cCnt)) (clk q.1 t₀ + C_hi)
          - pausedPath (valCnt (q.2 cCnt)) (clk q.1 t₀)
      · exact Or.inl hMge
      · push Not at hMge; right
        have hct_lo : clk q.1 t₀ ≤ clk q.1 t := hclk_mono q.1 ht.1
        have hct_hi : clk q.1 t ≤ clk q.1 t₀ + C_hi := by
          have := hclk_mono q.1 ht.2
          simp only [E_clk, Set.mem_ofPred_eq, not_lt] at hc; linarith
        have hp_lo : pausedPath (valCnt (q.2 cCnt)) (clk q.1 t₀)
            ≤ pausedPath (valCnt (q.2 cCnt)) (clk q.1 t) := pausedPath_monotone _ hct_lo
        have hp_hi : pausedPath (valCnt (q.2 cCnt)) (clk q.1 t)
            ≤ pausedPath (valCnt (q.2 cCnt)) (clk q.1 t₀ + C_hi) := pausedPath_monotone _ hct_hi
        let k₀ : ℤ := ⌊pausedPath (valCnt (q.2 cCnt)) (clk q.1 t₀)⌋
        let kt : ℤ := ⌊pausedPath (valCnt (q.2 cCnt)) (clk q.1 t)⌋
        have hkt_ge : k₀ ≤ kt := Int.floor_mono hp_lo
        have hkt_lt : kt < k₀ + ((M + 1 : ℕ) : ℤ) := by
          have h1 : (kt : ℝ) ≤ pausedPath (valCnt (q.2 cCnt)) (clk q.1 t) := Int.floor_le _
          have h2 : pausedPath (valCnt (q.2 cCnt)) (clk q.1 t₀) < (k₀ : ℝ) + 1 :=
            Int.lt_floor_add_one _
          have hreal : (kt : ℝ) < (k₀ : ℝ) + ((M + 1 : ℕ) : ℝ) := by push_cast; linarith
          exact_mod_cast hreal
        refine Set.mem_biUnion (Finset.mem_range.mpr (show (kt - k₀).toNat < M + 1 by omega)) ?_
        have hidx_eq : k₀ + (((kt - k₀).toNat : ℕ) : ℤ) = kt := by omega
        show u < valExp (k₀ + (((kt - k₀).toNat : ℕ) : ℤ))
          (q.2 (cExp (k₀ + (((kt - k₀).toNat : ℕ) : ℤ))))
        rw [hidx_eq]; exact hgt
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add le_rfl ((measure_union_le _ _).trans
    (add_le_add le_rfl (measure_biUnion_finset_le _ _)))).trans ?_
  have hP_clk : condMeasure (E_clk ×ˢ Set.univ) = dynHyperMeasure E_clk := by
    unfold condMeasure; rw [Measure.prod_prod, measure_univ, mul_one]
  have hm_cnt : Measurable fun ω : DynSpace H R => valCnt (ω cCnt) :=
    hCnt_m.comp (mp_dyn_coord cCnt).measurable
  have hP_cnt : condMeasure E_cnt
      ≤ ENNReal.ofReal (Real.exp (-(M : ℝ) + C_hi * (Real.exp 1 - 1))) := by
    have hm_diff : Measurable fun q : DynHyperSpace H R × DynSpace H R =>
        pausedPath (valCnt (q.2 cCnt)) (clk q.1 t₀ + C_hi)
          - pausedPath (valCnt (q.2 cCnt)) (clk q.1 t₀) :=
      (measurable_pausedPath_uncurry.comp
        ((hm_cnt.comp measurable_snd).prodMk
          (((hclk_m t₀).add measurable_const).comp measurable_fst))).sub
      (measurable_pausedPath_uncurry.comp
        ((hm_cnt.comp measurable_snd).prodMk ((hclk_m t₀).comp measurable_fst)))
    have hE_meas : MeasurableSet E_cnt := measurableSet_le measurable_const hm_diff
    unfold condMeasure; rw [Measure.prod_apply hE_meas]
    have hfiber : ∀ θ_d : DynHyperSpace H R,
        dynMeasure (Prod.mk θ_d ⁻¹' E_cnt)
          ≤ ENNReal.ofReal (Real.exp (-(M : ℝ) + C_hi * (Real.exp 1 - 1))) := fun θ_d => by
      have hmp := mp_dyn_coord (H := H) (R := R) cCnt
      have hmp' : MeasurePreserving (fun ω : DynSpace H R => valCnt (ω cCnt))
          dynMeasure (cellsLaw 1 (Measure.dirac (1 : ℝ))) := by
        refine ⟨hm_cnt, ?_⟩
        have hcomp : (fun ω : DynSpace H R => valCnt (ω cCnt))
            = valCnt ∘ (fun ω : DynSpace H R => ω cCnt) := rfl
        rw [hcomp, ← Measure.map_map hCnt_m hmp.measurable, hmp.map_eq, hCnt_law]
      have hdir0 : Measure.dirac (1 : ℝ) (Set.Iic (0 : ℝ)) = 0 := by simp
      have hlaw := hasLaw_pausedPath_sub 1 (Measure.dirac (1 : ℝ)) hdir0
        (show clk θ_d t₀ ≤ clk θ_d t₀ + C_hi by linarith)
      have hm_sub : Measurable fun c : Cells =>
          pausedPath c (clk θ_d t₀ + C_hi) - pausedPath c (clk θ_d t₀) :=
        (measurable_pausedPath _).sub (measurable_pausedPath _)
      have hmap : Measure.map (fun ω : DynSpace H R =>
            pausedPath (valCnt (ω cCnt)) (clk θ_d t₀ + C_hi)
              - pausedPath (valCnt (ω cCnt)) (clk θ_d t₀)) dynMeasure
          = pauseLaw (Real.toNNReal (1 * (clk θ_d t₀ + C_hi - clk θ_d t₀)))
              (Measure.dirac (1 : ℝ)) := by
        have hcomp : (fun ω : DynSpace H R =>
              pausedPath (valCnt (ω cCnt)) (clk θ_d t₀ + C_hi)
                - pausedPath (valCnt (ω cCnt)) (clk θ_d t₀))
            = (fun c : Cells => pausedPath c (clk θ_d t₀ + C_hi) - pausedPath c (clk θ_d t₀))
              ∘ (fun ω : DynSpace H R => valCnt (ω cCnt)) := rfl
        rw [hcomp, ← Measure.map_map hm_sub hmp'.measurable, hmp'.map_eq]
        exact hlaw.map_eq
      change dynMeasure ((fun ω : DynSpace H R =>
        pausedPath (valCnt (ω cCnt)) (clk θ_d t₀ + C_hi)
          - pausedPath (valCnt (ω cCnt)) (clk θ_d t₀)) ⁻¹' Set.Ici (M : ℝ)) ≤ _
      have hm_tot : Measurable fun ω : DynSpace H R =>
          pausedPath (valCnt (ω cCnt)) (clk θ_d t₀ + C_hi)
            - pausedPath (valCnt (ω cCnt)) (clk θ_d t₀) := hm_sub.comp hmp'.measurable
      rw [← Measure.map_apply hm_tot measurableSet_Ici, hmap]
      refine (pauseLaw_dirac1_Ici_le _ M).trans (ENNReal.ofReal_le_ofReal ?_)
      have heq : (1 : ℝ) * (clk θ_d t₀ + C_hi - clk θ_d t₀) = C_hi := by ring
      rw [Real.coe_toNNReal _ (by rw [heq]; exact hChi), heq]
    calc ∫⁻ θ_d, dynMeasure (Prod.mk θ_d ⁻¹' E_cnt) ∂dynHyperMeasure
        ≤ ∫⁻ _θ_d, ENNReal.ofReal (Real.exp (-(M : ℝ) + C_hi * (Real.exp 1 - 1)))
            ∂dynHyperMeasure := lintegral_mono hfiber
      _ = ENNReal.ofReal (Real.exp (-(M : ℝ) + C_hi * (Real.exp 1 - 1))) := by
          rw [lintegral_const, measure_univ, mul_one]
  have hP_exp : ∀ j ∈ Finset.range (M + 1),
      condMeasure (E_exp j) ≤ ENNReal.ofReal (Real.exp (-u)) :=
    fun j _ => by
      have hm_idx : Measurable fun q : DynHyperSpace H R × DynSpace H R =>
          ⌊pausedPath (valCnt (q.2 cCnt)) (clk q.1 t₀)⌋ + (j : ℤ) :=
        (Int.measurable_floor.comp (measurable_pausedPath_uncurry.comp
          ((hm_cnt.comp measurable_snd).prodMk ((hclk_m t₀).comp measurable_fst)))).add
          measurable_const
      have hEm : MeasurableSet (E_exp j) := by
        have heq : E_exp j = ⋃ k : ℤ,
            ({q : DynHyperSpace H R × DynSpace H R |
                ⌊pausedPath (valCnt (q.2 cCnt)) (clk q.1 t₀)⌋ + (j : ℤ) = k}
              ∩ {q | u < valExp k (q.2 (cExp k))}) := by ext q; simp [E_exp]
        rw [heq]
        exact MeasurableSet.iUnion fun k =>
          ((measurableSet_singleton k).preimage hm_idx).inter
            (measurableSet_lt measurable_const
              (((hExp_m k).comp (mp_dyn_coord (cExp k)).measurable).comp measurable_snd))
      unfold condMeasure; rw [Measure.prod_apply hEm]
      have hfib : ∀ θ_d : DynHyperSpace H R,
          dynMeasure (Prod.mk θ_d ⁻¹' E_exp j) ≤ ENNReal.ofReal (Real.exp (-u)) := fun θ_d => by
        let P : DynCoord H R → Prop := fun c => ∃ k : ℤ, c = cExp k
        classical
        let idxOf : DynSpace H R → ℤ := fun ω =>
          ⌊pausedPath (valCnt (ω cCnt)) (clk θ_d t₀)⌋ + (j : ℤ)
        have hidx_m : Measurable idxOf :=
          (Int.measurable_floor.comp ((measurable_pausedPath (clk θ_d t₀)).comp hm_cnt)).add
            measurable_const
        let A : ℤ → Set (DynSpace H R) := fun k => {ω | u < valExp k (ω (cExp k))}
        have hAm : ∀ k, MeasurableSet (A k) := fun k =>
          measurableSet_lt measurable_const ((hExp_m k).comp (mp_dyn_coord (cExp k)).measurable)
        refine dynMeasure_set_at_idx_le hidx_m P hAm
          (fun u1 v u2 => by
            have hnot : ¬ P cCnt := fun ⟨k, hk⟩ => hdisj k hk
            have h1 : (splitPiEquiv P (fun d : DynCoord H R => d.Val)).symm (u1, v) cCnt
                = v ⟨cCnt, hnot⟩ := dite_eq_right hnot
            have h2 : (splitPiEquiv P (fun d : DynCoord H R => d.Val)).symm (u2, v) cCnt
                = v ⟨cCnt, hnot⟩ := dite_eq_right hnot
            dsimp only [idxOf]; rw [h1.trans h2.symm])
          (fun k u1 v1 v2 => by
            have hy : P (cExp k) := ⟨k, rfl⟩
            have h1 : (splitPiEquiv P (fun d : DynCoord H R => d.Val)).symm (u1, v1) (cExp k)
                = u1 ⟨cExp k, hy⟩ := dite_eq_left hy
            have h2 : (splitPiEquiv P (fun d : DynCoord H R => d.Val)).symm (u1, v2) (cExp k)
                = u1 ⟨cExp k, hy⟩ := dite_eq_left hy
            simp only [A, Set.mem_ofPred_eq, h1.trans h2.symm])
          (fun k => ?_)
        have hmp := mp_dyn_coord (H := H) (R := R) (cExp k)
        have hmp' : MeasurePreserving (fun ω : DynSpace H R => valExp k (ω (cExp k)))
            dynMeasure unitExp := by
          refine ⟨(hExp_m k).comp hmp.measurable, ?_⟩
          have hcomp : (fun ω : DynSpace H R => valExp k (ω (cExp k)))
              = valExp k ∘ (fun ω : DynSpace H R => ω (cExp k)) := rfl
          rw [hcomp, ← Measure.map_map (hExp_m k) hmp.measurable, hmp.map_eq, hExp_law k]
        change dynMeasure ((fun ω : DynSpace H R => valExp k (ω (cExp k))) ⁻¹' Set.Ioi u) ≤ _
        rw [hmp'.measure_preimage measurableSet_Ioi.nullMeasurableSet]
        exact (unitExp_Ioi_eq hu).le
      calc ∫⁻ θ_d, dynMeasure (Prod.mk θ_d ⁻¹' E_exp j) ∂dynHyperMeasure
          ≤ ∫⁻ _θ_d, ENNReal.ofReal (Real.exp (-u)) ∂dynHyperMeasure := lintegral_mono hfib
        _ = ENNReal.ofReal (Real.exp (-u)) := by rw [lintegral_const, measure_univ, mul_one]
  rw [hP_clk]
  have hsum : ∑ j ∈ Finset.range (M + 1), condMeasure (E_exp j)
      ≤ ENNReal.ofReal (((M + 1 : ℕ) : ℝ) * Real.exp (-u)) := by
    calc ∑ j ∈ Finset.range (M + 1), condMeasure (E_exp j)
        ≤ ∑ _j ∈ Finset.range (M + 1), ENNReal.ofReal (Real.exp (-u)) := Finset.sum_le_sum hP_exp
      _ = ((M + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-u)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ENNReal.ofReal (((M + 1 : ℕ) : ℝ) * Real.exp (-u)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine add_le_add le_rfl ((add_le_add hP_cnt hsum).trans ?_)
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (by positivity)]

/-- Helper: if `∃ t ∈ [t₀, t₀ + W], 0 < backlog X t`, then for any `h₀ > 0`, EITHER
`0 < X (t₀ + W) - X (t₀ - h₀)` OR `h₀ ≤ backlog X (t₀ - h₀) + (X (t₀ + W) - X (t₀ - h₀))`. -/
theorem backlog_interval_pos_dichotomy {X : Time → ℝ} (ht : Tame X) (hm : Monotone X)
    {t₀ W h₀ : ℝ} (hW : 0 ≤ W) (hh₀ : 0 < h₀)
    (hpos : ∃ t ∈ Set.Icc t₀ (t₀ + W), 0 < backlog X t) :
    0 < X (t₀ + W) - X (t₀ - h₀)
      ∨ h₀ ≤ backlog X (t₀ - h₀) + (X (t₀ + W) - X (t₀ - h₀)) := by
  by_cases hinc : 0 < X (t₀ + W) - X (t₀ - h₀)
  · exact Or.inl hinc
  · push Not at hinc; right
    rcases hpos with ⟨t, ⟨ht1, ht2⟩, hbl⟩
    have hstep := backlog_le_max_sub_add ht hm (show t₀ - h₀ ≤ t by linarith)
    have hXt : X t - X (t₀ - h₀) ≤ 0 := by linarith [hm ht2]
    have hpos_sub : 0 < backlog X (t₀ - h₀) - (t - (t₀ - h₀)) := by
      by_contra hle; push Not at hle
      rw [max_eq_right hle] at hstep; linarith
    rw [max_eq_left hpos_sub.le] at hstep
    have hXnn : 0 ≤ X (t₀ + W) - X (t₀ - h₀) := sub_nonneg.mpr (hm (by linarith))
    linarith

private theorem measurable_hostBlockLoad_ag (θ_s : StaticHyperSpace H R)
    (h : H) (m : ℤ) (k : Fin 2) :
    Measurable fun p : DynHyperSpace H R × Time =>
      PathSample.hostBlockLoad (sliceHyper θ_s p.1) h m p.2 k := by
  have hgp : ∀ idx : Fin 4,
      Measurable fun p : DynHyperSpace H R × Time =>
        PathSample.hostGP (sliceHyper θ_s p.1) h idx p.2 := fun idx => by
    have hcomp : (fun p : DynHyperSpace H R × Time =>
          PathSample.hostGP (sliceHyper θ_s p.1) h idx p.2)
        = (fun q : (ℝ≥0 → ℝ) × Time => stationaryPath 1 1 q.1 q.2)
          ∘ fun p : DynHyperSpace H R × Time =>
            (p.1 ⟨.hostModGP h idx, rfl⟩,
              p.2 / PathSample.logNorm (Real.log 120) (3 / 5) (θ_s ⟨.hostModTimeG h idx, rfl⟩)) :=
      rfl
    rw [hcomp]
    exact (measurable_stationaryPath_uncurry 1 1).comp
      (((mp_dynHyper_coord ⟨.hostModGP h idx, rfl⟩).measurable.comp measurable_fst).prodMk
        (measurable_snd.div_const _))
  have ha : ∀ l : Fin 2, Measurable fun p : DynHyperSpace H R × Time =>
      if l = 0 then
        (-7 + (3 / 2) * staticXiOs θ_s h + (2 / 5) * p.1 ⟨.hostRegimeParam h 0 m, rfl⟩)
          + sigmoid ((1 / 2) * p.1 ⟨.hostRegimeParam h 1 m, rfl⟩)
            * Real.tanh (PathSample.hostGP (sliceHyper θ_s p.1) h 0 p.2)
      else
        (-65 / 10 + 2 * staticXiNet θ_s h + (2 / 5) * p.1 ⟨.hostRegimeParam h 2 m, rfl⟩)
          + sigmoid ((1 / 2) * p.1 ⟨.hostRegimeParam h 3 m, rfl⟩)
            * Real.tanh (PathSample.hostGP (sliceHyper θ_s p.1) h 1 p.2) := fun l => by
    fin_cases l
    · exact ((measurable_const.add (measurable_const.mul
        ((mp_dynHyper_coord ⟨.hostRegimeParam h 0 m, rfl⟩).measurable.comp measurable_fst))).add
        ((measurable_sigmoid.comp (measurable_const.mul
          ((mp_dynHyper_coord ⟨.hostRegimeParam h 1 m, rfl⟩).measurable.comp
            measurable_fst))).mul (continuous_tanh.measurable.comp (hgp 0))))
    · exact ((measurable_const.add (measurable_const.mul
        ((mp_dynHyper_coord ⟨.hostRegimeParam h 2 m, rfl⟩).measurable.comp measurable_fst))).add
        ((measurable_sigmoid.comp (measurable_const.mul
          ((mp_dynHyper_coord ⟨.hostRegimeParam h 3 m, rfl⟩).measurable.comp
            measurable_fst))).mul (continuous_tanh.measurable.comp (hgp 1))))
  have heq : (fun p : DynHyperSpace H R × Time =>
        PathSample.hostBlockLoad (sliceHyper θ_s p.1) h m p.2 k)
      = fun p => (1 / 4 : ℝ) * (Real.exp (
          if k = 0 then
            (-7 + (3 / 2) * staticXiOs θ_s h + (2 / 5) * p.1 ⟨.hostRegimeParam h 0 m, rfl⟩)
              + sigmoid ((1 / 2) * p.1 ⟨.hostRegimeParam h 1 m, rfl⟩)
                * Real.tanh (PathSample.hostGP (sliceHyper θ_s p.1) h 0 p.2)
          else
            (-65 / 10 + 2 * staticXiNet θ_s h + (2 / 5) * p.1 ⟨.hostRegimeParam h 2 m, rfl⟩)
              + sigmoid ((1 / 2) * p.1 ⟨.hostRegimeParam h 3 m, rfl⟩)
                * Real.tanh (PathSample.hostGP (sliceHyper θ_s p.1) h 1 p.2))
        / (1 + (Real.exp ((-7 + (3 / 2) * staticXiOs θ_s h
            + (2 / 5) * p.1 ⟨.hostRegimeParam h 0 m, rfl⟩)
            + sigmoid ((1 / 2) * p.1 ⟨.hostRegimeParam h 1 m, rfl⟩)
              * Real.tanh (PathSample.hostGP (sliceHyper θ_s p.1) h 0 p.2))
          + Real.exp ((-65 / 10 + 2 * staticXiNet θ_s h
            + (2 / 5) * p.1 ⟨.hostRegimeParam h 2 m, rfl⟩)
            + sigmoid ((1 / 2) * p.1 ⟨.hostRegimeParam h 3 m, rfl⟩)
              * Real.tanh (PathSample.hostGP (sliceHyper θ_s p.1) h 1 p.2))))) := by
    funext p; unfold PathSample.hostBlockLoad softmaxLoad; simp_rw [Fin.sum_univ_two]; rfl
  rw [heq]
  exact measurable_const.mul ((Real.continuous_exp.measurable.comp (ha k)).div
    (measurable_const.add ((Real.continuous_exp.measurable.comp (ha 0)).add
      (Real.continuous_exp.measurable.comp (ha 1)))))

/-- **Uniform interval-sup OS-pause positivity bound on `[t₀, t₀ + W]`:**
uses `hostPausedPosUB` directly with slot width `h₀ + W` and threshold `A < h₀`! -/
theorem condMeasure_hostPaused_interval_pos_le (h_host : H) (θ_s : StaticHyperSpace H R)
    {xi_lo xi_hi lam_hi T₁ A scale h₀ W z_m z_ld z₁ z₂ z₃ z₄ : ℝ} {t₀ : Time}
    (hxi_lo : xi_lo ≤ staticXiOs θ_s h_host) (hxi_hi : staticXiOs θ_s h_host ≤ xi_hi)
    (hlam_hi : staticHostSwRate θ_s h_host ≤ lam_hi)
    (htame : ∀ᵐ q ∂(condMeasure (H := H) (R := R)),
      Tame (hostPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) h_host))
    (hW : 0 ≤ W) (hh₀ : 0 < h₀) (hT₁ : 0 < T₁) (hscale : 1 ≤ scale) (hA_lt : A < h₀)
    (hzm : 0 ≤ z_m) (hzld : 0 ≤ z_ld) (hz1 : 0 ≤ z₁) (hz12 : z₁ ≤ z₂)
    (hz23 : z₂ ≤ z₃) (hz34 : z₃ ≤ z₄)
    (hρ64 : scale * (((1 / 4 : ℝ) * Real.exp (-6 + (3 / 2 : ℝ) * xi_hi))
      * Real.exp ((2 / 5 : ℝ) * z_ld)) ≤ 1 / 64)
    (haM4 : 2 * (((3 / 250 : ℝ) * Real.exp ((3 / 5 : ℝ) * xi_hi))
      * Real.exp ((2 / 5 : ℝ) * z₄)) ≤ A - (h₀ + W) / scale) :
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        ∃ t ∈ Set.Icc t₀ (t₀ + W),
          0 < backlog (hostPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) h_host)
            t}
      ≤ ENNReal.ofReal (hostPausedPosUB xi_lo xi_hi lam_hi T₁ A scale (h₀ + W)
          z_m z_ld z₁ z₂ z₃ z₄) := by
  let θ_of := sliceHyper θ_s
  let c_ld : ℝ := (1 / 4 : ℝ) * Real.exp (-6 + (3 / 2 : ℝ) * xi_hi)
  let c_m_lo : ℝ := (1 / 500 : ℝ) * Real.exp ((3 / 5 : ℝ) * xi_lo)
  let c_m : ℝ := (3 / 250 : ℝ) * Real.exp ((3 / 5 : ℝ) * xi_hi)
  let M_bar : ℝ := (7 / 500 : ℝ) * Real.exp ((3 / 5 : ℝ) * xi_hi + 2 / 25)
  let P_m : DynHyperCoord H R → Prop := fun c =>
    ∃ m : ℤ, c = ⟨.hostRegimeParam h_host 4 m, rfl⟩ ∨ c = ⟨.hostRegimeParam h_host 5 m, rfl⟩
  let P_ld : DynHyperCoord H R → Prop := fun c => ∃ m : ℤ, c = ⟨.hostRegimeParam h_host 0 m, rfl⟩
  classical
  have hmain := condMeasure_twoPhase_k_or_4band_le
    (swCells := fun θ_d : DynHyperSpace H R => θ_d ⟨.swHostCells h_host, rfl⟩)
    (by simpa [hyperCoordLaw] using
      mp_dynHyper_coord (H := H) (R := R) ⟨.swHostCells h_host, rfl⟩)
    (swPath := fun θ_d => pausedPath (θ_d ⟨.swHostCells h_host, rfl⟩)) (fun _ => rfl)
    (lamSw := staticHostSwRate θ_s h_host) (PathSample.logNorm_pos _ _ _).le
    (w := fun θ_d m => PathSample.hostPauseWeight (θ_of θ_d) h_host m)
    (mean₁ := fun θ_d m => PathSample.hostPauseMean₁ (θ_of θ_d) h_host m)
    (mean₂ := fun θ_d m => PathSample.hostPauseMean₂ (θ_of θ_d) h_host m)
    (load := fun θ_d m u => PathSample.hostBlockLoad (θ_of θ_d) h_host m u 0)
    (fun _ _ => sigmoid_pos _) (fun _ _ => sigmoid_lt_one _)
    (fun _ _ => PathSample.logNorm_pos _ _ _) (fun _ _ => PathSample.logNorm_pos _ _ _)
    (fun θ_d m => continuous_const.mul (continuous_softmaxLoad_fin2 (fun l => by
      fin_cases l
      · exact continuous_const.add (continuous_const.mul (continuous_tanh.comp
          ((continuous_stationaryPath 1 1 _).comp (continuous_id.div_const _))))
      · exact continuous_const.add (continuous_const.mul (continuous_tanh.comp
          ((continuous_stationaryPath 1 1 _).comp (continuous_id.div_const _))))) 0))
    (fun _ _ _ => mul_nonneg (by norm_num) (softmaxLoad_pos _ _).le)
    (fun m => measurable_sigmoid.comp (measurable_const.add (measurable_const.mul
      (mp_dynHyper_coord ⟨.hostRegimeParam h_host 6 m, rfl⟩).measurable)))
    (fun m => Real.continuous_exp.measurable.comp (by
      show Measurable fun θ_d : DynHyperSpace H R =>
        Real.log (2 / 1000) + (3 / 5) * staticXiOs θ_s h_host
          + (2 / 5) * θ_d ⟨.hostRegimeParam h_host 4 m, rfl⟩
      exact measurable_const.add (measurable_const.mul
        (mp_dynHyper_coord ⟨.hostRegimeParam h_host 4 m, rfl⟩).measurable)))
    (fun m => Real.continuous_exp.measurable.comp (by
      show Measurable fun θ_d : DynHyperSpace H R =>
        Real.log (12 / 1000) + (3 / 5) * staticXiOs θ_s h_host
          + (2 / 5) * θ_d ⟨.hostRegimeParam h_host 5 m, rfl⟩
      exact measurable_const.add (measurable_const.mul
        (mp_dynHyper_coord ⟨.hostRegimeParam h_host 5 m, rfl⟩).measurable)))
    (fun m => measurable_hostBlockLoad_ag θ_s h_host m 0)
    (cell₁ := fun ω m => ω (.hostPauseCells h_host 0 m))
    (cell₂ := fun ω m => ω (.hostPauseCells h_host 1 m))
    (fun m => (mp_dyn_coord (.hostPauseCells h_host 0 m)).measurable)
    (fun m => (mp_dyn_coord (.hostPauseCells h_host 1 m)).measurable)
    (iIndepFun_dynCells_pair_slice (idx := fun ph m => .hostPauseCells h_host ph m)
      (fun _ _ => rfl) (fun a b hab => by
        rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; cases hab; rfl)
      _ _ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => measurable_id))
    (fun m => by
      simpa [dynCoordLaw] using mp_dyn_coord (H := H) (R := R) (.hostPauseCells h_host 0 m))
    (fun m => by
      simpa [dynCoordLaw] using mp_dyn_coord (H := H) (R := R) (.hostPauseCells h_host 1 m))
    (ρ_unif := 1 / 4) (M_bar := M_bar) (c_ld := c_ld) (σ_ld := 2 / 5) (c_m_lo := c_m_lo)
    (c_m := c_m) (σ_m := 2 / 5)
    (by norm_num) le_rfl (by dsimp only [M_bar]; positivity)
    (fun θ_d m u => by
      unfold PathSample.hostBlockLoad
      have h1 := softmaxLoad_le_one (a := fun l : Fin 2 =>
        if l = 0 then
          (-7 + (3 / 2) * PathSample.xiOs (θ_of θ_d) h_host
              + (2 / 5) * θ_of θ_d (.hostRegimeParam h_host 0 m))
            + sigmoid ((1 / 2) * θ_of θ_d (.hostRegimeParam h_host 1 m))
              * Real.tanh (PathSample.hostGP (θ_of θ_d) h_host 0 u)
        else
          (-65 / 10 + 2 * PathSample.xiNet (θ_of θ_d) h_host
              + (2 / 5) * θ_of θ_d (.hostRegimeParam h_host 2 m))
            + sigmoid ((1 / 2) * θ_of θ_d (.hostRegimeParam h_host 3 m))
              * Real.tanh (PathSample.hostGP (θ_of θ_d) h_host 1 u)) 0
      linarith)
    (by dsimp only [c_ld]; positivity) (by norm_num) (by dsimp only [c_m_lo]; positivity)
    (by dsimp only [c_m]; positivity) (by norm_num)
    (Z_ld := fun θ_d m => θ_d ⟨.hostRegimeParam h_host 0 m, rfl⟩)
    (Z_m1 := fun θ_d m => θ_d ⟨.hostRegimeParam h_host 4 m, rfl⟩)
    (Z_m2 := fun θ_d m => θ_d ⟨.hostRegimeParam h_host 5 m, rfl⟩)
    (fun θ_d m u => by
      unfold PathSample.hostBlockLoad
      refine (mul_le_mul_of_nonneg_left (softmaxLoad_le_exp _ 0) (by norm_num)).trans ?_
      simp only [↓reduceIte]
      dsimp only [c_ld]; rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      have hst := sigmoid_mul_tanh_le_one
        ((1 / 2) * θ_of θ_d (.hostRegimeParam h_host 1 m))
        (PathSample.hostGP (θ_of θ_d) h_host 0 u)
      have hxi : PathSample.xiOs (θ_of θ_d) h_host ≤ xi_hi := hxi_hi
      have hz0 : θ_of θ_d (.hostRegimeParam h_host 0 m) = θ_d ⟨.hostRegimeParam h_host 0 m, rfl⟩ :=
        rfl
      rw [hz0]; linarith)
    (fun θ_d m => by
      constructor
      · unfold PathSample.hostPauseMean₁ PathSample.logNorm
        dsimp only [c_m_lo]; rw [mul_assoc, ← Real.exp_add, exp_log_mul_ag (by norm_num)]
        refine Real.exp_le_exp.mpr ?_
        have hlog : Real.log (1 / 500 : ℝ) = Real.log (2 / 1000 : ℝ) := by norm_num
        change _ ≤ Real.log (2 / 1000) + (3 / 5) * staticXiOs θ_s h_host
          + (2 / 5) * θ_d ⟨.hostRegimeParam h_host 4 m, rfl⟩
        rw [← hlog]; linarith
      · unfold PathSample.hostPauseMean₂ PathSample.logNorm
        dsimp only [c_m_lo]; rw [mul_assoc, ← Real.exp_add, exp_log_mul_ag (by norm_num)]
        refine Real.exp_le_exp.mpr ?_
        have hlog : Real.log (1 / 500 : ℝ) ≤ Real.log (12 / 1000 : ℝ) :=
          Real.log_le_log (by norm_num) (by norm_num)
        change _ ≤ Real.log (12 / 1000) + (3 / 5) * staticXiOs θ_s h_host
          + (2 / 5) * θ_d ⟨.hostRegimeParam h_host 5 m, rfl⟩
        linarith)
    (fun θ_d m => by
      constructor
      · unfold PathSample.hostPauseMean₁ PathSample.logNorm
        dsimp only [c_m]; rw [mul_assoc, ← Real.exp_add, exp_log_mul_ag (by norm_num)]
        refine Real.exp_le_exp.mpr ?_
        have hlog : Real.log (2 / 1000 : ℝ) ≤ Real.log (3 / 250 : ℝ) :=
          Real.log_le_log (by norm_num) (by norm_num)
        change Real.log (2 / 1000) + (3 / 5) * staticXiOs θ_s h_host
          + (2 / 5) * θ_d ⟨.hostRegimeParam h_host 4 m, rfl⟩ ≤ _
        linarith
      · unfold PathSample.hostPauseMean₂ PathSample.logNorm
        dsimp only [c_m]; rw [mul_assoc, ← Real.exp_add, exp_log_mul_ag (by norm_num)]
        refine Real.exp_le_exp.mpr ?_
        have hlog : Real.log (12 / 1000 : ℝ) = Real.log (3 / 250 : ℝ) := by norm_num
        change Real.log (12 / 1000) + (3 / 5) * staticXiOs θ_s h_host
          + (2 / 5) * θ_d ⟨.hostRegimeParam h_host 5 m, rfl⟩ ≤ _
        rw [hlog]; linarith)
    P_m
    (fun u v u' => congrArg pausedPath (splitDynHyper_not_ag (fun ⟨_, h'⟩ => by
      rcases h' with h' | h' <;> exact absurd (congrArg Subtype.val h') (by simp)) u u' v))
    (fun m u v v' => by
      have h1 := splitDynHyper_yes_ag (P := P_m) ⟨m, Or.inl rfl⟩ u v v'
      have h2 := splitDynHyper_yes_ag (P := P_m) ⟨m, Or.inr rfl⟩ u v v'
      unfold PathSample.hostPauseMean₁ PathSample.hostPauseMean₂ PathSample.logNorm
      change Real.exp (Real.log (2 / 1000) + (3 / 5) * staticXiOs θ_s h_host
          + (2 / 5) * (splitPiEquiv P_m (fun x : DynHyperCoord H R => x.1.Val)).symm (u, v)
              ⟨.hostRegimeParam h_host 4 m, rfl⟩)
        + Real.exp (Real.log (12 / 1000) + (3 / 5) * staticXiOs θ_s h_host
          + (2 / 5) * (splitPiEquiv P_m (fun x : DynHyperCoord H R => x.1.Val)).symm (u, v)
              ⟨.hostRegimeParam h_host 5 m, rfl⟩) = _
      rw [h1, h2]; rfl)
    (fun m u v v' => splitDynHyper_yes_ag (P := P_m) ⟨m, Or.inl rfl⟩ u v v')
    (fun m u v v' => splitDynHyper_yes_ag (P := P_m) ⟨m, Or.inr rfl⟩ u v v')
    (fun m => by
      have hpt : ∀ θ_d : DynHyperSpace H R,
          ENNReal.ofReal (PathSample.hostPauseMean₁ (θ_of θ_d) h_host m
            + PathSample.hostPauseMean₂ (θ_of θ_d) h_host m)
          ≤ ENNReal.ofReal (((1 / 500 : ℝ) * Real.exp ((3 / 5 : ℝ) * xi_hi))
              * Real.exp ((2 / 5 : ℝ) * θ_d ⟨.hostRegimeParam h_host 4 m, rfl⟩)
            + ((3 / 250 : ℝ) * Real.exp ((3 / 5 : ℝ) * xi_hi))
              * Real.exp ((2 / 5 : ℝ) * θ_d ⟨.hostRegimeParam h_host 5 m, rfl⟩)) := fun θ_d => by
        refine ENNReal.ofReal_le_ofReal (add_le_add ?_ ?_)
        · unfold PathSample.hostPauseMean₁ PathSample.logNorm
          rw [mul_assoc, ← Real.exp_add, exp_log_mul_ag (by norm_num)]
          refine Real.exp_le_exp.mpr ?_
          have hlog : Real.log (2 / 1000 : ℝ) = Real.log (1 / 500 : ℝ) := by norm_num
          change Real.log (2 / 1000) + (3 / 5) * staticXiOs θ_s h_host
            + (2 / 5) * θ_d ⟨.hostRegimeParam h_host 4 m, rfl⟩ ≤ _
          rw [hlog]; linarith
        · unfold PathSample.hostPauseMean₂ PathSample.logNorm
          rw [mul_assoc, ← Real.exp_add, exp_log_mul_ag (by norm_num)]
          refine Real.exp_le_exp.mpr ?_
          have hlog : Real.log (12 / 1000 : ℝ) = Real.log (3 / 250 : ℝ) := by norm_num
          change Real.log (12 / 1000) + (3 / 5) * staticXiOs θ_s h_host
            + (2 / 5) * θ_d ⟨.hostRegimeParam h_host 5 m, rfl⟩ ≤ _
          rw [hlog]; linarith
      refine (lintegral_mono hpt).trans ?_
      refine (lintegral_logNorm_add_le
        (by simpa [hyperCoordLaw] using
          mp_dynHyper_coord (H := H) (R := R) ⟨.hostRegimeParam h_host 4 m, rfl⟩)
        (by simpa [hyperCoordLaw] using
          mp_dynHyper_coord (H := H) (R := R) ⟨.hostRegimeParam h_host 5 m, rfl⟩)
        (by positivity) (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
      dsimp only [M_bar]
      rw [← add_mul, mul_assoc, ← Real.exp_add]
      refine le_of_eq ?_; congr 1; · norm_num
      · congr 1; ring)
    (fun m => by
      simpa [hyperCoordLaw] using
        mp_dynHyper_coord (H := H) (R := R) ⟨.hostRegimeParam h_host 4 m, rfl⟩)
    (fun m => by
      simpa [hyperCoordLaw] using
        mp_dynHyper_coord (H := H) (R := R) ⟨.hostRegimeParam h_host 5 m, rfl⟩)
    P_ld
    (fun u v u' => congrArg pausedPath (splitDynHyper_not_ag (fun ⟨_, h'⟩ =>
      absurd (congrArg Subtype.val h') (by simp)) u u' v))
    (fun m u v u' => splitDynHyper_not_ag (fun ⟨_, h'⟩ => by
      have := congrArg Subtype.val h'; simp [HyperCoord.hostRegimeParam.injEq] at this) u u' v)
    (fun m u v u' => splitDynHyper_not_ag (fun ⟨_, h'⟩ => by
      have := congrArg Subtype.val h'; simp [HyperCoord.hostRegimeParam.injEq] at this) u u' v)
    (fun m u v v' => splitDynHyper_yes_ag (P := P_ld) ⟨m, rfl⟩ u v v')
    (fun m => by
      simpa [hyperCoordLaw] using
        mp_dynHyper_coord (H := H) (R := R) ⟨.hostRegimeParam h_host 0 m, rfl⟩)
    (t₀ := t₀ - h₀) (δ := h₀ + W) (M := 1) (k := 1) (by linarith) hT₁ hscale hzm hzld hz1 hz12
    hz23 hz34 hρ64 (by simpa using haM4)
  have hae : ({q : DynHyperSpace H R × DynSpace H R |
        ∃ t ∈ Set.Icc t₀ (t₀ + W),
          0 < backlog (hostPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) h_host)
            t} : Set _)
      ≤ᵐ[condMeasure (H := H) (R := R)]
      ({q | ∃ S ∈ (Finset.range 1).powersetCard 1,
          ∀ j ∈ S, 0 < hostPausedRaw (θ_of q.1) (extractDyn q.2) h_host
                ((t₀ - h₀) + ((j + 1 : ℕ) : ℝ) * (h₀ + W))
            - hostPausedRaw (θ_of q.1) (extractDyn q.2) h_host ((t₀ - h₀) + (j : ℝ) * (h₀ + W))}
        ∪ {q | Tame (hostPausedRaw (θ_of q.1) (extractDyn q.2) h_host)
            ∧ A < backlog (hostPausedRaw (θ_of q.1) (extractDyn q.2) h_host) (t₀ - h₀)
                + (hostPausedRaw (θ_of q.1) (extractDyn q.2) h_host ((t₀ - h₀) + (1 : ℕ) * (h₀ + W))
                  - hostPausedRaw (θ_of q.1) (extractDyn q.2) h_host (t₀ - h₀))}) := by
    filter_upwards [htame] with q hq hpos
    rw [sliceHyper_eq θ_s q] at hq hpos
    have hmono : Monotone (hostPausedRaw (θ_of q.1) (extractDyn q.2) h_host) :=
      switchedCoxRaw_twoPhase_monotone (pausedPath_zero _) (pausedPath_monotone _)
        (PathSample.logNorm_pos _ _ _).le
        (w := PathSample.hostPauseWeight (θ_of q.1) h_host)
        (mean₁ := PathSample.hostPauseMean₁ (θ_of q.1) h_host)
        (mean₂ := PathSample.hostPauseMean₂ (θ_of q.1) h_host)
        (load := fun m u => PathSample.hostBlockLoad (θ_of q.1) h_host m u 0)
        (fun _ => sigmoid_pos _) (fun _ => sigmoid_lt_one _)
        (fun _ => PathSample.logNorm_pos _ _ _) (fun _ => PathSample.logNorm_pos _ _ _)
        (fun m => continuous_const.mul (continuous_softmaxLoad_fin2 (fun l => by
          fin_cases l
          · exact continuous_const.add (continuous_const.mul (continuous_tanh.comp
              ((continuous_stationaryPath 1 1 _).comp (continuous_id.div_const _))))
          · exact continuous_const.add (continuous_const.mul (continuous_tanh.comp
              ((continuous_stationaryPath 1 1 _).comp (continuous_id.div_const _))))) 0))
        (fun _ _ => mul_nonneg (by norm_num) (softmaxLoad_pos _ _).le)
        (ρ := 1 / 4) (fun _ _ => by
          unfold PathSample.hostBlockLoad
          exact (mul_le_mul_of_nonneg_left (softmaxLoad_le_one _ 0) (by norm_num)).trans
            (by norm_num))
        (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
        (fun _ => pausedPath_monotone _) (fun _ => pausedPath_monotone _)
    rcases backlog_interval_pos_dichotomy hq hmono hW hh₀ hpos with hinc | hbl
    · left
      refine ⟨{0}, by simp, fun j hj => ?_⟩
      simp only [Finset.mem_singleton] at hj; subst hj
      simpa [show t₀ - h₀ + (h₀ + W) = t₀ + W by ring] using hinc
    · right
      refine ⟨hq, ?_⟩
      simpa [show t₀ - h₀ + (h₀ + W) = t₀ + W by ring] using lt_of_lt_of_le hA_lt hbl
  refine (measure_mono_ae hae).trans (hmain.trans (ENNReal.ofReal_le_ofReal ?_))
  unfold hostPausedPosUB; dsimp only [c_ld, c_m_lo, c_m, M_bar]
  have hM4_pos : 0 < ((3 / 250 : ℝ) * Real.exp ((3 / 5 : ℝ) * xi_hi))
      * Real.exp ((2 / 5 : ℝ) * z₄) := by positivity
  have h1 := mul_le_mul_of_nonneg_right hlam_hi (show (0 : ℝ) ≤ h₀ + W by linarith)
  have h2 := mul_le_mul_of_nonneg_right hlam_hi
    (show (0 : ℝ) ≤ T₁ + (h₀ + W) + scale
      * (((3 / 250 : ℝ) * Real.exp ((3 / 5 : ℝ) * xi_hi)) * Real.exp ((2 / 5 : ℝ) * z₄)) by
      nlinarith)
  simp only [Nat.cast_one, one_mul, pow_one, Nat.factorial_one, div_one]
  linarith

/-- **Uniform interval-sup host-medium-storm positivity bound on `[t₀, t₀ + W]`:**
uses `mediumStormPosUB` directly with slot width `h₀ + W` and threshold `A < h₀`! -/
theorem condMeasure_mediumStorm_interval_pos_le (h_host : H) (θ_s : StaticHyperSpace H R)
    {xi_lo xi_hi lam_hi T₁ A scale h₀ W z_m z_ld z₁ z₂ z₃ z₄ : ℝ} {t₀ : Time}
    (hxi_lo : xi_lo ≤ staticXiNet θ_s h_host) (hxi_hi : staticXiNet θ_s h_host ≤ xi_hi)
    (hlam_hi : staticHostSwRate θ_s h_host ≤ lam_hi)
    (htame : ∀ᵐ q ∂(condMeasure (H := H) (R := R)),
      Tame (mediumStormRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) h_host))
    (hW : 0 ≤ W) (hh₀ : 0 < h₀) (hT₁ : 0 < T₁) (hscale : 1 ≤ scale) (hA_lt : A < h₀)
    (hzm : 0 ≤ z_m) (hzld : 0 ≤ z_ld) (hz1 : 0 ≤ z₁) (hz12 : z₁ ≤ z₂)
    (hz23 : z₂ ≤ z₃) (hz34 : z₃ ≤ z₄)
    (hρ64 : scale * (((1 / 4 : ℝ) * Real.exp (-11 / 2 + 2 * xi_hi))
      * Real.exp ((2 / 5 : ℝ) * z_ld)) ≤ 1 / 64)
    (haM4 : 2 * (((9 / 50 : ℝ) * Real.exp ((2 / 5 : ℝ) * xi_hi))
      * Real.exp ((2 / 5 : ℝ) * z₄)) ≤ A - (h₀ + W) / scale) :
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        ∃ t ∈ Set.Icc t₀ (t₀ + W),
          0 < backlog (mediumStormRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) h_host)
            t}
      ≤ ENNReal.ofReal (mediumStormPosUB xi_lo xi_hi lam_hi T₁ A scale (h₀ + W)
          z_m z_ld z₁ z₂ z₃ z₄) := by
  let θ_of := sliceHyper θ_s
  let c_ld : ℝ := (1 / 4 : ℝ) * Real.exp (-11 / 2 + 2 * xi_hi)
  let c_m_lo : ℝ := (1 / 50 : ℝ) * Real.exp ((2 / 5 : ℝ) * xi_lo)
  let c_m : ℝ := (9 / 50 : ℝ) * Real.exp ((2 / 5 : ℝ) * xi_hi)
  let M_bar : ℝ := (1 / 5 : ℝ) * Real.exp ((2 / 5 : ℝ) * xi_hi + 2 / 25)
  let P_m : DynHyperCoord H R → Prop := fun c =>
    ∃ m : ℤ, c = ⟨.hostRegimeParam h_host 7 m, rfl⟩ ∨ c = ⟨.hostRegimeParam h_host 8 m, rfl⟩
  let P_ld : DynHyperCoord H R → Prop := fun c => ∃ m : ℤ, c = ⟨.hostRegimeParam h_host 2 m, rfl⟩
  classical
  have hmain := condMeasure_twoPhase_k_or_4band_le
    (swCells := fun θ_d : DynHyperSpace H R => θ_d ⟨.swHostCells h_host, rfl⟩)
    (by simpa [hyperCoordLaw] using
      mp_dynHyper_coord (H := H) (R := R) ⟨.swHostCells h_host, rfl⟩)
    (swPath := fun θ_d => pausedPath (θ_d ⟨.swHostCells h_host, rfl⟩)) (fun _ => rfl)
    (lamSw := staticHostSwRate θ_s h_host) (PathSample.logNorm_pos _ _ _).le
    (w := fun θ_d m => PathSample.hostStormWeight (θ_of θ_d) h_host m)
    (mean₁ := fun θ_d m => PathSample.hostStormMean₁ (θ_of θ_d) h_host m)
    (mean₂ := fun θ_d m => PathSample.hostStormMean₂ (θ_of θ_d) h_host m)
    (load := fun θ_d m u => PathSample.hostBlockLoad (θ_of θ_d) h_host m u 1)
    (fun _ _ => sigmoid_pos _) (fun _ _ => sigmoid_lt_one _)
    (fun _ _ => PathSample.logNorm_pos _ _ _) (fun _ _ => PathSample.logNorm_pos _ _ _)
    (fun θ_d m => continuous_const.mul (continuous_softmaxLoad_fin2 (fun l => by
      fin_cases l
      · exact continuous_const.add (continuous_const.mul (continuous_tanh.comp
          ((continuous_stationaryPath 1 1 _).comp (continuous_id.div_const _))))
      · exact continuous_const.add (continuous_const.mul (continuous_tanh.comp
          ((continuous_stationaryPath 1 1 _).comp (continuous_id.div_const _))))) 1))
    (fun _ _ _ => mul_nonneg (by norm_num) (softmaxLoad_pos _ _).le)
    (fun m => measurable_sigmoid.comp (by
      show Measurable fun θ_d : DynHyperSpace H R =>
        3 / 2 - (1 / 3) * staticXiNet θ_s h_host + (1 / 2) * θ_d ⟨.hostRegimeParam h_host 9 m, rfl⟩
      exact measurable_const.add (measurable_const.mul
        (mp_dynHyper_coord ⟨.hostRegimeParam h_host 9 m, rfl⟩).measurable)))
    (fun m => Real.continuous_exp.measurable.comp (by
      show Measurable fun θ_d : DynHyperSpace H R =>
        Real.log (20 / 1000) + (2 / 5) * staticXiNet θ_s h_host
          + (2 / 5) * θ_d ⟨.hostRegimeParam h_host 7 m, rfl⟩
      exact measurable_const.add (measurable_const.mul
        (mp_dynHyper_coord ⟨.hostRegimeParam h_host 7 m, rfl⟩).measurable)))
    (fun m => Real.continuous_exp.measurable.comp (by
      show Measurable fun θ_d : DynHyperSpace H R =>
        Real.log (180 / 1000) + (2 / 5) * staticXiNet θ_s h_host
          + (2 / 5) * θ_d ⟨.hostRegimeParam h_host 8 m, rfl⟩
      exact measurable_const.add (measurable_const.mul
        (mp_dynHyper_coord ⟨.hostRegimeParam h_host 8 m, rfl⟩).measurable)))
    (fun m => measurable_hostBlockLoad_ag θ_s h_host m 1)
    (cell₁ := fun ω m => ω (.hostStormCells h_host 0 m))
    (cell₂ := fun ω m => ω (.hostStormCells h_host 1 m))
    (fun m => (mp_dyn_coord (.hostStormCells h_host 0 m)).measurable)
    (fun m => (mp_dyn_coord (.hostStormCells h_host 1 m)).measurable)
    (iIndepFun_dynCells_pair_slice (idx := fun ph m => .hostStormCells h_host ph m)
      (fun _ _ => rfl) (fun a b hab => by
        rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; cases hab; rfl)
      _ _ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => measurable_id))
    (fun m => by
      simpa [dynCoordLaw] using mp_dyn_coord (H := H) (R := R) (.hostStormCells h_host 0 m))
    (fun m => by
      simpa [dynCoordLaw] using mp_dyn_coord (H := H) (R := R) (.hostStormCells h_host 1 m))
    (ρ_unif := 1 / 4) (M_bar := M_bar) (c_ld := c_ld) (σ_ld := 2 / 5) (c_m_lo := c_m_lo)
    (c_m := c_m) (σ_m := 2 / 5)
    (by norm_num) le_rfl (by dsimp only [M_bar]; positivity)
    (fun θ_d m u => by
      unfold PathSample.hostBlockLoad
      have h1 := softmaxLoad_le_one (a := fun l : Fin 2 =>
        if l = 0 then
          (-7 + (3 / 2) * PathSample.xiOs (θ_of θ_d) h_host
              + (2 / 5) * θ_of θ_d (.hostRegimeParam h_host 0 m))
            + sigmoid ((1 / 2) * θ_of θ_d (.hostRegimeParam h_host 1 m))
              * Real.tanh (PathSample.hostGP (θ_of θ_d) h_host 0 u)
        else
          (-65 / 10 + 2 * PathSample.xiNet (θ_of θ_d) h_host
              + (2 / 5) * θ_of θ_d (.hostRegimeParam h_host 2 m))
            + sigmoid ((1 / 2) * θ_of θ_d (.hostRegimeParam h_host 3 m))
              * Real.tanh (PathSample.hostGP (θ_of θ_d) h_host 1 u)) 1
      linarith)
    (by dsimp only [c_ld]; positivity) (by norm_num) (by dsimp only [c_m_lo]; positivity)
    (by dsimp only [c_m]; positivity) (by norm_num)
    (Z_ld := fun θ_d m => θ_d ⟨.hostRegimeParam h_host 2 m, rfl⟩)
    (Z_m1 := fun θ_d m => θ_d ⟨.hostRegimeParam h_host 7 m, rfl⟩)
    (Z_m2 := fun θ_d m => θ_d ⟨.hostRegimeParam h_host 8 m, rfl⟩)
    (fun θ_d m u => by
      unfold PathSample.hostBlockLoad
      refine (mul_le_mul_of_nonneg_left (softmaxLoad_le_exp _ 1) (by norm_num)).trans ?_
      have h10 : ((1 : Fin 2) = 0) = False := by decide
      simp only [h10, ite_false]
      dsimp only [c_ld]; rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      have hst := sigmoid_mul_tanh_le_one
        ((1 / 2) * θ_of θ_d (.hostRegimeParam h_host 3 m))
        (PathSample.hostGP (θ_of θ_d) h_host 1 u)
      have hxi : PathSample.xiNet (θ_of θ_d) h_host ≤ xi_hi := hxi_hi
      have hz2 : θ_of θ_d (.hostRegimeParam h_host 2 m) = θ_d ⟨.hostRegimeParam h_host 2 m, rfl⟩ :=
        rfl
      rw [hz2]; linarith)
    (fun θ_d m => by
      constructor
      · unfold PathSample.hostStormMean₁ PathSample.logNorm
        dsimp only [c_m_lo]; rw [mul_assoc, ← Real.exp_add, exp_log_mul_ag (by norm_num)]
        refine Real.exp_le_exp.mpr ?_
        have hlog : Real.log (1 / 50 : ℝ) = Real.log (20 / 1000 : ℝ) := by norm_num
        change _ ≤ Real.log (20 / 1000) + (2 / 5) * staticXiNet θ_s h_host
          + (2 / 5) * θ_d ⟨.hostRegimeParam h_host 7 m, rfl⟩
        rw [← hlog]; linarith
      · unfold PathSample.hostStormMean₂ PathSample.logNorm
        dsimp only [c_m_lo]; rw [mul_assoc, ← Real.exp_add, exp_log_mul_ag (by norm_num)]
        refine Real.exp_le_exp.mpr ?_
        have hlog : Real.log (1 / 50 : ℝ) ≤ Real.log (180 / 1000 : ℝ) :=
          Real.log_le_log (by norm_num) (by norm_num)
        change _ ≤ Real.log (180 / 1000) + (2 / 5) * staticXiNet θ_s h_host
          + (2 / 5) * θ_d ⟨.hostRegimeParam h_host 8 m, rfl⟩
        linarith)
    (fun θ_d m => by
      constructor
      · unfold PathSample.hostStormMean₁ PathSample.logNorm
        dsimp only [c_m]; rw [mul_assoc, ← Real.exp_add, exp_log_mul_ag (by norm_num)]
        refine Real.exp_le_exp.mpr ?_
        have hlog : Real.log (20 / 1000 : ℝ) ≤ Real.log (9 / 50 : ℝ) :=
          Real.log_le_log (by norm_num) (by norm_num)
        change Real.log (20 / 1000) + (2 / 5) * staticXiNet θ_s h_host
          + (2 / 5) * θ_d ⟨.hostRegimeParam h_host 7 m, rfl⟩ ≤ _
        linarith
      · unfold PathSample.hostStormMean₂ PathSample.logNorm
        dsimp only [c_m]; rw [mul_assoc, ← Real.exp_add, exp_log_mul_ag (by norm_num)]
        refine Real.exp_le_exp.mpr ?_
        have hlog : Real.log (180 / 1000 : ℝ) = Real.log (9 / 50 : ℝ) := by norm_num
        change Real.log (180 / 1000) + (2 / 5) * staticXiNet θ_s h_host
          + (2 / 5) * θ_d ⟨.hostRegimeParam h_host 8 m, rfl⟩ ≤ _
        rw [hlog]; linarith)
    P_m
    (fun u v u' => congrArg pausedPath (splitDynHyper_not_ag (fun ⟨_, h'⟩ => by
      rcases h' with h' | h' <;> exact absurd (congrArg Subtype.val h') (by simp)) u u' v))
    (fun m u v v' => by
      have h1 := splitDynHyper_yes_ag (P := P_m) ⟨m, Or.inl rfl⟩ u v v'
      have h2 := splitDynHyper_yes_ag (P := P_m) ⟨m, Or.inr rfl⟩ u v v'
      unfold PathSample.hostStormMean₁ PathSample.hostStormMean₂ PathSample.logNorm
      change Real.exp (Real.log (20 / 1000) + (2 / 5) * staticXiNet θ_s h_host
          + (2 / 5) * (splitPiEquiv P_m (fun x : DynHyperCoord H R => x.1.Val)).symm (u, v)
              ⟨.hostRegimeParam h_host 7 m, rfl⟩)
        + Real.exp (Real.log (180 / 1000) + (2 / 5) * staticXiNet θ_s h_host
          + (2 / 5) * (splitPiEquiv P_m (fun x : DynHyperCoord H R => x.1.Val)).symm (u, v)
              ⟨.hostRegimeParam h_host 8 m, rfl⟩) = _
      rw [h1, h2]; rfl)
    (fun m u v v' => splitDynHyper_yes_ag (P := P_m) ⟨m, Or.inl rfl⟩ u v v')
    (fun m u v v' => splitDynHyper_yes_ag (P := P_m) ⟨m, Or.inr rfl⟩ u v v')
    (fun m => by
      have hpt : ∀ θ_d : DynHyperSpace H R,
          ENNReal.ofReal (PathSample.hostStormMean₁ (θ_of θ_d) h_host m
            + PathSample.hostStormMean₂ (θ_of θ_d) h_host m)
          ≤ ENNReal.ofReal (((1 / 50 : ℝ) * Real.exp ((2 / 5 : ℝ) * xi_hi))
              * Real.exp ((2 / 5 : ℝ) * θ_d ⟨.hostRegimeParam h_host 7 m, rfl⟩)
            + ((9 / 50 : ℝ) * Real.exp ((2 / 5 : ℝ) * xi_hi))
              * Real.exp ((2 / 5 : ℝ) * θ_d ⟨.hostRegimeParam h_host 8 m, rfl⟩)) := fun θ_d => by
        refine ENNReal.ofReal_le_ofReal (add_le_add ?_ ?_)
        · unfold PathSample.hostStormMean₁ PathSample.logNorm
          rw [mul_assoc, ← Real.exp_add, exp_log_mul_ag (by norm_num)]
          refine Real.exp_le_exp.mpr ?_
          have hlog : Real.log (20 / 1000 : ℝ) = Real.log (1 / 50 : ℝ) := by norm_num
          change Real.log (20 / 1000) + (2 / 5) * staticXiNet θ_s h_host
            + (2 / 5) * θ_d ⟨.hostRegimeParam h_host 7 m, rfl⟩ ≤ _
          rw [hlog]; linarith
        · unfold PathSample.hostStormMean₂ PathSample.logNorm
          rw [mul_assoc, ← Real.exp_add, exp_log_mul_ag (by norm_num)]
          refine Real.exp_le_exp.mpr ?_
          have hlog : Real.log (180 / 1000 : ℝ) = Real.log (9 / 50 : ℝ) := by norm_num
          change Real.log (180 / 1000) + (2 / 5) * staticXiNet θ_s h_host
            + (2 / 5) * θ_d ⟨.hostRegimeParam h_host 8 m, rfl⟩ ≤ _
          rw [hlog]; linarith
      refine (lintegral_mono hpt).trans ?_
      refine (lintegral_logNorm_add_le
        (by simpa [hyperCoordLaw] using
          mp_dynHyper_coord (H := H) (R := R) ⟨.hostRegimeParam h_host 7 m, rfl⟩)
        (by simpa [hyperCoordLaw] using
          mp_dynHyper_coord (H := H) (R := R) ⟨.hostRegimeParam h_host 8 m, rfl⟩)
        (by positivity) (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
      dsimp only [M_bar]
      rw [← add_mul, mul_assoc, ← Real.exp_add]
      refine le_of_eq ?_; congr 1; · norm_num
      · congr 1; ring)
    (fun m => by
      simpa [hyperCoordLaw] using
        mp_dynHyper_coord (H := H) (R := R) ⟨.hostRegimeParam h_host 7 m, rfl⟩)
    (fun m => by
      simpa [hyperCoordLaw] using
        mp_dynHyper_coord (H := H) (R := R) ⟨.hostRegimeParam h_host 8 m, rfl⟩)
    P_ld
    (fun u v u' => congrArg pausedPath (splitDynHyper_not_ag (fun ⟨_, h'⟩ =>
      absurd (congrArg Subtype.val h') (by simp)) u u' v))
    (fun m u v u' => splitDynHyper_not_ag (fun ⟨_, h'⟩ => by
      have := congrArg Subtype.val h'; simp [HyperCoord.hostRegimeParam.injEq] at this) u u' v)
    (fun m u v u' => splitDynHyper_not_ag (fun ⟨_, h'⟩ => by
      have := congrArg Subtype.val h'; simp [HyperCoord.hostRegimeParam.injEq] at this) u u' v)
    (fun m u v v' => splitDynHyper_yes_ag (P := P_ld) ⟨m, rfl⟩ u v v')
    (fun m => by
      simpa [hyperCoordLaw] using
        mp_dynHyper_coord (H := H) (R := R) ⟨.hostRegimeParam h_host 2 m, rfl⟩)
    (t₀ := t₀ - h₀) (δ := h₀ + W) (M := 1) (k := 1) (by linarith) hT₁ hscale hzm hzld hz1 hz12
    hz23 hz34 hρ64 (by simpa using haM4)
  have hae : ({q : DynHyperSpace H R × DynSpace H R |
        ∃ t ∈ Set.Icc t₀ (t₀ + W),
          0 < backlog (mediumStormRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) h_host)
            t} : Set _)
      ≤ᵐ[condMeasure (H := H) (R := R)]
      ({q | ∃ S ∈ (Finset.range 1).powersetCard 1,
          ∀ j ∈ S, 0 < mediumStormRaw (θ_of q.1) (extractDyn q.2) h_host
                ((t₀ - h₀) + ((j + 1 : ℕ) : ℝ) * (h₀ + W))
            - mediumStormRaw (θ_of q.1) (extractDyn q.2) h_host ((t₀ - h₀) + (j : ℝ) * (h₀ + W))}
        ∪ {q | Tame (mediumStormRaw (θ_of q.1) (extractDyn q.2) h_host)
            ∧ A < backlog (mediumStormRaw (θ_of q.1) (extractDyn q.2) h_host) (t₀ - h₀)
                + (mediumStormRaw (θ_of q.1) (extractDyn q.2) h_host
                    ((t₀ - h₀) + (1 : ℕ) * (h₀ + W))
                  - mediumStormRaw (θ_of q.1) (extractDyn q.2) h_host (t₀ - h₀))}) := by
    filter_upwards [htame] with q hq hpos
    rw [sliceHyper_eq θ_s q] at hq hpos
    have hmono : Monotone (mediumStormRaw (θ_of q.1) (extractDyn q.2) h_host) :=
      switchedCoxRaw_twoPhase_monotone (pausedPath_zero _) (pausedPath_monotone _)
        (PathSample.logNorm_pos _ _ _).le
        (w := PathSample.hostStormWeight (θ_of q.1) h_host)
        (mean₁ := PathSample.hostStormMean₁ (θ_of q.1) h_host)
        (mean₂ := PathSample.hostStormMean₂ (θ_of q.1) h_host)
        (load := fun m u => PathSample.hostBlockLoad (θ_of q.1) h_host m u 1)
        (fun _ => sigmoid_pos _) (fun _ => sigmoid_lt_one _)
        (fun _ => PathSample.logNorm_pos _ _ _) (fun _ => PathSample.logNorm_pos _ _ _)
        (fun m => continuous_const.mul (continuous_softmaxLoad_fin2 (fun l => by
          fin_cases l
          · exact continuous_const.add (continuous_const.mul (continuous_tanh.comp
              ((continuous_stationaryPath 1 1 _).comp (continuous_id.div_const _))))
          · exact continuous_const.add (continuous_const.mul (continuous_tanh.comp
              ((continuous_stationaryPath 1 1 _).comp (continuous_id.div_const _))))) 1))
        (fun _ _ => mul_nonneg (by norm_num) (softmaxLoad_pos _ _).le)
        (ρ := 1 / 4) (fun _ _ => by
          unfold PathSample.hostBlockLoad
          exact (mul_le_mul_of_nonneg_left (softmaxLoad_le_one _ 1) (by norm_num)).trans
            (by norm_num))
        (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
        (fun _ => pausedPath_monotone _) (fun _ => pausedPath_monotone _)
    rcases backlog_interval_pos_dichotomy hq hmono hW hh₀ hpos with hinc | hbl
    · left
      refine ⟨{0}, by simp, fun j hj => ?_⟩
      simp only [Finset.mem_singleton] at hj; subst hj
      simpa [show t₀ - h₀ + (h₀ + W) = t₀ + W by ring] using hinc
    · right
      refine ⟨hq, ?_⟩
      simpa [show t₀ - h₀ + (h₀ + W) = t₀ + W by ring] using lt_of_lt_of_le hA_lt hbl
  refine (measure_mono_ae hae).trans (hmain.trans (ENNReal.ofReal_le_ofReal ?_))
  unfold mediumStormPosUB; dsimp only [c_ld, c_m_lo, c_m, M_bar]
  have hM4_pos : 0 < ((9 / 50 : ℝ) * Real.exp ((2 / 5 : ℝ) * xi_hi))
      * Real.exp ((2 / 5 : ℝ) * z₄) := by positivity
  have h1 := mul_le_mul_of_nonneg_right hlam_hi (show (0 : ℝ) ≤ h₀ + W by linarith)
  have h2 := mul_le_mul_of_nonneg_right hlam_hi
    (show (0 : ℝ) ≤ T₁ + (h₀ + W) + scale
      * (((9 / 50 : ℝ) * Real.exp ((2 / 5 : ℝ) * xi_hi)) * Real.exp ((2 / 5 : ℝ) * z₄)) by
      nlinarith)
  simp only [Nat.cast_one, one_mul, pow_one, Nat.factorial_one, div_one]
  linarith

/-- **Uniform interval-sup shared-channel-storm positivity bound on `[t₀, t₀ + W]`:**
uses `channelStormPosUB` directly with slot width `h₀ + W` and threshold `A < h₀`! -/
theorem condMeasure_channelStorm_interval_pos_le (θ_s : StaticHyperSpace H R)
    {xi_lo xi_hi lam_hi T₁ A scale h₀ W z_m z_ld z₁ z₂ z₃ z₄ : ℝ} {t₀ : Time}
    (hxi_lo : xi_lo ≤ staticXiCh θ_s) (hxi_hi : staticXiCh θ_s ≤ xi_hi)
    (hlam_hi : staticChSwRate θ_s ≤ lam_hi)
    (htame : ∀ᵐ q ∂(condMeasure (H := H) (R := R)),
      Tame (channelStormRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2)))
    (hW : 0 ≤ W) (hh₀ : 0 < h₀) (hT₁ : 0 < T₁) (hscale : 1 ≤ scale) (hA_lt : A < h₀)
    (hzm : 0 ≤ z_m) (hzld : 0 ≤ z_ld) (hz1 : 0 ≤ z₁) (hz12 : z₁ ≤ z₂)
    (hz23 : z₂ ≤ z₃) (hz34 : z₃ ≤ z₄)
    (hρ64 : scale * (((1 / 4 : ℝ) * Real.exp (-5 + (9 / 5 : ℝ) * xi_hi))
      * Real.exp ((2 / 5 : ℝ) * z_ld)) ≤ 1 / 64)
    (haM4 : 2 * (((7 / 20 : ℝ) * Real.exp ((2 / 5 : ℝ) * xi_hi))
      * Real.exp ((2 / 5 : ℝ) * z₄)) ≤ A - (h₀ + W) / scale) :
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        ∃ t ∈ Set.Icc t₀ (t₀ + W),
          0 < backlog (channelStormRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2)) t}
      ≤ ENNReal.ofReal (channelStormPosUB xi_lo xi_hi lam_hi T₁ A scale (h₀ + W)
          z_m z_ld z₁ z₂ z₃ z₄) := by
  let θ_of := sliceHyper θ_s
  let c_ld : ℝ := (1 / 4 : ℝ) * Real.exp (-5 + (9 / 5 : ℝ) * xi_hi)
  let c_m_lo : ℝ := (9 / 200 : ℝ) * Real.exp ((2 / 5 : ℝ) * xi_lo)
  let c_m : ℝ := (7 / 20 : ℝ) * Real.exp ((2 / 5 : ℝ) * xi_hi)
  let M_bar : ℝ := (79 / 200 : ℝ) * Real.exp ((2 / 5 : ℝ) * xi_hi + 2 / 25)
  let P_m : DynHyperCoord H R → Prop := fun c =>
    ∃ m : ℤ, c = ⟨.chRegimeParam 2 m, rfl⟩ ∨ c = ⟨.chRegimeParam 3 m, rfl⟩
  let P_ld : DynHyperCoord H R → Prop := fun c => ∃ m : ℤ, c = ⟨.chRegimeParam 0 m, rfl⟩
  let chW : DynHyperSpace H R → ℤ → ℝ := fun θ_d m =>
    sigmoid (3 / 2 - (1 / 3) * staticXiCh θ_s + (1 / 2) * θ_d ⟨.chRegimeParam 4 m, rfl⟩)
  let chM₁ : DynHyperSpace H R → ℤ → ℝ := fun θ_d m =>
    PathSample.logNorm (Real.log (45 / 1000) + (2 / 5) * staticXiCh θ_s) (2 / 5)
      (θ_d ⟨.chRegimeParam 2 m, rfl⟩)
  let chM₂ : DynHyperSpace H R → ℤ → ℝ := fun θ_d m =>
    PathSample.logNorm (Real.log (350 / 1000) + (2 / 5) * staticXiCh θ_s) (2 / 5)
      (θ_d ⟨.chRegimeParam 3 m, rfl⟩)
  let chLd : DynHyperSpace H R → ℤ → Time → ℝ := fun θ_d m u =>
    (1 / 4) * sigmoid ((-6 + (9 / 5) * staticXiCh θ_s + (2 / 5) * θ_d ⟨.chRegimeParam 0 m, rfl⟩)
      + sigmoid ((1 / 2) * θ_d ⟨.chRegimeParam 1 m, rfl⟩)
        * Real.tanh (PathSample.chGP (θ_of θ_d) u))
  classical
  have hmain := condMeasure_twoPhase_k_or_4band_le
    (swCells := fun θ_d : DynHyperSpace H R => θ_d ⟨.swChannelCells, rfl⟩)
    (by simpa [hyperCoordLaw] using mp_dynHyper_coord (H := H) (R := R) ⟨.swChannelCells, rfl⟩)
    (swPath := fun θ_d => pausedPath (θ_d ⟨.swChannelCells, rfl⟩)) (fun _ => rfl)
    (lamSw := staticChSwRate θ_s) (PathSample.logNorm_pos _ _ _).le
    (w := chW) (mean₁ := chM₁) (mean₂ := chM₂) (load := chLd)
    (fun _ _ => sigmoid_pos _) (fun _ _ => sigmoid_lt_one _)
    (fun _ _ => PathSample.logNorm_pos _ _ _) (fun _ _ => PathSample.logNorm_pos _ _ _)
    (fun θ_d m => continuous_const.mul (continuous_sigmoid.comp
      (continuous_const.add (continuous_const.mul (continuous_tanh.comp
        ((continuous_stationaryPath 1 1 _).comp (continuous_id.div_const _)))))))
    (fun _ _ _ => mul_nonneg (by norm_num) (sigmoid_pos _).le)
    (fun m => measurable_sigmoid.comp (measurable_const.add (measurable_const.mul
      (mp_dynHyper_coord ⟨.chRegimeParam 4 m, rfl⟩).measurable)))
    (fun m => Real.continuous_exp.measurable.comp (measurable_const.add (measurable_const.mul
      (mp_dynHyper_coord ⟨.chRegimeParam 2 m, rfl⟩).measurable)))
    (fun m => Real.continuous_exp.measurable.comp (measurable_const.add (measurable_const.mul
      (mp_dynHyper_coord ⟨.chRegimeParam 3 m, rfl⟩).measurable)))
    (fun m => by
      have hgp : Measurable fun p : DynHyperSpace H R × Time =>
          PathSample.chGP (θ_of p.1) p.2 := by
        have hcomp : (fun p : DynHyperSpace H R × Time => PathSample.chGP (θ_of p.1) p.2)
            = (fun q : (ℝ≥0 → ℝ) × Time => stationaryPath 1 1 q.1 q.2)
              ∘ fun p : DynHyperSpace H R × Time =>
                (p.1 ⟨.chModGP, rfl⟩,
                  p.2 / PathSample.logNorm (Real.log 120) (3 / 5) (θ_s ⟨.chModTimeG, rfl⟩)) := rfl
        rw [hcomp]
        exact (measurable_stationaryPath_uncurry 1 1).comp
          (((mp_dynHyper_coord ⟨.chModGP, rfl⟩).measurable.comp measurable_fst).prodMk
            (measurable_snd.div_const _))
      exact measurable_const.mul (measurable_sigmoid.comp
        ((measurable_const.add (measurable_const.mul
          ((mp_dynHyper_coord ⟨.chRegimeParam 0 m, rfl⟩).measurable.comp measurable_fst))).add
          ((measurable_sigmoid.comp (measurable_const.mul
            ((mp_dynHyper_coord ⟨.chRegimeParam 1 m, rfl⟩).measurable.comp measurable_fst))).mul
            (continuous_tanh.measurable.comp hgp)))))
    (cell₁ := fun ω m => ω (.chStormCells 0 m))
    (cell₂ := fun ω m => ω (.chStormCells 1 m))
    (fun m => (mp_dyn_coord (.chStormCells 0 m)).measurable)
    (fun m => (mp_dyn_coord (.chStormCells 1 m)).measurable)
    (iIndepFun_dynCells_pair_slice (idx := fun ph m => .chStormCells ph m)
      (fun _ _ => rfl) (fun a b hab => by
        rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; cases hab; rfl)
      _ _ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => measurable_id))
    (fun m => by simpa [dynCoordLaw] using mp_dyn_coord (H := H) (R := R) (.chStormCells 0 m))
    (fun m => by simpa [dynCoordLaw] using mp_dyn_coord (H := H) (R := R) (.chStormCells 1 m))
    (ρ_unif := 1 / 4) (M_bar := M_bar) (c_ld := c_ld) (σ_ld := 2 / 5) (c_m_lo := c_m_lo)
    (c_m := c_m) (σ_m := 2 / 5)
    (by norm_num) le_rfl (by dsimp only [M_bar]; positivity)
    (fun θ_d m u => by
      dsimp only [chLd]
      have h1 := sigmoid_lt_one ((-6 + (9 / 5) * staticXiCh θ_s
        + (2 / 5) * θ_d ⟨.chRegimeParam 0 m, rfl⟩)
        + sigmoid ((1 / 2) * θ_d ⟨.chRegimeParam 1 m, rfl⟩)
          * Real.tanh (PathSample.chGP (θ_of θ_d) u))
      linarith)
    (by dsimp only [c_ld]; positivity) (by norm_num) (by dsimp only [c_m_lo]; positivity)
    (by dsimp only [c_m]; positivity) (by norm_num)
    (Z_ld := fun θ_d m => θ_d ⟨.chRegimeParam 0 m, rfl⟩)
    (Z_m1 := fun θ_d m => θ_d ⟨.chRegimeParam 2 m, rfl⟩)
    (Z_m2 := fun θ_d m => θ_d ⟨.chRegimeParam 3 m, rfl⟩)
    (fun θ_d m u => by
      dsimp only [chLd, c_ld]
      refine (mul_le_mul_of_nonneg_left (sigmoid_le_exp _) (by norm_num)).trans ?_
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      have hst := sigmoid_mul_tanh_le_one
        ((1 / 2) * θ_d ⟨.chRegimeParam 1 m, rfl⟩) (PathSample.chGP (θ_of θ_d) u)
      linarith)
    (fun θ_d m => by
      constructor
      · dsimp only [chM₁, c_m_lo]; unfold PathSample.logNorm
        rw [mul_assoc, ← Real.exp_add, exp_log_mul_ag (by norm_num)]
        refine Real.exp_le_exp.mpr ?_
        have hlog : Real.log (9 / 200 : ℝ) = Real.log (45 / 1000 : ℝ) := by norm_num
        rw [← hlog]; linarith
      · dsimp only [chM₂, c_m_lo]; unfold PathSample.logNorm
        rw [mul_assoc, ← Real.exp_add, exp_log_mul_ag (by norm_num)]
        refine Real.exp_le_exp.mpr ?_
        have hlog : Real.log (9 / 200 : ℝ) ≤ Real.log (350 / 1000 : ℝ) :=
          Real.log_le_log (by norm_num) (by norm_num)
        linarith)
    (fun θ_d m => by
      constructor
      · dsimp only [chM₁, c_m]; unfold PathSample.logNorm
        rw [mul_assoc, ← Real.exp_add, exp_log_mul_ag (by norm_num)]
        refine Real.exp_le_exp.mpr ?_
        have hlog : Real.log (45 / 1000 : ℝ) ≤ Real.log (7 / 20 : ℝ) :=
          Real.log_le_log (by norm_num) (by norm_num)
        linarith
      · dsimp only [chM₂, c_m]; unfold PathSample.logNorm
        rw [mul_assoc, ← Real.exp_add, exp_log_mul_ag (by norm_num)]
        refine Real.exp_le_exp.mpr ?_
        have hlog : Real.log (350 / 1000 : ℝ) = Real.log (7 / 20 : ℝ) := by norm_num
        rw [hlog]; linarith)
    P_m
    (fun u v u' => congrArg pausedPath (splitDynHyper_not_ag (fun ⟨_, h'⟩ => by
      rcases h' with h' | h' <;> exact absurd (congrArg Subtype.val h') (by simp)) u u' v))
    (fun m u v v' => by
      have h1 := splitDynHyper_yes_ag (P := P_m) ⟨m, Or.inl rfl⟩ u v v'
      have h2 := splitDynHyper_yes_ag (P := P_m) ⟨m, Or.inr rfl⟩ u v v'
      dsimp only [chM₁, chM₂]; rw [h1, h2])
    (fun m u v v' => splitDynHyper_yes_ag (P := P_m) ⟨m, Or.inl rfl⟩ u v v')
    (fun m u v v' => splitDynHyper_yes_ag (P := P_m) ⟨m, Or.inr rfl⟩ u v v')
    (fun m => by
      have hpt : ∀ θ_d : DynHyperSpace H R,
          ENNReal.ofReal (chM₁ θ_d m + chM₂ θ_d m)
          ≤ ENNReal.ofReal (((9 / 200 : ℝ) * Real.exp ((2 / 5 : ℝ) * xi_hi))
              * Real.exp ((2 / 5 : ℝ) * θ_d ⟨.chRegimeParam 2 m, rfl⟩)
            + ((7 / 20 : ℝ) * Real.exp ((2 / 5 : ℝ) * xi_hi))
              * Real.exp ((2 / 5 : ℝ) * θ_d ⟨.chRegimeParam 3 m, rfl⟩)) := fun θ_d => by
        refine ENNReal.ofReal_le_ofReal (add_le_add ?_ ?_)
        · dsimp only [chM₁]; unfold PathSample.logNorm
          rw [mul_assoc, ← Real.exp_add, exp_log_mul_ag (by norm_num)]
          refine Real.exp_le_exp.mpr ?_
          have hlog : Real.log (45 / 1000 : ℝ) = Real.log (9 / 200 : ℝ) := by norm_num
          rw [hlog]; linarith
        · dsimp only [chM₂]; unfold PathSample.logNorm
          rw [mul_assoc, ← Real.exp_add, exp_log_mul_ag (by norm_num)]
          refine Real.exp_le_exp.mpr ?_
          have hlog : Real.log (350 / 1000 : ℝ) = Real.log (7 / 20 : ℝ) := by norm_num
          rw [hlog]; linarith
      refine (lintegral_mono hpt).trans ?_
      refine (lintegral_logNorm_add_le
        (by simpa [hyperCoordLaw] using
          mp_dynHyper_coord (H := H) (R := R) ⟨.chRegimeParam 2 m, rfl⟩)
        (by simpa [hyperCoordLaw] using
          mp_dynHyper_coord (H := H) (R := R) ⟨.chRegimeParam 3 m, rfl⟩)
        (by positivity) (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
      dsimp only [M_bar]
      rw [← add_mul, mul_assoc, ← Real.exp_add]
      refine le_of_eq ?_; congr 1; · norm_num
      · congr 1; ring)
    (fun m => by
      simpa [hyperCoordLaw] using mp_dynHyper_coord (H := H) (R := R) ⟨.chRegimeParam 2 m, rfl⟩)
    (fun m => by
      simpa [hyperCoordLaw] using mp_dynHyper_coord (H := H) (R := R) ⟨.chRegimeParam 3 m, rfl⟩)
    P_ld
    (fun u v u' => congrArg pausedPath (splitDynHyper_not_ag (fun ⟨_, h'⟩ =>
      absurd (congrArg Subtype.val h') (by simp)) u u' v))
    (fun m u v u' => splitDynHyper_not_ag (fun ⟨_, h'⟩ => by
      have := congrArg Subtype.val h'; simp [HyperCoord.chRegimeParam.injEq] at this) u u' v)
    (fun m u v u' => splitDynHyper_not_ag (fun ⟨_, h'⟩ => by
      have := congrArg Subtype.val h'; simp [HyperCoord.chRegimeParam.injEq] at this) u u' v)
    (fun m u v v' => splitDynHyper_yes_ag (P := P_ld) ⟨m, rfl⟩ u v v')
    (fun m => by
      simpa [hyperCoordLaw] using mp_dynHyper_coord (H := H) (R := R) ⟨.chRegimeParam 0 m, rfl⟩)
    (t₀ := t₀ - h₀) (δ := h₀ + W) (M := 1) (k := 1) (by linarith) hT₁ hscale hzm hzld hz1 hz12
    hz23 hz34 hρ64 (by simpa using haM4)
  have hae : ({q : DynHyperSpace H R × DynSpace H R |
        ∃ t ∈ Set.Icc t₀ (t₀ + W),
          0 < backlog (channelStormRaw (extractHyper (assembleRaw θ_s q).1)
            (extractDyn q.2)) t} : Set _)
      ≤ᵐ[condMeasure (H := H) (R := R)]
      ({q | ∃ S ∈ (Finset.range 1).powersetCard 1,
          ∀ j ∈ S, 0 < channelStormRaw (θ_of q.1) (extractDyn q.2)
                ((t₀ - h₀) + ((j + 1 : ℕ) : ℝ) * (h₀ + W))
            - channelStormRaw (θ_of q.1) (extractDyn q.2) ((t₀ - h₀) + (j : ℝ) * (h₀ + W))}
        ∪ {q | Tame (channelStormRaw (θ_of q.1) (extractDyn q.2))
            ∧ A < backlog (channelStormRaw (θ_of q.1) (extractDyn q.2)) (t₀ - h₀)
                + (channelStormRaw (θ_of q.1) (extractDyn q.2) ((t₀ - h₀) + (1 : ℕ) * (h₀ + W))
                  - channelStormRaw (θ_of q.1) (extractDyn q.2) (t₀ - h₀))}) := by
    filter_upwards [htame] with q hq hpos
    rw [sliceHyper_eq θ_s q] at hq hpos
    have hmono : Monotone (channelStormRaw (θ_of q.1) (extractDyn q.2)) :=
      switchedCoxRaw_twoPhase_monotone (pausedPath_zero _) (pausedPath_monotone _)
        (PathSample.logNorm_pos _ _ _).le
        (w := chW q.1) (mean₁ := chM₁ q.1) (mean₂ := chM₂ q.1) (load := chLd q.1)
        (fun _ => sigmoid_pos _) (fun _ => sigmoid_lt_one _)
        (fun _ => PathSample.logNorm_pos _ _ _) (fun _ => PathSample.logNorm_pos _ _ _)
        (fun m => continuous_const.mul (continuous_sigmoid.comp
          (continuous_const.add (continuous_const.mul (continuous_tanh.comp
            ((continuous_stationaryPath 1 1 _).comp (continuous_id.div_const _)))))))
        (fun _ _ => mul_nonneg (by norm_num) (sigmoid_pos _).le)
        (ρ := 1 / 4) (fun m u => by
          dsimp only [chLd]
          have h1 := sigmoid_lt_one ((-6 + (9 / 5) * staticXiCh θ_s
            + (2 / 5) * q.1 ⟨.chRegimeParam 0 m, rfl⟩)
            + sigmoid ((1 / 2) * q.1 ⟨.chRegimeParam 1 m, rfl⟩)
              * Real.tanh (PathSample.chGP (θ_of q.1) u))
          linarith)
        (fun _ => pausedPath_zero _) (fun _ => pausedPath_zero _)
        (fun _ => pausedPath_monotone _) (fun _ => pausedPath_monotone _)
    rcases backlog_interval_pos_dichotomy hq hmono hW hh₀ hpos with hinc | hbl
    · left
      refine ⟨{0}, by simp, fun j hj => ?_⟩
      simp only [Finset.mem_singleton] at hj; subst hj
      simpa [show t₀ - h₀ + (h₀ + W) = t₀ + W by ring] using hinc
    · right
      refine ⟨hq, ?_⟩
      simpa [show t₀ - h₀ + (h₀ + W) = t₀ + W by ring] using lt_of_lt_of_le hA_lt hbl
  refine (measure_mono_ae hae).trans (hmain.trans (ENNReal.ofReal_le_ofReal ?_))
  unfold channelStormPosUB; dsimp only [c_ld, c_m_lo, c_m, M_bar]
  have hM4_pos : 0 < ((7 / 20 : ℝ) * Real.exp ((2 / 5 : ℝ) * xi_hi))
      * Real.exp ((2 / 5 : ℝ) * z₄) := by positivity
  have h1 := mul_le_mul_of_nonneg_right hlam_hi (show (0 : ℝ) ≤ h₀ + W by linarith)
  have h2 := mul_le_mul_of_nonneg_right hlam_hi
    (show (0 : ℝ) ≤ T₁ + (h₀ + W) + scale
      * (((7 / 20 : ℝ) * Real.exp ((2 / 5 : ℝ) * xi_hi)) * Real.exp ((2 / 5 : ℝ) * z₄)) by
      nlinarith)
  simp only [Nat.cast_one, one_mul, pow_one, Nat.factorial_one, div_one]
  linarith

/-- Helper: switch-free interval probability bound for any unit-rate Poisson switch coordinate. -/
private theorem switch_pos_on_Icc_le {sw : DynHyperSpace H R → Cells}
    (hmp : MeasurePreserving sw dynHyperMeasure (cellsLaw 1 (Measure.dirac (1 : ℝ))))
    {lamSw t₀ W : ℝ} (hlam : 0 ≤ lamSw) (hW : 0 ≤ W) :
    dynHyperMeasure {θ_d : DynHyperSpace H R |
        0 < pausedPath (sw θ_d) (lamSw * (t₀ + W)) - pausedPath (sw θ_d) (lamSw * t₀)}
      ≤ ENNReal.ofReal (lamSw * W) := by
  have hle : lamSw * t₀ ≤ lamSw * (t₀ + W) := by nlinarith
  have hdir0 : Measure.dirac (1 : ℝ) (Set.Iic (0 : ℝ)) = 0 := by simp
  have hlaw := hasLaw_pausedPath_sub 1 (Measure.dirac (1 : ℝ)) hdir0 hle
  have hm_sub : Measurable fun c : Cells =>
      pausedPath c (lamSw * (t₀ + W)) - pausedPath c (lamSw * t₀) :=
    (measurable_pausedPath _).sub (measurable_pausedPath _)
  have hm_tot : Measurable fun θ_d : DynHyperSpace H R =>
      pausedPath (sw θ_d) (lamSw * (t₀ + W)) - pausedPath (sw θ_d) (lamSw * t₀) :=
    hm_sub.comp hmp.measurable
  have hmap : Measure.map (fun θ_d : DynHyperSpace H R =>
        pausedPath (sw θ_d) (lamSw * (t₀ + W)) - pausedPath (sw θ_d) (lamSw * t₀))
        dynHyperMeasure
      = pauseLaw (Real.toNNReal (1 * (lamSw * (t₀ + W) - lamSw * t₀)))
          (Measure.dirac (1 : ℝ)) := by
    have hcomp : (fun θ_d : DynHyperSpace H R =>
          pausedPath (sw θ_d) (lamSw * (t₀ + W)) - pausedPath (sw θ_d) (lamSw * t₀))
        = (fun c : Cells => pausedPath c (lamSw * (t₀ + W)) - pausedPath c (lamSw * t₀)) ∘ sw :=
      rfl
    rw [hcomp, ← Measure.map_map hm_sub hmp.measurable, hmp.map_eq]
    exact hlaw.map_eq
  change dynHyperMeasure ((fun θ_d : DynHyperSpace H R =>
    pausedPath (sw θ_d) (lamSw * (t₀ + W)) - pausedPath (sw θ_d) (lamSw * t₀)) ⁻¹' Set.Ioi 0) ≤ _
  rw [← Measure.map_apply hm_tot measurableSet_Ioi, hmap]
  have hsub_ne : Set.Ioi (0 : ℝ) ⊆ {x : ℝ | x ≠ 0} := fun x hx => ne_of_gt (Set.mem_Ioi.mp hx)
  refine (measure_mono hsub_ne).trans ((pauseLaw_dirac_one_ne_zero_le _).trans ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  have heq : (1 : ℝ) * (lamSw * (t₀ + W) - lamSw * t₀) = lamSw * W := by ring
  rw [Real.coe_toNNReal _ (by rw [heq]; exact mul_nonneg hlam hW), heq]

end IntervalSupBounds

/-! ## Section 3: Target latency, static NIC/RTT bounds, and device median-L2 aggregate -/

section TargetAndDeviceAggregates

/-- Deterministic NIC TX baseline upper bound `txNicBase ≤ (1 / 2) * hostNicScale`. -/
theorem txNicBase_le (θ : HyperPaths H R) (ω : DynPaths H R) (h : H) :
    PathSample.txNicBase θ ω h ≤ (1 / 2 : ℝ) * PathSample.hostNicScale θ h := by
  unfold PathSample.txNicBase
  have hs := (sigmoid_lt_one ((1 / 2 : ℝ) * ω (.hostNicSplitG h))).le
  have hnn : 0 ≤ PathSample.hostNicScale θ h := (PathSample.logNorm_pos _ _ _).le
  nlinarith

/-- Deterministic NIC RX baseline upper bound `rxNicBase ≤ (1 / 2) * hostNicScale`. -/
theorem rxNicBase_le (θ : HyperPaths H R) (ω : DynPaths H R) (h : H) :
    PathSample.rxNicBase θ ω h ≤ (1 / 2 : ℝ) * PathSample.hostNicScale θ h := by
  unfold PathSample.rxNicBase
  have hs := (sigmoid_lt_one (-(1 / 2 : ℝ) * ω (.hostNicSplitG h))).le
  have hnn : 0 ≤ PathSample.hostNicScale θ h := (PathSample.logNorm_pos _ _ _).le
  nlinarith

/-- Deterministic one-way base propagation bound `baseSplit * baseRtt ≤ baseRtt`. -/
theorem baseSplit_mul_baseRtt_le [DecidableEq H] (θ : HyperPaths H R) (ω : DynPaths H R)
    (i j : H) :
    PathSample.baseSplit θ ω i j * PathSample.baseRtt θ i j ≤ PathSample.baseRtt θ i j := by
  have hs := (PathSample.baseSplit_lt_one θ ω i j).le
  have hr := (PathSample.baseRtt_pos θ i j).le
  nlinarith

/-- Static target-latency switching rate extracted from `θ_s`. -/
def staticTargetSwRate (θ_s : StaticHyperSpace H R) : ℝ :=
  PathSample.logNorm (Real.log (1 / 600)) 1 (θ_s ⟨.swTargetRateG, rfl⟩)

/-- **Uniform interval upper bound on `targetLatencyAt` over `[t₀, t₀ + W]`:**
if `(1 / 20) * exp ((7 / 20) * z₀ + 1 / 2) ≤ L_hi`, then
`P(∃ t ∈ [t₀, t₀ + W], L_hi < targetLatencyAt θ t) ≤ staticTargetSwRate θ_s * W + exp(-(z₀² / 2))`.
-/
theorem condMeasure_targetLatency_interval_gt_le (θ_s : StaticHyperSpace H R)
    {t₀ W z₀ L_hi : ℝ} (hW : 0 ≤ W) (hz0 : 0 ≤ z₀)
    (hL : (1 / 20 : ℝ) * Real.exp ((7 / 20 : ℝ) * z₀ + 1 / 2) ≤ L_hi) :
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        ∃ t ∈ Set.Icc t₀ (t₀ + W),
          L_hi < PathSample.targetLatencyAt (extractHyper (assembleRaw θ_s q).1) t}
      ≤ ENNReal.ofReal (staticTargetSwRate θ_s * W + Real.exp (-(z₀ ^ 2 / 2))) := by
  let lamSw := staticTargetSwRate θ_s
  have hlam_pos : 0 < lamSw := PathSample.logNorm_pos _ _ _
  let mOf : DynHyperSpace H R → ℤ := fun θ_d =>
    regimeIdx (pausedPath (θ_d ⟨.swTargetCells, rfl⟩)) lamSw t₀
  have hm_mOf : Measurable mOf :=
    Int.measurable_floor.comp ((measurable_pausedPath _).comp
      (mp_dynHyper_coord ⟨.swTargetCells, rfl⟩).measurable)
  let E_sw : Set (DynHyperSpace H R) :=
    {θ_d | 0 < pausedPath (θ_d ⟨.swTargetCells, rfl⟩) (lamSw * (t₀ + W))
             - pausedPath (θ_d ⟨.swTargetCells, rfl⟩) (lamSw * t₀)}
  let E_z : Set (DynHyperSpace H R) :=
    {θ_d | z₀ < θ_d ⟨.targetRegimeParam 0 (mOf θ_d), rfl⟩}
  have hsub : {q : DynHyperSpace H R × DynSpace H R |
        ∃ t ∈ Set.Icc t₀ (t₀ + W),
          L_hi < PathSample.targetLatencyAt (extractHyper (assembleRaw θ_s q).1) t}
      ⊆ (E_sw ×ˢ Set.univ) ∪ (E_z ×ˢ Set.univ) := by
    intro q ⟨t, ht, hgt⟩
    by_cases hsw : q.1 ∈ E_sw
    · exact Or.inl ⟨hsw, Set.mem_univ _⟩
    · right; refine ⟨?_, Set.mem_univ _⟩
      by_contra hz
      simp only [E_z, Set.mem_ofPred_eq, not_lt] at hz
      have hsw_eq : pausedPath (q.1 ⟨.swTargetCells, rfl⟩) (lamSw * (t₀ + W))
          = pausedPath (q.1 ⟨.swTargetCells, rfl⟩) (lamSw * t₀) := by
        have hle := pausedPath_monotone (q.1 ⟨.swTargetCells, rfl⟩)
          (show lamSw * t₀ ≤ lamSw * (t₀ + W) by nlinarith)
        simp only [E_sw, Set.mem_ofPred_eq, not_lt] at hsw; linarith
      have hreg : PathSample.targetRegime (sliceHyper θ_s q.1) t = mOf q.1 := by
        have hlo := pausedPath_monotone (q.1 ⟨.swTargetCells, rfl⟩)
          (mul_le_mul_of_nonneg_left ht.1 hlam_pos.le)
        have hhi := pausedPath_monotone (q.1 ⟨.swTargetCells, rfl⟩)
          (mul_le_mul_of_nonneg_left ht.2 hlam_pos.le)
        change ⌊pausedPath (q.1 ⟨.swTargetCells, rfl⟩) (lamSw * t)⌋
          = ⌊pausedPath (q.1 ⟨.swTargetCells, rfl⟩) (lamSw * t₀)⌋
        rw [show pausedPath (q.1 ⟨.swTargetCells, rfl⟩) (lamSw * t)
            = pausedPath (q.1 ⟨.swTargetCells, rfl⟩) (lamSw * t₀) by linarith]
      rw [sliceHyper_eq θ_s q] at hgt
      have hle_L : PathSample.targetLatencyAt (sliceHyper θ_s q.1) t ≤ L_hi := by
        unfold PathSample.targetLatencyAt
        rw [hreg]
        have hgp : PathSample.targetGP (sliceHyper θ_s q.1) t ≤ 1 := by
          unfold PathSample.targetGP
          exact (le_abs_self _).trans
            (abs_scaledBand_le zero_le_one (PathSample.logNorm_pos _ _ _) _ _)
        have hamp0 : 0 ≤ (1 / 2 : ℝ)
            * sigmoid (sliceHyper θ_s q.1 (.targetRegimeParam 1 (mOf q.1))) :=
          mul_nonneg (by norm_num) (sigmoid_pos _).le
        have hamp1 : (1 / 2 : ℝ)
            * sigmoid (sliceHyper θ_s q.1 (.targetRegimeParam 1 (mOf q.1))) ≤ 1 / 2 := by
          linarith [sigmoid_lt_one (sliceHyper θ_s q.1 (.targetRegimeParam 1 (mOf q.1)))]
        have hbase : PathSample.logNorm (Real.log (1 / 20)) (7 / 20)
              (sliceHyper θ_s q.1 (.targetRegimeParam 0 (mOf q.1)))
            ≤ (1 / 20 : ℝ) * Real.exp ((7 / 20 : ℝ) * z₀) := by
          unfold PathSample.logNorm
          rw [Real.exp_add, Real.exp_log (by norm_num)]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
          have hz' : q.1 ⟨.targetRegimeParam 0 (mOf q.1), rfl⟩ ≤ z₀ := hz
          change (7 / 20 : ℝ) * q.1 ⟨.targetRegimeParam 0 (mOf q.1), rfl⟩ ≤ _
          linarith
        have hexp : Real.exp ((1 / 2 : ℝ)
              * sigmoid (sliceHyper θ_s q.1 (.targetRegimeParam 1 (mOf q.1)))
              * PathSample.targetGP (sliceHyper θ_s q.1) t)
            ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr (by nlinarith)
        calc _ ≤ ((1 / 20 : ℝ) * Real.exp ((7 / 20 : ℝ) * z₀)) * Real.exp (1 / 2 : ℝ) :=
              mul_le_mul hbase hexp (Real.exp_pos _).le (by positivity)
          _ = (1 / 20 : ℝ) * Real.exp ((7 / 20 : ℝ) * z₀ + 1 / 2) := by
              rw [mul_assoc, ← Real.exp_add]
          _ ≤ L_hi := hL
      linarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  unfold condMeasure
  rw [Measure.prod_prod, measure_univ, mul_one, Measure.prod_prod, measure_univ, mul_one]
  have hP_sw : dynHyperMeasure E_sw ≤ ENNReal.ofReal (lamSw * W) := by
    have hmp_sw : MeasurePreserving (fun θ_d : DynHyperSpace H R => θ_d ⟨.swTargetCells, rfl⟩)
        dynHyperMeasure (cellsLaw 1 (Measure.dirac (1 : ℝ))) := by
      simpa [hyperCoordLaw] using mp_dynHyper_coord (H := H) (R := R) ⟨.swTargetCells, rfl⟩
    exact switch_pos_on_Icc_le hmp_sw hlam_pos.le hW
  let P0 : DynHyperCoord H R → Prop := fun c => ∃ m : ℤ, c = ⟨.targetRegimeParam 0 m, rfl⟩
  classical
  have hP_z : dynHyperMeasure E_z ≤ ENNReal.ofReal (Real.exp (-(z₀ ^ 2 / 2))) :=
    dynHyperMeasure_coord_at_regime_Ioi_le hm_mOf P0
      (fun u v u' => congrArg pausedPath (splitDynHyper_not_ag (fun ⟨_, h'⟩ =>
        absurd (congrArg Subtype.val h') (by simp)) u u' v))
      (fun m u v v' => splitDynHyper_yes_ag (P := P0) ⟨m, rfl⟩ u v v')
      (fun m => by
        simpa [hyperCoordLaw] using
          mp_dynHyper_coord (H := H) (R := R) ⟨.targetRegimeParam 0 m, rfl⟩) hz0
  refine (add_le_add hP_sw hP_z).trans ?_
  rw [← ENNReal.ofReal_add (mul_nonneg hlam_pos.le hW) (Real.exp_pos _).le]

/-- **Uniform interval lower bound on `targetLatencyAt` over `[t₀, t₀ + W]`:**
if `L_lo ≤ (1 / 20) * exp (-(7 / 20) * z₀ - 1 / 2)`, then
`P(∃ t ∈ [t₀, t₀ + W], targetLatencyAt θ t < L_lo) ≤ staticTargetSwRate θ_s * W + exp(-(z₀² / 2))`.
-/
theorem condMeasure_targetLatency_interval_lt_le (θ_s : StaticHyperSpace H R)
    {t₀ W z₀ L_lo : ℝ} (hW : 0 ≤ W) (hz0 : 0 ≤ z₀)
    (hL : L_lo ≤ (1 / 20 : ℝ) * Real.exp (-((7 / 20 : ℝ) * z₀) - 1 / 2)) :
    condMeasure {q : DynHyperSpace H R × DynSpace H R |
        ∃ t ∈ Set.Icc t₀ (t₀ + W),
          PathSample.targetLatencyAt (extractHyper (assembleRaw θ_s q).1) t < L_lo}
      ≤ ENNReal.ofReal (staticTargetSwRate θ_s * W + Real.exp (-(z₀ ^ 2 / 2))) := by
  let lamSw := staticTargetSwRate θ_s
  have hlam_pos : 0 < lamSw := PathSample.logNorm_pos _ _ _
  let mOf : DynHyperSpace H R → ℤ := fun θ_d =>
    regimeIdx (pausedPath (θ_d ⟨.swTargetCells, rfl⟩)) lamSw t₀
  have hm_mOf : Measurable mOf :=
    Int.measurable_floor.comp ((measurable_pausedPath _).comp
      (mp_dynHyper_coord ⟨.swTargetCells, rfl⟩).measurable)
  let E_sw : Set (DynHyperSpace H R) :=
    {θ_d | 0 < pausedPath (θ_d ⟨.swTargetCells, rfl⟩) (lamSw * (t₀ + W))
             - pausedPath (θ_d ⟨.swTargetCells, rfl⟩) (lamSw * t₀)}
  let E_z : Set (DynHyperSpace H R) :=
    {θ_d | θ_d ⟨.targetRegimeParam 0 (mOf θ_d), rfl⟩ < -z₀}
  have hsub : {q : DynHyperSpace H R × DynSpace H R |
        ∃ t ∈ Set.Icc t₀ (t₀ + W),
          PathSample.targetLatencyAt (extractHyper (assembleRaw θ_s q).1) t < L_lo}
      ⊆ (E_sw ×ˢ Set.univ) ∪ (E_z ×ˢ Set.univ) := by
    intro q ⟨t, ht, hlt⟩
    by_cases hsw : q.1 ∈ E_sw
    · exact Or.inl ⟨hsw, Set.mem_univ _⟩
    · right; refine ⟨?_, Set.mem_univ _⟩
      by_contra hz
      simp only [E_z, Set.mem_ofPred_eq, not_lt] at hz
      have hsw_eq : pausedPath (q.1 ⟨.swTargetCells, rfl⟩) (lamSw * (t₀ + W))
          = pausedPath (q.1 ⟨.swTargetCells, rfl⟩) (lamSw * t₀) := by
        have hle := pausedPath_monotone (q.1 ⟨.swTargetCells, rfl⟩)
          (show lamSw * t₀ ≤ lamSw * (t₀ + W) by nlinarith)
        simp only [E_sw, Set.mem_ofPred_eq, not_lt] at hsw; linarith
      have hreg : PathSample.targetRegime (sliceHyper θ_s q.1) t = mOf q.1 := by
        have hlo := pausedPath_monotone (q.1 ⟨.swTargetCells, rfl⟩)
          (mul_le_mul_of_nonneg_left ht.1 hlam_pos.le)
        have hhi := pausedPath_monotone (q.1 ⟨.swTargetCells, rfl⟩)
          (mul_le_mul_of_nonneg_left ht.2 hlam_pos.le)
        change ⌊pausedPath (q.1 ⟨.swTargetCells, rfl⟩) (lamSw * t)⌋
          = ⌊pausedPath (q.1 ⟨.swTargetCells, rfl⟩) (lamSw * t₀)⌋
        rw [show pausedPath (q.1 ⟨.swTargetCells, rfl⟩) (lamSw * t)
            = pausedPath (q.1 ⟨.swTargetCells, rfl⟩) (lamSw * t₀) by linarith]
      rw [sliceHyper_eq θ_s q] at hlt
      have hge_L : L_lo ≤ PathSample.targetLatencyAt (sliceHyper θ_s q.1) t := by
        unfold PathSample.targetLatencyAt
        rw [hreg]
        have hgp : -1 ≤ PathSample.targetGP (sliceHyper θ_s q.1) t := by
          unfold PathSample.targetGP
          exact neg_le_of_abs_le
            (abs_scaledBand_le zero_le_one (PathSample.logNorm_pos _ _ _) _ _)
        have hamp0 : 0 ≤ (1 / 2 : ℝ)
            * sigmoid (sliceHyper θ_s q.1 (.targetRegimeParam 1 (mOf q.1))) :=
          mul_nonneg (by norm_num) (sigmoid_pos _).le
        have hamp1 : (1 / 2 : ℝ)
            * sigmoid (sliceHyper θ_s q.1 (.targetRegimeParam 1 (mOf q.1))) ≤ 1 / 2 := by
          linarith [sigmoid_lt_one (sliceHyper θ_s q.1 (.targetRegimeParam 1 (mOf q.1)))]
        have hbase : (1 / 20 : ℝ) * Real.exp (-((7 / 20 : ℝ) * z₀))
            ≤ PathSample.logNorm (Real.log (1 / 20)) (7 / 20)
                (sliceHyper θ_s q.1 (.targetRegimeParam 0 (mOf q.1))) := by
          unfold PathSample.logNorm
          rw [Real.exp_add, Real.exp_log (by norm_num)]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
          have hz' : -z₀ ≤ q.1 ⟨.targetRegimeParam 0 (mOf q.1), rfl⟩ := hz
          change _ ≤ (7 / 20 : ℝ) * q.1 ⟨.targetRegimeParam 0 (mOf q.1), rfl⟩
          linarith
        have hexp : Real.exp (-(1 / 2 : ℝ))
            ≤ Real.exp ((1 / 2 : ℝ)
                * sigmoid (sliceHyper θ_s q.1 (.targetRegimeParam 1 (mOf q.1)))
                * PathSample.targetGP (sliceHyper θ_s q.1) t) :=
          Real.exp_le_exp.mpr (by nlinarith)
        calc L_lo ≤ (1 / 20 : ℝ) * Real.exp (-((7 / 20 : ℝ) * z₀) - 1 / 2) := hL
          _ = ((1 / 20 : ℝ) * Real.exp (-((7 / 20 : ℝ) * z₀))) * Real.exp (-(1 / 2 : ℝ)) := by
              rw [mul_assoc, ← Real.exp_add]; rfl
          _ ≤ _ := mul_le_mul hbase hexp (Real.exp_pos _).le (PathSample.logNorm_pos _ _ _).le
      linarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  unfold condMeasure
  rw [Measure.prod_prod, measure_univ, mul_one, Measure.prod_prod, measure_univ, mul_one]
  have hP_sw : dynHyperMeasure E_sw ≤ ENNReal.ofReal (lamSw * W) := by
    have hmp_sw : MeasurePreserving (fun θ_d : DynHyperSpace H R => θ_d ⟨.swTargetCells, rfl⟩)
        dynHyperMeasure (cellsLaw 1 (Measure.dirac (1 : ℝ))) := by
      simpa [hyperCoordLaw] using mp_dynHyper_coord (H := H) (R := R) ⟨.swTargetCells, rfl⟩
    exact switch_pos_on_Icc_le hmp_sw hlam_pos.le hW
  let P0 : DynHyperCoord H R → Prop := fun c => ∃ m : ℤ, c = ⟨.targetRegimeParam 0 m, rfl⟩
  classical
  have hP_z : dynHyperMeasure E_z ≤ ENNReal.ofReal (Real.exp (-(z₀ ^ 2 / 2))) :=
    dynHyperMeasure_coord_at_regime_Iio_neg_le hm_mOf P0
      (fun u v u' => congrArg pausedPath (splitDynHyper_not_ag (fun ⟨_, h'⟩ =>
        absurd (congrArg Subtype.val h') (by simp)) u u' v))
      (fun m u v v' => splitDynHyper_yes_ag (P := P0) ⟨m, rfl⟩ u v v')
      (fun m => by
        simpa [hyperCoordLaw] using
          mp_dynHyper_coord (H := H) (R := R) ⟨.targetRegimeParam 0 m, rfl⟩) hz0
  refine (add_le_add hP_sw hP_z).trans ?_
  rw [← ENNReal.ofReal_add (mul_nonneg hlam_pos.le hW) (Real.exp_pos _).le]

/-- **Young-inequality tightened median-of-131 device timestamp L2 bound on `condMeasure`:**
on the good event `G` where at most `54` of the `131` blocks in `S` have a Cox outlier AND
`hostPaused` is `0` at every query time `qOf b` (`b ∈ S`), any median `M` of `devTotalReportErr`
over `S` satisfies:
`∫⁻ q, G.indicator (fun q => ENNReal.ofReal (M q ^ 2)) q ∂condMeasure`
`≤ ENNReal.ofReal ((131 / 11 : ℝ) * ((21 / 20 : ℝ) * (6 / 10 ^ 8 : ℝ) + 21 * (qStep / 2) ^ 2))`. -/
theorem condMeasure_devReport_median_sq_le (dep : Deployment H R) (x : Option (Fin R))
    (θ_s : StaticHyperSpace H R)
    (S : Finset ℕ) (hS : S.card ≤ 131) (tOf qOf : ℕ → Time)
    (M : DynHyperSpace H R × DynSpace H R → ℝ)
    (hM_lo : ∀ q, 66 ≤ (S.filter fun b =>
      PathSample.devTotalReportErr (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2)
        dep x b (tOf b) (qOf b) ≤ M q).card)
    (hM_hi : ∀ q, 66 ≤ (S.filter fun b =>
      M q ≤ PathSample.devTotalReportErr (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2)
        dep x b (tOf b) (qOf b)).card) :
    let h := PathSample.devHost dep x
    let qStep := PathSample.logNorm (Real.log (1 / 2000)) (1 / 2) (θ_s ⟨.devQuantStepG x, rfl⟩)
    let G : Set (DynHyperSpace H R × DynSpace H R) :=
      {q | (S.filter fun b => q.2 (.devOutU x b) <
              (1 / 2) * sigmoid ((-5 + (2 / 5)
                  * PathSample.xiOs (extractHyper (assembleRaw θ_s q).1) h
                + (3 / 10) * extractHyper (assembleRaw θ_s q).1
                (.devRegimeParam x 4 (PathSample.hostRegime (extractHyper (assembleRaw θ_s q).1)
                  h (tOf b))))
                + (1 / 2) * Real.tanh (PathSample.devGP (extractHyper (assembleRaw θ_s q).1)
                  x 2 (tOf b)))).card ≤ 54
          ∧ ∀ b ∈ S,
              backlog (hostPausedRaw (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2) h)
                (qOf b) = 0}
    ∫⁻ q, G.indicator (fun q => ENNReal.ofReal (M q ^ 2)) q ∂condMeasure
      ≤ ENNReal.ofReal ((131 / 11 : ℝ) * ((21 / 20 : ℝ) * (6 / 10 ^ 8 : ℝ)
          + 21 * (qStep / 2) ^ 2)) := by
  intro h qStep G
  let repTime := PathSample.logNorm (Real.log 2) (3 / 5) (θ_s ⟨.devReportTimeG x, rfl⟩)
  let gpErr : ℕ → DynHyperSpace H R × DynSpace H R → ℝ := fun b q =>
    PathSample.logNorm (Real.log (1 / 10000)) (2 / 5)
      (q.1 ⟨.devRegimeParam x 2 (regimeIdx (pausedPath (q.1 ⟨.swHostCells h, rfl⟩))
        (staticHostSwRate θ_s h) (tOf b)), rfl⟩)
    * Real.exp (sigmoid (-1 / 2 + (1 / 2) * q.1 ⟨.devRegimeParam x 3
        (regimeIdx (pausedPath (q.1 ⟨.swHostCells h, rfl⟩))
          (staticHostSwRate θ_s h) (tOf b)), rfl⟩)
        * Real.tanh (PathSample.devGP (sliceHyper θ_s q.1) x 1 (tOf b)))
    * stationaryPath 1 1 (q.2 (.devReportGP x)) (tOf b / repTime)
  let qErr : ℕ → DynHyperSpace H R × DynSpace H R → ℝ := fun b q =>
    qStep * (Int.fract (tOf b / qStep + q.2 (.devQuantU x 0)) - 1 / 2)
  have hpt : ∀ q ∈ G, ENNReal.ofReal (M q ^ 2)
      ≤ ENNReal.ofReal ((1 / 11 : ℝ) * ∑ b ∈ S, ((21 / 20 : ℝ) * gpErr b q ^ 2
          + 21 * (qStep / 2) ^ 2)) := fun q ⟨hout, hp0⟩ => by
    refine ENNReal.ofReal_le_ofReal ?_
    let f : ℕ → ℝ := fun b =>
      PathSample.devTotalReportErr (extractHyper (assembleRaw θ_s q).1) (extractDyn q.2)
        dep x b (tOf b) (qOf b)
    let g : ℕ → ℝ := fun b => gpErr b q + qErr b q
    have hneq_sub : (S.filter fun b => f b ≠ g b) ⊆
        (S.filter fun b => q.2 (.devOutU x b) <
          (1 / 2) * sigmoid ((-5 + (2 / 5) * PathSample.xiOs (extractHyper (assembleRaw θ_s q).1) h
            + (3 / 10) * extractHyper (assembleRaw θ_s q).1
            (.devRegimeParam x 4 (PathSample.hostRegime (extractHyper (assembleRaw θ_s q).1)
              h (tOf b))))
            + (1 / 2) * Real.tanh (PathSample.devGP (extractHyper (assembleRaw θ_s q).1)
              x 2 (tOf b)))) := by
      intro b hb
      rcases Finset.mem_filter.mp hb with ⟨hbS, hne⟩
      refine Finset.mem_filter.mpr ⟨hbS, ?_⟩
      by_contra hnot
      apply hne
      dsimp only [f, g, gpErr, qErr]
      have hbl0 : backlog (PathSample.hostPaused (extractHyper (assembleRaw θ_s q).1)
          (extractDyn q.2) h) (qOf b) = 0 :=
        backlog_switchedCox_eq_zero_of_raw (hp0 b hbS)
      unfold PathSample.devTotalReportErr
      dsimp only
      rw [show PathSample.devHost dep x = h from rfl, hbl0, mul_zero, add_zero]
      have hnot' : ¬ extractDyn q.2 (.devOutU x b) <
          (1 / 2) * sigmoid ((-5 + (2 / 5) * PathSample.xiOs (extractHyper (assembleRaw θ_s q).1) h
            + (3 / 10) * extractHyper (assembleRaw θ_s q).1
            (.devRegimeParam x 4 (PathSample.hostRegime (extractHyper (assembleRaw θ_s q).1)
              h (tOf b))))
            + (1 / 2) * Real.tanh (PathSample.devGP (extractHyper (assembleRaw θ_s q).1)
              x 2 (tOf b))) := hnot
      rw [ite_eq_right hnot', add_zero, sliceHyper_eq θ_s q]
      rfl
    have hmed := median_sq_le_of_nonoutlier_sq S f g (M q) 65 54 (hM_lo q) (hM_hi q)
      ((Finset.card_le_card hneq_sub).trans hout)
    have hsum_le : ∑ b ∈ S, g b ^ 2
        ≤ ∑ b ∈ S, ((21 / 20 : ℝ) * gpErr b q ^ 2 + 21 * (qStep / 2) ^ 2) := by
      refine Finset.sum_le_sum fun b _ => ?_
      have hqabs : |qErr b q| ≤ qStep / 2 := devQuantErr_abs_le x (tOf b) θ_s q.2
      have hqsq : qErr b q ^ 2 ≤ (qStep / 2) ^ 2 := by
        rw [← sq_abs (qErr b q)]
        exact pow_le_pow_left₀ (abs_nonneg _) hqabs 2
      have hyoung : (gpErr b q + qErr b q) ^ 2
          ≤ (21 / 20 : ℝ) * gpErr b q ^ 2 + 21 * qErr b q ^ 2 := by
        nlinarith [sq_nonneg (gpErr b q - 20 * qErr b q)]
      dsimp only [g]; linarith
    norm_num at hmed
    nlinarith [sq_nonneg (M q)]
  have hmono_int : ∫⁻ q, G.indicator (fun q => ENNReal.ofReal (M q ^ 2)) q ∂condMeasure
      ≤ ∫⁻ q : DynHyperSpace H R × DynSpace H R,
          ENNReal.ofReal ((1 / 11 : ℝ) * ∑ b ∈ S, ((21 / 20 : ℝ) * gpErr b q ^ 2
            + 21 * (qStep / 2) ^ 2)) ∂condMeasure := by
    refine lintegral_mono fun q => ?_
    by_cases hq : q ∈ G
    · rw [Set.indicator_of_mem hq]; exact hpt q hq
    · rw [Set.indicator_of_notMem hq]; exact zero_le
  -- Rewrite the sum outside the lintegral and apply `condMeasure_devGpErr_sq_lintegral_le`.
  have hsum_int : ∫⁻ q : DynHyperSpace H R × DynSpace H R,
        ENNReal.ofReal ((1 / 11 : ℝ) * ∑ b ∈ S, ((21 / 20 : ℝ) * gpErr b q ^ 2
          + 21 * (qStep / 2) ^ 2)) ∂condMeasure
      ≤ ENNReal.ofReal ((131 / 11 : ℝ) * ((21 / 20 : ℝ) * (6 / 10 ^ 8 : ℝ)
          + 21 * (qStep / 2) ^ 2)) := by
    have hrew : ∀ q : DynHyperSpace H R × DynSpace H R,
        ENNReal.ofReal ((1 / 11 : ℝ) * ∑ b ∈ S, ((21 / 20 : ℝ) * gpErr b q ^ 2
          + 21 * (qStep / 2) ^ 2))
        = ENNReal.ofReal (1 / 11 : ℝ) * ∑ b ∈ S,
            (ENNReal.ofReal (21 / 20 : ℝ) * ENNReal.ofReal (gpErr b q ^ 2)
              + ENNReal.ofReal (21 * (qStep / 2) ^ 2)) := fun q => by
      rw [ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_sum_of_nonneg fun b _ => by positivity]
      congr 1; refine Finset.sum_congr rfl fun b _ => ?_
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num)]
    simp_rw [hrew]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hgp_m : ∀ b, Measurable fun q : DynHyperSpace H R × DynSpace H R =>
        ENNReal.ofReal (gpErr b q ^ 2) := fun b => by
      let mOfb : DynHyperSpace H R → ℤ := fun θ_d =>
        regimeIdx (pausedPath (θ_d ⟨.swHostCells h, rfl⟩)) (staticHostSwRate θ_s h) (tOf b)
      have hm_mOfb : Measurable mOfb :=
        Int.measurable_floor.comp ((measurable_pausedPath _).comp
          (mp_dynHyper_coord ⟨.swHostCells h, rfl⟩).measurable)
      have hgp_dev : Measurable fun θ_d : DynHyperSpace H R =>
          PathSample.devGP (sliceHyper θ_s θ_d) x 1 (tOf b) := by
        have hcomp : (fun θ_d : DynHyperSpace H R =>
              PathSample.devGP (sliceHyper θ_s θ_d) x 1 (tOf b))
            = (fun y => stationaryPath 1 1 y
                (tOf b / PathSample.logNorm (Real.log 120) (3 / 5)
                  (θ_s ⟨.devModTimeG x 1, rfl⟩)))
              ∘ fun θ_d : DynHyperSpace H R => θ_d ⟨.devModGP x 1, rfl⟩ := rfl
        rw [hcomp]
        exact (measurable_stationaryPath_apply 1 1 _).comp
          (mp_dynHyper_coord ⟨.devModGP x 1, rfl⟩).measurable
      have h1 : Measurable fun q : DynHyperSpace H R × DynSpace H R =>
          PathSample.logNorm (Real.log (1 / 10000)) (2 / 5)
            (q.1 ⟨.devRegimeParam x 2 (mOfb q.1), rfl⟩) := by
        have heq : (fun q : DynHyperSpace H R × DynSpace H R =>
              PathSample.logNorm (Real.log (1 / 10000)) (2 / 5)
                (q.1 ⟨.devRegimeParam x 2 (mOfb q.1), rfl⟩))
            = fun q => ∑' m : ℤ, if m = mOfb q.1 then
                PathSample.logNorm (Real.log (1 / 10000)) (2 / 5)
                  (q.1 ⟨.devRegimeParam x 2 m, rfl⟩) else 0 := by
          funext q; rw [tsum_ite_eq]
        rw [heq]
        exact Measurable.tsum fun m =>
          (Real.continuous_exp.measurable.comp (measurable_const.add (measurable_const.mul
            ((mp_dynHyper_coord ⟨.devRegimeParam x 2 m, rfl⟩).measurable.comp
              measurable_fst)))).ite
            (measurableSet_eq_fun measurable_const (hm_mOfb.comp measurable_fst)) measurable_const
      have h2 : Measurable fun q : DynHyperSpace H R × DynSpace H R =>
          Real.exp (sigmoid (-1 / 2 + (1 / 2) * q.1 ⟨.devRegimeParam x 3 (mOfb q.1), rfl⟩)
            * Real.tanh (PathSample.devGP (sliceHyper θ_s q.1) x 1 (tOf b))) := by
        have h3 : Measurable fun q : DynHyperSpace H R × DynSpace H R =>
            q.1 ⟨.devRegimeParam x 3 (mOfb q.1), rfl⟩ := by
          have heq : (fun q : DynHyperSpace H R × DynSpace H R =>
                q.1 ⟨.devRegimeParam x 3 (mOfb q.1), rfl⟩)
              = fun q => ∑' m : ℤ, if m = mOfb q.1 then
                  q.1 ⟨.devRegimeParam x 3 m, rfl⟩ else 0 := by
            funext q; rw [tsum_ite_eq]
          rw [heq]
          exact Measurable.tsum fun m =>
            ((mp_dynHyper_coord ⟨.devRegimeParam x 3 m, rfl⟩).measurable.comp measurable_fst).ite
              (measurableSet_eq_fun measurable_const (hm_mOfb.comp measurable_fst)) measurable_const
        exact Real.continuous_exp.measurable.comp
          ((measurable_sigmoid.comp (measurable_const.add (measurable_const.mul h3))).mul
            (continuous_tanh.measurable.comp (hgp_dev.comp measurable_fst)))
      have h3 : Measurable fun q : DynHyperSpace H R × DynSpace H R =>
          stationaryPath 1 1 (q.2 (.devReportGP x)) (tOf b / repTime) :=
        (measurable_stationaryPath_apply 1 1 _).comp
          ((mp_dyn_coord (.devReportGP x)).measurable.comp measurable_snd)
      exact (((h1.mul h2).mul h3).pow_const 2).ennreal_ofReal
    have hsum_comm : ∫⁻ q : DynHyperSpace H R × DynSpace H R,
          (∑ b ∈ S, (ENNReal.ofReal (21 / 20 : ℝ) * ENNReal.ofReal (gpErr b q ^ 2)
            + ENNReal.ofReal (21 * (qStep / 2) ^ 2))) ∂condMeasure
        = ∑ b ∈ S, ∫⁻ q : DynHyperSpace H R × DynSpace H R,
            (ENNReal.ofReal (21 / 20 : ℝ) * ENNReal.ofReal (gpErr b q ^ 2)
              + ENNReal.ofReal (21 * (qStep / 2) ^ 2)) ∂condMeasure := by
      let term : ℕ → DynHyperSpace H R × DynSpace H R → ℝ≥0∞ := fun b q =>
        ENNReal.ofReal (21 / 20 : ℝ) * ENNReal.ofReal (gpErr b q ^ 2)
          + ENNReal.ofReal (21 * (qStep / 2) ^ 2)
      have htm : ∀ b, Measurable (term b) := fun b => ((hgp_m b).const_mul _).add measurable_const
      have hgen : ∀ T : Finset ℕ,
          ∫⁻ q, (∑ b ∈ T, term b q) ∂condMeasure = ∑ b ∈ T, ∫⁻ q, term b q ∂condMeasure := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          rw [lintegral_add_left (htm a), ih]
      exact hgen S
    rw [hsum_comm]
    have hterm : ∀ b ∈ S,
        ∫⁻ q : DynHyperSpace H R × DynSpace H R,
            (ENNReal.ofReal (21 / 20 : ℝ) * ENNReal.ofReal (gpErr b q ^ 2)
              + ENNReal.ofReal (21 * (qStep / 2) ^ 2)) ∂condMeasure
          ≤ ENNReal.ofReal ((21 / 20 : ℝ) * (6 / 10 ^ 8 : ℝ) + 21 * (qStep / 2) ^ 2) :=
      fun b _ => by
        rw [lintegral_add_left ((hgp_m b).const_mul _), lintegral_const_mul _ (hgp_m b),
          lintegral_const, measure_univ, mul_one]
        have hgb := condMeasure_devGpErr_sq_lintegral_le dep x θ_s (tOf b)
        refine (add_le_add (mul_le_mul_right hgb _) le_rfl).trans ?_
        rw [← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine (mul_le_mul_right (Finset.sum_le_sum hterm) _).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hSc : (S.card : ℝ) ≤ 131 := Nat.cast_le.mpr hS
    nlinarith [sq_nonneg (qStep / 2)]
  exact hmono_int.trans hsum_int

end TargetAndDeviceAggregates

end Unisono.Solutions.Adaptive.Unified
