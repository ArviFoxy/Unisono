/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunArqDrainRunP0Engine

/-!
# Piece-0 Helpers, `Piece0Spec`, `B0Del`, & `GoodPiece0Jit` Complement Bound

Provides the Piece-0 foundations used by `RunArqDrainRunPiece0Close`:

* **Section 1 — Past-Backlog Split, `N_retx`-Window Retx Rules, `rTrig`, & `B0Del`:**
  - `backlogM_past_gt_imp_scaled`: exact split of `A + β * (t₁ - lv) < c * backlogM X lv`
    (`lv ≤ t₁`), staying unscaled (`EpCapMode.point`) whenever `c ≤ β` and scaling by `c / β > 1`
    (`EpCapMode.cap`) otherwise.
  - `cpRetxAnchorN`, `cpRetxRuleN`: `N_retx`-subwindow cooldown-wide ARQ retransmission rules
    pairwise disjoint for all draws and exact on regular draws.
  - `rTrig`: `clockSplitParts`-determined trigger block indices strictly ordered for all draws and
    equal to `pl.sTrig b (kt m) d` on regular draws.
  - `measure_readyAtM_clockSplit_gt_le`: `readyAtTail` bound for any `clockSplitParts`-determined
    block index.
  - `b0DelProb`, `measure_b0Del_le`: single-shot 4-stage delay bound on block `b`'s fresh handover
    transmission.
* **Section 2 — `Piece0Spec`, `GoodPiece0Jit` & Complement Bound:**
  - `Piece0Spec`: all Piece-0 checkpoint, trigger, jitter, and renewal-DP parameters.
  - `GoodPiece0Jit`, `goodPiece0JitFailProb`, `measure_not_goodPiece0Jit_le`: unconditional
    probability bound on the Piece-0 calm-jitter / `CaptureOrigin` / `NoAncientRev` event.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology Unisono.Spec.StreamingWorld.RunMeasurable
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-! ## Section 1 — Past-Backlog Split, `cpRetxRuleN`, `rTrig`, & `B0Del` -/

section Piece0Helpers

variable {H : Type} {R : ℕ}

/-- For `1 ≤ s`, monotone right-continuous tame `X`, and tame `s * X`,
`s * backlogM X t ≤ backlogM (fun u => s * X u) t`. -/
theorem backlogM_const_mul_ge {X : Time → ℝ} (hmono : Monotone X)
    (hrc : ∀ u, ContinuousWithinAt X (Set.Ici u) u) (htame : GenerativeWorld.Tame X)
    {s : ℝ} (hs1 : 1 ≤ s) (htame_s : GenerativeWorld.Tame (fun u => s * X u)) (t : Time) :
    s * backlogM X t ≤ backlogM (fun u => s * X u) t := by
  have hs0 : 0 < s := by linarith
  have hmono_s : Monotone (fun u => s * X u) := fun a b hab =>
    mul_le_mul_of_nonneg_left (hmono hab) hs0.le
  have hrc_s : ∀ u, ContinuousWithinAt (fun v => s * X v) (Set.Ici u) u := fun u =>
    continuousWithinAt_const.mul (hrc u)
  rw [← backlog_eq_backlogM hmono hrc t, ← backlog_eq_backlogM hmono_s hrc_s t]
  have hX := GenerativeWorld.isBacklog_backlog htame hmono t
  have hY := GenerativeWorld.isBacklog_backlog htame_s hmono_s t
  have hle : GenerativeWorld.backlog X t ≤ GenerativeWorld.backlog (fun u => s * X u) t / s := by
    refine hX.2 fun y hy => ?_
    rcases hy with ⟨u, hut, rfl⟩
    rw [le_div_iff₀ hs0]
    have h1 : (X t - X u - (t - u)) * s ≤ s * X t - s * X u - (t - u) := by
      have htu : 0 ≤ t - u := sub_nonneg.2 hut
      nlinarith
    exact h1.trans (hY.1 ⟨u, hut, rfl⟩)
  exact (le_div_iff₀ hs0).1 hle |> fun h => by linarith

/-- **Exact past-backlog split (`backlogM_past_gt_imp_scaled`):**
from `lv ≤ t₁` and `A + β * (t₁ - lv) < c * backlogM X lv` (`0 ≤ A`, `0 < β`, `0 ≤ c`), deduces
`0 < c` AND:
- if `c ≤ β`: `A / c < backlogM X t₁` (unscaled);
- if `β < c` and `(c / β) * X` is tame: `A / β < backlogM (fun u => (c / β) * X u) t₁`. -/
theorem backlogM_past_gt_imp_scaled {X : Time → ℝ} (hmono : Monotone X)
    (hrc : ∀ u, ContinuousWithinAt X (Set.Ici u) u) (htame : GenerativeWorld.Tame X)
    {lv t₁ A β c : ℝ} (hlv : lv ≤ t₁) (hA : 0 ≤ A) (hβ : 0 < β) (hc : 0 ≤ c)
    (hgt : A + β * (t₁ - lv) < c * backlogM X lv) :
    0 < c
      ∧ (c ≤ β → A / c < backlogM X t₁)
      ∧ (β < c → GenerativeWorld.Tame (fun u => (c / β) * X u) →
          A / β < backlogM (fun u => (c / β) * X u) t₁) := by
  have hc_pos : 0 < c := by
    rcases hc.eq_or_lt with rfl | hpos
    · have : 0 ≤ β * (t₁ - lv) := mul_nonneg hβ.le (sub_nonneg.2 hlv)
      linarith
    · exact hpos
  refine ⟨hc_pos, fun hcle => ?_, fun hblt htame_s => ?_⟩
  · have h1 : c * (t₁ - lv) ≤ β * (t₁ - lv) :=
      mul_le_mul_of_nonneg_right hcle (sub_nonneg.2 hlv)
    have h2 : A + c * (t₁ - lv) < c * backlogM X lv := by linarith
    have h3 : A / c + (t₁ - lv) < backlogM X lv := by
      have := (div_lt_iff₀ hc_pos).2 (show A + c * (t₁ - lv) < backlogM X lv * c by linarith)
      rw [add_div, mul_div_cancel_left₀ _ hc_pos.ne'] at this; exact this
    have hsub := backlogM_sub_le hmono hrc htame hlv
    linarith
  · set s : ℝ := c / β
    have hs1 : 1 ≤ s := (one_le_div hβ).2 hblt.le
    have hs_pos : 0 < s := by linarith
    have hmono_s : Monotone (fun u => s * X u) := fun a b hab =>
      mul_le_mul_of_nonneg_left (hmono hab) hs_pos.le
    have hrc_s : ∀ u, ContinuousWithinAt (fun v => s * X v) (Set.Ici u) u := fun u =>
      continuousWithinAt_const.mul (hrc u)
    have h1 : A / β + (t₁ - lv) < s * backlogM X lv := by
      have := (div_lt_iff₀ hβ).2 (show A + β * (t₁ - lv) < (s * backlogM X lv) * β by
        have hsb : s * β = c := div_mul_cancel₀ c hβ.ne'
        calc A + β * (t₁ - lv) < c * backlogM X lv := hgt
          _ = (s * β) * backlogM X lv := by rw [hsb]
          _ = (s * backlogM X lv) * β := by ring)
      rw [add_div, mul_div_cancel_left₀ _ hβ.ne'] at this; exact this
    have h2 := backlogM_const_mul_ge hmono hrc htame hs1 htame_s lv
    have hsub := backlogM_sub_le hmono_s hrc_s htame_s hlv
    linarith

/-- Recursively monotone sender-clock anchor for checkpoint list `ks : Fin K → ℤ`, separated by at
least `N_retx * p.retxCooldown` for EVERY draw `d : Draw H R`, and equal to
`d.readingAtM f m.sender (pl.gridTime b (ks i) d)` on every regular draw. -/
def cpRetxAnchorN {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b N_retx : ℕ) {K : ℕ} (ks : Fin K → ℤ) :
    ℕ → Draw H R → ℝ
  | 0, d => if h : 0 < K then d.readingAtM f m.sender (pl.gridTime b (ks ⟨0, h⟩) d) else 0
  | i + 1, d =>
    max (cpRetxAnchorN pl b N_retx ks i d + (N_retx : ℝ) * p.retxCooldown)
      (if h : i + 1 < K then d.readingAtM f m.sender (pl.gridTime b (ks ⟨i + 1, h⟩) d) else 0)

theorem cpRetxAnchorN_measurable {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L) (b N_retx : ℕ) {K : ℕ} (ks : Fin K → ℤ)
    (i : ℕ) : Measurable (cpRetxAnchorN pl b N_retx ks i) := by
  induction i with
  | zero =>
    change Measurable fun (d : Draw H R) => if h : 0 < K then
      d.readingAtM f m.sender (pl.gridTime b (ks ⟨0, h⟩) d) else 0
    by_cases h : 0 < K
    · simp only [h, ↓reduceDIte]
      exact measurable_readingAtM f m.sender (pl.measurable_gridTime b (ks ⟨0, h⟩))
    · simp only [h, ↓reduceDIte]; exact measurable_const
  | succ i ih =>
    change Measurable fun (d : Draw H R) =>
      max (cpRetxAnchorN pl b N_retx ks i d + (N_retx : ℝ) * p.retxCooldown)
        (if h : i + 1 < K then d.readingAtM f m.sender (pl.gridTime b (ks ⟨i + 1, h⟩) d) else 0)
    refine (ih.add_const _).max ?_
    by_cases h : i + 1 < K
    · simp only [h, ↓reduceDIte]
      exact measurable_readingAtM f m.sender (pl.measurable_gridTime b (ks ⟨i + 1, h⟩))
    · simp only [h, ↓reduceDIte]; exact measurable_const

theorem cpRetxAnchorN_maskDraw [DecidableEq H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L) (b N_retx : ℕ) {K : ℕ} (ks : Fin K → ℤ)
    (i : ℕ) (c : H × H → ℕ) (d : Draw H R) :
    cpRetxAnchorN pl b N_retx ks i (maskDraw c d) = cpRetxAnchorN pl b N_retx ks i d := by
  have hgm : ∀ k : ℤ, pl.gridTime b k (maskDraw c d) = pl.gridTime b k d := fun k => by
    rw [← pl.gridTime_keepDraw_clockSplit b k (maskDraw c d), keepDraw_clockSplit_maskDraw,
      pl.gridTime_keepDraw_clockSplit]
  induction i with
  | zero =>
    dsimp only [cpRetxAnchorN]
    by_cases h : 0 < K
    · simp only [h, ↓reduceDIte, hgm]; rfl
    · simp only [h, ↓reduceDIte]
  | succ i ih =>
    dsimp only [cpRetxAnchorN]; rw [ih]
    by_cases h : i + 1 < K
    · simp only [h, ↓reduceDIte, hgm]; rfl
    · simp only [h, ↓reduceDIte]

theorem cpRetxAnchorN_sep {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (hcd : 0 ≤ p.retxCooldown) (b N_retx : ℕ) {K : ℕ}
    (ks : Fin K → ℤ) {i₁ i₂ : ℕ} (hlt : i₁ < i₂) (d : Draw H R) :
    cpRetxAnchorN pl b N_retx ks i₁ d + (N_retx : ℝ) * p.retxCooldown
      ≤ cpRetxAnchorN pl b N_retx ks i₂ d := by
  have hstep : 0 ≤ (N_retx : ℝ) * p.retxCooldown := mul_nonneg (Nat.cast_nonneg _) hcd
  induction i₂ with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hlt) with rfl | hlt'
    · exact le_max_left _ _
    · have h1 := ih hlt'
      have h2 : cpRetxAnchorN pl b N_retx ks n d + (N_retx : ℝ) * p.retxCooldown
          ≤ cpRetxAnchorN pl b N_retx ks (n + 1) d := le_max_left _ _
      linarith

theorem cpRetxAnchorN_eq_of_regular {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} (pl : WifiArqPlan m f p j L) (htick : 0 < p.tick) (hcd : 0 ≤ p.retxCooldown)
    (b N_retx : ℕ) {K : ℕ} (ks : Fin K → ℤ)
    (hsep : ∀ (i : ℕ) (hi : i + 1 < K),
      (N_retx : ℝ) * p.retxCooldown ≤ ((ks ⟨i + 1, hi⟩ - ks ⟨i, by omega⟩ : ℤ) : ℝ)
        * (Real.exp (-2 * m.clockTolerance) * p.tick))
    {d : Draw H R} (hd : d.Regular f) {i : ℕ} (hi : i < K) :
    cpRetxAnchorN pl b N_retx ks i d = d.readingAtM f m.sender (pl.gridTime b (ks ⟨i, hi⟩) d) := by
  induction i with
  | zero => simp [cpRetxAnchorN, hi]
  | succ n ih =>
    have hn : n < K := by omega
    have hprev := ih hn
    simp only [cpRetxAnchorN, hi, ↓reduceDIte, hprev]
    refine max_eq_right ?_
    have hk_le : ks ⟨n, hn⟩ ≤ ks ⟨n + 1, hi⟩ := by
      by_contra hlt; push Not at hlt
      have hdiff_neg : ((ks ⟨n + 1, hi⟩ - ks ⟨n, hn⟩ : ℤ) : ℝ) < 0 := by
        exact_mod_cast sub_neg.2 hlt
      have hpos : 0 < Real.exp (-2 * m.clockTolerance) * p.tick :=
        mul_pos (Real.exp_pos _) htick
      have hprod_neg : ((ks ⟨n + 1, hi⟩ - ks ⟨n, hn⟩ : ℤ) : ℝ)
          * (Real.exp (-2 * m.clockTolerance) * p.tick) < 0 :=
        mul_neg_of_neg_of_pos hdiff_neg hpos
      have hnn : 0 ≤ (N_retx : ℝ) * p.retxCooldown := mul_nonneg (Nat.cast_nonneg _) hcd
      linarith [hsep n hi]
    have hgt := (pl.gridTime_diff_bounds htick hd b hk_le).1
    have hle_t : pl.gridTime b (ks ⟨n, hn⟩) d ≤ pl.gridTime b (ks ⟨n + 1, hi⟩) d := by
      have h0 : (0 : ℝ) ≤ ((ks ⟨n + 1, hi⟩ - ks ⟨n, hn⟩ : ℤ) : ℝ) * pl.tickLo :=
        mul_nonneg (by exact_mod_cast sub_nonneg.2 hk_le)
          (mul_nonneg (Real.exp_pos _).le htick.le)
      linarith
    have hrd := (WifiArqPlan.hostClock_diff_bounds (f := f) hd m.sender hle_t).1
    rw [Draw.readingAtM_eq hd, Draw.readingAtM_eq hd]
    have h2 : Real.exp (-m.clockTolerance)
          * (((ks ⟨n + 1, hi⟩ - ks ⟨n, hn⟩ : ℤ) : ℝ) * pl.tickLo)
        ≤ Real.exp (-m.clockTolerance)
          * (pl.gridTime b (ks ⟨n + 1, hi⟩) d - pl.gridTime b (ks ⟨n, hn⟩) d) :=
      mul_le_mul_of_nonneg_left hgt (Real.exp_pos _).le
    have hexp : Real.exp (-m.clockTolerance) * pl.tickLo
        = Real.exp (-2 * m.clockTolerance) * p.tick := by
      unfold WifiArqPlan.tickLo
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    have h3 : ((ks ⟨n + 1, hi⟩ - ks ⟨n, hn⟩ : ℤ) : ℝ)
          * (Real.exp (-2 * m.clockTolerance) * p.tick)
        ≤ d.reading f m.sender (pl.gridTime b (ks ⟨n + 1, hi⟩) d)
          - d.reading f m.sender (pl.gridTime b (ks ⟨n, hn⟩) d) := by
      calc ((ks ⟨n + 1, hi⟩ - ks ⟨n, hn⟩ : ℤ) : ℝ) * (Real.exp (-2 * m.clockTolerance) * p.tick)
          = Real.exp (-m.clockTolerance)
              * (((ks ⟨n + 1, hi⟩ - ks ⟨n, hn⟩ : ℤ) : ℝ) * pl.tickLo) := by
            rw [← hexp]; ring
        _ ≤ Real.exp (-m.clockTolerance)
              * (pl.gridTime b (ks ⟨n + 1, hi⟩) d - pl.gridTime b (ks ⟨n, hn⟩) d) := h2
        _ ≤ _ := hrd
    linarith [hsep n hi]

/-- Lower endpoint of cooldown-wide ARQ retransmission subwindow `(i, sub)`. -/
def cpRetxStartN {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b N_retx : ℕ) {K : ℕ} (ks : Fin K → ℤ)
    (i : Fin K) (sub : Fin N_retx) (d : Draw H R) : ℝ :=
  cpRetxAnchorN pl b N_retx ks i.1 d - p.retxCooldown - 3 * p.tick / 4
    + (sub.1 : ℝ) * p.retxCooldown

/-- Upper endpoint of cooldown-wide ARQ retransmission subwindow `(i, sub)`. -/
def cpRetxStopN {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b N_retx : ℕ) {K : ℕ} (ks : Fin K → ℤ)
    (i : Fin K) (sub : Fin N_retx) (d : Draw H R) : ℝ :=
  cpRetxAnchorN pl b N_retx ks i.1 d - 3 * p.tick / 4 + (sub.1 : ℝ) * p.retxCooldown

/-- `N_retx`-subwindow ARQ retransmission `SendRule` for block `b` around checkpoint `ks i`. -/
def cpRetxRuleN {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b N_retx : ℕ) {K : ℕ} (ks : Fin K → ℤ)
    (i : Fin K) (sub : Fin N_retx) : SendRule H R (Msg H R ℝ) :=
  retxBlockRule p (ToldConfig.ofTold m).capBlock m.sender j b
    (cpRetxStartN pl b N_retx ks i sub) (cpRetxStopN pl b N_retx ks i sub)

theorem cpRetxRuleN_width_eq {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b N_retx : ℕ) {K : ℕ} (ks : Fin K → ℤ)
    (i : Fin K) (sub : Fin N_retx) (d : Draw H R) :
    cpRetxStopN pl b N_retx ks i sub d - cpRetxStartN pl b N_retx ks i sub d = p.retxCooldown := by
  unfold cpRetxStartN cpRetxStopN; ring

theorem cpRetxStartN_measurable {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b N_retx : ℕ) {K : ℕ} (ks : Fin K → ℤ)
    (i : Fin K) (sub : Fin N_retx) : Measurable (cpRetxStartN pl b N_retx ks i sub) :=
  (((cpRetxAnchorN_measurable pl b N_retx ks i.1).sub_const _).sub_const _).add_const _

theorem cpRetxStopN_measurable {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b N_retx : ℕ) {K : ℕ} (ks : Fin K → ℤ)
    (i : Fin K) (sub : Fin N_retx) : Measurable (cpRetxStopN pl b N_retx ks i sub) :=
  ((cpRetxAnchorN_measurable pl b N_retx ks i.1).sub_const _).add_const _

theorem cpRetxStartN_maskDraw [DecidableEq H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L) (b N_retx : ℕ) {K : ℕ} (ks : Fin K → ℤ)
    (i : Fin K) (sub : Fin N_retx) (c : H × H → ℕ) (d : Draw H R) :
    cpRetxStartN pl b N_retx ks i sub (maskDraw c d) = cpRetxStartN pl b N_retx ks i sub d := by
  unfold cpRetxStartN; rw [cpRetxAnchorN_maskDraw]

theorem cpRetxStopN_maskDraw [DecidableEq H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L) (b N_retx : ℕ) {K : ℕ} (ks : Fin K → ℤ)
    (i : Fin K) (sub : Fin N_retx) (c : H × H → ℕ) (d : Draw H R) :
    cpRetxStopN pl b N_retx ks i sub (maskDraw c d) = cpRetxStopN pl b N_retx ks i sub d := by
  unfold cpRetxStopN; rw [cpRetxAnchorN_maskDraw]

theorem cpRetxRuleN_decided [DecidableEq H] [MeasurableSpace H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L) (b N_retx : ℕ)
    {K : ℕ} (ks : Fin K → ℤ) (i : Fin K) (sub : Fin N_retx) :
    (cpRetxRuleN pl b N_retx ks i sub).Decided :=
  retxBlockRule_decided p _ m.sender j b (cpRetxStartN_measurable pl b N_retx ks i sub)
    (cpRetxStopN_measurable pl b N_retx ks i sub) (cpRetxStartN_maskDraw pl b N_retx ks i sub)
    (cpRetxStopN_maskDraw pl b N_retx ks i sub)

theorem cpRetxRuleN_disjoint_message [Countable H] [DecidableEq H] [MeasurableSpace H]
    [DiscreteMeasurableSpace H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} (pl : WifiArqPlan m f p j L) (hcd : 0 ≤ p.retxCooldown) (la : ℕ+) (b N_retx : ℕ)
    {K : ℕ} (ks : Fin K → ℤ) {i₁ i₂ : Fin K} {sub₁ sub₂ : Fin N_retx}
    (hne : (i₁, sub₁) ≠ (i₂, sub₂)) (t : ℕ ×ₗ ℕ) :
    Disjoint
      (((cpRetxRuleN pl b N_retx ks i₁ sub₁).message
        (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p) m f la
        (cpRetxRuleN_decided pl b N_retx ks i₁ sub₁)).isAt t)
      (((cpRetxRuleN pl b N_retx ks i₂ sub₂).message
        (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p) m f la
        (cpRetxRuleN_decided pl b N_retx ks i₂ sub₂)).isAt t) := by
  refine SendRule.disjoint_message _ (cpRetxRuleN_decided pl b N_retx ks i₁ sub₁)
    (cpRetxRuleN_decided pl b N_retx ks i₂ sub₂) (Or.inr (Or.inr (Or.inr ⟨rfl, ?_⟩))) t
  have hord : ∀ (a₁ a₂ : Fin K) (s₁ s₂ : Fin N_retx),
      a₁.1 < a₂.1 → ∀ d, cpRetxStopN pl b N_retx ks a₁ s₁ d
        ≤ cpRetxStartN pl b N_retx ks a₂ s₂ d := by
    intro a₁ a₂ s₁ s₂ hlt d
    have hsep := cpRetxAnchorN_sep pl hcd b N_retx ks hlt d
    have hs1 : ((s₁.1 + 1 : ℕ) : ℝ) ≤ (N_retx : ℝ) := by exact_mod_cast s₁.2
    have hs2 : (0 : ℝ) ≤ (s₂.1 : ℝ) := Nat.cast_nonneg _
    unfold cpRetxStartN cpRetxStopN
    push_cast at hs1
    nlinarith
  by_cases hi : i₁ = i₂
  · subst hi
    have hs : sub₁ ≠ sub₂ := fun h => hne (by simp [h])
    rcases lt_or_gt_of_ne (fun h => hs (Fin.ext h)) with hlt | hlt
    · refine Or.inl fun d => ?_
      have h1 : ((sub₁.1 + 1 : ℕ) : ℝ) ≤ (sub₂.1 : ℝ) := by exact_mod_cast hlt
      unfold cpRetxRuleN retxBlockRule cpRetxStartN cpRetxStopN; dsimp only
      push_cast at h1; nlinarith
    · refine Or.inr fun d => ?_
      have h1 : ((sub₂.1 + 1 : ℕ) : ℝ) ≤ (sub₁.1 : ℝ) := by exact_mod_cast hlt
      unfold cpRetxRuleN retxBlockRule cpRetxStartN cpRetxStopN; dsimp only
      push_cast at h1; nlinarith
  · rcases lt_or_gt_of_ne (fun h => hi (Fin.ext h)) with hlt | hlt
    · exact Or.inl (hord i₁ i₂ sub₁ sub₂ hlt)
    · exact Or.inr (hord i₂ i₁ sub₂ sub₁ hlt)

/-- Any sender-clock reading `r` in `[anchor - cd - 3*tick/4, anchor + (N_retx - 1)*cd - 3*tick/4)`
falls into a unique subwindow `sub : Fin N_retx`. -/
theorem exists_cpRetxSubN {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (hcd : 0 < p.retxCooldown) (b N_retx : ℕ) {K : ℕ}
    (ks : Fin K → ℤ) (i : Fin K) (d : Draw H R) {r : ℝ}
    (hlo : cpRetxAnchorN pl b N_retx ks i.1 d - p.retxCooldown - 3 * p.tick / 4 ≤ r)
    (hhi : r < cpRetxAnchorN pl b N_retx ks i.1 d + ((N_retx : ℝ) - 1) * p.retxCooldown
        - 3 * p.tick / 4) :
    ∃ sub : Fin N_retx,
      cpRetxStartN pl b N_retx ks i sub d ≤ r ∧ r < cpRetxStopN pl b N_retx ks i sub d := by
  set base := cpRetxAnchorN pl b N_retx ks i.1 d - p.retxCooldown - 3 * p.tick / 4
  set q := (r - base) / p.retxCooldown
  have hq0 : 0 ≤ q := div_nonneg (sub_nonneg.2 hlo) hcd.le
  have hq_lt : q < (N_retx : ℝ) := by
    rw [div_lt_iff₀ hcd]; dsimp only [base]; linarith
  have hfl_lt : Nat.floor q < N_retx := (Nat.floor_lt hq0).2 hq_lt
  refine ⟨⟨Nat.floor q, hfl_lt⟩, ?_, ?_⟩
  · unfold cpRetxStartN
    have h1 := (le_div_iff₀ hcd).1 (Nat.floor_le hq0)
    dsimp only [base] at h1; linarith
  · unfold cpRetxStopN
    have h2 := (div_lt_iff₀ hcd).1 (Nat.lt_floor_add_one q)
    dsimp only [base] at h2; linarith

/-- Recursively strictly increasing trigger block indices `b < rTrig 0 d < rTrig 1 d < ...` for ALL
draws `d : Draw H R`, determined solely by `clockSplitParts` and equal to `pl.sTrig b (kt m) d` on
every regular draw. -/
def rTrig {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b : ℕ) {K : ℕ} (kt : Fin K → ℤ) : ℕ → Draw H R → ℕ
  | 0, d => max (b + 1) (if h : 0 < K then pl.sTrig b (kt ⟨0, h⟩) d else 0)
  | i + 1, d => max (rTrig pl b kt i d + 1)
      (if h : i + 1 < K then pl.sTrig b (kt ⟨i + 1, h⟩) d else 0)

theorem rTrig_gt_b {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b : ℕ) {K : ℕ} (kt : Fin K → ℤ) (i : ℕ) (d : Draw H R) :
    b < rTrig pl b kt i d := by
  induction i with
  | zero => exact lt_of_lt_of_le (Nat.lt_succ_self b) (le_max_left _ _)
  | succ i ih => exact lt_of_lt_of_le (Nat.lt_succ_of_lt ih) (le_max_left _ _)

theorem rTrig_strictMono {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b : ℕ) {K : ℕ} (kt : Fin K → ℤ) {i₁ i₂ : ℕ} (hlt : i₁ < i₂)
    (d : Draw H R) : rTrig pl b kt i₁ d < rTrig pl b kt i₂ d := by
  induction i₂ with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hlt) with rfl | hlt'
    · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    · exact lt_of_lt_of_le (Nat.lt_succ_of_lt (ih hlt')) (le_max_left _ _)

theorem rTrig_keepDraw_clockSplit [DecidableEq H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L) (b : ℕ) {K : ℕ}
    (kt : Fin K → ℤ) (i : ℕ) (d : Draw H R) :
    rTrig pl b kt i (keepDraw (clockSplitParts H R) d) = rTrig pl b kt i d := by
  induction i with
  | zero =>
    dsimp only [rTrig]
    by_cases h : 0 < K
    · simp only [h, ↓reduceDIte, pl.sTrig_keepDraw_clockSplit]
    · simp only [h, ↓reduceDIte]
  | succ i ih =>
    dsimp only [rTrig]; rw [ih]
    by_cases h : i + 1 < K
    · simp only [h, ↓reduceDIte, pl.sTrig_keepDraw_clockSplit]
    · simp only [h, ↓reduceDIte]

theorem rTrig_maskDraw [DecidableEq H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L) (b : ℕ) {K : ℕ} (kt : Fin K → ℤ) (i : ℕ)
    (c : H × H → ℕ) (d : Draw H R) :
    rTrig pl b kt i (maskDraw c d) = rTrig pl b kt i d := by
  rw [← rTrig_keepDraw_clockSplit pl b kt i (maskDraw c d), keepDraw_clockSplit_maskDraw,
    rTrig_keepDraw_clockSplit]

theorem measurable_rTrig {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (b : ℕ) {K : ℕ} (kt : Fin K → ℤ) (i : ℕ) :
    Measurable (rTrig pl b kt i) := by
  induction i with
  | zero =>
    change Measurable fun d : Draw H R =>
      max (b + 1) (if h : 0 < K then pl.sTrig b (kt ⟨0, h⟩) d else 0)
    by_cases h : 0 < K
    · simp only [h, ↓reduceDIte]; exact measurable_const.max (pl.measurable_sTrig b (kt ⟨0, h⟩))
    · simp only [h, ↓reduceDIte]; exact measurable_const
  | succ i ih =>
    change Measurable fun d : Draw H R =>
      max (rTrig pl b kt i d + 1) (if h : i + 1 < K then pl.sTrig b (kt ⟨i + 1, h⟩) d else 0)
    refine (ih.add_const 1).max ?_
    by_cases h : i + 1 < K
    · simp only [h, ↓reduceDIte]; exact pl.measurable_sTrig b (kt ⟨i + 1, h⟩)
    · simp only [h, ↓reduceDIte]; exact measurable_const

theorem rTrig_eq_sTrig_of_regular {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} (pl : WifiArqPlan m f p j L) (htick : 0 < p.tick) (b : ℕ) {K : ℕ} (kt : Fin K → ℤ)
    (hkt0 : ∀ h : 0 < K, -1 ≤ kt ⟨0, h⟩) (hkt_str : StrictMono kt)
    {d : Draw H R} (hd : d.Regular f) {i : ℕ} (hi : i < K) :
    rTrig pl b kt i d = pl.sTrig b (kt ⟨i, hi⟩) d := by
  induction i with
  | zero =>
    simp only [rTrig, hi, ↓reduceDIte]
    exact max_eq_right (sTrig_gt_b_of_ge_neg_one pl htick hd (hkt0 hi)).2
  | succ n ih =>
    have hn : n < K := by omega
    simp only [rTrig, hi, ↓reduceDIte, ih hn]
    have hge : -1 ≤ kt ⟨n, hn⟩ := by
      have h0 := hkt0 (by omega)
      have hle : kt ⟨0, by omega⟩ ≤ kt ⟨n, hn⟩ := hkt_str.monotone (Fin.mk_le_mk.2 (Nat.zero_le n))
      omega
    have hpos : 1 ≤ blockCountAtM f d (pl.gridTime b (kt ⟨n, hn⟩) d - pl.D_trig) := by
      have := (sTrig_gt_b_of_ge_neg_one pl htick (b := b) hd hge).1; omega
    have hlt := sTrig_strictMono_of_pos pl htick hd
      (hkt_str (Fin.mk_lt_mk.2 (Nat.lt_succ_self n) : (⟨n, hn⟩ : Fin K) < ⟨n + 1, hi⟩)) hpos
    exact max_eq_right hlt

/-- **Random-block capture readiness tail (`measure_readyAtM_clockSplit_gt_le`):**
for any measurable `clockSplitParts`-determined block index `sOf : Draw H R → ℕ`, the probability
that `readyAtM f (sOf d) d` exceeds `captureAtM ((sOf d + 1) * bs - 1) + τ` is at most
`readyAtTail m θd Md τ`. -/
theorem measure_readyAtM_clockSplit_gt_le [Fintype H] [DecidableEq H] {m : Told H R} {f : Member m}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {θd Md : ℝ} (hsub : SubExpLaw (f.deviceJitterLaw none) θd Md)
    {sOf : Draw H R → ℕ} (hs_m : Measurable sOf)
    (hs_cs : ∀ d, sOf (keepDraw (clockSplitParts H R) d) = sOf d) (τ : ℝ) :
    P {ω | (D ω).captureAtM f ((sOf (D ω) + 1) * m.devBlockSize none - 1) + τ
        < readyAtM f (sOf (D ω)) (D ω)}
      ≤ ENNReal.ofReal (readyAtTail m θd Md τ) := by
  have _ := hD.prob
  have _ := f.deviceJitterLaw_prob none
  have hθ := hsub.θ_pos
  have hM0 : 0 ≤ Md := by linarith [hsub.one_le_M]
  set step : ℝ := Real.exp (-m.clockTolerance) * ((m.devBlockSize none : ℝ) / m.rate)
  have hbs : (0 : ℝ) < (m.devBlockSize none : ℝ) := by exact_mod_cast m.devBlockSize_pos none
  have hstep_pos : 0 < step := mul_pos (Real.exp_pos _) (div_pos hbs m.rate_pos)
  set r : ℝ := Real.exp (-θd * step)
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hcov : {ω | (D ω).captureAtM f ((sOf (D ω) + 1) * m.devBlockSize none - 1) + τ
        < readyAtM f (sOf (D ω)) (D ω)}
      ≤ᵐ[P] {ω | ∃ k ∈ Finset.range (sOf (D ω) + 1),
          τ + ((sOf (D ω) - k : ℕ) : ℝ) * step < (D ω).deviceJitter none k} := by
    filter_upwards [hD.ae_regular] with ω hd hgt
    change (D ω).captureAtM f ((sOf (D ω) + 1) * m.devBlockSize none - 1) + τ
      < readyAtM f (sOf (D ω)) (D ω) at hgt
    rw [Draw.captureAtM_eq hd] at hgt
    by_contra hno; push Not at hno
    have hle := readyAtM_sub_captureAt_le hd (sOf (D ω)) (τ := τ) fun k hk => by
      have h1 := hno k (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
      simpa [step, mul_div_assoc, mul_left_comm, mul_comm] using h1
    linarith
  have hS_m : MeasurableSet {q : ℕ × (ℕ → ℝ) | ∃ k ∈ Finset.range (q.1 + 1),
      τ + ((q.1 - k : ℕ) : ℝ) * step < q.2 k} := by
    have heq : {q : ℕ × (ℕ → ℝ) | ∃ k ∈ Finset.range (q.1 + 1),
          τ + ((q.1 - k : ℕ) : ℝ) * step < q.2 k}
        = ⋃ s : ℕ, ({q : ℕ × (ℕ → ℝ) | q.1 = s} ∩ ⋃ k ∈ Finset.range (s + 1),
            {q | τ + ((s - k : ℕ) : ℝ) * step < q.2 k}) := by
      ext ⟨s, g⟩; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun ⟨k, hk, hlt⟩ => ⟨s, rfl, k, hk, hlt⟩,
        fun ⟨s', hs', k, hk, hlt⟩ => by subst hs'; exact ⟨k, hk, hlt⟩⟩
    rw [heq]
    refine MeasurableSet.iUnion fun s =>
      (measurable_fst (measurableSet_singleton s)).inter
        (Finset.measurableSet_biUnion _ fun k _ =>
          measurableSet_Ioi.preimage ((measurable_pi_apply k).comp measurable_snd))
  have hind : IndepFun (fun ω => sOf (D ω)) (fun ω => (D ω).deviceJitter none) P := by
    have hdis : Disjoint (clockSplitParts H R) ({Part.deviceJitter (H := H) (R := R) none}) :=
      Set.disjoint_singleton_right.2 (by simp [clockSplitParts])
    exact ((indepFun_keepDraw_of_disjoint hD hdis).comp hs_m
      ((measurable_pi_apply none).comp measurable_draw_deviceJitter)).congr
      (ae_of_all _ fun ω => hs_cs (D ω))
      (ae_of_all _ fun ω => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
  refine (measure_mono_ae hcov).trans (measure_mem_le_of_indepFun
    (hs_m.comp_aemeasurable hD.aemeasurable)
    (((measurable_pi_apply none).comp measurable_draw_deviceJitter).comp_aemeasurable
      hD.aemeasurable) hind hS_m fun s => ?_)
  have hsub_u : {ω | (s, (D ω).deviceJitter none) ∈ {q : ℕ × (ℕ → ℝ) |
        ∃ k ∈ Finset.range (q.1 + 1), τ + ((q.1 - k : ℕ) : ℝ) * step < q.2 k}}
      = ⋃ k ∈ Finset.range (s + 1),
          {ω | τ + ((s - k : ℕ) : ℝ) * step < (D ω).deviceJitter none k} := by
    ext ω; simp
  dsimp only [Function.comp_apply]
  rw [hsub_u]
  refine (measure_biUnion_finset_le _ _).trans ?_
  have hterm : ∀ k ∈ Finset.range (s + 1),
      P {ω | τ + ((s - k : ℕ) : ℝ) * step < (D ω).deviceJitter none k}
        ≤ ENNReal.ofReal (Md * Real.exp (-θd * τ) * r ^ (s - k)) := fun k _ => by
    have hY := hD.deviceJitter_law none
    have hpre : P {ω | τ + ((s - k : ℕ) : ℝ) * step < (D ω).deviceJitter none k}
        = (f.deviceJitterLaw none) (Set.Ioi (τ + ((s - k : ℕ) : ℝ) * step)) := by
      have hm_ev := measurePreserving_eval_infinitePi (fun _ : ℕ => f.deviceJitterLaw none) k
      have h1 : P ((fun ω => (D ω).deviceJitter none) ⁻¹'
            ((fun g : ℕ → ℝ => g k) ⁻¹' Set.Ioi (τ + ((s - k : ℕ) : ℝ) * step)))
          = (Measure.infinitePi fun _ : ℕ => f.deviceJitterLaw none)
              ((fun g : ℕ → ℝ => g k) ⁻¹' Set.Ioi (τ + ((s - k : ℕ) : ℝ) * step)) := by
        rw [← hY.map_eq, Measure.map_apply_of_aemeasurable hY.aemeasurable
          (measurableSet_Ioi.preimage (measurable_pi_apply k))]
      rw [← hm_ev.measure_preimage measurableSet_Ioi.nullMeasurableSet]; exact h1
    rw [hpre]
    refine (subExpLaw_tail_gt_le hsub _).trans (ENNReal.ofReal_le_ofReal ?_)
    have hexp : Real.exp (-θd * (τ + ((s - k : ℕ) : ℝ) * step))
        = Real.exp (-θd * τ) * r ^ (s - k) := by
      rw [show r ^ (s - k) = Real.exp (((s - k : ℕ) : ℝ) * (-θd * step)) from
        (Real.exp_natCast_mul (s - k) (-θd * step)).symm, ← Real.exp_add]
      congr 1; ring
    rw [hexp, mul_assoc]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsum_eq : ∑ k ∈ Finset.range (s + 1), Md * Real.exp (-θd * τ) * r ^ (s - k)
      = Md * Real.exp (-θd * τ) * ∑ i ∈ Finset.range (s + 1), r ^ i := by
    rw [← Finset.mul_sum]; congr 1
    exact Finset.sum_range_reflect (fun i => r ^ i) (s + 1)
  rw [hsum_eq, geom_sum_eq hr1.ne]
  have h1r : 0 < 1 - r := sub_pos.2 hr1
  have hnum : (r ^ (s + 1) - 1) / (r - 1) ≤ 1 / (1 - r) := by
    have hdiv : (r ^ (s + 1) - 1) / (r - 1) = (1 - r ^ (s + 1)) / (1 - r) := by
      have hne : r - 1 ≠ 0 := by linarith
      have hne' : 1 - r ≠ 0 := by linarith
      field_simp [hne, hne']; ring
    rw [hdiv]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0.le (s + 1)]) h1r.le
  have hle := mul_le_mul_of_nonneg_left hnum (mul_nonneg hM0 (Real.exp_pos (-θd * τ)).le)
  simpa only [readyAtTail, step, r, div_eq_mul_inv, one_mul, mul_assoc] using hle

private theorem twoPhase_longer_nonneg {e : TwoPhaseEpisodes} (hv : e.Valid) (u : ℝ) :
    0 ≤ e.longer (fun z => Real.exp (-z)) u := by
  unfold TwoPhaseEpisodes.longer TwoPhaseEpisodes.load TwoPhaseEpisodes.mean
  have h1 := hv.rate_nonneg; have h2 := hv.weight_nonneg; have h3 := hv.one_sub_weight_nonneg
  have h4 := hv.rate₁_pos; have h5 := hv.rate₂_pos; have h6 := hv.ratio_nonneg
  have h7 : 0 < 1 - e.ratio := sub_pos.2 hv.ratio_lt_one
  positivity

/-- Closed-form probability bound for block `b`'s fresh transmission delay `B0Del`. -/
def b0DelProb {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (sp : WifiEpSpecs m f j)
    (D_txF D_ownF D_rxj D_pkt_b0 : ℝ) (w₀ w₁ w₂ w₃ : ℝ) : ℝ :=
  let H_b0 := L - blkHi m - pl.τ_can - pl.D_hpj_b - f.roundTrip m.sender j
    - D_txF - (1 + f.stormJitterFactor m.sender j + f.channelJitterFactor m.sender j) * D_ownF
    - D_rxj - D_pkt_b0
  let c_ms := f.stormCoupling m.sender j
  let c_cs := f.channelCoupling m.sender j
  let shift := pl.τ_can + w₀ * H_b0
  let H_rem := (1 - w₀) * H_b0 - (c_ms + c_cs) * shift
  sp.pktF_exp.C * Real.exp (-sp.pktF_exp.θ * D_pkt_b0)
    + 2 * sp.hp0.longer (fun z => Real.exp (-z)) (w₀ / 2 * H_b0)
    + sp.lpF.longer (fun z => Real.exp (-z)) (w₁ * H_rem)
    + (if 0 < c_ms then sp.ms0.longer (fun z => Real.exp (-z)) (w₂ * H_rem / c_ms) else 0)
    + (if 0 < c_cs then sp.cs.longer (fun z => Real.exp (-z)) (w₃ * H_rem / c_cs) else 0)

theorem b0DelProb_nonneg {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (sp : WifiEpSpecs m f j)
    (D_txF D_ownF D_rxj D_pkt_b0 w₀ w₁ w₂ w₃ : ℝ) :
    0 ≤ b0DelProb pl sp D_txF D_ownF D_rxj D_pkt_b0 w₀ w₁ w₂ w₃ := by
  unfold b0DelProb; dsimp only
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg sp.pktF_exp.hC (Real.exp_pos _).le)
    (mul_nonneg zero_le_two (twoPhase_longer_nonneg sp.hhp0 _)))
    (twoPhase_longer_nonneg sp.hlpF _)) ?_) ?_
  · split_ifs; exact twoPhase_longer_nonneg sp.hms0 _; exact le_rfl
  · split_ifs; exact twoPhase_longer_nonneg sp.hcs _; exact le_rfl

private theorem b0Del_det_split [DecidableEq H] [Countable H] [MeasurableSpace H]
    [DiscreteMeasurableSpace H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} (pl : WifiArqPlan m f p j L) {w : World H R} {la : ℕ+} {b : ℕ} {d : Draw H R}
    (hB : Builds m f d w) (hex : ∀ h : H, h = m.sender ∨ ∃ r, m.host r = h)
    (hj_rem : j ∈ (ToldConfig.ofTold m).remotes) (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    {D_txF D_ownF D_rxj D_pkt_b0 w₀ w₁ w₂ w₃ : ℝ}
    (hD_txF : 0 ≤ D_txF) (hD_ownF : 0 ≤ D_ownF) (hD_rxj : 0 ≤ D_rxj) (hD_pkt0 : 0 ≤ D_pkt_b0)
    (hw₀ : 0 ≤ w₀) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃)
    (hw_sum : w₁ + (if 0 < f.stormCoupling m.sender j then w₂ else 0)
        + (if 0 < f.channelCoupling m.sender j then w₃ else 0) = 1)
    (hHb0_nn : 0 ≤ L - blkHi m - pl.τ_can - pl.D_hpj_b - f.roundTrip m.sender j
        - D_txF - (1 + f.stormJitterFactor m.sender j + f.channelJitterFactor m.sender j) * D_ownF
        - D_rxj - D_pkt_b0)
    (hHrem_nn : 0 ≤ (1 - w₀) * (L - blkHi m - pl.τ_can - pl.D_hpj_b - f.roundTrip m.sender j
          - D_txF - (1 + f.stormJitterFactor m.sender j + f.channelJitterFactor m.sender j) * D_ownF
          - D_rxj - D_pkt_b0)
        - (f.stormCoupling m.sender j + f.channelCoupling m.sender j)
          * (pl.τ_can + w₀ * (L - blkHi m - pl.τ_can - pl.D_hpj_b - f.roundTrip m.sender j
            - D_txF
            - (1 + f.stormJitterFactor m.sender j + f.channelJitterFactor m.sender j) * D_ownF
            - D_rxj - D_pkt_b0)))
    (hcan : CanSend (ToldConfig.ofTold m) p w la j b)
    (hobs_gt : pl.tCap b d + L
      < d.observed f m.sender j (w.source.handed b) (handoverNumber f p la j b d))
    (hready : readyAtM f b d ≤ d.captureAtM f ((b + 1) * m.devBlockSize none - 1) + pl.τ_can)
    (hjit : ∀ t, pl.tCap b d ≤ t → t ≤ pl.tCap b d + L →
      d.txJitter m.sender t ≤ D_txF ∧ d.jitter m.sender j t ≤ D_ownF ∧ d.rxJitter j t ≤ D_rxj)
    (hhpj : backlogM (d.hostPaused j) (pl.tCap b d + L - pl.D_hpj_b) ≤ pl.D_hpj_b) :
    let H_b0 := L - blkHi m - pl.τ_can - pl.D_hpj_b - f.roundTrip m.sender j
      - D_txF - (1 + f.stormJitterFactor m.sender j + f.channelJitterFactor m.sender j) * D_ownF
      - D_rxj - D_pkt_b0
    let c_ms := f.stormCoupling m.sender j
    let c_cs := f.channelCoupling m.sender j
    let shift := pl.τ_can + w₀ * H_b0
    let H_rem := (1 - w₀) * H_b0 - (c_ms + c_cs) * shift
    let t0 := d.captureAtM f ((b + 1) * m.devBlockSize none - 1) + pl.τ_can
    let t05 := t0 + w₀ / 2 * H_b0
    let t1 := t0 + w₀ * H_b0
    let t1_cs := t1 + (1 / 2) * f.roundTrip m.sender m.sender
    d ∈ (handoverOfMessage (m := m) (f := f) p la j (sOf := fun _ => b) measurable_const
          (fun _ _ => rfl)).sentIn Set.univ {z : ℝ × Bool | D_pkt_b0 < z.1}
      ∨ w₀ / 2 * H_b0 < backlogM (d.hostPaused m.sender) t0
      ∨ w₀ / 2 * H_b0 < backlogM (d.hostPaused m.sender) t05
      ∨ w₁ * H_rem < backlogM (d.linkPaused m.sender j) t1
      ∨ (0 < c_ms ∧ w₂ * H_rem / c_ms < backlogM (d.mediumStorm m.sender) t1)
      ∨ (0 < c_cs ∧ w₃ * H_rem / c_cs < backlogM d.channelStorm t1_cs) := by
  intro H_b0 c_ms c_cs shift H_rem t0 t05 t1 t1_cs
  have hd := hR.regular
  have hsh := hR.shaped
  have hw1_le1 : w₁ ≤ 1 := by
    have h2 : 0 ≤ if 0 < c_ms then w₂ else 0 := by split_ifs <;> linarith
    have h3 : 0 ≤ if 0 < c_cs then w₃ else 0 := by split_ifs <;> linarith
    linarith
  set q := handoverNumber f p la j b d
  set cap := d.captureAt f ((b + 1) * m.devBlockSize none - 1)
  have hcap_eq : d.captureAtM f ((b + 1) * m.devBlockSize none - 1) = cap := Draw.captureAtM_eq hd _
  have htcap_eq : pl.tCap b d = d.captureAt f (b * m.devBlockSize none) := Draw.captureAtM_eq hd _
  have hcap_le_rd : cap ≤ readyAtM f b d := by
    have h0 := captureAt_add_le_readyAtM hd hsh (b := b) le_rfl
    rw [sub_self, mul_zero, add_zero] at h0; exact h0
  have hle_idx : b * m.devBlockSize none ≤ (b + 1) * m.devBlockSize none - 1 := by
    have hbs := m.devBlockSize_pos none
    have : (b + 1) * m.devBlockSize none = b * m.devBlockSize none + m.devBlockSize none := by ring
    omega
  have hcap_sub : cap - pl.tCap b d ≤ blkHi m := by
    rw [htcap_eq]; dsimp only [cap]
    have hdev := (hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
      (div_le_div_of_nonneg_right (Nat.cast_le.2 hle_idx) m.rate_pos.le)).2
    have hgap : (((b + 1) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate
        - ((b * m.devBlockSize none : ℕ) : ℝ) / m.rate ≤ (m.devBlockSize none : ℝ) / m.rate := by
      rw [← sub_div, ← Nat.cast_sub hle_idx]
      refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) m.rate_pos.le
      have hbs := m.devBlockSize_pos none
      have : (b + 1) * m.devBlockSize none = b * m.devBlockSize none + m.devBlockSize none := by
        ring
      omega
    have hsc := mul_le_mul_of_nonneg_left hgap (Real.exp_pos m.clockTolerance).le
    unfold Draw.captureAt at hdev ⊢; unfold blkHi; linarith
  have htcap_le_cap : pl.tCap b d ≤ cap := by
    rw [htcap_eq]; dsimp only [cap]
    have hsm : StrictMono (d.deviceReading f none) :=
      clockAdvance_strictMono (hd.device_continuous none)
    refine hsm.le_iff_le.1 ?_
    rw [deviceReading_captureAt hd, deviceReading_captureAt hd]
    linarith [div_le_div_of_nonneg_right (Nat.cast_le.2 hle_idx) m.rate_pos.le]
  by_cases hpkt : D_pkt_b0 < d.pktJitter m.sender j q
  · obtain ⟨n, l, _, _, _, _, hfat, _, _, _⟩ := handoverNumber_spec_cs hR hj_rem hcan
    exact Or.inl (handoverOfMessage_sentIn (sOf := fun _ => b) measurable_const (fun _ _ => rfl)
      hfat hpkt)
  push Not at hpkt
  by_cases h1a : w₀ / 2 * H_b0 < backlogM (d.hostPaused m.sender) t0
  · exact Or.inr (Or.inl h1a)
  push Not at h1a
  by_cases h1b : w₀ / 2 * H_b0 < backlogM (d.hostPaused m.sender) t05
  · exact Or.inr (Or.inr (Or.inl h1b))
  push Not at h1b
  have hhand_eq : w.source.handed b
      = readyAtM f b d + backlogM (d.hostPaused m.sender) (readyAtM f b d) :=
    handed_eq_handedAtM hB hex hd hsh b
  have hhand_le : w.source.handed b ≤ t05 := by
    rw [hhand_eq]
    have hmono := add_backlogM_mono (hsh.hostPaused_monotone m.sender)
      (hsh.hostPaused_right m.sender) hready
    dsimp only [t05, t0]; linarith
  have hhand_ge : cap ≤ w.source.handed b := by
    rw [hhand_eq]; linarith [backlogM_nonneg (hsh.hostPaused_right m.sender) (readyAtM f b d)]
  set lv := d.leaves m.sender (w.source.handed b)
  have hlv_le : lv ≤ t1 := by
    dsimp only [lv]; unfold Draw.leaves
    rw [backlog_eq_backlogM (hsh.hostPaused_monotone m.sender) (hsh.hostPaused_right m.sender)]
    have hmono := add_backlogM_mono (hsh.hostPaused_monotone m.sender)
      (hsh.hostPaused_right m.sender) hhand_le
    dsimp only [t1, t05, t0] at hmono ⊢; linarith
  have hcap_le_lv : cap ≤ lv := by
    dsimp only [lv]; unfold Draw.leaves
    linarith [backlog_nonneg (d.hostPaused m.sender) (w.source.handed b)]
  have hreach_gt : pl.tCap b d + L - pl.D_hpj_b < d.reaches f m.sender j (w.source.handed b) q := by
    by_contra hle; push Not at hle
    have hm := add_backlogM_mono (hsh.hostPaused_monotone j) (hsh.hostPaused_right j) hle
    have hobs_le : d.observed f m.sender j (w.source.handed b) q ≤ pl.tCap b d + L := by
      unfold Draw.observed
      rw [backlog_eq_backlogM (hsh.hostPaused_monotone j) (hsh.hostPaused_right j)]; linarith
    linarith
  set cf := d.split m.sender j * f.roundTrip m.sender j
  set c_s0 := (1 / 2 : ℝ) * f.roundTrip m.sender m.sender
  have hs0_eq : d.split m.sender m.sender = 1 / 2 := by
    linarith [hsh.split_swap m.sender m.sender]
  have hcf_le : cf ≤ f.roundTrip m.sender j := by
    nlinarith [(hd.split_mem m.sender j).2, (f.roundTrip_pos m.sender j).le]
  have hlp_le : lv + backlogM (d.linkPaused m.sender j) lv
      ≤ t1 + backlogM (d.linkPaused m.sender j) t1 :=
    add_backlogM_mono (hsh.linkPaused_monotone m.sender j) (hsh.linkPaused_right m.sender j) hlv_le
  have hms_le : backlogM (d.mediumStorm m.sender) lv
      ≤ shift + backlogM (d.mediumStorm m.sender) t1 := by
    have := add_backlogM_mono (hsh.mediumStorm_monotone m.sender)
      (hsh.mediumStorm_right m.sender) hlv_le
    have hs : t1 - cap = shift := by dsimp only [t1, t0, shift]; rw [hcap_eq]; ring
    linarith
  have hcs_le : backlogM d.channelStorm (lv + c_s0) ≤ shift + backlogM d.channelStorm t1_cs := by
    have hlv_cs : lv + c_s0 ≤ t1_cs := by dsimp only [t1_cs, c_s0]; linarith
    have := add_backlogM_mono hsh.channelStorm_monotone hsh.channelStorm_right hlv_cs
    have hs : t1 - cap = shift := by dsimp only [t1, t0, shift]; rw [hcap_eq]; ring
    dsimp only [t1_cs, c_s0] at this ⊢; linarith
  have ht1_le : t1 ≤ pl.tCap b d + blkHi m + pl.τ_can + w₀ * H_b0 := by
    dsimp only [t1, t0]; rw [hcap_eq]; linarith
  have hcs_shift_nn : 0 ≤ (c_ms + c_cs) * shift :=
    mul_nonneg
      (add_nonneg (f.stormCoupling_nonneg m.sender j) (f.channelCoupling_nonneg m.sender j))
      (add_nonneg pl.hτ_can (mul_nonneg hw₀ hHb0_nn))
  have h1w_nn : 0 ≤ (1 - w₀) * H_b0 := by linarith
  have hJ_nn : 0 ≤ (1 + f.stormJitterFactor m.sender j
      + f.channelJitterFactor m.sender j) * D_ownF :=
    mul_nonneg (by linarith [f.stormJitterFactor_nonneg m.sender j,
      f.channelJitterFactor_nonneg m.sender j]) hD_ownF
  have ht1_in_hi : t1 ≤ pl.tCap b d + L := by
    have : H_b0 = L - blkHi m - pl.τ_can - pl.D_hpj_b - f.roundTrip m.sender j - D_txF
      - (1 + f.stormJitterFactor m.sender j + f.channelJitterFactor m.sender j) * D_ownF
      - D_rxj - D_pkt_b0 := rfl
    linarith [pl.hD_hpj_b, (f.roundTrip_pos m.sender j).le]
  set rel := d.released m.sender j (w.source.handed b)
  have hrel_eq : rel = lv + backlogM (d.linkPaused m.sender j) lv := by
    dsimp only [rel]; unfold Draw.released
    rw [backlog_eq_backlogM (hsh.linkPaused_monotone m.sender j) (hsh.linkPaused_right m.sender j)]
  by_cases hrel_hi : pl.tCap b d + L < rel
  · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    have hrem_le : H_rem ≤ (1 - w₀) * H_b0 := by
      have : H_rem = (1 - w₀) * H_b0 - (c_ms + c_cs) * shift := rfl
      linarith only [this, hcs_shift_nn]
    have hw1_rem : w₁ * H_rem ≤ H_rem := mul_le_of_le_one_left hHrem_nn hw1_le1
    have hHb0_def : H_b0 = L - blkHi m - pl.τ_can - pl.D_hpj_b - f.roundTrip m.sender j - D_txF
      - (1 + f.stormJitterFactor m.sender j + f.channelJitterFactor m.sender j) * D_ownF
      - D_rxj - D_pkt_b0 := rfl
    linarith only [hrem_le, hw1_rem, ht1_le, hrel_hi, hlp_le, hrel_eq, hJ_nn, hD_txF, hD_rxj,
      hD_pkt0, pl.hD_hpj_b, (f.roundTrip_pos m.sender j).le, hHb0_def]
  push Not at hrel_hi
  have hlv_le_rel : lv ≤ rel := by
    rw [hrel_eq]; linarith [backlogM_nonneg (hsh.linkPaused_right m.sender j) lv]
  have htx_le : d.txJitter m.sender lv ≤ D_txF :=
    (hjit lv (htcap_le_cap.trans hcap_le_lv) (hlv_le.trans ht1_in_hi)).1
  have hown_le : d.jitter m.sender j rel ≤ D_ownF :=
    (hjit rel (htcap_le_cap.trans (hcap_le_lv.trans hlv_le_rel)) hrel_hi).2.1
  have hown_nn : 0 ≤ d.jitter m.sender j rel := by
    unfold Draw.jitter; exact hd.jitter_nonneg m.sender j _
  have harr_gt : pl.tCap b d + L - pl.D_hpj_b - D_rxj
      < d.arrivesAtRx f m.sender j (w.source.handed b) q := by
    by_contra hle; push Not at hle
    have hlv_le_arr : lv ≤ d.arrivesAtRx f m.sender j (w.source.handed b) q := by
      unfold Draw.arrivesAtRx
      have h1 : 0 ≤ f.stormCoupling m.sender j
          * GenerativeWorld.backlog (d.mediumStorm m.sender) lv :=
        mul_nonneg (f.stormCoupling_nonneg m.sender j) (backlog_nonneg _ _)
      have h2 : 0 ≤ f.channelCoupling m.sender j
          * GenerativeWorld.backlog d.channelStorm
              (d.channelTime f m.sender (w.source.handed b)) :=
        mul_nonneg (f.channelCoupling_nonneg m.sender j) (backlog_nonneg _ _)
      have h3 : 0 ≤ d.txJitter m.sender lv := by unfold Draw.txJitter; exact hd.txJitter_nonneg _ _
      have h4 : 0 ≤ d.split m.sender j * f.roundTrip m.sender j :=
        mul_nonneg (hd.split_mem m.sender j).1.le (f.roundTrip_pos m.sender j).le
      have h5 : 0 ≤ (1 + (if 0 < GenerativeWorld.backlog (d.mediumStorm m.sender) lv then
            f.stormJitterFactor m.sender j else 0)
          + (if 0 < GenerativeWorld.backlog d.channelStorm
              (d.channelTime f m.sender (w.source.handed b)) then
            f.channelJitterFactor m.sender j else 0)) * d.jitter m.sender j rel := by
        have hsj := f.stormJitterFactor_nonneg m.sender j
        have hcj := f.channelJitterFactor_nonneg m.sender j
        have ha : 0 ≤ if 0 < GenerativeWorld.backlog (d.mediumStorm m.sender) lv then
            f.stormJitterFactor m.sender j else 0 := by split_ifs <;> linarith
        have hb : 0 ≤ if 0 < GenerativeWorld.backlog d.channelStorm
            (d.channelTime f m.sender (w.source.handed b)) then
            f.channelJitterFactor m.sender j else 0 := by split_ifs <;> linarith
        exact mul_nonneg (by linarith) hown_nn
      have h6 := hd.pktJitter_nonneg m.sender j q
      change lv ≤ rel + _ + _ + _ + _ + _ + _
      linarith
    have harr_ge : pl.tCap b d ≤ d.arrivesAtRx f m.sender j (w.source.handed b) q :=
      (htcap_le_cap.trans hcap_le_lv).trans hlv_le_arr
    have hrx_le := (hjit _ harr_ge (by linarith [pl.hD_hpj_b])).2.2
    have hrch_eq : d.reaches f m.sender j (w.source.handed b) q
        = d.arrivesAtRx f m.sender j (w.source.handed b) q
          + d.rxJitter j (d.arrivesAtRx f m.sender j (w.source.handed b) q) := rfl
    linarith
  have hms_eq : GenerativeWorld.backlog (d.mediumStorm m.sender) lv
      = backlogM (d.mediumStorm m.sender) lv :=
    backlog_eq_backlogM (hsh.mediumStorm_monotone m.sender) (hsh.mediumStorm_right m.sender) lv
  have hcs_eq : GenerativeWorld.backlog d.channelStorm
        (d.channelTime f m.sender (w.source.handed b))
      = backlogM d.channelStorm (lv + c_s0) := by
    unfold Draw.channelTime
    rw [backlog_eq_backlogM hsh.channelStorm_monotone hsh.channelStorm_right, hs0_eq]
  have hfac_le : (1 + (if 0 < GenerativeWorld.backlog (d.mediumStorm m.sender) lv then
        f.stormJitterFactor m.sender j else 0)
      + (if 0 < GenerativeWorld.backlog d.channelStorm
          (d.channelTime f m.sender (w.source.handed b)) then
        f.channelJitterFactor m.sender j else 0)) * d.jitter m.sender j rel
      ≤ (1 + f.stormJitterFactor m.sender j + f.channelJitterFactor m.sender j) * D_ownF := by
    have hsj := f.stormJitterFactor_nonneg m.sender j
    have hcj := f.channelJitterFactor_nonneg m.sender j
    have hf1 : (if 0 < GenerativeWorld.backlog (d.mediumStorm m.sender) lv then
        f.stormJitterFactor m.sender j else 0) ≤ f.stormJitterFactor m.sender j := by
      split_ifs <;> [exact le_rfl; exact hsj]
    have hf2 : (if 0 < GenerativeWorld.backlog d.channelStorm
        (d.channelTime f m.sender (w.source.handed b)) then
        f.channelJitterFactor m.sender j else 0) ≤ f.channelJitterFactor m.sender j := by
      split_ifs <;> [exact le_rfl; exact hcj]
    exact mul_le_mul (by linarith) hown_le hown_nn (by linarith)
  have hms_mul := mul_le_mul_of_nonneg_left hms_le (f.stormCoupling_nonneg m.sender j)
  have hcs_mul := mul_le_mul_of_nonneg_left hcs_le (f.channelCoupling_nonneg m.sender j)
  have harr_def : d.arrivesAtRx f m.sender j (w.source.handed b) q
      = rel + c_ms * GenerativeWorld.backlog (d.mediumStorm m.sender) lv
        + c_cs * GenerativeWorld.backlog d.channelStorm
            (d.channelTime f m.sender (w.source.handed b))
        + d.txJitter m.sender lv + cf
        + (1 + (if 0 < GenerativeWorld.backlog (d.mediumStorm m.sender) lv then
              f.stormJitterFactor m.sender j else 0)
            + (if 0 < GenerativeWorld.backlog d.channelStorm
                (d.channelTime f m.sender (w.source.handed b)) then
              f.channelJitterFactor m.sender j else 0)) * d.jitter m.sender j rel
        + d.pktJitter m.sender j q := rfl
  have hsum_gt : H_rem < backlogM (d.linkPaused m.sender j) t1
      + c_ms * backlogM (d.mediumStorm m.sender) t1
      + c_cs * backlogM d.channelStorm t1_cs := by
    have hms_mul' : c_ms * GenerativeWorld.backlog (d.mediumStorm m.sender) lv
        ≤ c_ms * (shift + backlogM (d.mediumStorm m.sender) t1) := by rw [hms_eq]; exact hms_mul
    have hcs_mul' : c_cs * GenerativeWorld.backlog d.channelStorm
          (d.channelTime f m.sender (w.source.handed b))
        ≤ c_cs * (shift + backlogM d.channelStorm t1_cs) := by rw [hcs_eq]; exact hcs_mul
    have h1 : d.arrivesAtRx f m.sender j (w.source.handed b) q
        ≤ t1 + backlogM (d.linkPaused m.sender j) t1
          + c_ms * (shift + backlogM (d.mediumStorm m.sender) t1)
          + c_cs * (shift + backlogM d.channelStorm t1_cs)
          + D_txF + f.roundTrip m.sender j
          + (1 + f.stormJitterFactor m.sender j + f.channelJitterFactor m.sender j) * D_ownF
          + D_pkt_b0 := by
      linarith only [harr_def, hrel_eq, hlp_le, hms_mul', hcs_mul', htx_le, hcf_le, hfac_le, hpkt]
    have hrem_eq : H_rem = (1 - w₀) * H_b0 - (c_ms + c_cs) * shift := rfl
    have hHb0_eq : H_b0 = L - blkHi m - pl.τ_can - pl.D_hpj_b - f.roundTrip m.sender j - D_txF
      - (1 + f.stormJitterFactor m.sender j + f.channelJitterFactor m.sender j) * D_ownF
      - D_rxj - D_pkt_b0 := rfl
    linarith only [harr_gt, h1, ht1_le, hrem_eq, hHb0_eq]
  by_contra hno
  push Not at hno
  obtain ⟨_, _, _, hlp_le', hms_le', hcs_le'⟩ := hno
  have hms_term : c_ms * backlogM (d.mediumStorm m.sender) t1
      ≤ (if 0 < c_ms then w₂ else 0) * H_rem := by
    by_cases hc : 0 < c_ms
    · rw [ite_eq_left hc]; linarith [(le_div_iff₀ hc).1 (hms_le' hc)]
    · rw [ite_eq_right hc, zero_mul,
        le_antisymm (not_lt.1 hc) (f.stormCoupling_nonneg m.sender j), zero_mul]
  have hcs_term : c_cs * backlogM d.channelStorm t1_cs
      ≤ (if 0 < c_cs then w₃ else 0) * H_rem := by
    by_cases hc : 0 < c_cs
    · rw [ite_eq_left hc]; linarith [(le_div_iff₀ hc).1 (hcs_le' hc)]
    · rw [ite_eq_right hc, zero_mul,
        le_antisymm (not_lt.1 hc) (f.channelCoupling_nonneg m.sender j), zero_mul]
  have htot : w₁ * H_rem + (if 0 < c_ms then w₂ else 0) * H_rem
      + (if 0 < c_cs then w₃ else 0) * H_rem = H_rem := by
    have : w₁ * H_rem + (if 0 < c_ms then w₂ else 0) * H_rem
        + (if 0 < c_cs then w₃ else 0) * H_rem
        = (w₁ + (if 0 < c_ms then w₂ else 0) + (if 0 < c_cs then w₃ else 0)) * H_rem := by ring
    rw [this, hw_sum, one_mul]
  linarith

/-- Single-shot 4-stage bound on `B0Del`: fresh handover of block `b` is not lost, yet observed
strictly after `pl.tCap b d + L`, while forward redrawn jitter and capture readiness are calm. -/
theorem measure_b0Del_le [Fintype H] [DecidableEq H] [MeasurableSpace H]
    [DiscreteMeasurableSpace H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} (pl : WifiArqPlan m f p j L) (sp : WifiEpSpecs m f j)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) {world : Ω → World H R} (hB : ∀ ω, Builds m f (D ω) (world ω))
    (hex : ∀ h : H, h = m.sender ∨ ∃ r, m.host r = h)
    (hj_rem : j ∈ (ToldConfig.ofTold m).remotes) (la : ℕ+) (b : ℕ)
    (hae_run : ∀ᵐ ω ∂P, RunOfDraw f (ToldConfig.ofTold m) p (world ω) la (D ω))
    {D_txF D_ownF D_rxj D_pkt_b0 w₀ w₁ w₂ w₃ : ℝ}
    (hD_txF : 0 ≤ D_txF) (hD_ownF : 0 ≤ D_ownF) (hD_rxj : 0 ≤ D_rxj)
    (hD_pkt0 : 0 ≤ D_pkt_b0) (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃)
    (hw_sum : w₁ + (if 0 < f.stormCoupling m.sender j then w₂ else 0)
        + (if 0 < f.channelCoupling m.sender j then w₃ else 0) = 1)
    (hHb0_nn : 0 ≤ L - blkHi m - pl.τ_can - pl.D_hpj_b - f.roundTrip m.sender j
        - D_txF - (1 + f.stormJitterFactor m.sender j + f.channelJitterFactor m.sender j) * D_ownF
        - D_rxj - D_pkt_b0)
    (hHrem_nn : 0 ≤ (1 - w₀) * (L - blkHi m - pl.τ_can - pl.D_hpj_b - f.roundTrip m.sender j
          - D_txF - (1 + f.stormJitterFactor m.sender j + f.channelJitterFactor m.sender j) * D_ownF
          - D_rxj - D_pkt_b0)
        - (f.stormCoupling m.sender j + f.channelCoupling m.sender j)
          * (pl.τ_can + w₀ * (L - blkHi m - pl.τ_can - pl.D_hpj_b - f.roundTrip m.sender j
            - D_txF
            - (1 + f.stormJitterFactor m.sender j + f.channelJitterFactor m.sender j) * D_ownF
            - D_rxj - D_pkt_b0))) :
    P {ω | CanSend (ToldConfig.ofTold m) p (world ω) la j b
        ∧ ¬ (D ω).lost f m.sender j ((world ω).source.handed b) (handoverNumber f p la j b (D ω))
        ∧ pl.tCap b (D ω) + L
            < (D ω).observed f m.sender j ((world ω).source.handed b)
                (handoverNumber f p la j b (D ω))
        ∧ readyAtM f b (D ω)
            ≤ (D ω).captureAtM f ((b + 1) * m.devBlockSize none - 1) + pl.τ_can
        ∧ (∀ t, pl.tCap b (D ω) ≤ t → t ≤ pl.tCap b (D ω) + L →
            (D ω).txJitter m.sender t ≤ D_txF
            ∧ (D ω).jitter m.sender j t ≤ D_ownF
            ∧ (D ω).rxJitter j t ≤ D_rxj)
        ∧ backlogM ((D ω).hostPaused j) (pl.tCap b (D ω) + L - pl.D_hpj_b) ≤ pl.D_hpj_b}
      ≤ ENNReal.ofReal (b0DelProb pl sp D_txF D_ownF D_rxj D_pkt_b0 w₀ w₁ w₂ w₃) := by
  have _ := hD.prob
  set H_b0 := L - blkHi m - pl.τ_can - pl.D_hpj_b - f.roundTrip m.sender j
    - D_txF - (1 + f.stormJitterFactor m.sender j + f.channelJitterFactor m.sender j) * D_ownF
    - D_rxj - D_pkt_b0
  set c_ms := f.stormCoupling m.sender j
  set c_cs := f.channelCoupling m.sender j
  set shift := pl.τ_can + w₀ * H_b0
  set H_rem := (1 - w₀) * H_b0 - (c_ms + c_cs) * shift
  let capB : Draw H R → Time := fun d => d.captureAtM f ((b + 1) * m.devBlockSize none - 1)
  let t0 : Draw H R → Time := fun d => capB d + pl.τ_can
  let t05 : Draw H R → Time := fun d => t0 d + w₀ / 2 * H_b0
  let t1 : Draw H R → Time := fun d => t0 d + w₀ * H_b0
  let t1_cs : Draw H R → Time := fun d => t1 d + (1 / 2) * f.roundTrip m.sender m.sender
  have hm_cap : Measurable capB := measurable_captureAtM f _
  have hm_t0 : Measurable t0 := hm_cap.add_const _
  have hm_t05 : Measurable t05 := hm_t0.add_const _
  have hm_t1 : Measurable t1 := hm_t0.add_const _
  have hm_t1cs : Measurable t1_cs := hm_t1.add_const _
  have hcs_cap : ∀ d, capB (keepDraw (clockSplitParts H R) d) = capB d :=
    fun d => keepDraw_clockSplit_captureAtM f d _
  have hcs_t0 : ∀ d, t0 (keepDraw (clockSplitParts H R) d) = t0 d :=
    fun d => by simp [t0, hcs_cap]
  have hcs_t05 : ∀ d, t05 (keepDraw (clockSplitParts H R) d) = t05 d :=
    fun d => by simp [t05, hcs_t0]
  have hcs_t1 : ∀ d, t1 (keepDraw (clockSplitParts H R) d) = t1 d :=
    fun d => by simp [t1, hcs_t0]
  have hcs_t1cs : ∀ d, t1_cs (keepDraw (clockSplitParts H R) d) = t1_cs d :=
    fun d => by simp [t1_cs, hcs_t1]
  let A_pkt : Set (ℝ × Bool) := {z | D_pkt_b0 < z.1}
  let xB := handoverOfMessage (m := m) (f := f) p la j (sOf := fun _ => b) measurable_const
    (fun _ _ => rfl)
  let E0 : Set Ω := {ω | D ω ∈ xB.sentIn Set.univ A_pkt}
  let E1a : Set Ω := {ω | w₀ / 2 * H_b0 < backlogM ((D ω).hostPaused m.sender) (t0 (D ω))}
  let E1b : Set Ω := {ω | w₀ / 2 * H_b0 < backlogM ((D ω).hostPaused m.sender) (t05 (D ω))}
  let E2 : Set Ω := {ω | w₁ * H_rem < backlogM ((D ω).linkPaused m.sender j) (t1 (D ω))}
  let E3 : Set Ω :=
    {ω | 0 < c_ms ∧ w₂ * H_rem / c_ms < backlogM ((D ω).mediumStorm m.sender) (t1 (D ω))}
  let E4 : Set Ω := {ω | 0 < c_cs ∧ w₃ * H_rem / c_cs < backlogM (D ω).channelStorm (t1_cs (D ω))}
  have hcov : {ω | CanSend (ToldConfig.ofTold m) p (world ω) la j b
        ∧ ¬ (D ω).lost f m.sender j ((world ω).source.handed b) (handoverNumber f p la j b (D ω))
        ∧ pl.tCap b (D ω) + L
            < (D ω).observed f m.sender j ((world ω).source.handed b)
                (handoverNumber f p la j b (D ω))
        ∧ readyAtM f b (D ω) ≤ capB (D ω) + pl.τ_can
        ∧ (∀ t, pl.tCap b (D ω) ≤ t → t ≤ pl.tCap b (D ω) + L →
            (D ω).txJitter m.sender t ≤ D_txF
            ∧ (D ω).jitter m.sender j t ≤ D_ownF
            ∧ (D ω).rxJitter j t ≤ D_rxj)
        ∧ backlogM ((D ω).hostPaused j) (pl.tCap b (D ω) + L - pl.D_hpj_b) ≤ pl.D_hpj_b}
      ≤ᵐ[P] ((((E0 ∪ E1a) ∪ E1b) ∪ E2) ∪ E3) ∪ E4 := by
    filter_upwards [hae_run] with ω hR ⟨hcan, _, hobs_gt, hready, hjit, hhpj⟩
    rcases b0Del_det_split pl (hB ω) hex hj_rem hR hD_txF hD_ownF hD_rxj hD_pkt0 hw₀ hw₂
      hw₃ hw_sum hHb0_nn hHrem_nn hcan hobs_gt hready hjit hhpj with
      h | h | h | h | h | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hB0 : P E0 ≤ ENNReal.ofReal (sp.pktF_exp.C * Real.exp (-sp.pktF_exp.θ * D_pkt_b0)) := by
    have : Countable (ℕ ×ₗ ℕ) := inferInstanceAs (Countable (ℕ × ℕ))
    have hAm : MeasurableSet A_pkt := measurableSet_Ioi.preimage measurable_fst
    have hlaw : drawLaw f (m.sender, j) A_pkt
        ≤ ENNReal.ofReal (sp.pktF_exp.C * Real.exp (-sp.pktF_exp.θ * D_pkt_b0)) := by
      have _ := f.pktJitterLaw_prob m.sender j
      have hprod : drawLaw f (m.sender, j) A_pkt
          = (f.pktJitterLaw m.sender j) (Set.Ioi D_pkt_b0) := by
        unfold drawLaw
        have hAeq : A_pkt = Set.Ioi D_pkt_b0 ×ˢ (Set.univ : Set Bool) := by
          ext ⟨x, y⟩; simp [A_pkt]
        rw [hAeq, Measure.prod_prod, measure_univ, mul_one]
      rw [hprod]
      exact sp.pktF_exp.bound D_pkt_b0 hD_pkt0
    have h1 := measure_chosen_sentIn_le hD
      (knownAt_sentBefore (adaptiveCodedSolution (ToldConfig.ofTold m) p) m f la)
      (fun t => measurable_sentBefore (m := m) (f := f) (la := la)
        (adaptiveCodedSolution_codedMeasurable (ToldConfig.ofTold m) p) t)
      (fun d => sentBefore_mono d) (fun _ : Unit => xB) (fun _ _ h => absurd rfl h)
      hAm (p := fun _ => ENNReal.ofReal (sp.pktF_exp.C * Real.exp (-sp.pktF_exp.θ * D_pkt_b0)))
      (fun _ => hlaw) ({()} : Finset Unit) (F := Set.univ)
      ⟨MeasurableSet.univ, fun _ _ => Iff.rfl⟩
    have hEq : E0 = {ω | D ω ∈ (Set.univ : Set (Draw H R))
        ∧ ∀ a ∈ ({()} : Finset Unit), D ω ∈ xB.sentIn Set.univ A_pkt} := by
      ext ω; simp [E0]
    rw [hEq]
    refine h1.trans ?_
    simp only [Set.mem_univ, Set.ofPred_true, measure_univ, one_mul, Finset.prod_singleton, le_rfl]
  have hEp_hp0 : EpisodeProcess sp.hp0.rate sp.hp0.law (fun ω => (D ω).hostPaused m.sender) P := by
    rw [sp.hhp0_r, sp.hhp0_l]; exact episodeProcess_hostPaused hD m.sender
  have hEp_lpF :
      EpisodeProcess sp.lpF.rate sp.lpF.law (fun ω => (D ω).linkPaused m.sender j) P := by
    rw [sp.hlpF_r, sp.hlpF_l]; exact episodeProcess_linkPaused hD m.sender j
  have hEp_ms0 : EpisodeProcess sp.ms0.rate sp.ms0.law (fun ω => (D ω).mediumStorm m.sender) P := by
    rw [sp.hms0_r, sp.hms0_l]; exact episodeProcess_mediumStorm hD m.sender
  have hEp_cs : EpisodeProcess sp.cs.rate sp.cs.law (fun ω => (D ω).channelStorm) P := by
    rw [sp.hcs_r, sp.hcs_l]; exact episodeProcess_channelStorm hD
  have hw02_nn : 0 ≤ w₀ / 2 * H_b0 := mul_nonneg (div_nonneg hw₀ zero_le_two) hHb0_nn
  have hB1a : P E1a ≤ ENNReal.ofReal (sp.hp0.longer (fun z => Real.exp (-z)) (w₀ / 2 * H_b0)) :=
    measure_backlogM_gt_clockSplit_le hD sp.hhp0 (pt := .hostPaused m.sender)
      (by simp [clockSplitParts]) ((measurable_pi_apply m.sender).comp measurable_draw_hostPaused)
      hEp_hp0 (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      hm_t0 hcs_t0 hw02_nn
  have hB1b : P E1b ≤ ENNReal.ofReal (sp.hp0.longer (fun z => Real.exp (-z)) (w₀ / 2 * H_b0)) :=
    measure_backlogM_gt_clockSplit_le hD sp.hhp0 (pt := .hostPaused m.sender)
      (by simp [clockSplitParts]) ((measurable_pi_apply m.sender).comp measurable_draw_hostPaused)
      hEp_hp0 (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      hm_t05 hcs_t05 hw02_nn
  have hB2 : P E2 ≤ ENNReal.ofReal (sp.lpF.longer (fun z => Real.exp (-z)) (w₁ * H_rem)) :=
    measure_backlogM_gt_clockSplit_le hD sp.hlpF (pt := .linkPaused m.sender j)
      (by simp [clockSplitParts])
      ((measurable_pi_apply j).comp
        ((measurable_pi_apply m.sender).comp measurable_draw_linkPaused))
      hEp_lpF (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      hm_t1 hcs_t1 (mul_nonneg hw₁ hHrem_nn)
  have hB3 : P E3 ≤ ENNReal.ofReal
      (if 0 < c_ms then sp.ms0.longer (fun z => Real.exp (-z)) (w₂ * H_rem / c_ms) else 0) := by
    by_cases hc : 0 < c_ms
    · rw [ite_eq_left hc]
      refine (measure_mono (show E3 ⊆ {ω | w₂ * H_rem / c_ms
          < backlogM ((D ω).mediumStorm m.sender) (t1 (D ω))} from fun ω h => h.2)).trans ?_
      exact measure_backlogM_gt_clockSplit_le hD sp.hms0 (pt := .mediumStorm m.sender)
        (by simp [clockSplitParts])
        ((measurable_pi_apply m.sender).comp measurable_draw_mediumStorm) hEp_ms0
        (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
        hm_t1 hcs_t1 (div_nonneg (mul_nonneg hw₂ hHrem_nn) hc.le)
    · rw [ite_eq_right hc, ENNReal.ofReal_zero]
      have hemp : E3 = ∅ := by ext ω; simp [E3, hc]
      rw [hemp, measure_empty]
  have hB4 : P E4 ≤ ENNReal.ofReal
      (if 0 < c_cs then sp.cs.longer (fun z => Real.exp (-z)) (w₃ * H_rem / c_cs) else 0) := by
    by_cases hc : 0 < c_cs
    · rw [ite_eq_left hc]
      refine (measure_mono (show E4 ⊆ {ω | w₃ * H_rem / c_cs
          < backlogM (D ω).channelStorm (t1_cs (D ω))} from fun ω h => h.2)).trans ?_
      exact measure_backlogM_gt_clockSplit_le hD sp.hcs (pt := .channelStorm)
        (by simp [clockSplitParts]) measurable_draw_channelStorm hEp_cs
        (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
        hm_t1cs hcs_t1cs (div_nonneg (mul_nonneg hw₃ hHrem_nn) hc.le)
    · rw [ite_eq_right hc, ENNReal.ofReal_zero]
      have hemp : E4 = ∅ := by ext ω; simp [E4, hc]
      rw [hemp, measure_empty]
  have hu : P {ω | CanSend (ToldConfig.ofTold m) p (world ω) la j b
        ∧ ¬ (D ω).lost f m.sender j ((world ω).source.handed b) (handoverNumber f p la j b (D ω))
        ∧ pl.tCap b (D ω) + L
            < (D ω).observed f m.sender j ((world ω).source.handed b)
                (handoverNumber f p la j b (D ω))
        ∧ readyAtM f b (D ω) ≤ capB (D ω) + pl.τ_can
        ∧ (∀ t, pl.tCap b (D ω) ≤ t → t ≤ pl.tCap b (D ω) + L →
            (D ω).txJitter m.sender t ≤ D_txF
            ∧ (D ω).jitter m.sender j t ≤ D_ownF
            ∧ (D ω).rxJitter j t ≤ D_rxj)
        ∧ backlogM ((D ω).hostPaused j) (pl.tCap b (D ω) + L - pl.D_hpj_b) ≤ pl.D_hpj_b}
      ≤ P E0 + P E1a + P E1b + P E2 + P E3 + P E4 := by
    refine (measure_mono_ae hcov).trans ?_
    exact (measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add
          ((measure_union_le _ _).trans (add_le_add
            (measure_union_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)
  refine hu.trans ((add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    hB0 hB1a) hB1b) hB2) hB3) hB4).trans ?_)
  have h0n : 0 ≤ sp.pktF_exp.C * Real.exp (-sp.pktF_exp.θ * D_pkt_b0) :=
    mul_nonneg sp.pktF_exp.hC (Real.exp_pos _).le
  have h1n := twoPhase_longer_nonneg sp.hhp0 (w₀ / 2 * H_b0)
  have h2n := twoPhase_longer_nonneg sp.hlpF (w₁ * H_rem)
  have h3n : 0 ≤ if 0 < c_ms then sp.ms0.longer (fun z => Real.exp (-z)) (w₂ * H_rem / c_ms)
      else 0 := by split_ifs; exact twoPhase_longer_nonneg sp.hms0 _; exact le_rfl
  have h4n : 0 ≤ if 0 < c_cs then sp.cs.longer (fun z => Real.exp (-z)) (w₃ * H_rem / c_cs)
      else 0 := by split_ifs; exact twoPhase_longer_nonneg sp.hcs _; exact le_rfl
  unfold b0DelProb; dsimp only
  rw [← ENNReal.ofReal_add h0n h1n, ← ENNReal.ofReal_add (add_nonneg h0n h1n) h1n,
    ← ENNReal.ofReal_add (by linarith) h2n, ← ENNReal.ofReal_add (by linarith) h3n,
    ← ENNReal.ofReal_add (by linarith) h4n]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

end Piece0Helpers

/-! ## Section 2 — `Piece0Spec`, `GoodPiece0Jit` & Complement Bound -/

section Piece0SpecAndGood

variable {H : Type} {R : ℕ}

/-- Full Piece-0 parameter specification for a Wi-Fi / hybrid / clustered link `(m.sender, j)`,
extending `WifiArqPlan`, `WifiConsParams`, and `WifiEpSpecs`. -/
structure Piece0Spec {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (cp : WifiConsParams pl) (sp : WifiEpSpecs m f j) where
  /-- Number of trigger / ARQ checkpoints (`K ≥ 1`, total slots `K + 1` including `b0`). -/
  K : ℕ
  hK_pos : 1 ≤ K
  /-- Trigger receiver-grid offsets (`0 ≤ kt 0 < kt 1 < ... < kt (K - 1)`). -/
  kt : Fin K → ℤ
  hkt0 : ∀ h : 0 < K, 0 ≤ kt ⟨0, h⟩
  hkt_str : StrictMono kt
  /-- ARQ receiver-grid offsets (`kt i ≤ ks i < pl.K_L`). -/
  ks : Fin K → ℤ
  hkt_le_ks : ∀ i : Fin K, kt i ≤ ks i
  hks_lt_KL : ∀ i : Fin K, ks i < (pl.K_L : ℤ)
  /-- Number of cooldown-wide ARQ retransmission subwindows per checkpoint (`2` or `3`). -/
  N_retx : ℕ
  hN_retx : 2 ≤ N_retx
  /-- Piece-0 feedback arrival tolerance `D_rev_p0 ≥ 0` for ARQ checkpoints `u_{ks i}`. -/
  D_rev_p0 : ℝ
  hD_rev_p0 : 0 ≤ D_rev_p0
  hrtt_r_le_p0 : f.roundTrip j m.sender ≤ D_rev_p0
  hcs0_le_retx : (1 / 2) * f.roundTrip m.sender m.sender
    ≤ Real.exp m.clockTolerance * p.retxCooldown + t34 m p
  /-- `ks` separation covers `N_retx * p.retxCooldown` in sender clock. -/
  hks_sep : ∀ (i : ℕ) (hi : i + 1 < K),
    (N_retx : ℝ) * p.retxCooldown ≤ ((ks ⟨i + 1, hi⟩ - ks ⟨i, by omega⟩ : ℤ) : ℝ)
      * (Real.exp (-2 * m.clockTolerance) * p.tick)
  /-- `cpRetxRuleN` covers `read(u_k) + exp(tol) * D_rev_p0`. -/
  hD_rev_p0_retx : Real.exp m.clockTolerance * D_rev_p0
    < ((N_retx : ℝ) - 1) * p.retxCooldown - 3 * p.tick / 4
  /-- Last checkpoint plus `D_rev_p0` fits before `tCap b + L - rtt_f - D_red_b - D_hpj_b`. -/
  hks_last_fit : ∀ i : Fin K,
    Real.exp m.clockTolerance * (((3 : ℕ) * m.devBlockSize none : ℕ) / m.rate)
      + pl.D_trig + ((ks i + 2 : ℤ) : ℝ) * pl.tickHi
      + D_rev_p0 + f.roundTrip m.sender j + pl.D_red_b + pl.D_hpj_b ≤ L
  /-- `NoAncientRev` lookback window `K_prev ≥ 1`. -/
  K_prev : ℕ
  hK_prev_pos : 0 < ((K_prev + 1 : ℕ) : ℝ) * pl.tickLo - t34 m p
  hcms_lt : f.stormCoupling j m.sender < 4
  hccs_lt : f.channelCoupling j m.sender < 4
  hrtt_cs_anc : f.channelCoupling j m.sender > 0 →
    f.roundTrip j m.sender ≤ (1 / (5 * f.channelCoupling j m.sender) - 1 / 20)
      * (((K_prev + 1 : ℕ) : ℝ) * pl.tickLo - t34 m p)
  hrtt_jit_anc : f.roundTrip j m.sender ≤ (3 / 20)
    * (((K_prev + 1 : ℕ) : ℝ) * pl.tickLo - t34 m p)
  /-- Receiver host-pause cap `H_hpj ≥ 0` at `u_{kt m - 1}`. -/
  H_hpj : ℝ
  hH_hpj : 0 ≤ H_hpj
  /-- Forward redrawn-jitter caps on `[tCap b, tCap b + L]`. -/
  D_txF : ℝ
  D_ownF : ℝ
  D_rxj : ℝ
  hD_txF : 0 ≤ D_txF
  hD_ownF : 0 ≤ D_ownF
  hD_rxj : 0 ≤ D_rxj
  /-- Shared chosen-message packet-jitter threshold `D_pkt_cp ≥ 0` (triggers, retxs, feedback). -/
  D_pkt_cp : ℝ
  hD_pkt_cp : 0 ≤ D_pkt_cp
  /-- Trigger arrival margin: forward jitter fits inside `D_trig - τ_can - rtt_f`. -/
  htrig_jit_fit : D_txF + D_ownF + D_rxj + D_pkt_cp
    < pl.D_trig - pl.τ_can - f.roundTrip m.sender j
  /-- ARQ retransmission forward jitter fits inside `pl.D_red_b`. -/
  hretx_jit_fit : D_txF + D_ownF + D_rxj + D_pkt_cp ≤ pl.D_red_b
  /-- Checkpoint reverse redrawn-jitter caps at `u_{ks i}`. -/
  D_txR_cp : ℝ
  D_ownR_cp : ℝ
  D_rx0_cp : ℝ
  hD_txR_cp : 0 ≤ D_txR_cp
  hD_ownR_cp : 0 ≤ D_ownR_cp
  hD_rx0_cp : 0 ≤ D_rx0_cp
  hrev_cp_fit : f.roundTrip j m.sender + D_txR_cp + D_ownR_cp + D_rx0_cp + D_pkt_cp ≤ D_rev_p0
  /-- `B0Del` packet-jitter threshold and 4-stage weights. -/
  D_pkt_b0 : ℝ
  hD_pkt_b0 : 0 ≤ D_pkt_b0
  w₀ : ℝ
  w₁ : ℝ
  w₂ : ℝ
  w₃ : ℝ
  hw₀ : 0 ≤ w₀
  hw₁ : 0 ≤ w₁
  hw₂ : 0 ≤ w₂
  hw₃ : 0 ≤ w₃
  hw_sum : w₁ + (if 0 < f.stormCoupling m.sender j then w₂ else 0)
    + (if 0 < f.channelCoupling m.sender j then w₃ else 0) = 1
  hHb0_nn : 0 ≤ L - blkHi m - pl.τ_can - pl.D_hpj_b - f.roundTrip m.sender j
    - D_txF - (1 + f.stormJitterFactor m.sender j + f.channelJitterFactor m.sender j) * D_ownF
    - D_rxj - D_pkt_b0
  hHrem_nn : 0 ≤ (1 - w₀) * (L - blkHi m - pl.τ_can - pl.D_hpj_b - f.roundTrip m.sender j
        - D_txF - (1 + f.stormJitterFactor m.sender j + f.channelJitterFactor m.sender j) * D_ownF
        - D_rxj - D_pkt_b0)
      - (f.stormCoupling m.sender j + f.channelCoupling m.sender j)
        * (pl.τ_can + w₀ * (L - blkHi m - pl.τ_can - pl.D_hpj_b - f.roundTrip m.sender j
          - D_txF
          - (1 + f.stormJitterFactor m.sender j + f.channelJitterFactor m.sender j) * D_ownF
          - D_rxj - D_pkt_b0))
  /-- `BranchB1` reverse-backlog split weights `α₁ + α₂ + α₃ = 1` and `β₁ + β₂ + β₃ = 1`. -/
  α₁ : ℝ
  α₂ : ℝ
  α₃ : ℝ
  hα₁ : 0 ≤ α₁
  hα₂ : 0 ≤ α₂
  hα₃ : 0 ≤ α₃
  hα_sum : α₁ + (if 0 < f.stormCoupling j m.sender then α₂ else 0)
    + (if 0 < f.channelCoupling j m.sender then α₃ else 0) = 1
  β₁ : ℝ
  β₂ : ℝ
  β₃ : ℝ
  hβ₁ : 0 < β₁
  hβ₂ : 0 ≤ β₂
  hβ₃ : 0 ≤ β₃
  hβ₂_pos : 0 < f.stormCoupling j m.sender → 0 < β₂
  hβ₃_pos : 0 < f.channelCoupling j m.sender → 0 < β₃
  hβ_sum : β₁ + (if 0 < f.stormCoupling j m.sender then β₂ else 0)
    + (if 0 < f.channelCoupling j m.sender then β₃ else 0) = 1
  /-- Tilts and validity proofs for scaled reverse processes when `β_i < c_i`. -/
  tilt'_lpR : ℝ
  hvalid_lpR : β₁ < 1 → (scaleTwoPhaseEpisodes sp.lpR (1 / β₁) tilt'_lpR).Valid
  tilt'_ms1 : ℝ
  hvalid_ms1 : β₂ < f.stormCoupling j m.sender →
    (scaleTwoPhaseEpisodes sp.ms1 (f.stormCoupling j m.sender / β₂) tilt'_ms1).Valid
  tilt'_cs : ℝ
  hvalid_cs : β₃ < f.channelCoupling j m.sender →
    (scaleTwoPhaseEpisodes sp.cs (f.channelCoupling j m.sender / β₃) tilt'_cs).Valid
  /-- Nonnegative-gap positivity conditions for all slot pairs and `t_f` boundaries. -/
  hgap_b0_tr : 0 ≤ (kt ⟨0, hK_pos⟩ + 1 : ℝ) * pl.tickLo + pl.blkLo - blkHi1 m - pl.τ_can
  hgap_tr_tr : ∀ (i₁ i₂ : Fin K), i₁ < i₂ →
    0 ≤ ((kt i₂ - kt i₁ : ℤ) : ℝ) * pl.tickLo - blkHi1 m - pl.τ_can
  hgap_b0_arq : ∀ i : Fin K,
    0 ≤ ((ks i + 1 : ℤ) : ℝ) * pl.tickLo + pl.blkLo + pl.D_trig
      - (Real.exp m.clockTolerance * p.retxCooldown + t34 m p) - pl.τ_can
  hgap_tr_arq : ∀ (i₁ i₂ : Fin K), i₁ < i₂ →
    0 ≤ ((ks i₂ - kt i₁ : ℤ) : ℝ) * pl.tickLo + pl.D_trig
      - (Real.exp m.clockTolerance * p.retxCooldown + t34 m p) - pl.τ_can
  hgap_arq_arq : ∀ (i₁ i₂ : Fin K), i₁ < i₂ →
    0 ≤ ((ks i₂ - ks i₁ : ℤ) : ℝ) * pl.tickLo
      - (Real.exp m.clockTolerance * p.retxCooldown + t34 m p + D_rev_p0)
  hgap_hp1_tr : ∀ (i₁ i₂ : Fin K), i₁ < i₂ →
    0 ≤ ((kt i₂ - kt i₁ : ℤ) : ℝ) * pl.tickLo - pl.Δ
  hgap_tf_b0_cs : ∀ jstar : Fin K,
    0 ≤ (kt jstar : ℝ) * pl.tickLo + pl.blkLo + pl.D_trig + H_hpj
      - pl.τ_can - (1 / 2) * f.roundTrip m.sender m.sender
  hgap_tf_tr_cs : ∀ (i jstar : Fin K), i < jstar →
    0 ≤ ((kt jstar - 1 - kt i : ℤ) : ℝ) * pl.tickLo + pl.D_trig + H_hpj
      - pl.τ_can - (1 / 2) * f.roundTrip m.sender m.sender
  hgap_tf_post_cs : ∀ (jstar i : Fin K), jstar < i →
    0 ≤ ((ks i - (kt jstar - 1) : ℤ) : ℝ) * pl.tickLo
      - (Real.exp m.clockTolerance * p.retxCooldown + t34 m p + H_hpj
          + f.roundTrip j m.sender - (1 / 2) * f.roundTrip m.sender m.sender)
  hgap_tf_post_rev : ∀ (jstar i : Fin K), jstar < i →
    0 ≤ ((ks i - (kt jstar - 1) : ℤ) : ℝ) * pl.tickLo - H_hpj
  /-- Renewal DP grid parameters (`M_v`, `N_ab`, `kmax`, monotone grids `vs : Fin 9 → ℕ → ℝ`). -/
  M_v : ℕ
  N_ab : ℕ
  hN_ab : 1 ≤ N_ab
  kmax : ℕ
  vs : Fin 9 → ℕ → ℝ
  hvs0 : ∀ r, vs r 0 = 0
  hvs_mono : ∀ r a b, a ≤ b → b ≤ M_v → vs r a ≤ vs r b

/-- Piece-0 global calm-jitter, `CaptureOrigin`, `NoAncientRev`, and `hp1` tail event. -/
def GoodPiece0Jit [DecidableEq H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) (w : World H R) (la : ℕ+) (b : ℕ) (d : Draw H R) : Prop :=
  CaptureOrigin m w p.devWin pl.e_orig b
    ∧ readyAtM f b d ≤ d.captureAtM f ((b + 1) * m.devBlockSize none - 1) + pl.τ_can
    ∧ (∀ i : Fin ps.K,
        readyAtM f (rTrig pl b ps.kt i.1 d) d
          ≤ d.captureAtM f ((rTrig pl b ps.kt i.1 d + 1) * m.devBlockSize none - 1) + pl.τ_can)
    ∧ (∀ t, pl.tCap b d ≤ t → t ≤ pl.tCap b d + L →
        d.txJitter m.sender t ≤ ps.D_txF
        ∧ d.jitter m.sender j t ≤ ps.D_ownF
        ∧ d.rxJitter j t ≤ ps.D_rxj)
    ∧ GoodRevStorm cp (pl.gridTime b (-(ps.K_prev : ℤ)) d) (pl.tCap b d + L) d
    ∧ (∀ i : Fin ps.K,
        d.txJitter j (pl.gridTime b (ps.ks i) d) ≤ ps.D_txR_cp
        ∧ d.jitter j m.sender (pl.gridTime b (ps.ks i) d) ≤ ps.D_ownR_cp
        ∧ ∀ t, pl.gridTime b (ps.ks i) d ≤ t → t ≤ pl.gridTime b (ps.ks i) d + ps.D_rev_p0 →
            d.rxJitter m.sender t ≤ ps.D_rx0_cp)
    ∧ GoodRevPkt cp la b (-(ps.K_prev : ℤ)) (pl.K_L : ℤ) d
    ∧ NoAncientRev pl la b 0 ps.K_prev d
    ∧ backlogM (d.hostPaused j) (pl.tCap b d + L - pl.D_hpj_b) ≤ pl.D_hpj_b
    ∧ ∀ i : Fin ps.K, backlogM (d.hostPaused j) (pl.gridTime b (ps.kt i - 1) d) ≤ ps.H_hpj

/-- Closed-form probability upper bound on `¬ GoodPiece0Jit` (excluding `CaptureOrigin`, which is
added separately as `bud_cap.originFail`). -/
def goodPiece0JitFailProb {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    {pl : WifiArqPlan m f p j L} {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j}
    (ps : Piece0Spec pl cp sp) : ℝ :=
  let L_rev := ((ps.K_prev : ℕ) : ℝ) * pl.tickHi + L
  ((ps.K + 1 : ℕ) : ℝ) * readyAtTail m sp.θd sp.Md pl.τ_can
    + (1 + f.txJitterRate m.sender * L) * sp.txF_exp.C * Real.exp (-sp.txF_exp.θ * ps.D_txF)
    + (1 + f.jitterRate m.sender j * L) * sp.ownF_exp.C * Real.exp (-sp.ownF_exp.θ * ps.D_ownF)
    + (1 + f.rxJitterRate j * L) * sp.rxj_exp.C * Real.exp (-sp.rxj_exp.θ * ps.D_rxj)
    + (1 + f.txJitterRate j * L_rev) * sp.txR_exp.C * Real.exp (-sp.txR_exp.θ * cp.D_tx_st)
    + (1 + f.jitterRate j m.sender * L_rev) * sp.ownR_exp.C
        * Real.exp (-sp.ownR_exp.θ * cp.D_own_st)
    + (1 + f.rxJitterRate m.sender * L_rev) * sp.rx0_exp.C * Real.exp (-sp.rx0_exp.θ * cp.D_rx_st)
    + (if ps.D_txR_cp < cp.D_tx_st then
        (ps.K : ℝ) * sp.txR_exp.C * Real.exp (-sp.txR_exp.θ * ps.D_txR_cp) else 0)
    + (if ps.D_ownR_cp < cp.D_own_st then
        (ps.K : ℝ) * sp.ownR_exp.C * Real.exp (-sp.ownR_exp.θ * ps.D_ownR_cp) else 0)
    + (if ps.D_rx0_cp < cp.D_rx_st then
        (ps.K : ℝ) * (1 + f.rxJitterRate m.sender * ps.D_rev_p0)
          * sp.rx0_exp.C * Real.exp (-sp.rx0_exp.θ * ps.D_rx0_cp) else 0)
    + ((ps.K_prev + pl.K_L : ℕ) : ℝ) * (2 * sp.pktR_exp.C * Real.exp (-sp.pktR_exp.θ * cp.D_pkt_st))
    + noAncientRevProb pl sp ps.K_prev
    + sp.hp1.longer (fun z => Real.exp (-z)) pl.D_hpj_b
    + (ps.K : ℝ) * sp.hp1.longer (fun z => Real.exp (-z)) ps.H_hpj

private theorem redrawn_cs_exp_le [Fintype H] [DecidableEq H] {m : Told H R} {f : Member m}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {ptC ptL : Part H R} (hC_cs : ptC ∉ clockSplitParts H R) (hL_cs : ptL ∉ clockSplitParts H R)
    (hne : ptC ≠ ptL) {r W : ℝ} (hr : 0 ≤ r) (hW : 0 ≤ W) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (ex : ExpTailSpec μ)
    {C : Draw H R → Time → ℝ} {L : Draw H R → ℤ → ℝ}
    (hCm : Measurable C) (hLm : Measurable L)
    (hC_pt : ∀ d, C (keepDraw {ptC} d) = C d) (hL_pt : ∀ d, L (keepDraw {ptL} d) = L d)
    (hC_pair : ∀ d, C (keepDraw {ptC, ptL} d) = C d)
    (hL_pair : ∀ d, L (keepDraw {ptC, ptL} d) = L d)
    (hC_ep : EpisodeProcess r (Measure.dirac 1) (fun ω => C (D ω)) P)
    (hL_law : HasLaw (fun ω => L (D ω)) (Measure.infinitePi fun _ : ℤ => μ) P)
    {τ : Draw H R → Time} (hτ : Measurable τ)
    (hτ_cs : ∀ d, τ (keepDraw (clockSplitParts H R) d) = τ d) {B : ℝ} (hB : 0 ≤ B) :
    P {ω | ∃ t ∈ Set.Icc (τ (D ω)) (τ (D ω) + W), B < redrawn (C (D ω)) (L (D ω)) t}
      ≤ ENNReal.ofReal ((1 + r * W) * ex.C * Real.exp (-ex.θ * B)) := by
  refine (measure_redrawn_clockSplit_gt_le hD hC_cs hL_cs hne hW hCm hLm hC_pt hL_pt
    hC_pair hL_pair hC_ep hL_law hτ hτ_cs B).trans ?_
  refine (mul_le_mul' le_rfl (ex.bound B hB)).trans ?_
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (mul_nonneg hr hW),
    ← ENNReal.ofReal_mul (by positivity)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

/-- **Unconditional bound on `¬ GoodPiece0Jit` (`measure_not_goodPiece0Jit_le`):**
requires `2 * p.devWin + bud_cap.spill ≤ b` and `deviceErr ≤ pl.e_orig` for `CaptureOrigin`. -/
theorem measure_not_goodPiece0Jit_le [Fintype H] [DecidableEq H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L}
    {cp : WifiConsParams pl} {sp : WifiEpSpecs m f j} (ps : Piece0Spec pl cp sp)
    (htick : 0 < p.tick) (hL_nn : 0 ≤ L)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) {world : Ω → World H R} (hW : ∀ ω, Devices m f (D ω) (world ω))
    (hκ : Real.exp m.clockTolerance - 1 < 1) {θh Mh : ℝ}
    (hsub_h : MemberSubExp f θh Mh) (hst_h : MemberStable f θh Mh)
    {h_calm : ℕ} (hh : 1 ≤ h_calm) (bud_cap : CalmBudget m none p.devWin h_calm)
    {E_cap B_cap : ℝ} (hE_cap : 0 ≤ E_cap) (hB_cap : bud_cap.backlogBound ≤ B_cap)
    (he_fit : deviceErr m f none p.devWin E_cap B_cap ≤ pl.e_orig)
    (la : ℕ+) {b : ℕ} (hb_calm : 2 * p.devWin + bud_cap.spill ≤ b) :
    P {ω | ¬ GoodPiece0Jit ps (world ω) la b (D ω)}
      ≤ bud_cap.originFail f m.sender E_cap θh Mh
        + ENNReal.ofReal (goodPiece0JitFailProb ps) := by
  have _ := hD.prob
  have _ := f.txJitterLaw_prob m.sender; have _ := f.jitterLaw_prob m.sender j
  have _ := f.rxJitterLaw_prob j; have _ := f.txJitterLaw_prob j
  have _ := f.jitterLaw_prob j m.sender; have _ := f.rxJitterLaw_prob m.sender
  have _ := f.pktJitterLaw_prob j m.sender
  set L_rev := ((ps.K_prev : ℕ) : ℝ) * pl.tickHi + L
  have hLrev_nn : 0 ≤ L_rev := by
    have : 0 ≤ pl.tickHi := mul_nonneg (Real.exp_pos _).le htick.le
    dsimp only [L_rev]; positivity
  -- 1. `CaptureOrigin`
  let E_orig : Set Ω := {ω | ¬ CaptureOrigin m (world ω) p.devWin pl.e_orig b}
  have hP_orig : P E_orig ≤ bud_cap.originFail f m.sender E_cap θh Mh := by
    have hsub : E_orig ⊆ {ω | 2 * p.devWin + bud_cap.spill ≤ b
        ∧ ¬ CaptureOrigin m (world ω) p.devWin (deviceErr m f none p.devWin E_cap B_cap) b} := by
      intro ω hno; refine ⟨hb_calm, fun horig => hno ?_⟩
      obtain ⟨o, ho1, ho2⟩ := horig; exact ⟨o, ho1, ho2.trans he_fit⟩
    exact (measure_mono hsub).trans (streaming_captureOrigin_index_fail_le hD hW hκ hsub_h hst_h
      hh bud_cap (idx := fun _ => b) measurable_const (fun _ => rfl) hE_cap hB_cap)
  -- 2. Capture readiness (`b` and `rTrig 0..K-1`)
  let E_rdB : Set Ω := {ω | (D ω).captureAtM f ((b + 1) * m.devBlockSize none - 1) + pl.τ_can
    < readyAtM f b (D ω)}
  let E_rdT : Fin ps.K → Set Ω := fun i =>
    {ω | (D ω).captureAtM f ((rTrig pl b ps.kt i.1 (D ω) + 1) * m.devBlockSize none - 1) + pl.τ_can
      < readyAtM f (rTrig pl b ps.kt i.1 (D ω)) (D ω)}
  have hrt_nn : 0 ≤ readyAtTail m sp.θd sp.Md pl.τ_can :=
    readyAtTail_nonneg m sp.hsubD.θ_pos (by linarith [sp.hsubD.one_le_M])
  have hP_rd : P (E_rdB ∪ ⋃ i : Fin ps.K, E_rdT i)
      ≤ ENNReal.ofReal (((ps.K + 1 : ℕ) : ℝ) * readyAtTail m sp.θd sp.Md pl.τ_can) := by
    have h0 := measure_readyAtM_clockSplit_gt_le hD sp.hsubD (sOf := fun _ => b)
      measurable_const (fun _ => rfl) pl.τ_can
    have hT : ∀ i : Fin ps.K, P (E_rdT i) ≤ ENNReal.ofReal (readyAtTail m sp.θd sp.Md pl.τ_can) :=
      fun i => measure_readyAtM_clockSplit_gt_le hD sp.hsubD (measurable_rTrig pl b ps.kt i.1)
        (rTrig_keepDraw_clockSplit pl b ps.kt i.1) pl.τ_can
    refine (measure_union_le _ _).trans ((add_le_add h0 ((measure_iUnion_fintype_le P _).trans
      (Finset.sum_le_sum fun i _ => hT i))).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_add hrt_nn (mul_nonneg (Nat.cast_nonneg _) hrt_nn)]
    exact le_of_eq (congrArg ENNReal.ofReal (by push_cast; ring))
  -- 3. Forward redrawn jitters on `[tCap b, tCap b + L]`
  let E_txF : Set Ω := {ω | ∃ t ∈ Set.Icc (pl.tCap b (D ω)) (pl.tCap b (D ω) + L),
    ps.D_txF < (D ω).txJitter m.sender t}
  let E_ownF : Set Ω := {ω | ∃ t ∈ Set.Icc (pl.tCap b (D ω)) (pl.tCap b (D ω) + L),
    ps.D_ownF < (D ω).jitter m.sender j t}
  let E_rxj : Set Ω := {ω | ∃ t ∈ Set.Icc (pl.tCap b (D ω)) (pl.tCap b (D ω) + L),
    ps.D_rxj < (D ω).rxJitter j t}
  have hm_tcap : Measurable (pl.tCap b) := measurable_captureAtM f _
  have hcs_tcap : ∀ d, pl.tCap b (keepDraw (clockSplitParts H R) d) = pl.tCap b d :=
    pl.tCap_keepDraw_clockSplit b
  have hP_txF : P E_txF ≤ ENNReal.ofReal ((1 + f.txJitterRate m.sender * L) * sp.txF_exp.C
      * Real.exp (-sp.txF_exp.θ * ps.D_txF)) :=
    redrawn_cs_exp_le hD (ptC := .txJitterCount m.sender) (ptL := .txJitterLevel m.sender)
      (by simp [clockSplitParts]) (by simp [clockSplitParts]) (by intro h; cases h)
      (f.txJitterRate_nonneg m.sender) hL_nn sp.txF_exp
      ((measurable_pi_apply m.sender).comp measurable_draw_txJitterCount)
      ((measurable_pi_apply m.sender).comp measurable_draw_txJitterLevel)
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (episodeProcess_of_isEpisodePath (f.txJitterRate_nonneg m.sender)
        (hD.txJitterCount_law m.sender))
      (hD.txJitterLevel_law m.sender) hm_tcap hcs_tcap ps.hD_txF
  have hP_ownF : P E_ownF ≤ ENNReal.ofReal ((1 + f.jitterRate m.sender j * L) * sp.ownF_exp.C
      * Real.exp (-sp.ownF_exp.θ * ps.D_ownF)) :=
    redrawn_cs_exp_le hD (ptC := .jitterCount m.sender j) (ptL := .jitterLevel m.sender j)
      (by simp [clockSplitParts]) (by simp [clockSplitParts]) (by intro h; cases h)
      (f.jitterRate_pos m.sender j).le hL_nn sp.ownF_exp
      ((measurable_pi_apply j).comp
        ((measurable_pi_apply m.sender).comp measurable_draw_jitterCount))
      ((measurable_pi_apply j).comp
        ((measurable_pi_apply m.sender).comp measurable_draw_jitterLevel))
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (episodeProcess_of_isEpisodePath (f.jitterRate_pos m.sender j).le
        (hD.jitterCount_law m.sender j))
      (hD.jitterLevel_law m.sender j) hm_tcap hcs_tcap ps.hD_ownF
  have hP_rxj : P E_rxj ≤ ENNReal.ofReal ((1 + f.rxJitterRate j * L) * sp.rxj_exp.C
      * Real.exp (-sp.rxj_exp.θ * ps.D_rxj)) :=
    redrawn_cs_exp_le hD (ptC := .rxJitterCount j) (ptL := .rxJitterLevel j)
      (by simp [clockSplitParts]) (by simp [clockSplitParts]) (by intro h; cases h)
      (f.rxJitterRate_nonneg j) hL_nn sp.rxj_exp
      ((measurable_pi_apply j).comp measurable_draw_rxJitterCount)
      ((measurable_pi_apply j).comp measurable_draw_rxJitterLevel)
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (episodeProcess_of_isEpisodePath (f.rxJitterRate_nonneg j) (hD.rxJitterCount_law j))
      (hD.rxJitterLevel_law j) hm_tcap hcs_tcap ps.hD_rxj
  -- 4. Reverse `GoodRevStorm` on `[u_{-K_prev}, u_{-K_prev} + L_rev]`
  let uPre : Draw H R → Time := pl.gridTime b (-(ps.K_prev : ℤ))
  have hm_uPre : Measurable uPre := pl.measurable_gridTime b _
  have hcs_uPre : ∀ d, uPre (keepDraw (clockSplitParts H R) d) = uPre d :=
    pl.gridTime_keepDraw_clockSplit b _
  let E_txR : Set Ω := {ω | ∃ t ∈ Set.Icc (uPre (D ω)) (uPre (D ω) + L_rev),
    cp.D_tx_st < (D ω).txJitter j t}
  let E_ownR : Set Ω := {ω | ∃ t ∈ Set.Icc (uPre (D ω)) (uPre (D ω) + L_rev),
    cp.D_own_st < (D ω).jitter j m.sender t}
  let E_rx0 : Set Ω := {ω | ∃ t ∈ Set.Icc (uPre (D ω)) (uPre (D ω) + L_rev),
    cp.D_rx_st < (D ω).rxJitter m.sender t}
  have hP_txR : P E_txR ≤ ENNReal.ofReal ((1 + f.txJitterRate j * L_rev) * sp.txR_exp.C
      * Real.exp (-sp.txR_exp.θ * cp.D_tx_st)) :=
    redrawn_cs_exp_le hD (ptC := .txJitterCount j) (ptL := .txJitterLevel j)
      (by simp [clockSplitParts]) (by simp [clockSplitParts]) (by intro h; cases h)
      (f.txJitterRate_nonneg j) hLrev_nn sp.txR_exp
      ((measurable_pi_apply j).comp measurable_draw_txJitterCount)
      ((measurable_pi_apply j).comp measurable_draw_txJitterLevel)
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (episodeProcess_of_isEpisodePath (f.txJitterRate_nonneg j) (hD.txJitterCount_law j))
      (hD.txJitterLevel_law j) hm_uPre hcs_uPre cp.hD_tx_st
  have hP_ownR : P E_ownR ≤ ENNReal.ofReal ((1 + f.jitterRate j m.sender * L_rev) * sp.ownR_exp.C
      * Real.exp (-sp.ownR_exp.θ * cp.D_own_st)) :=
    redrawn_cs_exp_le hD (ptC := .jitterCount j m.sender) (ptL := .jitterLevel j m.sender)
      (by simp [clockSplitParts]) (by simp [clockSplitParts]) (by intro h; cases h)
      (f.jitterRate_pos j m.sender).le hLrev_nn sp.ownR_exp
      ((measurable_pi_apply m.sender).comp
        ((measurable_pi_apply j).comp measurable_draw_jitterCount))
      ((measurable_pi_apply m.sender).comp
        ((measurable_pi_apply j).comp measurable_draw_jitterLevel))
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (episodeProcess_of_isEpisodePath (f.jitterRate_pos j m.sender).le
        (hD.jitterCount_law j m.sender))
      (hD.jitterLevel_law j m.sender) hm_uPre hcs_uPre cp.hD_own_st
  have hP_rx0 : P E_rx0 ≤ ENNReal.ofReal ((1 + f.rxJitterRate m.sender * L_rev) * sp.rx0_exp.C
      * Real.exp (-sp.rx0_exp.θ * cp.D_rx_st)) :=
    redrawn_cs_exp_le hD (ptC := .rxJitterCount m.sender) (ptL := .rxJitterLevel m.sender)
      (by simp [clockSplitParts]) (by simp [clockSplitParts]) (by intro h; cases h)
      (f.rxJitterRate_nonneg m.sender) hLrev_nn sp.rx0_exp
      ((measurable_pi_apply m.sender).comp measurable_draw_rxJitterCount)
      ((measurable_pi_apply m.sender).comp measurable_draw_rxJitterLevel)
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      (episodeProcess_of_isEpisodePath (f.rxJitterRate_nonneg m.sender)
        (hD.rxJitterCount_law m.sender))
      (hD.rxJitterLevel_law m.sender) hm_uPre hcs_uPre cp.hD_rx_st
  -- 5. Checkpoint-specific reverse jitters (skipped if `D_*_cp ≥ cp.D_*_st`)
  let E_txC : Set Ω := if ps.D_txR_cp < cp.D_tx_st then
    ⋃ i : Fin ps.K, {ω | ∃ t ∈ Set.Icc (pl.gridTime b (ps.ks i) (D ω))
      (pl.gridTime b (ps.ks i) (D ω) + 0), ps.D_txR_cp < (D ω).txJitter j t} else ∅
  let E_ownC : Set Ω := if ps.D_ownR_cp < cp.D_own_st then
    ⋃ i : Fin ps.K, {ω | ∃ t ∈ Set.Icc (pl.gridTime b (ps.ks i) (D ω))
      (pl.gridTime b (ps.ks i) (D ω) + 0), ps.D_ownR_cp < (D ω).jitter j m.sender t} else ∅
  let E_rxC : Set Ω := if ps.D_rx0_cp < cp.D_rx_st then
    ⋃ i : Fin ps.K, {ω | ∃ t ∈ Set.Icc (pl.gridTime b (ps.ks i) (D ω))
      (pl.gridTime b (ps.ks i) (D ω) + ps.D_rev_p0), ps.D_rx0_cp < (D ω).rxJitter m.sender t}
    else ∅
  have hP_txC : P E_txC ≤ ENNReal.ofReal (if ps.D_txR_cp < cp.D_tx_st then
      (ps.K : ℝ) * sp.txR_exp.C * Real.exp (-sp.txR_exp.θ * ps.D_txR_cp) else 0) := by
    by_cases hlt : ps.D_txR_cp < cp.D_tx_st
    · simp only [E_txC, hlt, ↓reduceIte]
      refine (measure_iUnion_fintype_le P _).trans ((Finset.sum_le_sum fun i _ =>
        redrawn_cs_exp_le hD (ptC := .txJitterCount j) (ptL := .txJitterLevel j)
          (by simp [clockSplitParts]) (by simp [clockSplitParts]) (by intro h; cases h)
          (f.txJitterRate_nonneg j) le_rfl sp.txR_exp
          ((measurable_pi_apply j).comp measurable_draw_txJitterCount)
          ((measurable_pi_apply j).comp measurable_draw_txJitterLevel)
          (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
          (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
          (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
          (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
          (episodeProcess_of_isEpisodePath (f.txJitterRate_nonneg j) (hD.txJitterCount_law j))
          (hD.txJitterLevel_law j) (pl.measurable_gridTime b (ps.ks i))
          (pl.gridTime_keepDraw_clockSplit b (ps.ks i)) ps.hD_txR_cp).trans ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact le_of_eq (congrArg ENNReal.ofReal (by ring))
    · simp only [E_txC, hlt, ↓reduceIte, measure_empty, ENNReal.ofReal_zero, le_rfl]
  have hP_ownC : P E_ownC ≤ ENNReal.ofReal (if ps.D_ownR_cp < cp.D_own_st then
      (ps.K : ℝ) * sp.ownR_exp.C * Real.exp (-sp.ownR_exp.θ * ps.D_ownR_cp) else 0) := by
    by_cases hlt : ps.D_ownR_cp < cp.D_own_st
    · simp only [E_ownC, hlt, ↓reduceIte]
      refine (measure_iUnion_fintype_le P _).trans ((Finset.sum_le_sum fun i _ =>
        redrawn_cs_exp_le hD (ptC := .jitterCount j m.sender) (ptL := .jitterLevel j m.sender)
          (by simp [clockSplitParts]) (by simp [clockSplitParts]) (by intro h; cases h)
          (f.jitterRate_pos j m.sender).le le_rfl sp.ownR_exp
          ((measurable_pi_apply m.sender).comp
            ((measurable_pi_apply j).comp measurable_draw_jitterCount))
          ((measurable_pi_apply m.sender).comp
            ((measurable_pi_apply j).comp measurable_draw_jitterLevel))
          (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
          (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
          (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
          (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
          (episodeProcess_of_isEpisodePath (f.jitterRate_pos j m.sender).le
            (hD.jitterCount_law j m.sender))
          (hD.jitterLevel_law j m.sender) (pl.measurable_gridTime b (ps.ks i))
          (pl.gridTime_keepDraw_clockSplit b (ps.ks i)) ps.hD_ownR_cp).trans ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact le_of_eq (congrArg ENNReal.ofReal (by ring))
    · simp only [E_ownC, hlt, ↓reduceIte, measure_empty, ENNReal.ofReal_zero, le_rfl]
  have hP_rxC : P E_rxC ≤ ENNReal.ofReal (if ps.D_rx0_cp < cp.D_rx_st then
      (ps.K : ℝ) * (1 + f.rxJitterRate m.sender * ps.D_rev_p0)
        * sp.rx0_exp.C * Real.exp (-sp.rx0_exp.θ * ps.D_rx0_cp) else 0) := by
    by_cases hlt : ps.D_rx0_cp < cp.D_rx_st
    · simp only [E_rxC, hlt, ↓reduceIte]
      refine (measure_iUnion_fintype_le P _).trans ((Finset.sum_le_sum fun i _ =>
        redrawn_cs_exp_le hD (ptC := .rxJitterCount m.sender) (ptL := .rxJitterLevel m.sender)
          (by simp [clockSplitParts]) (by simp [clockSplitParts]) (by intro h; cases h)
          (f.rxJitterRate_nonneg m.sender) ps.hD_rev_p0 sp.rx0_exp
          ((measurable_pi_apply m.sender).comp measurable_draw_rxJitterCount)
          ((measurable_pi_apply m.sender).comp measurable_draw_rxJitterLevel)
          (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
          (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
          (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
          (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
          (episodeProcess_of_isEpisodePath (f.rxJitterRate_nonneg m.sender)
            (hD.rxJitterCount_law m.sender))
          (hD.rxJitterLevel_law m.sender) (pl.measurable_gridTime b (ps.ks i))
          (pl.gridTime_keepDraw_clockSplit b (ps.ks i)) ps.hD_rx0_cp).trans ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact le_of_eq (congrArg ENNReal.ofReal (by ring))
    · simp only [E_rxC, hlt, ↓reduceIte, measure_empty, ENNReal.ofReal_zero, le_rfl]
  -- 6. `GoodRevPkt` over `[-K_prev, K_L)`
  let E_pktR : Set Ω := ⋃ idx : Fin (ps.K_prev + pl.K_L),
    {ω | cp.D_pkt_st < (D ω).pktJitter j m.sender
      (fbNum pl la b (-(ps.K_prev : ℤ) + (idx.1 : ℤ)) (D ω))}
  have hP_pktR : P E_pktR ≤ ENNReal.ofReal (((ps.K_prev + pl.K_L : ℕ) : ℝ)
      * (2 * sp.pktR_exp.C * Real.exp (-sp.pktR_exp.θ * cp.D_pkt_st))) := by
    refine (measure_iUnion_fintype_le P _).trans ((Finset.sum_le_sum fun idx _ =>
      (measure_pktJitter_fbNum_gt_le hD pl la b (-(ps.K_prev : ℤ) + (idx.1 : ℤ))
        cp.D_pkt_st).trans ((mul_le_mul' le_rfl (sp.pktR_exp.bound cp.D_pkt_st cp.hD_pkt_st)).trans
          (by rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 from by norm_num,
                ← ENNReal.ofReal_mul zero_le_two]))).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))
  let E_anc : Set Ω := {ω | ¬ NoAncientRev pl la b 0 ps.K_prev (D ω)}
  have hP_anc : P E_anc ≤ ENNReal.ofReal (noAncientRevProb pl sp ps.K_prev) :=
    measure_not_noAncientRev_le hD pl sp htick la b 0 ps.K_prev ps.hK_prev_pos
      ps.hcms_lt ps.hccs_lt ps.hrtt_cs_anc ps.hrtt_jit_anc
  -- 8. Receiver `hp1` tail bounds
  have hEp_hp1 : EpisodeProcess sp.hp1.rate sp.hp1.law (fun ω => (D ω).hostPaused j) P := by
    rw [sp.hhp1_r, sp.hhp1_l]; exact episodeProcess_hostPaused hD j
  let E_hp1B : Set Ω := {ω | pl.D_hpj_b < backlogM ((D ω).hostPaused j)
    (pl.tCap b (D ω) + L - pl.D_hpj_b)}
  let E_hp1T : Set Ω := ⋃ i : Fin ps.K,
    {ω | ps.H_hpj < backlogM ((D ω).hostPaused j) (pl.gridTime b (ps.kt i - 1) (D ω))}
  have hP_hp1B : P E_hp1B ≤ ENNReal.ofReal (sp.hp1.longer (fun z => Real.exp (-z)) pl.D_hpj_b) :=
    measure_backlogM_gt_clockSplit_le hD sp.hhp1 (pt := .hostPaused j) (by simp [clockSplitParts])
      ((measurable_pi_apply j).comp measurable_draw_hostPaused) hEp_hp1
      (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
      ((hm_tcap.add_const L).sub_const _) (fun d => by simp [hcs_tcap]) pl.hD_hpj_b
  have hP_hp1T : P E_hp1T
      ≤ ENNReal.ofReal ((ps.K : ℝ) * sp.hp1.longer (fun z => Real.exp (-z)) ps.H_hpj) := by
    refine (measure_iUnion_fintype_le P _).trans ((Finset.sum_le_sum fun i _ =>
      measure_backlogM_gt_clockSplit_le hD sp.hhp1 (pt := .hostPaused j) (by simp [clockSplitParts])
        ((measurable_pi_apply j).comp measurable_draw_hostPaused) hEp_hp1
        (fun d => by classical simp [keepDraw, keepParts, Draw.ofParts, Draw.part])
        (pl.measurable_gridTime b (ps.kt i - 1))
        (pl.gridTime_keepDraw_clockSplit b (ps.kt i - 1)) ps.hH_hpj).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  -- Covering lemma (a.e. regular): `¬ GoodPiece0Jit` is covered by the union of all 14 events.
  have hcov : {ω | ¬ GoodPiece0Jit ps (world ω) la b (D ω)}
      ≤ᵐ[P] E_orig ∪ ((((((((((((((E_rdB ∪ ⋃ i : Fin ps.K, E_rdT i) ∪ E_txF) ∪ E_ownF) ∪ E_rxj)
        ∪ E_txR) ∪ E_ownR) ∪ E_rx0) ∪ E_txC) ∪ E_ownC) ∪ E_rxC) ∪ E_pktR) ∪ E_anc)
        ∪ E_hp1B) ∪ E_hp1T) := by
    filter_upwards [hD.ae_regular] with ω hd hnot
    by_contra hno
    simp only [Set.mem_union, not_or] at hno
    obtain ⟨h1, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h2, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩,
      h15⟩⟩ := hno
    apply hnot
    have h2' : readyAtM f b (D ω)
          ≤ (D ω).captureAtM f ((b + 1) * m.devBlockSize none - 1) + pl.τ_can
        ∧ ∀ i : Fin ps.K, readyAtM f (rTrig pl b ps.kt i.1 (D ω)) (D ω)
          ≤ (D ω).captureAtM f ((rTrig pl b ps.kt i.1 (D ω) + 1) * m.devBlockSize none - 1)
            + pl.τ_can := by
      simp only [Set.mem_iUnion, not_exists, E_rdB, E_rdT, Set.mem_ofPred_eq, not_lt] at h2
      exact h2
    have hLrev_cov : pl.tCap b (D ω) + L ≤ uPre (D ω) + L_rev := by
      have hu0_ge : pl.tCap b (D ω) ≤ pl.gridTime b 0 (D ω) := by
        have hgt := (sTrig_gt_b_of_ge_neg_one pl htick hd (b := b) (by omega : (-1 : ℤ) ≤ 0)).1
        have hsm : StrictMono ((D ω).reading f j) := fun a c hac => by
          have := (WifiArqPlan.hostClock_diff_bounds (f := f) hd j hac.le).1
          linarith [mul_pos (Real.exp_pos (-m.clockTolerance)) (sub_pos.2 hac)]
        have hu_gt : (D ω).captureAt f ((b + 2) * m.devBlockSize none) + pl.D_trig
            < pl.gridTime b 0 (D ω) := by
          unfold WifiArqPlan.gridTime; rw [Draw.timeOfM_eq hd]
          refine hsm.lt_iff_lt.1 ?_; rw [hd.reading_timeOf]; unfold WifiArqPlan.z0
          rw [Draw.captureAtM_eq hd, Draw.readingAtM_eq hd]
          set q := (D ω).reading f j
            ((D ω).captureAt f ((b + 2) * m.devBlockSize none) + pl.D_trig) / p.tick
          have hq1 := Int.lt_floor_add_one q
          have hq2 : (⌊q⌋ : ℝ) + 1 ≤ ((⌊q⌋ + 2 + 0 : ℤ) : ℝ) := by push_cast; linarith
          exact (div_lt_iff₀ htick).1 (lt_of_lt_of_le hq1 hq2)
        have hcap_le : pl.tCap b (D ω) ≤ (D ω).captureAt f ((b + 2) * m.devBlockSize none) := by
          unfold WifiArqPlan.tCap; rw [Draw.captureAtM_eq hd]
          have hsm_d : StrictMono ((D ω).deviceReading f none) :=
            clockAdvance_strictMono (hd.device_continuous none)
          refine hsm_d.le_iff_le.1 ?_
          rw [deviceReading_captureAt hd, deviceReading_captureAt hd]
          have : ((b * m.devBlockSize none : ℕ) : ℝ) / m.rate
              ≤ (((b + 2) * m.devBlockSize none : ℕ) : ℝ) / m.rate :=
            div_le_div_of_nonneg_right (Nat.cast_le.2 (Nat.mul_le_mul_right _ (by omega)))
              m.rate_pos.le
          linarith
        linarith [pl.hD_trig]
      have hstep := (pl.gridTime_diff_bounds htick hd b (k₁ := -(ps.K_prev : ℤ)) (k₂ := 0)
        (by omega)).2
      have hcast : ((0 - -(ps.K_prev : ℤ) : ℤ) : ℝ) = ((ps.K_prev : ℕ) : ℝ) := by push_cast; ring
      rw [hcast] at hstep
      dsimp only [uPre, L_rev]; linarith
    have hstorm : GoodRevStorm cp (uPre (D ω)) (pl.tCap b (D ω) + L) (D ω) := by
      simp only [E_txR, E_ownR, E_rx0, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at h6 h7 h8
      exact ⟨fun t ht1 ht2 => h6 t ⟨ht1, ht2.trans hLrev_cov⟩,
        fun t ht1 ht2 => h7 t ⟨ht1, ht2.trans hLrev_cov⟩,
        fun t ht1 ht2 => h8 t ⟨ht1, ht2.trans hLrev_cov⟩⟩
    have hcp_jit : ∀ i : Fin ps.K,
        (D ω).txJitter j (pl.gridTime b (ps.ks i) (D ω)) ≤ ps.D_txR_cp
        ∧ (D ω).jitter j m.sender (pl.gridTime b (ps.ks i) (D ω)) ≤ ps.D_ownR_cp
        ∧ ∀ t, pl.gridTime b (ps.ks i) (D ω) ≤ t →
            t ≤ pl.gridTime b (ps.ks i) (D ω) + ps.D_rev_p0 →
            (D ω).rxJitter m.sender t ≤ ps.D_rx0_cp := fun i => by
      have hu_ge : uPre (D ω) ≤ pl.gridTime b (ps.ks i) (D ω) := by
        have hle_k : -(ps.K_prev : ℤ) ≤ ps.ks i := by
          have ha := ps.hkt0 ps.hK_pos
          have hb := ps.hkt_str.monotone (show (⟨0, ps.hK_pos⟩ : Fin ps.K) ≤ i from
            Fin.le_def.2 (Nat.zero_le i.1))
          have hc := ps.hkt_le_ks i
          omega
        have h1' := (pl.gridTime_diff_bounds htick hd b hle_k).1
        have hnn : 0 ≤ ((ps.ks i - -(ps.K_prev : ℤ) : ℤ) : ℝ) * pl.tickLo :=
          mul_nonneg (by exact_mod_cast sub_nonneg.2 hle_k)
            (mul_nonneg (Real.exp_pos _).le htick.le)
        dsimp only [uPre]; linarith
      have hu_hi : pl.gridTime b (ps.ks i) (D ω) + ps.D_rev_p0 ≤ pl.tCap b (D ω) + L := by
        have hsm : StrictMono ((D ω).reading f j) := fun a c hac => by
          have := (WifiArqPlan.hostClock_diff_bounds (f := f) hd j hac.le).1
          linarith [mul_pos (Real.exp_pos (-m.clockTolerance)) (sub_pos.2 hac)]
        have hu_m2_le : pl.gridTime b (-2) (D ω)
            ≤ (D ω).captureAt f ((b + 2) * m.devBlockSize none) + pl.D_trig := by
          unfold WifiArqPlan.gridTime; rw [Draw.timeOfM_eq hd]
          refine hsm.le_iff_le.1 ?_; rw [hd.reading_timeOf]; unfold WifiArqPlan.z0
          rw [Draw.captureAtM_eq hd, Draw.readingAtM_eq hd]
          set q := (D ω).reading f j
            ((D ω).captureAt f ((b + 2) * m.devBlockSize none) + pl.D_trig) / p.tick
          have hq := Int.floor_le q
          have h1' : (((⌊q⌋ + 2 + (-2 : ℤ) : ℤ) : ℝ)) = (⌊q⌋ : ℝ) := by push_cast; ring
          rw [h1']; exact (le_div_iff₀ htick).1 hq
        have hle2 : (-2 : ℤ) ≤ ps.ks i := by
          have ha := ps.hkt0 ps.hK_pos
          have hb := ps.hkt_str.monotone (show (⟨0, ps.hK_pos⟩ : Fin ps.K) ≤ i from
            Fin.le_def.2 (Nat.zero_le i.1))
          have hc := ps.hkt_le_ks i; omega
        have hdiff := (pl.gridTime_diff_bounds htick hd b hle2).2
        have hcast2 : ((ps.ks i - (-2 : ℤ) : ℤ) : ℝ) = ((ps.ks i + 2 : ℤ) : ℝ) := by
          push_cast; ring
        rw [hcast2] at hdiff
        have hcap3 : (D ω).captureAt f ((b + 2) * m.devBlockSize none) - pl.tCap b (D ω)
            ≤ Real.exp m.clockTolerance * (((3 : ℕ) * m.devBlockSize none : ℕ) / m.rate) := by
          unfold WifiArqPlan.tCap; rw [Draw.captureAtM_eq hd]
          have hdev := (hd.deviceTime_sub_bounds none ((D ω).timeOf f m.sender f.captureStart)
            (div_le_div_of_nonneg_right (Nat.cast_le.2
              (Nat.mul_le_mul_right (m.devBlockSize none) (by omega : b ≤ b + 2)))
              m.rate_pos.le)).2
          have hgap : (((b + 2) * m.devBlockSize none : ℕ) : ℝ) / m.rate
              - ((b * m.devBlockSize none : ℕ) : ℝ) / m.rate
              ≤ (((3 : ℕ) * m.devBlockSize none : ℕ) : ℝ) / m.rate := by
            rw [← sub_div]
            refine div_le_div_of_nonneg_right ?_ m.rate_pos.le
            push_cast; nlinarith [m.devBlockSize_pos none]
          have hsc := mul_le_mul_of_nonneg_left hgap (Real.exp_pos m.clockTolerance).le
          unfold Draw.captureAt at hdev ⊢; linarith
        have hfit := ps.hks_last_fit i
        linarith [(f.roundTrip_pos m.sender j).le, pl.hD_red_b, pl.hD_hpj_b]
      refine ⟨?_, ?_, fun t ht1 ht2 => ?_⟩
      · by_cases hlt : ps.D_txR_cp < cp.D_tx_st
        · simp only [E_txC, hlt, ↓reduceIte, Set.mem_iUnion, not_exists, Set.mem_ofPred_eq,
            not_and, not_lt] at h9
          exact h9 i (pl.gridTime b (ps.ks i) (D ω)) ⟨le_rfl, by linarith⟩
        · exact (hstorm.1 _ hu_ge (by linarith [ps.hD_rev_p0])).trans (not_lt.1 hlt)
      · by_cases hlt : ps.D_ownR_cp < cp.D_own_st
        · simp only [E_ownC, hlt, ↓reduceIte, Set.mem_iUnion, not_exists, Set.mem_ofPred_eq,
            not_and, not_lt] at h10
          exact h10 i (pl.gridTime b (ps.ks i) (D ω)) ⟨le_rfl, by linarith⟩
        · exact (hstorm.2.1 _ hu_ge (by linarith [ps.hD_rev_p0])).trans (not_lt.1 hlt)
      · by_cases hlt : ps.D_rx0_cp < cp.D_rx_st
        · simp only [E_rxC, hlt, ↓reduceIte, Set.mem_iUnion, not_exists, Set.mem_ofPred_eq,
            not_and, not_lt] at h11
          exact h11 i t ⟨ht1, ht2⟩
        · exact (hstorm.2.2 t (hu_ge.trans ht1) (ht2.trans hu_hi)).trans (not_lt.1 hlt)
    have hpktR : GoodRevPkt cp la b (-(ps.K_prev : ℤ)) (pl.K_L : ℤ) (D ω) := by
      intro k hk1 hk2
      simp only [E_pktR, Set.mem_iUnion, not_exists, Set.mem_ofPred_eq, not_lt] at h12
      have hidx : (k + (ps.K_prev : ℤ)).toNat < ps.K_prev + pl.K_L := by omega
      have hkeq : -(ps.K_prev : ℤ) + ((k + (ps.K_prev : ℤ)).toNat : ℤ) = k := by omega
      have h12' := h12 ⟨(k + (ps.K_prev : ℤ)).toNat, hidx⟩
      rw [hkeq] at h12'; exact h12'
    simp only [E_orig, E_txF, E_ownF, E_rxj, E_anc, E_hp1B, E_hp1T, Set.mem_iUnion,
      Set.mem_ofPred_eq, not_exists, not_and, not_not, not_lt] at h1 h3 h4 h5 h13 h14 h15
    exact show GoodPiece0Jit ps (world ω) la b (D ω) from
      ⟨h1, h2'.1, h2'.2, fun t ht1 ht2 => ⟨h3 t ⟨ht1, ht2⟩, h4 t ⟨ht1, ht2⟩, h5 t ⟨ht1, ht2⟩⟩,
        hstorm, hcp_jit, hpktR, h13, h14, h15⟩
  -- Combine all 14 bounds via `measure_union_le`.
  have hU : P {ω | ¬ GoodPiece0Jit ps (world ω) la b (D ω)}
      ≤ P E_orig + (P (E_rdB ∪ ⋃ i : Fin ps.K, E_rdT i) + P E_txF + P E_ownF + P E_rxj
        + P E_txR + P E_ownR + P E_rx0 + P E_txC + P E_ownC + P E_rxC + P E_pktR + P E_anc
        + P E_hp1B + P E_hp1T) := by
    refine (measure_mono_ae hcov).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
    exact (measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add
          ((measure_union_le _ _).trans (add_le_add
            ((measure_union_le _ _).trans (add_le_add
              ((measure_union_le _ _).trans (add_le_add
                ((measure_union_le _ _).trans (add_le_add
                  ((measure_union_le _ _).trans (add_le_add
                    ((measure_union_le _ _).trans (add_le_add
                      ((measure_union_le _ _).trans (add_le_add
                        ((measure_union_le _ _).trans (add_le_add
                          ((measure_union_le _ _).trans (add_le_add
                            (measure_union_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)) le_rfl))
                  le_rfl)) le_rfl)) le_rfl)) le_rfl)) le_rfl)) le_rfl)) le_rfl)
  refine hU.trans (add_le_add hP_orig ?_)
  refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      hP_rd hP_txF) hP_ownF) hP_rxj) hP_txR) hP_ownR) hP_rx0) hP_txC) hP_ownC) hP_rxC)
      hP_pktR) hP_anc) hP_hp1B) hP_hp1T).trans ?_
  have hn1 : 0 ≤ ((ps.K + 1 : ℕ) : ℝ) * readyAtTail m sp.θd sp.Md pl.τ_can :=
    mul_nonneg (Nat.cast_nonneg _) hrt_nn
  have hn2 : 0 ≤ (1 + f.txJitterRate m.sender * L) * sp.txF_exp.C
      * Real.exp (-sp.txF_exp.θ * ps.D_txF) := by
    have := f.txJitterRate_nonneg m.sender; have := sp.txF_exp.hC; positivity
  have hn3 : 0 ≤ (1 + f.jitterRate m.sender j * L) * sp.ownF_exp.C
      * Real.exp (-sp.ownF_exp.θ * ps.D_ownF) := by
    have := (f.jitterRate_pos m.sender j).le; have := sp.ownF_exp.hC; positivity
  have hn4 : 0 ≤ (1 + f.rxJitterRate j * L) * sp.rxj_exp.C
      * Real.exp (-sp.rxj_exp.θ * ps.D_rxj) := by
    have := f.rxJitterRate_nonneg j; have := sp.rxj_exp.hC; positivity
  have hn5 : 0 ≤ (1 + f.txJitterRate j * L_rev) * sp.txR_exp.C
      * Real.exp (-sp.txR_exp.θ * cp.D_tx_st) := by
    have := f.txJitterRate_nonneg j; have := sp.txR_exp.hC; positivity
  have hn6 : 0 ≤ (1 + f.jitterRate j m.sender * L_rev) * sp.ownR_exp.C
      * Real.exp (-sp.ownR_exp.θ * cp.D_own_st) := by
    have := (f.jitterRate_pos j m.sender).le; have := sp.ownR_exp.hC; positivity
  have hn7 : 0 ≤ (1 + f.rxJitterRate m.sender * L_rev) * sp.rx0_exp.C
      * Real.exp (-sp.rx0_exp.θ * cp.D_rx_st) := by
    have := f.rxJitterRate_nonneg m.sender; have := sp.rx0_exp.hC; positivity
  have hn8 : 0 ≤ if ps.D_txR_cp < cp.D_tx_st then
      (ps.K : ℝ) * sp.txR_exp.C * Real.exp (-sp.txR_exp.θ * ps.D_txR_cp) else 0 := by
    split_ifs; · have := sp.txR_exp.hC; positivity
    · exact le_rfl
  have hn9 : 0 ≤ if ps.D_ownR_cp < cp.D_own_st then
      (ps.K : ℝ) * sp.ownR_exp.C * Real.exp (-sp.ownR_exp.θ * ps.D_ownR_cp) else 0 := by
    split_ifs; · have := sp.ownR_exp.hC; positivity
    · exact le_rfl
  have hn10 : 0 ≤ if ps.D_rx0_cp < cp.D_rx_st then
      (ps.K : ℝ) * (1 + f.rxJitterRate m.sender * ps.D_rev_p0)
        * sp.rx0_exp.C * Real.exp (-sp.rx0_exp.θ * ps.D_rx0_cp) else 0 := by
    split_ifs
    · have := f.rxJitterRate_nonneg m.sender; have := sp.rx0_exp.hC; have := ps.hD_rev_p0
      positivity
    · exact le_rfl
  have hn11 : 0 ≤ ((ps.K_prev + pl.K_L : ℕ) : ℝ)
      * (2 * sp.pktR_exp.C * Real.exp (-sp.pktR_exp.θ * cp.D_pkt_st)) := by
    have := sp.pktR_exp.hC; positivity
  have hn12 : 0 ≤ noAncientRevProb pl sp ps.K_prev := by
    unfold noAncientRevProb; dsimp only
    have hδ : 0 < pl.tickLo := mul_pos (Real.exp_pos _) htick
    set D₀ := ((ps.K_prev + 1 : ℕ) : ℝ) * pl.tickLo - t34 m p
    have hD₀ : 0 < D₀ := ps.hK_prev_pos
    have ha1 := epLongerGeomSum_nonneg sp.hhp1 (s_lin := 1 / 20) (shift := 0) (D₀ := D₀)
      (by norm_num) hδ
    have ha2 := epLongerGeomSum_nonneg sp.hlpR (s_lin := 1 / 5) (shift := 0) (D₀ := D₀)
      (by norm_num) hδ
    have ha3 : 0 ≤ if 0 < f.stormCoupling j m.sender then
        epLongerGeomSum sp.ms1 (1 / (5 * f.stormCoupling j m.sender) - 1 / 20) 0 D₀ pl.tickLo
      else 0 := by
      split_ifs with hc
      · exact epLongerGeomSum_nonneg sp.hms1 (by
          rw [sub_pos, one_div_lt_one_div (by norm_num : (0 : ℝ) < 20) (by linarith)]
          linarith [ps.hcms_lt]) hδ
      · exact le_rfl
    have ha4 : 0 ≤ if 0 < f.channelCoupling j m.sender then
        epLongerGeomSum sp.cs (1 / (5 * f.channelCoupling j m.sender) - 1 / 20)
          (f.roundTrip j m.sender) D₀ pl.tickLo
      else 0 := by
      split_ifs with hc
      · exact epLongerGeomSum_nonneg sp.hcs (by
          rw [sub_pos, one_div_lt_one_div (by norm_num : (0 : ℝ) < 20) (by linarith)]
          linarith [ps.hccs_lt]) hδ
      · exact le_rfl
    have ha5 := redrawnGeomSum_nonneg (f.txJitterRate_nonneg j) (w_lin := 1 / 20) (by norm_num)
      sp.txR_exp.hC sp.txR_exp.hθ (s_lin := 1 / 20) (by norm_num)
      (shift := f.roundTrip j m.sender / 3) hD₀.le hδ
    have hJ : 0 < 1 + f.stormJitterFactor j m.sender + f.channelJitterFactor j m.sender := by
      linarith [f.stormJitterFactor_nonneg j m.sender, f.channelJitterFactor_nonneg j m.sender]
    have ha6 := redrawnGeomSum_nonneg (f.jitterRate_pos j m.sender).le (w_lin := 13 / 20)
      (by norm_num) sp.ownR_exp.hC sp.ownR_exp.hθ
      (s_lin := 1 / (20 * (1 + f.stormJitterFactor j m.sender + f.channelJitterFactor j m.sender)))
      (by positivity)
      (shift := f.roundTrip j m.sender
        / (3 * (1 + f.stormJitterFactor j m.sender + f.channelJitterFactor j m.sender))) hD₀.le hδ
    have ha7 : 0 ≤ 2 * sp.pktR_exp.C * Real.exp (sp.pktR_exp.θ * f.roundTrip j m.sender / 3)
        * Real.exp (-(sp.pktR_exp.θ / 20) * D₀)
        / (1 - Real.exp (-(sp.pktR_exp.θ / 20) * pl.tickLo)) := by
      have hq : 0 < 1 - Real.exp (-(sp.pktR_exp.θ / 20) * pl.tickLo) :=
        sub_pos.2 (Real.exp_lt_one_iff.2 (by
          have : 0 < sp.pktR_exp.θ / 20 * pl.tickLo :=
            mul_pos (div_pos sp.pktR_exp.hθ (by norm_num)) hδ
          linarith))
      have := sp.pktR_exp.hC; positivity
    have ha8 := redrawnGeomSum_nonneg (f.rxJitterRate_nonneg m.sender) (w_lin := 4 / 5)
      (by norm_num) sp.rx0_exp.hC sp.rx0_exp.hθ (s_lin := 1 / 10) (by norm_num) (shift := 0)
      hD₀.le hδ
    have ha9 := epLongerGeomSum_nonneg sp.hhp0 (s_lin := 1 / 10) (shift := 0) (D₀ := D₀)
      (by norm_num) hδ
    linarith
  have hn13 := twoPhase_longer_nonneg sp.hhp1 pl.D_hpj_b
  have hn14 : 0 ≤ (ps.K : ℝ) * sp.hp1.longer (fun z => Real.exp (-z)) ps.H_hpj :=
    mul_nonneg (Nat.cast_nonneg _) (twoPhase_longer_nonneg sp.hhp1 ps.H_hpj)
  unfold goodPiece0JitFailProb; dsimp only
  rw [← ENNReal.ofReal_add hn1 hn2, ← ENNReal.ofReal_add (by linarith) hn3,
    ← ENNReal.ofReal_add (by linarith) hn4, ← ENNReal.ofReal_add (by linarith) hn5,
    ← ENNReal.ofReal_add (by linarith) hn6, ← ENNReal.ofReal_add (by linarith) hn7,
    ← ENNReal.ofReal_add (by linarith) hn8, ← ENNReal.ofReal_add (by linarith) hn9,
    ← ENNReal.ofReal_add (by linarith) hn10, ← ENNReal.ofReal_add (by linarith) hn11,
    ← ENNReal.ofReal_add (by linarith) hn12, ← ENNReal.ofReal_add (by linarith) hn13,
    ← ENNReal.ofReal_add (by linarith) hn14]

end Piece0SpecAndGood

end Unisono.Solutions.Adaptive
