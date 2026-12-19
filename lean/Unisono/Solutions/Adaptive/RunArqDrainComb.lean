/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunArqDrainMarkov

/-!
# Combined Reverse-Jitter Tail Bounds and Weighted Finite-Bin Coupling

Self-contained building blocks combining `ChosenMessages`, `MaskInvariant` slice coupling, and
single-tick exponential tail bounds for the reverse-link `max(diff, pos - Δ_gap)` jitter process:

1. **`measure_maskInv_slices_add_real_gt_le`**: slice-only summation-by-parts coupling of a
   `MaskInvariant` exponential-tail variable `X₀ ∘ D` with a real variable `Y` whose conditional
   tail bound is only assumed on the `X₀`-slices `{d | a < X₀ d ∧ X₀ d ≤ b}` (so the slices are
   independent of independent `MaskInvariant` bins).
2. **`lintegral_set_exp_weighted_bins_of_maskInv_le`**: finite-bin `MaskInvariant` coupling with
   variable-set `ChosenMessages` carrying arbitrary per-item nonnegative weights `wt : κ → ℝ`.
3. **Single-tick combined exponential tails**: `expDiff_tail_le_half_exp`,
   `expMeasure_lintegral_exp_pos`, `lintegral_exp_diff_eq`, `lintegral_exp_finSup_le`,
   `diff3_sup_single_tail_le`, `pos3_sup_single_tail_le`, `comb3_sup_single_tail_le`,
   `comb3_sup_chernoff_single_tail_le`, `comb2_sup_single_tail_le`, `comb2_single_tail_le`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-! ## Section 1 — Slice-Only `MaskInvariant` Coupling & Weighted Finite-Bin `ChosenMessages` -/

section SliceAndWeightedBins

variable {H : Type} {R : ℕ}

/-- **Slice-only summation-by-parts coupling (`measure_maskInv_slices_add_real_gt_le`):**
same bound as `measure_maskInv_add_real_gt_le`, requiring `hY_slice` only on the level slices
`{d | a < X₀ d ∧ X₀ d ≤ b}` of `X₀` rather than all `MaskInvariant` sets. -/
theorem measure_maskInv_slices_add_real_gt_le [Finite H] [DecidableEq H] {m : Told H R}
    {f : Member m} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Ω → Draw H R} (hD : Prior m f P D)
    {X₀ : Draw H R → ℝ} (hmX₀ : Measurable X₀)
    {Y : Ω → ℝ} {C_X s θ M_Y h T : ℝ} (hCX : 0 ≤ C_X) (hs : 0 < s) (hsθ : s < θ)
    (hMY : 0 ≤ M_Y) (hh : 0 < h)
    (hX_tail : ∀ x : ℝ, P {ω | x < X₀ (D ω)} ≤ ENNReal.ofReal (C_X * Real.exp (-s * x)))
    (hY_slice : ∀ a b : ℝ, ∀ y : ℝ, 0 ≤ y →
      P (D ⁻¹' {d | a < X₀ d ∧ X₀ d ≤ b} ∩ {ω | y < Y ω})
        ≤ P (D ⁻¹' {d | a < X₀ d ∧ X₀ d ≤ b}) * ENNReal.ofReal (M_Y * Real.exp (-θ * y))) :
    P {ω | T < X₀ (D ω) + Y ω}
      ≤ ENNReal.ofReal (C_X * Real.exp (-s * T)
          * (1 + M_Y * Real.exp (s * h) * (1 - Real.exp (-θ * h))
              / (1 - Real.exp (-(θ - s) * h)))) := by
  have hθ0 : 0 < θ := hs.trans hsθ
  let X : Ω → ℝ := fun ω => X₀ (D ω)
  let A : ℕ → Set Ω := fun c => {ω | T - (c : ℝ) * h < X ω}
  let F_slice : ℕ → Set (Draw H R) := fun c =>
    {d | T - ((c + 1 : ℕ) : ℝ) * h < X₀ d ∧ X₀ d ≤ T - (c : ℝ) * h}
  let Dc : ℕ → Set Ω := fun c => D ⁻¹' F_slice c
  have hA_nm : ∀ c, NullMeasurableSet (A c) P := fun c =>
    hD.aemeasurable.nullMeasurable (measurableSet_lt measurable_const hmX₀)
  have hA_mono : ∀ c, A c ⊆ A (c + 1) := fun c ω hω => by
    simp only [A, Set.mem_ofPred_eq] at hω ⊢; push_cast; linarith
  have hD_eq : ∀ c, Dc c = A (c + 1) \ A c := fun c => by
    ext ω; simp only [Dc, F_slice, A, Set.mem_preimage, Set.mem_sdiff, Set.mem_ofPred_eq, not_lt, X]
  have hPD : ∀ c, P (Dc c) + P (A c) = P (A (c + 1)) := fun c => by
    rw [hD_eq c, measure_sdiff (hA_mono c) (hA_nm c) (measure_ne_top P _),
      tsub_add_cancel_of_le (measure_mono (hA_mono c))]
  have hcov : {ω | T < X ω + Y ω} ⊆ A 0 ∪ ⋃ c : ℕ, Dc c ∩ {ω | (c : ℝ) * h < Y ω} := by
    intro ω hω
    by_cases h0 : T < X ω
    · left; simpa [A] using h0
    · right; push Not at h0
      set c : ℕ := Nat.floor ((T - X ω) / h)
      have hnn : 0 ≤ (T - X ω) / h := div_nonneg (by linarith) hh.le
      have hlo := (le_div_iff₀ hh).1 (Nat.floor_le hnn)
      have hhi := (div_lt_iff₀ hh).1 (Nat.lt_floor_add_one ((T - X ω) / h))
      refine Set.mem_iUnion.2 ⟨c, ⟨?_, ?_⟩, ?_⟩
      · push_cast; linarith
      · linarith
      · simp only [Set.mem_ofPred_eq] at hω ⊢; linarith
  have hterm : ∀ c : ℕ, P (Dc c ∩ {ω | (c : ℝ) * h < Y ω})
      ≤ ENNReal.ofReal (Real.exp (-θ * h * (c : ℝ))) * P (Dc c) * ENNReal.ofReal M_Y := by
    intro c
    have h1 := hY_slice (T - ((c + 1 : ℕ) : ℝ) * h) (T - (c : ℝ) * h) ((c : ℝ) * h)
      (mul_nonneg (Nat.cast_nonneg c) hh.le)
    refine h1.trans_eq ?_
    rw [ENNReal.ofReal_mul hMY, show -θ * ((c : ℝ) * h) = -θ * h * (c : ℝ) by ring]
    change P (Dc c) * (ENNReal.ofReal M_Y * ENNReal.ofReal (Real.exp (-θ * h * (c : ℝ)))) = _
    rw [mul_comm (ENNReal.ofReal M_Y), ← mul_assoc, mul_comm (P (Dc c))]
  set θh : ℝ := θ * h
  set sh : ℝ := s * h
  have hθh : 0 < θh := mul_pos hθ0 hh
  have hgap : 0 < θh - sh := by dsimp only [θh, sh]; nlinarith
  set r : ℝ := Real.exp (-(θh - sh))
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h1mr : 0 < 1 - r := sub_pos.2 hr1
  have h1mθ_nn : 0 ≤ 1 - Real.exp (-θh) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
  have hsbp : ∀ N : ℕ,
      (∑ c ∈ Finset.range N, ENNReal.ofReal (Real.exp (-θh * (c : ℝ))) * P (Dc c)) + P (A 0)
        ≤ ENNReal.ofReal (Real.exp (-θh * (N : ℝ))) * P (A N)
          + ∑ c ∈ Finset.range N,
              ENNReal.ofReal (Real.exp (-θh * (c : ℝ)) - Real.exp (-θh * ((c + 1 : ℕ) : ℝ)))
                * P (A (c + 1)) := by
    intro N; induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hle : Real.exp (-θh * ((n + 1 : ℕ) : ℝ)) ≤ Real.exp (-θh * (n : ℝ)) :=
        Real.exp_le_exp.2 (by push_cast; nlinarith)
      have hstep : ENNReal.ofReal (Real.exp (-θh * (n : ℝ)))
          = ENNReal.ofReal (Real.exp (-θh * ((n + 1 : ℕ) : ℝ)))
            + ENNReal.ofReal (Real.exp (-θh * (n : ℝ)) - Real.exp (-θh * ((n + 1 : ℕ) : ℝ))) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (sub_nonneg.2 hle), add_sub_cancel]
      have hsplit : ENNReal.ofReal (Real.exp (-θh * (n : ℝ))) * P (Dc n)
            + ENNReal.ofReal (Real.exp (-θh * (n : ℝ))) * P (A n)
          = ENNReal.ofReal (Real.exp (-θh * (n : ℝ))) * P (A (n + 1)) := by
        rw [← mul_add, hPD n]
      calc (∑ c ∈ Finset.range n, ENNReal.ofReal (Real.exp (-θh * (c : ℝ))) * P (Dc c))
              + ENNReal.ofReal (Real.exp (-θh * (n : ℝ))) * P (Dc n) + P (A 0)
          = ((∑ c ∈ Finset.range n, ENNReal.ofReal (Real.exp (-θh * (c : ℝ))) * P (Dc c))
                + P (A 0))
              + ENNReal.ofReal (Real.exp (-θh * (n : ℝ))) * P (Dc n) := by ring
        _ ≤ (ENNReal.ofReal (Real.exp (-θh * (n : ℝ))) * P (A n)
                + ∑ c ∈ Finset.range n,
                    ENNReal.ofReal (Real.exp (-θh * (c : ℝ)) - Real.exp (-θh * ((c + 1 : ℕ) : ℝ)))
                      * P (A (c + 1)))
              + ENNReal.ofReal (Real.exp (-θh * (n : ℝ))) * P (Dc n) := add_le_add ih le_rfl
        _ = ENNReal.ofReal (Real.exp (-θh * (n : ℝ))) * P (A (n + 1))
              + ∑ c ∈ Finset.range n,
                  ENNReal.ofReal (Real.exp (-θh * (c : ℝ)) - Real.exp (-θh * ((c + 1 : ℕ) : ℝ)))
                    * P (A (c + 1)) := by rw [← hsplit]; ring
        _ = ENNReal.ofReal (Real.exp (-θh * ((n + 1 : ℕ) : ℝ))) * P (A (n + 1))
              + (∑ c ∈ Finset.range n,
                  ENNReal.ofReal (Real.exp (-θh * (c : ℝ)) - Real.exp (-θh * ((c + 1 : ℕ) : ℝ)))
                    * P (A (c + 1))
                + ENNReal.ofReal (Real.exp (-θh * (n : ℝ)) - Real.exp (-θh * ((n + 1 : ℕ) : ℝ)))
                    * P (A (n + 1))) := by rw [hstep]; ring
  have hPA : ∀ c : ℕ, P (A c)
      ≤ ENNReal.ofReal (C_X * Real.exp (-s * T) * Real.exp (sh * (c : ℝ))) := fun c => by
    refine (hX_tail (T - (c : ℝ) * h)).trans_eq ?_
    congr 1; rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp only [sh]; ring
  have hpart : ∀ N : ℕ,
      ∑ c ∈ Finset.range N, ENNReal.ofReal (Real.exp (-θh * (c : ℝ))) * P (Dc c)
        ≤ ENNReal.ofReal (C_X * Real.exp (-s * T)
            * (Real.exp sh * (1 - Real.exp (-θh)) / (1 - r))) := by
    intro N
    have h1 : ∑ c ∈ Finset.range N, ENNReal.ofReal (Real.exp (-θh * (c : ℝ))) * P (Dc c)
        ≤ ENNReal.ofReal (Real.exp (-θh * (N : ℝ))) * P (A N)
          + ∑ c ∈ Finset.range N,
              ENNReal.ofReal (Real.exp (-θh * (c : ℝ)) - Real.exp (-θh * ((c + 1 : ℕ) : ℝ)))
                * P (A (c + 1)) := le_self_add.trans (hsbp N)
    have hfirst : ENNReal.ofReal (Real.exp (-θh * (N : ℝ)))
          * ENNReal.ofReal (C_X * Real.exp (-s * T) * Real.exp (sh * (N : ℝ)))
        = ENNReal.ofReal (C_X * Real.exp (-s * T) * r ^ N) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]; congr 1
      have hrN : r ^ N = Real.exp (-θh * (N : ℝ)) * Real.exp (sh * (N : ℝ)) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring
      rw [hrN]; ring
    have hrest : ∑ c ∈ Finset.range N,
          ENNReal.ofReal (Real.exp (-θh * (c : ℝ)) - Real.exp (-θh * ((c + 1 : ℕ) : ℝ)))
            * ENNReal.ofReal (C_X * Real.exp (-s * T) * Real.exp (sh * ((c + 1 : ℕ) : ℝ)))
        = ENNReal.ofReal (C_X * Real.exp (-s * T)
            * (Real.exp sh * (1 - Real.exp (-θh)) * ∑ c ∈ Finset.range N, r ^ c)) := by
      have hterm_eq : ∀ c ∈ Finset.range N,
          ENNReal.ofReal (Real.exp (-θh * (c : ℝ)) - Real.exp (-θh * ((c + 1 : ℕ) : ℝ)))
            * ENNReal.ofReal (C_X * Real.exp (-s * T) * Real.exp (sh * ((c + 1 : ℕ) : ℝ)))
          = ENNReal.ofReal (C_X * Real.exp (-s * T) * (Real.exp sh * (1 - Real.exp (-θh)))
              * r ^ c) := fun c _ => by
        have hle : Real.exp (-θh * ((c + 1 : ℕ) : ℝ)) ≤ Real.exp (-θh * (c : ℝ)) :=
          Real.exp_le_exp.2 (by push_cast; nlinarith)
        rw [← ENNReal.ofReal_mul (sub_nonneg.2 hle)]; congr 1
        have hdiff : Real.exp (-θh * (c : ℝ)) - Real.exp (-θh * ((c + 1 : ℕ) : ℝ))
            = Real.exp (-θh * (c : ℝ)) * (1 - Real.exp (-θh)) := by
          have : Real.exp (-θh * ((c + 1 : ℕ) : ℝ)) = Real.exp (-θh * (c : ℝ)) * Real.exp (-θh) :=
            by rw [← Real.exp_add]; congr 1; push_cast; ring
          rw [this]; ring
        have hsh1 : Real.exp (sh * ((c + 1 : ℕ) : ℝ)) = Real.exp sh * Real.exp (sh * (c : ℝ)) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        have hrc : r ^ c = Real.exp (-θh * (c : ℝ)) * Real.exp (sh * (c : ℝ)) := by
          rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring
        rw [hdiff, hsh1, hrc]; ring
      rw [Finset.sum_congr rfl hterm_eq,
        ← ENNReal.ofReal_sum_of_nonneg fun c _ => by positivity, ← Finset.mul_sum]
      congr 1; ring
    have ha_ge : 1 - r ≤ Real.exp sh * (1 - Real.exp (-θh)) := by
      have : Real.exp sh * (1 - Real.exp (-θh)) = Real.exp sh - r := by
        rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
      rw [this]; linarith [Real.one_le_exp (mul_nonneg hs.le hh.le : 0 ≤ sh)]
    calc ∑ c ∈ Finset.range N, ENNReal.ofReal (Real.exp (-θh * (c : ℝ))) * P (Dc c)
        ≤ ENNReal.ofReal (Real.exp (-θh * (N : ℝ)))
              * ENNReal.ofReal (C_X * Real.exp (-s * T) * Real.exp (sh * (N : ℝ)))
          + ∑ c ∈ Finset.range N,
              ENNReal.ofReal (Real.exp (-θh * (c : ℝ)) - Real.exp (-θh * ((c + 1 : ℕ) : ℝ)))
                * ENNReal.ofReal (C_X * Real.exp (-s * T) * Real.exp (sh * ((c + 1 : ℕ) : ℝ))) :=
          h1.trans (add_le_add (mul_le_mul_right (hPA N) _)
            (Finset.sum_le_sum fun c _ => mul_le_mul_right (hPA (c + 1)) _))
      _ = ENNReal.ofReal (C_X * Real.exp (-s * T)
            * (r ^ N + Real.exp sh * (1 - Real.exp (-θh)) * ∑ c ∈ Finset.range N, r ^ c)) := by
          rw [hfirst, hrest, ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity)
            (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => pow_nonneg hr0.le _)))]
          congr 1; ring
      _ ≤ ENNReal.ofReal (C_X * Real.exp (-s * T)
            * (Real.exp sh * (1 - Real.exp (-θh)) / (1 - r))) := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
          have hgeom : (∑ c ∈ Finset.range N, r ^ c) = (1 - r ^ N) / (1 - r) := by
            rw [geom_sum_eq hr1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
          rw [hgeom, ← mul_div_assoc, le_div_iff₀ h1mr, add_mul, div_mul_cancel₀ _ h1mr.ne']
          have hrN_nn : 0 ≤ r ^ N := pow_nonneg hr0.le N
          nlinarith
  have htsum : ∑' c : ℕ, P (Dc c ∩ {ω | (c : ℝ) * h < Y ω})
      ≤ ENNReal.ofReal (C_X * Real.exp (-s * T)
          * (M_Y * Real.exp sh * (1 - Real.exp (-θh)) / (1 - r))) := by
    calc ∑' c : ℕ, P (Dc c ∩ {ω | (c : ℝ) * h < Y ω})
        ≤ ∑' c : ℕ, ENNReal.ofReal (Real.exp (-θh * (c : ℝ))) * P (Dc c) * ENNReal.ofReal M_Y :=
          tsum_le_tsum fun c => by simpa [θh, neg_mul] using hterm c
      _ = (∑' c : ℕ, ENNReal.ofReal (Real.exp (-θh * (c : ℝ))) * P (Dc c)) * ENNReal.ofReal M_Y :=
          ENNReal.tsum_mul_right
      _ ≤ ENNReal.ofReal (C_X * Real.exp (-s * T)
              * (Real.exp sh * (1 - Real.exp (-θh)) / (1 - r))) * ENNReal.ofReal M_Y := by
          refine mul_le_mul' ?_ le_rfl
          rw [ENNReal.tsum_eq_iSup_nat]; exact iSup_le hpart
      _ = ENNReal.ofReal (C_X * Real.exp (-s * T)
            * (M_Y * Real.exp sh * (1 - Real.exp (-θh)) / (1 - r))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hA0 : P (A 0) ≤ ENNReal.ofReal (C_X * Real.exp (-s * T)) := by simpa [A] using hX_tail T
  calc P {ω | T < X ω + Y ω}
      ≤ P (A 0 ∪ ⋃ c : ℕ, Dc c ∩ {ω | (c : ℝ) * h < Y ω}) := measure_mono hcov
    _ ≤ P (A 0) + P (⋃ c : ℕ, Dc c ∩ {ω | (c : ℝ) * h < Y ω}) := measure_union_le _ _
    _ ≤ P (A 0) + ∑' c : ℕ, P (Dc c ∩ {ω | (c : ℝ) * h < Y ω}) :=
        add_le_add le_rfl (measure_iUnion_le _)
    _ ≤ ENNReal.ofReal (C_X * Real.exp (-s * T))
          + ENNReal.ofReal (C_X * Real.exp (-s * T)
              * (M_Y * Real.exp sh * (1 - Real.exp (-θh)) / (1 - r))) := add_le_add hA0 htsum
    _ = ENNReal.ofReal (C_X * Real.exp (-s * T)
          * (1 + M_Y * Real.exp (s * h) * (1 - Real.exp (-θ * h))
              / (1 - Real.exp (-(θ - s) * h)))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; dsimp only [r, θh, sh]
        rw [show -(θ * h - s * h) = -(θ - s) * h by ring]
        ring

open Classical in
/-- **Weighted finite-bin `MaskInvariant` coupling with `ChosenMessages`**
(`lintegral_set_exp_weighted_bins_of_maskInv_le`):
generalizes `lintegral_set_exp_sum_of_maskInv_bins_le` to arbitrary per-item nonnegative weights
`wt : κ → ℝ`, allowing all four `ChosenMessages` families (`freshOwn`, `retxOlder`, `retxBlock`,
and binned `feedbackTick`) to be coupled in a single call. -/
theorem lintegral_set_exp_weighted_bins_of_maskInv_le [Finite H] [DecidableEq H]
    {m : Told H R} {f : Member m} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw H R} {T : Type} [LinearOrder T] [Countable T]
    {q : T → Draw H R → H × H → ℕ}
    (hD : Prior m f P D) (hq : ∀ t, KnownAt (q t) Set.univ) (hqm : ∀ t, Measurable (q t))
    (hmono : ∀ d, Monotone fun t => q t d) {κ β : Type} [DecidableEq κ] [Fintype β]
    [DecidableEq β] (x : κ → ChosenMessage q)
    (hdis : ∀ a b, a ≠ b → ∀ t, Disjoint ((x a).isAt t) ((x b).isAt t))
    {bin : κ → Draw H R → β} (hbinM : ∀ a b, MaskInvariant {d | bin a d = b})
    {A : κ → β → Set (ℝ × Bool)} (hA : ∀ a b, MeasurableSet (A a b))
    {p : κ → β → ℝ≥0∞} (hp : ∀ a b, drawLaw f (x a).link (A a b) ≤ p a b)
    {wt : κ → ℝ} (hwt : ∀ a, 0 ≤ wt a)
    {G : Set (Draw H R)} (hG : MaskInvariant G) (S : Finset κ) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫⁻ ω in D ⁻¹' G, ENNReal.ofReal (Real.exp (θ * ∑ a ∈ S,
        if D ω ∈ (x a).sentIn Set.univ (A a (bin a (D ω))) then wt a else 0)) ∂P
      ≤ ∫⁻ ω in D ⁻¹' G, (∏ a ∈ S,
          (1 + p a (bin a (D ω)) * ENNReal.ofReal (Real.exp (θ * wt a) - 1))) ∂P := by
  let F : (S → β) → Set (Draw H R) := fun v => G ∩ ⋂ a : S, {d | bin a.1 d = v a}
  have hFM : ∀ v : S → β, MaskInvariant (F v) := fun v =>
    ⟨hG.1.inter (MeasurableSet.iInter fun a => (hbinM a.1 (v a)).1), fun c d => by
      simp only [F, Set.mem_inter_iff, Set.mem_iInter, hG.2 c d,
        fun a : S => (hbinM a.1 (v a)).2 c d]⟩
  have hG_nm : NullMeasurableSet (D ⁻¹' G) P := hD.aemeasurable.nullMeasurable hG.1
  rw [← lintegral_indicator₀ hG_nm, ← lintegral_indicator₀ hG_nm]
  rcases S.eq_empty_or_nonempty with rfl | ⟨a₀, _⟩
  · simp
  · by_cases hΩ : Nonempty Ω
    · let b₀ : β := bin a₀ (D hΩ.some)
      let vExt : (S → β) → κ → β := fun v a => if ha : a ∈ S then v ⟨a, ha⟩ else b₀
      have hL_eq : ∀ ω, (D ⁻¹' G).indicator (fun ω => ENNReal.ofReal (Real.exp (θ * ∑ a ∈ S,
            if D ω ∈ (x a).sentIn Set.univ (A a (bin a (D ω))) then wt a else 0))) ω
          = ∑ v : S → β, (D ⁻¹' F v).indicator (fun ω => ENNReal.ofReal (Real.exp (θ * ∑ a ∈ S,
              if D ω ∈ (x a).sentIn Set.univ (A a (vExt v a)) then wt a else 0))) ω := by
        intro ω
        by_cases hωG : D ω ∈ G
        · rw [Set.indicator_of_mem (show ω ∈ D ⁻¹' G from hωG)]
          let v₀ : S → β := fun a => bin a.1 (D ω)
          rw [Finset.sum_eq_single v₀ (fun v _ hv => by
              have hnot : ω ∉ D ⁻¹' F v := fun hmem =>
                hv (funext fun a => (Set.mem_iInter.1 hmem.2 a).symm)
              rw [Set.indicator_of_notMem hnot]) (fun h => absurd (Finset.mem_univ v₀) h)]
          rw [Set.indicator_of_mem (show ω ∈ D ⁻¹' F v₀ from ⟨hωG, Set.mem_iInter.2 fun _ => rfl⟩)]
          congr 3; refine Finset.sum_congr rfl fun a ha => by simp only [vExt, dite_eq_left ha, v₀]
        · rw [Set.indicator_of_notMem (show ω ∉ D ⁻¹' G from hωG)]
          exact (Finset.sum_eq_zero fun v _ =>
            Set.indicator_of_notMem (fun (h : ω ∈ D ⁻¹' F v) => hωG h.1) _).symm
      have hR_eq : ∀ ω, (D ⁻¹' G).indicator (fun ω => ∏ a ∈ S,
            (1 + p a (bin a (D ω)) * ENNReal.ofReal (Real.exp (θ * wt a) - 1))) ω
          = ∑ v : S → β, (D ⁻¹' F v).indicator (fun _ => ∏ a ∈ S,
              (1 + p a (vExt v a) * ENNReal.ofReal (Real.exp (θ * wt a) - 1))) ω := fun ω => by
        by_cases hωG : D ω ∈ G
        · rw [Set.indicator_of_mem (show ω ∈ D ⁻¹' G from hωG)]
          let v₀ : S → β := fun a => bin a.1 (D ω)
          rw [Finset.sum_eq_single v₀ (fun v _ hv => by
              have hnot : ω ∉ D ⁻¹' F v := fun hmem =>
                hv (funext fun a => (Set.mem_iInter.1 hmem.2 a).symm)
              rw [Set.indicator_of_notMem hnot]) (fun h => absurd (Finset.mem_univ v₀) h)]
          rw [Set.indicator_of_mem (show ω ∈ D ⁻¹' F v₀ from ⟨hωG, Set.mem_iInter.2 fun _ => rfl⟩)]
          refine Finset.prod_congr rfl fun a ha => by simp only [vExt, dite_eq_left ha, v₀]
        · rw [Set.indicator_of_notMem (show ω ∉ D ⁻¹' G from hωG)]
          exact (Finset.sum_eq_zero fun v _ =>
            Set.indicator_of_notMem (fun (h : ω ∈ D ⁻¹' F v) => hωG h.1) _).symm
      simp_rw [hL_eq, hR_eq]
      have hsentM : ∀ (a : κ) (b : β), MeasurableSet ((x a).sentIn Set.univ (A a b)) :=
        fun a b => by
          have heq : (x a).sentIn Set.univ (A a b)
              = ⋃ t : T, (x a).isAt t ∩ {d | drawOf (x a).link (q t d (x a).link) d ∈ A a b} := by
            ext d; simp [ChosenMessage.sentIn]
          rw [heq]
          refine MeasurableSet.iUnion fun t => ((x a).known t).measurable.inter ?_
          have hdraw : Measurable fun d : Draw H R => drawOf (x a).link (q t d (x a).link) d :=
            (measurable_from_prod_countable_left (f := fun z : Draw H R × ℕ =>
              drawOf (x a).link z.2 z.1) fun n => measurable_drawOf (x a).link n).comp
              (measurable_id.prodMk ((measurable_pi_apply (x a).link).comp (hqm t)))
          exact hdraw (hA a b)
      have hmL_v : ∀ v ∈ (Finset.univ : Finset (S → β)), AEMeasurable (fun ω =>
          (D ⁻¹' F v).indicator (fun ω => ENNReal.ofReal (Real.exp (θ * ∑ a ∈ S,
            if D ω ∈ (x a).sentIn Set.univ (A a (vExt v a)) then wt a else 0))) ω) P :=
        fun v _ =>
          ((ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
            (measurable_const.mul (Finset.measurable_sum S fun a _ =>
              measurable_const.ite (hsentM a (vExt v a)) measurable_const)))).comp_aemeasurable
            hD.aemeasurable).indicator₀ (hD.aemeasurable.nullMeasurable (hFM v).1)
      have hmR_v : ∀ v ∈ (Finset.univ : Finset (S → β)), AEMeasurable (fun ω =>
          (D ⁻¹' F v).indicator (fun _ => ∏ a ∈ S,
            (1 + p a (vExt v a) * ENNReal.ofReal (Real.exp (θ * wt a) - 1))) ω) P := fun v _ =>
        aemeasurable_const.indicator₀ (hD.aemeasurable.nullMeasurable (hFM v).1)
      have hsum_aem : ∀ (s : Finset (S → β)) (g : (S → β) → Ω → ℝ≥0∞),
          (∀ v ∈ s, AEMeasurable (g v) P) →
          ∫⁻ ω, (∑ v ∈ s, g v ω) ∂P = ∑ v ∈ s, ∫⁻ ω, g v ω ∂P := by
        intro s g hg; induction s using Finset.induction_on with
        | empty => simp
        | insert v s hv ih =>
          simp_rw [Finset.sum_insert hv]
          rw [lintegral_add_left' (hg v (Finset.mem_insert_self v s)),
            ih fun w hw => hg w (Finset.mem_insert_of_mem hw)]
      rw [hsum_aem Finset.univ _ hmL_v, hsum_aem Finset.univ _ hmR_v]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [lintegral_indicator₀ (hD.aemeasurable.nullMeasurable (hFM v).1),
        lintegral_indicator₀ (hD.aemeasurable.nullMeasurable (hFM v).1),
        setLIntegral_const, mul_comm]
      exact lintegral_set_exp_weighted_sum_of_maskInv_le hD hq hqm hmono x hdis
        (fun a => hA a (vExt v a)) (fun a => hp a (vExt v a)) hwt (hFM v) S hθ
    · have : IsEmpty Ω := not_nonempty_iff.1 hΩ
      simp [lintegral_of_isEmpty]

end SliceAndWeightedBins

/-! ## Section 2 — Single-Tick Combined `max(diff, pos - dgap)` Tail Bounds -/

section CombSingleTick

/-- Finite sum commutes with `lintegral` for `AEMeasurable` summands. -/
theorem lintegral_finset_sum_aem {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    (P : Measure Ω) (s : Finset ι) (f : ι → Ω → ℝ≥0∞)
    (hf : ∀ i ∈ s, AEMeasurable (f i) P) :
    ∫⁻ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫⁻ ω, f i ω ∂P := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [lintegral_add_left' (hf i (Finset.mem_insert_self i s)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private theorem lintegral_mul_indep' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hind : IndepFun f g P) :
    ∫⁻ ω, f ω * g ω ∂P = (∫⁻ ω, f ω ∂P) * (∫⁻ ω, g ω ∂P) :=
  lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hf hg hind

private theorem expMeasure_ae_nonneg {r : ℝ} : ∀ᵐ x ∂(expMeasure r), 0 ≤ x := by
  rw [ae_iff]
  exact measure_mono_null (fun x hx => le_of_not_ge (show ¬ 0 ≤ x from hx)) (expMeasure_Iic_zero r)

private theorem measurable_finset_sup' {α : Type*} (S : Finset α) (hS : S.Nonempty) :
    Measurable fun f : α → ℝ => S.sup' hS f := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => simpa using measurable_pi_apply a
  | cons a s has hne ih =>
    have heq : (fun f : α → ℝ => (s.cons a has).sup' (Finset.cons_nonempty has) f)
        = fun f => max (f a) (s.sup' hne f) := by
      funext f; exact Finset.sup'_cons hne f
    rw [heq]; exact (measurable_pi_apply a).max ih

/-- Reassociate 3-way mutual independence: `X ⟂ (Y, Z)` and `Y ⟂ Z` implies `Y ⟂ (X, Z)`. -/
theorem indepFun_snd_fst_thd {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hmX : Measurable X) (hmY : Measurable Y) (hmZ : Measurable Z)
    (h1 : IndepFun X (fun ω => (Y ω, Z ω)) P) (h2 : IndepFun Y Z P) :
    IndepFun Y (fun ω => (X ω, Z ω)) P := by
  refine indepFun_iff_measure_inter_preimage_eq_mul.2 fun s2 s13 hs2 hs13 => ?_
  have _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hmX.aemeasurable).2 inferInstance
  have _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hmY.aemeasurable).2 inferInstance
  have _ : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hmZ.aemeasurable).2 inferInstance
  have h1_23 := (indepFun_iff_map_prod_eq_prod_map_map hmX.aemeasurable
    (hmY.prodMk hmZ).aemeasurable).1 h1
  have h2_3 := (indepFun_iff_map_prod_eq_prod_map_map hmY.aemeasurable hmZ.aemeasurable).1 h2
  have h13_eq := (indepFun_iff_map_prod_eq_prod_map_map hmX.aemeasurable hmZ.aemeasurable).1
    (h1.comp measurable_id measurable_snd)
  let S_all : Set (α × (β × γ)) := {p | p.2.1 ∈ s2 ∧ (p.1, p.2.2) ∈ s13}
  have hmS : MeasurableSet S_all :=
    (hs2.preimage (measurable_fst.comp measurable_snd)).inter
      (hs13.preimage (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hpre : Y ⁻¹' s2 ∩ (fun ω => (X ω, Z ω)) ⁻¹' s13
      = (fun ω => (X ω, (Y ω, Z ω))) ⁻¹' S_all := rfl
  rw [hpre, ← Measure.map_apply (hmX.prodMk (hmY.prodMk hmZ)) hmS, h1_23, h2_3,
    Measure.prod_apply hmS]
  have hsec : ∀ x : α, ((P.map Y).prod (P.map Z)) (Prod.mk x ⁻¹' S_all)
      = P.map Y s2 * P.map Z (Prod.mk x ⁻¹' s13) := fun x => by
    have hrect : Prod.mk x ⁻¹' S_all = s2 ×ˢ (Prod.mk x ⁻¹' s13) := by
      ext ⟨y, z⟩; simp [S_all]
    rw [hrect, Measure.prod_prod]
  simp_rw [hsec]
  rw [lintegral_const_mul _ (measurable_measure_prodMk_left hs13), ← Measure.prod_apply hs13,
    ← h13_eq, Measure.map_apply hmY hs2, Measure.map_apply (hmX.prodMk hmZ) hs13]

/-- Reassociate 3-way mutual independence: `X ⟂ (Y, Z)` and `Y ⟂ Z` implies `(X, Y) ⟂ Z`. -/
theorem indepFun_fst_snd_thd {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hmX : Measurable X) (hmY : Measurable Y) (hmZ : Measurable Z)
    (h1 : IndepFun X (fun ω => (Y ω, Z ω)) P) (h2 : IndepFun Y Z P) :
    IndepFun (fun ω => (X ω, Y ω)) Z P := by
  refine indepFun_iff_measure_inter_preimage_eq_mul.2 fun s12 s3 hs12 hs3 => ?_
  have _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hmX.aemeasurable).2 inferInstance
  have _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hmY.aemeasurable).2 inferInstance
  have _ : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hmZ.aemeasurable).2 inferInstance
  have h1_23 := (indepFun_iff_map_prod_eq_prod_map_map hmX.aemeasurable
    (hmY.prodMk hmZ).aemeasurable).1 h1
  have h2_3 := (indepFun_iff_map_prod_eq_prod_map_map hmY.aemeasurable hmZ.aemeasurable).1 h2
  have h12_eq := (indepFun_iff_map_prod_eq_prod_map_map hmX.aemeasurable hmY.aemeasurable).1
    (h1.comp measurable_id measurable_fst)
  let S_all : Set (α × (β × γ)) := {p | (p.1, p.2.1) ∈ s12 ∧ p.2.2 ∈ s3}
  have hmS : MeasurableSet S_all :=
    (hs12.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).inter
      (hs3.preimage (measurable_snd.comp measurable_snd))
  have hpre : (fun ω => (X ω, Y ω)) ⁻¹' s12 ∩ Z ⁻¹' s3
      = (fun ω => (X ω, (Y ω, Z ω))) ⁻¹' S_all := rfl
  rw [hpre, ← Measure.map_apply (hmX.prodMk (hmY.prodMk hmZ)) hmS, h1_23, h2_3,
    Measure.prod_apply hmS]
  have hsec : ∀ x : α, ((P.map Y).prod (P.map Z)) (Prod.mk x ⁻¹' S_all)
      = P.map Y (Prod.mk x ⁻¹' s12) * P.map Z s3 := fun x => by
    have hrect : Prod.mk x ⁻¹' S_all = (Prod.mk x ⁻¹' s12) ×ˢ s3 := by
      ext ⟨y, z⟩; simp [S_all]
    rw [hrect, Measure.prod_prod]
  simp_rw [hsec]
  rw [lintegral_mul_const _ (measurable_measure_prodMk_left hs12), ← Measure.prod_apply hs12,
    ← h12_eq, Measure.map_apply (hmX.prodMk hmY) hs12, Measure.map_apply hmZ hs3]

/-- **All-`t` Laplace upper tail (`expDiff_tail_le_half_exp`):**
for independent `X, Y ~ Exp(b)` (`0 < b`) and **every** `t : ℝ` (positive or negative):
`P {ω | t < X ω - Y ω} ≤ ENNReal.ofReal ((1 / 2) * Real.exp (-b * t))`. -/
theorem expDiff_tail_le_half_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {b : ℝ} (hb : 0 < b)
    (hX : HasLaw X (expMeasure b) P) (hY : HasLaw Y (expMeasure b) P)
    (hind : IndepFun X Y P) (t : ℝ) :
    P {ω | t < X ω - Y ω} ≤ ENNReal.ofReal ((1 / 2) * Real.exp (-b * t)) := by
  have _ := isProbabilityMeasure_expMeasure hb
  by_cases ht : 0 ≤ t
  · have hmeas : MeasurableSet {p : ℝ × ℝ | t < p.1 - p.2} :=
      measurableSet_lt measurable_const (measurable_fst.sub measurable_snd)
    have hpre : {ω | t < X ω - Y ω}
        = (fun ω => (X ω, Y ω)) ⁻¹' {p : ℝ × ℝ | t < p.1 - p.2} := rfl
    rw [hpre, ← Measure.map_apply_of_aemeasurable (hX.aemeasurable.prodMk hY.aemeasurable) hmeas,
      (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 hind,
      hX.map_eq, hY.map_eq, Measure.prod_apply_symm hmeas]
    have hsec : ∀ y : ℝ, 0 ≤ y → expMeasure b ((Prod.mk · y) ⁻¹' {p : ℝ × ℝ | t < p.1 - p.2})
        = ENNReal.ofReal (Real.exp (-b * t)) * ENNReal.ofReal (Real.exp (-b * y)) := fun y hy => by
      have heq : (Prod.mk · y) ⁻¹' {p : ℝ × ℝ | t < p.1 - p.2} = Set.Ioi (t + y) := by
        ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioi]
        constructor <;> intro h <;> linarith
      rw [heq, expMeasure_Ioi_eq hb (add_nonneg ht hy), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add]
      congr 2; ring
    have hcon : ∫⁻ y, expMeasure b ((Prod.mk · y) ⁻¹' {p : ℝ × ℝ | t < p.1 - p.2}) ∂(expMeasure b)
        = ∫⁻ y, ENNReal.ofReal (Real.exp (-b * t)) * ENNReal.ofReal (Real.exp (-b * y))
            ∂(expMeasure b) := lintegral_congr_ae (expMeasure_ae_nonneg.mono hsec)
    have hm_eb : Measurable fun y : ℝ => ENNReal.ofReal (Real.exp (-b * y)) :=
      ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
    rw [hcon, lintegral_const_mul _ hm_eb,
      expMeasure_lintegral_exp_neg hb hb.le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine le_of_eq (congrArg ENNReal.ofReal ?_); field_simp [hb.ne']; ring
  · push Not at ht
    have hneg_t : 0 ≤ -t := by linarith
    have hle1 : P {ω | t < X ω - Y ω} = 1 - P {ω | -t ≤ Y ω - X ω} := by
      have hcompl : {ω | t < X ω - Y ω} = {ω | -t ≤ Y ω - X ω}ᶜ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
        constructor <;> intro h <;> linarith
      have hm : NullMeasurableSet {ω | -t ≤ Y ω - X ω} P :=
        (hY.aemeasurable.sub hX.aemeasurable).nullMeasurable (measurableSet_Ici (a := -t))
      rw [hcompl, prob_compl_eq_one_sub₀ hm]
    have hge : ENNReal.ofReal ((1 / 2) * Real.exp (b * t)) ≤ P {ω | -t ≤ Y ω - X ω} := by
      have hsub : {ω | -t < Y ω - X ω} ⊆ {ω | -t ≤ Y ω - X ω} := fun ω h => by
        simp only [Set.mem_ofPred_eq] at h ⊢; linarith
      refine le_trans ?_ (measure_mono hsub)
      have hmeas : MeasurableSet {p : ℝ × ℝ | -t < p.1 - p.2} :=
        measurableSet_lt measurable_const (measurable_fst.sub measurable_snd)
      have hpre : {ω | -t < Y ω - X ω}
          = (fun ω => (Y ω, X ω)) ⁻¹' {p : ℝ × ℝ | -t < p.1 - p.2} := rfl
      rw [hpre, ← Measure.map_apply_of_aemeasurable (hY.aemeasurable.prodMk hX.aemeasurable) hmeas,
        (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hX.aemeasurable).1 hind.symm,
        hY.map_eq, hX.map_eq, Measure.prod_apply_symm hmeas]
      have hcon : ∫⁻ y, expMeasure b ((Prod.mk · y) ⁻¹' {p : ℝ × ℝ | -t < p.1 - p.2})
            ∂(expMeasure b)
          = ∫⁻ y, ENNReal.ofReal (Real.exp (b * t)) * ENNReal.ofReal (Real.exp (-b * y))
              ∂(expMeasure b) := lintegral_congr_ae (expMeasure_ae_nonneg.mono fun y hy => by
        dsimp only
        have heq : (Prod.mk · y) ⁻¹' {p : ℝ × ℝ | -t < p.1 - p.2} = Set.Ioi (-t + y) := by
          ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioi]
          constructor <;> intro h <;> linarith
        rw [heq, expMeasure_Ioi_eq hb (add_nonneg hneg_t hy),
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring)
      have hm_eb : Measurable fun y : ℝ => ENNReal.ofReal (Real.exp (-b * y)) :=
        ENNReal.measurable_ofReal.comp
          (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
      rw [hcon, lintegral_const_mul _ hm_eb,
        expMeasure_lintegral_exp_neg hb hb.le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine le_of_eq (congrArg ENNReal.ofReal ?_); field_simp [hb.ne']; ring
    have halg : 1 - (1 / 2) * Real.exp (b * t) ≤ (1 / 2) * Real.exp (-b * t) := by
      have hu : 0 < Real.exp (b * t) := Real.exp_pos _
      have hinv : Real.exp (-b * t) = (Real.exp (b * t))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
      rw [hinv, ← sub_nonneg]
      have hsq : 0 ≤ (1 - Real.exp (b * t)) ^ 2 / (2 * Real.exp (b * t)) := by positivity
      refine hsq.trans_eq ?_; field_simp [hu.ne']; ring
    calc P {ω | t < X ω - Y ω}
        = 1 - P {ω | -t ≤ Y ω - X ω} := hle1
      _ ≤ 1 - ENNReal.ofReal ((1 / 2) * Real.exp (b * t)) := tsub_le_tsub_left hge 1
      _ = ENNReal.ofReal (1 - (1 / 2) * Real.exp (b * t)) := by
          rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal ((1 / 2) * Real.exp (-b * t)) := ENNReal.ofReal_le_ofReal halg

/-- **Exponential MGF of `Exp(a)` at `θ < a`** (`expMeasure_lintegral_exp_pos`):
`∫⁻ x, ofReal (exp (θ * x)) ∂(expMeasure a) = ofReal (a / (a - θ))`. -/
theorem expMeasure_lintegral_exp_pos {a θ : ℝ} (ha : 0 < a) (hθ : θ < a) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (θ * x)) ∂(expMeasure a)
      = ENNReal.ofReal (a / (a - θ)) := by
  have haθ : 0 < a - θ := sub_pos.2 hθ
  have hm1 : Measurable (gammaPDF 1 a) := (measurable_gammaPDFReal 1 a).ennreal_ofReal
  have hm2 : Measurable (gammaPDF 1 (a - θ)) := (measurable_gammaPDFReal 1 (a - θ)).ennreal_ofReal
  have hmg : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (θ * x)) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
  rw [expMeasure, gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ hm1 hmg]
  have hpt : ∀ x : ℝ, (gammaPDF 1 a * fun y => ENNReal.ofReal (Real.exp (θ * y))) x
      = ENNReal.ofReal (a / (a - θ)) * gammaPDF 1 (a - θ) x := fun x => by
    simp only [Pi.mul_apply]
    by_cases hx : 0 ≤ x
    · rw [gammaPDF_of_nonneg hx, gammaPDF_of_nonneg hx,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      simp only [Real.Gamma_one, div_one, sub_self, Real.rpow_zero, Real.rpow_one, mul_one]
      rw [mul_assoc, ← Real.exp_add]
      have harg : -(a * x) + θ * x = -((a - θ) * x) := by ring
      rw [harg]; field_simp [haθ.ne']
    · have hlt := lt_of_not_ge hx
      rw [gammaPDF_of_neg hlt, gammaPDF_of_neg hlt, zero_mul, mul_zero]
  simp_rw [hpt]
  rw [lintegral_const_mul _ hm2, lintegral_gammaPDF_eq_one one_pos haθ, mul_one]

/-- **Exponential MGF of `X - Y` for independent `X, Y ~ Exp(a)` at `0 ≤ θ < a`:**
`∫⁻ ω, ofReal (exp (θ * (X ω - Y ω))) ∂P = ofReal (a ^ 2 / (a ^ 2 - θ ^ 2))`. -/
theorem lintegral_exp_diff_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {a θ : ℝ} (ha : 0 < a) (hθ0 : 0 ≤ θ) (hθ : θ < a)
    (hX : HasLaw X (expMeasure a) P) (hY : HasLaw Y (expMeasure a) P)
    (hind : IndepFun X Y P) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * (X ω - Y ω))) ∂P
      = ENNReal.ofReal (a ^ 2 / (a ^ 2 - θ ^ 2)) := by
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (θ * (X ω - Y ω)))
      = ENNReal.ofReal (Real.exp (θ * X ω)) * ENNReal.ofReal (Real.exp (-θ * Y ω)) := fun ω => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
  simp_rw [hpt]
  have hm1 : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (θ * x)) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
  have hm2 : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (-θ * x)) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
  have hind' := hind.comp hm1 hm2
  have h1 : ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * X ω)) ∂P = ENNReal.ofReal (a / (a - θ)) := by
    rw [← lintegral_map' hm1.aemeasurable hX.aemeasurable, hX.map_eq]
    exact expMeasure_lintegral_exp_pos ha hθ
  have h2 : ∫⁻ ω, ENNReal.ofReal (Real.exp (-θ * Y ω)) ∂P = ENNReal.ofReal (a / (a + θ)) := by
    rw [← lintegral_map' hm2.aemeasurable hY.aemeasurable, hY.map_eq]
    exact expMeasure_lintegral_exp_neg ha hθ0
  have hmul : ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * X ω)) * ENNReal.ofReal (Real.exp (-θ * Y ω)) ∂P
      = (∫⁻ ω, ENNReal.ofReal (Real.exp (θ * X ω)) ∂P)
        * (∫⁻ ω, ENNReal.ofReal (Real.exp (-θ * Y ω)) ∂P) :=
    lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'
      (hm1.comp_aemeasurable hX.aemeasurable) (hm2.comp_aemeasurable hY.aemeasurable) hind'
  rw [hmul, h1, h2, ← ENNReal.ofReal_mul (div_nonneg ha.le (sub_pos.2 hθ).le)]
  congr 1
  have hne1 : a - θ ≠ 0 := (sub_pos.2 hθ).ne'
  have hne2 : a + θ ≠ 0 := by linarith
  have hne3 : a ^ 2 - θ ^ 2 ≠ 0 := by nlinarith
  field_simp [hne1, hne2, hne3]; ring

/-- **MGF of a finite maximum of `Exp(a)` variables (`lintegral_exp_finSup_le`):**
for `i₃ ≤ j₃` (`N := (j₃ - i₃).toNat`), `0 ≤ θ < a`, and `L ~ Exp(a)`:
`∫⁻ ω, ofReal (exp (θ * sup_{z ∈ [i₃, j₃]} L ω z)) ∂P ≤ ofReal (1 + (N + 1) * (θ / (a - θ)))`. -/
theorem lintegral_exp_finSup_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L : Ω → ℤ → ℝ} {a θ : ℝ} (ha : 0 < a) (hθ0 : 0 ≤ θ) (hθ : θ < a)
    (hmL : ∀ z, Measurable fun ω => L ω z)
    (hL_law : ∀ z, HasLaw (fun ω => L ω z) (expMeasure a) P)
    {i₃ j₃ : ℤ} (hij : i₃ ≤ j₃) :
    let S := Finset.Icc i₃ j₃
    have hne : S.Nonempty := Finset.nonempty_Icc.2 hij
    ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * S.sup' hne (fun z => L ω z))) ∂P
      ≤ ENNReal.ofReal (1 + (((j₃ - i₃).toNat + 1 : ℕ) : ℝ) * (θ / (a - θ))) := by
  intro S hne
  have hcard : S.card = (j₃ - i₃).toNat + 1 := by simp only [S, Int.card_Icc]; omega
  have hae_nn : ∀ z : ℤ, ∀ᵐ ω ∂P, 0 ≤ L ω z := fun z => by
    rw [ae_iff]
    have hpre : {ω | ¬ 0 ≤ L ω z} = (fun ω => L ω z) ⁻¹' Set.Iio 0 := by ext ω; simp
    rw [hpre, ← Measure.map_apply_of_aemeasurable (hL_law z).aemeasurable measurableSet_Iio,
      (hL_law z).map_eq]
    exact measure_mono_null Set.Iio_subset_Iic_self (expMeasure_Iic_zero a)
  have hpt : ∀ᵐ ω ∂P, ENNReal.ofReal (Real.exp (θ * S.sup' hne (fun z => L ω z)))
      ≤ 1 + ∑ z ∈ S, ENNReal.ofReal (Real.exp (θ * L ω z) - 1) := by
    have hnn : ∀ᵐ ω ∂P, ∀ z ∈ S, 0 ≤ L ω z :=
      (ae_ball_iff S.countable_toSet).2 fun z _ => hae_nn z
    filter_upwards [hnn] with ω hω
    obtain ⟨z₀, hz₀S, hsup_eq⟩ := Finset.exists_mem_eq_sup' hne (fun z => L ω z)
    rw [hsup_eq]
    have hge1 : 1 ≤ Real.exp (θ * L ω z₀) := Real.one_le_exp (mul_nonneg hθ0 (hω z₀ hz₀S))
    have h1 : ENNReal.ofReal (Real.exp (θ * L ω z₀))
        = 1 + ENNReal.ofReal (Real.exp (θ * L ω z₀) - 1) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sub_nonneg.2 hge1),
        add_sub_cancel]
    rw [h1]
    exact add_le_add le_rfl (Finset.single_le_sum (f := fun z =>
      ENNReal.ofReal (Real.exp (θ * L ω z) - 1)) (fun _ _ => bot_le) hz₀S)
  have hm_term : ∀ z ∈ S, Measurable fun ω => ENNReal.ofReal (Real.exp (θ * L ω z) - 1) :=
    fun z _ => ENNReal.measurable_ofReal.comp
      ((Real.continuous_exp.measurable.comp (measurable_const.mul (hmL z))).sub measurable_const)
  have hterm_int : ∀ z ∈ S,
      ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * L ω z) - 1) ∂P = ENNReal.ofReal (θ / (a - θ)) := by
    intro z _
    have hge1 : ∀ᵐ ω ∂P, 1 ≤ Real.exp (θ * L ω z) :=
      (hae_nn z).mono fun ω hω => Real.one_le_exp (mul_nonneg hθ0 hω)
    have hadd : (∫⁻ ω, ENNReal.ofReal (Real.exp (θ * L ω z) - 1) ∂P) + 1
        = ENNReal.ofReal (a / (a - θ)) := by
      have heq : (∫⁻ ω, ENNReal.ofReal (Real.exp (θ * L ω z) - 1) ∂P) + 1
          = ∫⁻ ω, (ENNReal.ofReal (Real.exp (θ * L ω z) - 1) + 1) ∂P := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      rw [heq]
      have hae_eq : (fun ω => ENNReal.ofReal (Real.exp (θ * L ω z) - 1) + 1)
          =ᵐ[P] fun ω => ENNReal.ofReal (Real.exp (θ * L ω z)) := by
        filter_upwards [hge1] with ω hω
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (sub_nonneg.2 hω) zero_le_one,
          sub_add_cancel]
      have hm_e : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (θ * x)) :=
        ENNReal.measurable_ofReal.comp
          (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
      rw [lintegral_congr_ae hae_eq,
        ← lintegral_map' hm_e.aemeasurable (hL_law z).aemeasurable, (hL_law z).map_eq]
      exact expMeasure_lintegral_exp_pos ha hθ
    have hsub_eq : ENNReal.ofReal (θ / (a - θ)) = ENNReal.ofReal (a / (a - θ)) - 1 := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ zero_le_one]
      congr 1; field_simp [(sub_pos.2 hθ).ne']; ring
    rw [hsub_eq]
    exact ENNReal.eq_sub_of_add_eq ENNReal.one_ne_top hadd
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * S.sup' hne (fun z => L ω z))) ∂P
      ≤ ∫⁻ ω, (1 + ∑ z ∈ S, ENNReal.ofReal (Real.exp (θ * L ω z) - 1)) ∂P :=
        lintegral_mono_ae hpt
    _ = 1 + ∑ z ∈ S, ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * L ω z) - 1) ∂P := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_finset_sum_aem P S _ fun z hz => (hm_term z hz).aemeasurable]
    _ = 1 + (S.card : ℝ≥0∞) * ENNReal.ofReal (θ / (a - θ)) := by
        rw [Finset.sum_congr rfl hterm_int, Finset.sum_const, nsmul_eq_mul]
    _ = ENNReal.ofReal (1 + (((j₃ - i₃).toNat + 1 : ℕ) : ℝ) * (θ / (a - θ))) := by
        rw [hcard, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
            (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hθ0 (sub_pos.2 hθ).le))]

/-- **Linear-in-`(N₃ + 1)` single-tick tail bound for `(X₁ - Y₁) + (X₂ - Y₂) + Z₃` (`b < a`):**
for `0 < b < a`, `0 ≤ c`, independent `L₁ ~ Exp(a)`, `L₂ ~ Exp(b)`, `L₃ ~ Exp(a)`, and ANY indices
`i₁, j₁, i₂, j₂, i₃ ≤ j₃` (`N₃ := (j₃ - i₃).toNat`). -/
theorem diff3_sup_single_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L₁ L₂ L₃ : Ω → ℤ → ℝ} {a b : ℝ} (hb : 0 < b) (hba : b < a)
    (hmL₁ : Measurable L₁) (hmL₂ : Measurable L₂) (hmL₃ : Measurable L₃)
    (hL₁_iid : iIndepFun (fun z ω => L₁ ω z) P)
    (hL₁_law : ∀ z, HasLaw (fun ω => L₁ ω z) (expMeasure a) P)
    (hL₂_iid : iIndepFun (fun z ω => L₂ ω z) P)
    (hL₂_law : ∀ z, HasLaw (fun ω => L₂ ω z) (expMeasure b) P)
    (hL₃_law : ∀ z, HasLaw (fun ω => L₃ ω z) (expMeasure a) P)
    (hind₁₂₃ : IndepFun L₁ (fun ω => (L₂ ω, L₃ ω)) P) (hind₂₃ : IndepFun L₂ L₃ P)
    {i₁ j₁ i₂ j₂ i₃ j₃ : ℤ} (hij₃ : i₃ ≤ j₃) {c : ℝ} (hc : 0 ≤ c) :
    let S₃ := Finset.Icc i₃ j₃
    have hne₃ : S₃.Nonempty := Finset.nonempty_Icc.2 hij₃
    let Z₃ : Ω → ℝ := fun ω => S₃.sup' hne₃ (fun z => L₃ ω z)
    let C₀ := (1 / 2) * (a ^ 2 / (a ^ 2 - b ^ 2)) * Real.exp (-b * c)
    let C₁ := max ((1 / 2) * (a ^ 2 / (a ^ 2 - b ^ 2)) * (b / (a - b)) * Real.exp (-b * c))
        ((1 + (1 / 2) * a * c) * Real.exp (-a * c))
    P {ω | c < (L₁ ω i₁ - L₁ ω j₁) + (L₂ ω i₂ - L₂ ω j₂) + Z₃ ω}
      ≤ ENNReal.ofReal (C₀ + (((j₃ - i₃).toNat + 1 : ℕ) : ℝ) * C₁) := by
  intro S₃ hne₃ Z₃ C₀ C₁
  have ha : 0 < a := hb.trans hba
  have hab : 0 < a - b := sub_pos.2 hba
  have ha2b2 : 0 < a ^ 2 - b ^ 2 := by nlinarith
  have hmL₁z : ∀ z, Measurable fun ω => L₁ ω z := fun z => (measurable_pi_apply z).comp hmL₁
  have hmL₂z : ∀ z, Measurable fun ω => L₂ ω z := fun z => (measurable_pi_apply z).comp hmL₂
  have hmL₃z : ∀ z, Measurable fun ω => L₃ ω z := fun z => (measurable_pi_apply z).comp hmL₃
  have hm_sup3 : Measurable fun f3 : ℤ → ℝ => S₃.sup' hne₃ f3 := measurable_finset_sup' S₃ hne₃
  have hmZ₃ : Measurable Z₃ := hm_sup3.comp hmL₃
  have hmW : Measurable fun ω => (L₁ ω i₁ - L₁ ω j₁) + Z₃ ω := ((hmL₁z i₁).sub (hmL₁z j₁)).add hmZ₃
  by_cases h2 : i₂ = j₂
  · subst h2
    have hcov : {ω | c < (L₁ ω i₁ - L₁ ω j₁) + (L₂ ω i₂ - L₂ ω i₂) + Z₃ ω}
        ⊆ ⋃ z ∈ S₃, {ω | c < (L₁ ω i₁ - L₁ ω j₁) + L₃ ω z} := by
      intro ω hω; simp only [Set.mem_ofPred_eq, sub_self, add_zero] at hω
      obtain ⟨z, hzS, hzeq⟩ := Finset.exists_mem_eq_sup' hne₃ (fun z => L₃ ω z)
      exact Set.mem_iUnion₂.2 ⟨z, hzS, by simpa [Z₃, hzeq] using hω⟩
    have hcard : S₃.card = (j₃ - i₃).toNat + 1 := by simp only [S₃, Int.card_Icc]; omega
    have hsingle : ∀ z ∈ S₃, P {ω | c < (L₁ ω i₁ - L₁ ω j₁) + L₃ ω z}
        ≤ ENNReal.ofReal ((1 + (1 / 2) * a * c) * Real.exp (-a * c)) := by
      intro z _
      by_cases h1 : i₁ = j₁
      · subst h1
        have heq : {ω | c < (L₁ ω i₁ - L₁ ω i₁) + L₃ ω z} = (fun ω => L₃ ω z) ⁻¹' Set.Ioi c := by
          ext ω; simp
        rw [heq, ← Measure.map_apply_of_aemeasurable (hL₃_law z).aemeasurable measurableSet_Ioi,
          (hL₃_law z).map_eq, expMeasure_Ioi_eq ha hc]
        refine ENNReal.ofReal_le_ofReal ?_
        have : 0 ≤ (1 / 2) * a * c := by positivity
        nlinarith [Real.exp_pos (-a * c)]
      · have hind_13 : IndepFun (fun ω => L₃ ω z) (fun ω => (L₁ ω i₁, L₁ ω j₁)) P :=
          (hind₁₂₃.comp ((measurable_pi_apply i₁).prodMk (measurable_pi_apply j₁))
            ((measurable_pi_apply z).comp measurable_snd)).symm
        have hind_11 : IndepFun (fun ω => L₁ ω i₁) (fun ω => L₁ ω j₁) P := hL₁_iid.indepFun h1
        have h_13_ind : IndepFun (fun ω => (L₁ ω i₁, L₃ ω z)) (fun ω => L₁ ω j₁) P :=
          (indepFun_fst_snd_thd (hmL₃z z) (hmL₁z i₁) (hmL₁z j₁) hind_13 hind_11).comp
            (measurable_snd.prodMk measurable_fst) measurable_id
        have hsum_law : ∀ y : ℝ, 0 ≤ y →
            P {ω | c + y < L₁ ω i₁ + L₃ ω z}
              ≤ ENNReal.ofReal ((1 + a * (c + y)) * Real.exp (-a * (c + y))) := fun y hy => by
          have h13 : IndepFun (fun ω => L₁ ω i₁) (fun ω => L₃ ω z) P :=
            (hind_13.comp measurable_id measurable_fst).symm
          have hmS : MeasurableSet {p : ℝ × ℝ | c + y < p.1 + p.2} :=
            measurableSet_lt measurable_const (measurable_fst.add measurable_snd)
          have _ := isProbabilityMeasure_expMeasure ha
          have hpre : {ω | c + y < L₁ ω i₁ + L₃ ω z}
              = (fun ω => (L₁ ω i₁, L₃ ω z)) ⁻¹' {p : ℝ × ℝ | c + y < p.1 + p.2} := rfl
          rw [hpre, ← Measure.map_apply_of_aemeasurable
              ((hL₁_law i₁).aemeasurable.prodMk (hL₃_law z).aemeasurable) hmS,
            (indepFun_iff_map_prod_eq_prod_map_map (hL₁_law i₁).aemeasurable
              (hL₃_law z).aemeasurable).1 h13, (hL₁_law i₁).map_eq, (hL₃_law z).map_eq,
            Measure.prod_apply_symm hmS]
          have hsec_le : ∀ᵐ x ∂(expMeasure a),
              expMeasure a ((Prod.mk · x) ⁻¹' {p : ℝ × ℝ | c + y < p.1 + p.2})
                ≤ if x ≤ c + y then ENNReal.ofReal (Real.exp (-a * (c + y - x))) else 1 := by
            filter_upwards [expMeasure_ae_nonneg] with x _
            have hset : (Prod.mk · x) ⁻¹' {p : ℝ × ℝ | c + y < p.1 + p.2}
                = Set.Ioi (c + y - x) := by
              ext u; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioi]
              constructor <;> intro h <;> linarith
            rw [hset]
            by_cases hxc : x ≤ c + y
            · rw [ite_eq_left hxc, expMeasure_Ioi_eq ha (sub_nonneg.2 hxc)]
            · rw [ite_eq_right hxc]; exact prob_le_one
          have hint_eq : ∫⁻ x, (if x ≤ c + y then ENNReal.ofReal (Real.exp (-a * (c + y - x)))
                else (1 : ℝ≥0∞)) ∂(expMeasure a)
              = ENNReal.ofReal ((1 + a * (c + y)) * Real.exp (-a * (c + y))) := by
            have hcy : 0 ≤ c + y := add_nonneg hc hy
            have hm_g : Measurable (gammaPDF 1 a) := (measurable_gammaPDFReal 1 a).ennreal_ofReal
            have hm_f : Measurable fun x : ℝ =>
                if x ≤ c + y then ENNReal.ofReal (Real.exp (-a * (c + y - x))) else 1 :=
              Measurable.ite (measurableSet_le measurable_id measurable_const)
                (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
                  (measurable_const.mul (measurable_const.sub measurable_id)))) measurable_const
            rw [expMeasure, gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ hm_g hm_f]
            have hpt1 : ∀ x : ℝ, (gammaPDF 1 a * fun u =>
                  if u ≤ c + y then ENNReal.ofReal (Real.exp (-a * (c + y - u))) else 1) x
                = (Set.Icc 0 (c + y)).indicator (fun _ =>
                      ENNReal.ofReal (a * Real.exp (-a * (c + y)))) x
                  + (Set.Ioi (c + y)).indicator (gammaPDF 1 a) x := fun x => by
              simp only [Pi.mul_apply]
              by_cases hx0 : 0 ≤ x
              · by_cases hxc : x ≤ c + y
                · have hm1 : x ∈ Set.Icc 0 (c + y) := ⟨hx0, hxc⟩
                  have hm2 : x ∉ Set.Ioi (c + y) := not_lt.2 hxc
                  rw [ite_eq_left hxc, Set.indicator_of_mem hm1, Set.indicator_of_notMem hm2,
                    add_zero, gammaPDF_of_nonneg hx0, ← ENNReal.ofReal_mul (by positivity)]
                  congr 1; simp only [Real.Gamma_one, div_one, sub_self, Real.rpow_zero,
                    Real.rpow_one, mul_one]
                  rw [mul_assoc, ← Real.exp_add]; congr 2; ring
                · have hgt : c + y < x := not_le.1 hxc
                  have hm1 : x ∉ Set.Icc 0 (c + y) := fun h => hxc h.2
                  have hm2 : x ∈ Set.Ioi (c + y) := hgt
                  rw [ite_eq_right hxc, mul_one, Set.indicator_of_notMem hm1,
                    Set.indicator_of_mem hm2, zero_add]
              · have hlt : x < 0 := lt_of_not_ge hx0
                have hm1 : x ∉ Set.Icc 0 (c + y) := fun h => hx0 h.1
                have hm2 : x ∉ Set.Ioi (c + y) := fun h => by
                  simp only [Set.mem_Ioi] at h; linarith
                rw [gammaPDF_of_neg hlt, zero_mul, Set.indicator_of_notMem hm1,
                  Set.indicator_of_notMem hm2, add_zero]
            simp_rw [hpt1]
            rw [lintegral_add_left (measurable_const.indicator measurableSet_Icc),
              lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, sub_zero,
              ← ENNReal.ofReal_mul (by positivity), lintegral_indicator measurableSet_Ioi]
            have htail : ∫⁻ x in Set.Ioi (c + y), gammaPDF 1 a x ∂volume
                = ENNReal.ofReal (Real.exp (-a * (c + y))) := by
              have := expMeasure_Ioi_eq ha hcy
              rwa [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Ioi] at this
            rw [htail, ← ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le]
            congr 1; ring
          exact (lintegral_mono_ae hsec_le).trans_eq hint_eq
        have hmEv : MeasurableSet {p : (ℝ × ℝ) × ℝ | c < p.1.1 - p.2 + p.1.2} :=
          measurableSet_lt measurable_const
            (((measurable_fst.comp measurable_fst).sub measurable_snd).add
              (measurable_snd.comp measurable_fst))
        have _ := isProbabilityMeasure_expMeasure ha
        have hpre : {ω | c < (L₁ ω i₁ - L₁ ω j₁) + L₃ ω z}
            = (fun ω => ((L₁ ω i₁, L₃ ω z), L₁ ω j₁)) ⁻¹'
                {p : (ℝ × ℝ) × ℝ | c < p.1.1 - p.2 + p.1.2} := rfl
        rw [hpre, ← Measure.map_apply_of_aemeasurable
            (((hmL₁z i₁).prodMk (hmL₃z z)).prodMk (hmL₁z j₁)).aemeasurable hmEv,
          (indepFun_iff_map_prod_eq_prod_map_map ((hmL₁z i₁).prodMk (hmL₃z z)).aemeasurable
            (hmL₁z j₁).aemeasurable).1 h_13_ind, (hL₁_law j₁).map_eq, Measure.prod_apply_symm hmEv]
        have hsec : ∀ᵐ y ∂(expMeasure a),
            (P.map fun ω => (L₁ ω i₁, L₃ ω z))
                ((Prod.mk · y) ⁻¹' {p : (ℝ × ℝ) × ℝ | c < p.1.1 - p.2 + p.1.2})
              ≤ ENNReal.ofReal ((1 + a * c) * Real.exp (-a * c))
                    * ENNReal.ofReal (Real.exp (-a * y))
                + ENNReal.ofReal (a * Real.exp (-a * c))
                    * ENNReal.ofReal (y * Real.exp (-a * y)) := by
          filter_upwards [expMeasure_ae_nonneg] with y hy
          have hset : (Prod.mk · y) ⁻¹' {p : (ℝ × ℝ) × ℝ | c < p.1.1 - p.2 + p.1.2}
              = {q : ℝ × ℝ | c + y < q.1 + q.2} := by
            ext q; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
            constructor <;> intro h <;> linarith
          have hmQ : MeasurableSet {q : ℝ × ℝ | c + y < q.1 + q.2} :=
            measurableSet_lt measurable_const (measurable_fst.add measurable_snd)
          rw [hset, Measure.map_apply ((hmL₁z i₁).prodMk (hmL₃z z)) hmQ]
          refine (hsum_law y hy).trans_eq ?_
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          have : Real.exp (-a * (c + y)) = Real.exp (-a * c) * Real.exp (-a * y) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [this]; ring
        have hm_e : Measurable fun y : ℝ => ENNReal.ofReal (Real.exp (-a * y)) :=
          ENNReal.measurable_ofReal.comp
            (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
        have hm_ye : Measurable fun y : ℝ => ENNReal.ofReal (y * Real.exp (-a * y)) :=
          ENNReal.measurable_ofReal.comp (measurable_id.mul
            (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)))
        have hm_ce : Measurable fun y : ℝ => ENNReal.ofReal ((1 + a * c) * Real.exp (-a * c))
            * ENNReal.ofReal (Real.exp (-a * y)) := measurable_const.mul hm_e
        calc ∫⁻ y, (P.map fun ω => (L₁ ω i₁, L₃ ω z))
                ((Prod.mk · y) ⁻¹' {p : (ℝ × ℝ) × ℝ | c < p.1.1 - p.2 + p.1.2}) ∂(expMeasure a)
            ≤ ∫⁻ y, (ENNReal.ofReal ((1 + a * c) * Real.exp (-a * c))
                    * ENNReal.ofReal (Real.exp (-a * y))
                + ENNReal.ofReal (a * Real.exp (-a * c))
                    * ENNReal.ofReal (y * Real.exp (-a * y))) ∂(expMeasure a) :=
              lintegral_mono_ae hsec
          _ = ENNReal.ofReal ((1 + a * c) * Real.exp (-a * c)) * ENNReal.ofReal (a / (a + a))
              + ENNReal.ofReal (a * Real.exp (-a * c)) * ENNReal.ofReal (a / (a + a) ^ 2) := by
              rw [lintegral_add_left hm_ce, lintegral_const_mul _ hm_e,
                lintegral_const_mul _ hm_ye, expMeasure_lintegral_exp_neg ha ha.le,
                expMeasure_lintegral_mul_exp_neg ha ha.le]
          _ = ENNReal.ofReal (((3 / 4) + (1 / 2) * a * c) * Real.exp (-a * c)) := by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1; field_simp [ha.ne']; ring
          _ ≤ ENNReal.ofReal ((1 + (1 / 2) * a * c) * Real.exp (-a * c)) :=
              ENNReal.ofReal_le_ofReal (by nlinarith [Real.exp_pos (-a * c)])
    calc P {ω | c < (L₁ ω i₁ - L₁ ω j₁) + (L₂ ω i₂ - L₂ ω i₂) + Z₃ ω}
        ≤ P (⋃ z ∈ S₃, {ω | c < (L₁ ω i₁ - L₁ ω j₁) + L₃ ω z}) := measure_mono hcov
      _ ≤ ∑ z ∈ S₃, P {ω | c < (L₁ ω i₁ - L₁ ω j₁) + L₃ ω z} := measure_biUnion_finset_le _ _
      _ ≤ ∑ _z ∈ S₃, ENNReal.ofReal ((1 + (1 / 2) * a * c) * Real.exp (-a * c)) :=
          Finset.sum_le_sum hsingle
      _ = ENNReal.ofReal ((((j₃ - i₃).toNat + 1 : ℕ) : ℝ)
            * ((1 + (1 / 2) * a * c) * Real.exp (-a * c))) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (C₀ + (((j₃ - i₃).toNat + 1 : ℕ) : ℝ) * C₁) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hC₀ : 0 ≤ C₀ := by positivity
          have hle : (1 + (1 / 2) * a * c) * Real.exp (-a * c) ≤ C₁ := le_max_right _ _
          nlinarith [Nat.cast_nonneg (α := ℝ) ((j₃ - i₃).toNat + 1)]
  · have hind_2W : IndepFun (fun ω => L₂ ω i₂ - L₂ ω j₂)
        (fun ω => (L₁ ω i₁ - L₁ ω j₁) + Z₃ ω) P := by
      have hm_g : Measurable fun f2 : ℤ → ℝ => f2 i₂ - f2 j₂ :=
        (measurable_pi_apply i₂).sub (measurable_pi_apply j₂)
      have hm_h : Measurable fun p : (ℤ → ℝ) × (ℤ → ℝ) =>
          (p.1 i₁ - p.1 j₁) + S₃.sup' hne₃ p.2 :=
        (((measurable_pi_apply i₁).comp measurable_fst).sub
          ((measurable_pi_apply j₁).comp measurable_fst)).add (hm_sup3.comp measurable_snd)
      exact (indepFun_snd_fst_thd hmL₁ hmL₂ hmL₃ hind₁₂₃ hind₂₃).comp hm_g hm_h
    have hmEv : MeasurableSet {p : ℝ × ℝ | c < p.2 + p.1} :=
      measurableSet_lt measurable_const (measurable_snd.add measurable_fst)
    have hpre : {ω | c < (L₁ ω i₁ - L₁ ω j₁) + (L₂ ω i₂ - L₂ ω j₂) + Z₃ ω}
        = (fun ω => (L₂ ω i₂ - L₂ ω j₂, (L₁ ω i₁ - L₁ ω j₁) + Z₃ ω)) ⁻¹'
            {p : ℝ × ℝ | c < p.2 + p.1} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
    have hm2d : Measurable fun ω => L₂ ω i₂ - L₂ ω j₂ := (hmL₂z i₂).sub (hmL₂z j₂)
    rw [hpre, ← Measure.map_apply_of_aemeasurable (hm2d.prodMk hmW).aemeasurable hmEv,
      (indepFun_iff_map_prod_eq_prod_map_map hm2d.aemeasurable hmW.aemeasurable).1 hind_2W,
      Measure.prod_apply_symm hmEv]
    have hsec : ∀ w : ℝ, (P.map fun ω => L₂ ω i₂ - L₂ ω j₂)
          ((Prod.mk · w) ⁻¹' {p : ℝ × ℝ | c < p.2 + p.1})
        ≤ ENNReal.ofReal ((1 / 2) * Real.exp (-b * c)) * ENNReal.ofReal (Real.exp (b * w)) := by
      intro w
      have hset : (Prod.mk · w) ⁻¹' {p : ℝ × ℝ | c < p.2 + p.1} = Set.Ioi (c - w) := by
        ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioi]
        constructor <;> intro h <;> linarith
      rw [hset, Measure.map_apply hm2d measurableSet_Ioi]
      refine (expDiff_tail_le_half_exp hb (hL₂_law i₂) (hL₂_law j₂) (hL₂_iid.indepFun h2)
        (c - w)).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]; congr 3; ring
    have hW_mgf : ∫⁻ ω, ENNReal.ofReal (Real.exp (b * ((L₁ ω i₁ - L₁ ω j₁) + Z₃ ω))) ∂P
        ≤ ENNReal.ofReal ((a ^ 2 / (a ^ 2 - b ^ 2))
            * (1 + (((j₃ - i₃).toNat + 1 : ℕ) : ℝ) * (b / (a - b)))) := by
      have hpt : ∀ ω, ENNReal.ofReal (Real.exp (b * ((L₁ ω i₁ - L₁ ω j₁) + Z₃ ω)))
          = ENNReal.ofReal (Real.exp (b * (L₁ ω i₁ - L₁ ω j₁)))
            * ENNReal.ofReal (Real.exp (b * Z₃ ω)) := fun ω => by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
      simp_rw [hpt]
      have hm1 : Measurable fun ω => ENNReal.ofReal (Real.exp (b * (L₁ ω i₁ - L₁ ω j₁))) :=
        ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (measurable_const.mul ((hmL₁z i₁).sub (hmL₁z j₁))))
      have hm3 : Measurable fun ω => ENNReal.ofReal (Real.exp (b * Z₃ ω)) :=
        ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (measurable_const.mul hmZ₃))
      have hind13 : IndepFun (fun ω => ENNReal.ofReal (Real.exp (b * (L₁ ω i₁ - L₁ ω j₁))))
          (fun ω => ENNReal.ofReal (Real.exp (b * Z₃ ω))) P :=
        hind₁₂₃.comp
          (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
            (measurable_const.mul ((measurable_pi_apply i₁).sub (measurable_pi_apply j₁)))))
          (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
            (measurable_const.mul (hm_sup3.comp measurable_snd))))
      rw [lintegral_mul_indep' hm1 hm3 hind13]
      have h1_le : ∫⁻ ω, ENNReal.ofReal (Real.exp (b * (L₁ ω i₁ - L₁ ω j₁))) ∂P
          ≤ ENNReal.ofReal (a ^ 2 / (a ^ 2 - b ^ 2)) := by
        by_cases h1 : i₁ = j₁
        · subst h1
          simp only [sub_self, mul_zero, Real.exp_zero, ENNReal.ofReal_one, lintegral_const,
            measure_univ, mul_one]
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal ((one_le_div ha2b2).2 (by nlinarith))
        · exact (lintegral_exp_diff_eq ha hb.le hba (hL₁_law i₁) (hL₁_law j₁)
            (hL₁_iid.indepFun h1)).le
      have h3_le := lintegral_exp_finSup_le ha hb.le hba hmL₃z hL₃_law hij₃
      exact (mul_le_mul' h1_le h3_le).trans_eq (ENNReal.ofReal_mul (by positivity)).symm
    have hm_ew : Measurable fun w : ℝ => ENNReal.ofReal (Real.exp (b * w)) :=
      ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
    calc ∫⁻ w, (P.map fun ω => L₂ ω i₂ - L₂ ω j₂)
            ((Prod.mk · w) ⁻¹' {p : ℝ × ℝ | c < p.2 + p.1})
            ∂(P.map fun ω => (L₁ ω i₁ - L₁ ω j₁) + Z₃ ω)
        ≤ ∫⁻ w, ENNReal.ofReal ((1 / 2) * Real.exp (-b * c)) * ENNReal.ofReal (Real.exp (b * w))
            ∂(P.map fun ω => (L₁ ω i₁ - L₁ ω j₁) + Z₃ ω) := lintegral_mono hsec
      _ = ENNReal.ofReal ((1 / 2) * Real.exp (-b * c))
            * ∫⁻ ω, ENNReal.ofReal (Real.exp (b * ((L₁ ω i₁ - L₁ ω j₁) + Z₃ ω))) ∂P := by
          rw [lintegral_const_mul _ hm_ew, lintegral_map' hm_ew.aemeasurable hmW.aemeasurable]
      _ ≤ ENNReal.ofReal ((1 / 2) * Real.exp (-b * c))
            * ENNReal.ofReal ((a ^ 2 / (a ^ 2 - b ^ 2))
                * (1 + (((j₃ - i₃).toNat + 1 : ℕ) : ℝ) * (b / (a - b)))) :=
          mul_le_mul_right hW_mgf _
      _ ≤ ENNReal.ofReal (C₀ + (((j₃ - i₃).toNat + 1 : ℕ) : ℝ) * C₁) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hle : (1 / 2) * (a ^ 2 / (a ^ 2 - b ^ 2)) * (b / (a - b)) * Real.exp (-b * c) ≤ C₁ :=
            le_max_left _ _
          have hnn : 0 ≤ (((j₃ - i₃).toNat + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          dsimp only [C₀]; nlinarith

/-- **Linear-in-`(N₃ + 1)` single-tick tail bound for `X₁ + X₂ + Z₃ > y` (`b < a`):**
for `0 < b < a`, `L₁, L₃ ~ Exp(a)`, `L₂ ~ Exp(b)` mutually independent, `i₃ ≤ j₃`, `y : ℝ`. -/
theorem pos3_sup_single_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L₁ L₂ L₃ : Ω → ℤ → ℝ} {a b : ℝ} (hb : 0 < b) (hba : b < a)
    (hmL₁ : Measurable L₁) (hmL₂ : Measurable L₂) (hmL₃ : Measurable L₃)
    (hL₁_law : ∀ z, HasLaw (fun ω => L₁ ω z) (expMeasure a) P)
    (hL₂_law : ∀ z, HasLaw (fun ω => L₂ ω z) (expMeasure b) P)
    (hL₃_law : ∀ z, HasLaw (fun ω => L₃ ω z) (expMeasure a) P)
    (hind₁₂₃ : IndepFun L₁ (fun ω => (L₂ ω, L₃ ω)) P) (hind₂₃ : IndepFun L₂ L₃ P)
    {i₁ i₂ i₃ j₃ : ℤ} (hij₃ : i₃ ≤ j₃) (y : ℝ) :
    let S₃ := Finset.Icc i₃ j₃
    have hne₃ : S₃.Nonempty := Finset.nonempty_Icc.2 hij₃
    let Z₃ : Ω → ℝ := fun ω => S₃.sup' hne₃ (fun z => L₃ ω z)
    P {ω | y < L₁ ω i₁ + L₂ ω i₂ + Z₃ ω}
      ≤ ENNReal.ofReal ((a / (a - b)) * Real.exp (-b * y)
          + (((j₃ - i₃).toNat + 1 : ℕ) : ℝ)
              * ((a / (a - b)) * (b / (a - b)) * Real.exp (-b * y))) := by
  intro S₃ hne₃ Z₃
  have ha : 0 < a := hb.trans hba
  have hab : 0 < a - b := sub_pos.2 hba
  have hmL₁z : ∀ z, Measurable fun ω => L₁ ω z := fun z => (measurable_pi_apply z).comp hmL₁
  have hmL₂z : ∀ z, Measurable fun ω => L₂ ω z := fun z => (measurable_pi_apply z).comp hmL₂
  have hmL₃z : ∀ z, Measurable fun ω => L₃ ω z := fun z => (measurable_pi_apply z).comp hmL₃
  have hm_sup3 : Measurable fun f3 : ℤ → ℝ => S₃.sup' hne₃ f3 := measurable_finset_sup' S₃ hne₃
  have hmZ₃ : Measurable Z₃ := hm_sup3.comp hmL₃
  have hmW : Measurable fun ω => L₁ ω i₁ + Z₃ ω := (hmL₁z i₁).add hmZ₃
  have hind_2W : IndepFun (fun ω => L₂ ω i₂) (fun ω => L₁ ω i₁ + Z₃ ω) P :=
    (indepFun_snd_fst_thd hmL₁ hmL₂ hmL₃ hind₁₂₃ hind₂₃).comp (measurable_pi_apply i₂)
      (((measurable_pi_apply i₁).comp measurable_fst).add (hm_sup3.comp measurable_snd))
  have hmEv : MeasurableSet {p : ℝ × ℝ | y < p.2 + p.1} :=
    measurableSet_lt measurable_const (measurable_snd.add measurable_fst)
  have _ := isProbabilityMeasure_expMeasure hb
  have hpre : {ω | y < L₁ ω i₁ + L₂ ω i₂ + Z₃ ω}
      = (fun ω => (L₂ ω i₂, L₁ ω i₁ + Z₃ ω)) ⁻¹' {p : ℝ × ℝ | y < p.2 + p.1} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [hpre, ← Measure.map_apply_of_aemeasurable ((hmL₂z i₂).prodMk hmW).aemeasurable hmEv,
    (indepFun_iff_map_prod_eq_prod_map_map (hmL₂z i₂).aemeasurable hmW.aemeasurable).1 hind_2W,
    (hL₂_law i₂).map_eq, Measure.prod_apply_symm hmEv]
  have hsec : ∀ w : ℝ, expMeasure b ((Prod.mk · w) ⁻¹' {p : ℝ × ℝ | y < p.2 + p.1})
      ≤ ENNReal.ofReal (Real.exp (-b * y)) * ENNReal.ofReal (Real.exp (b * w)) := fun w => by
    have hset : (Prod.mk · w) ⁻¹' {p : ℝ × ℝ | y < p.2 + p.1} = Set.Ioi (y - w) := by
      ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioi]
      constructor <;> intro h <;> linarith
    rw [hset, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      show -b * y + b * w = -b * (y - w) by ring]
    by_cases hyw : 0 ≤ y - w
    · rw [expMeasure_Ioi_eq hb hyw]
    · push Not at hyw
      refine prob_le_one.trans ?_
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by nlinarith))
  have hm_ew : Measurable fun w : ℝ => ENNReal.ofReal (Real.exp (b * w)) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
  have hW_mgf : ∫⁻ ω, ENNReal.ofReal (Real.exp (b * (L₁ ω i₁ + Z₃ ω))) ∂P
      ≤ ENNReal.ofReal ((a / (a - b))
          * (1 + (((j₃ - i₃).toNat + 1 : ℕ) : ℝ) * (b / (a - b)))) := by
    have hpt : ∀ ω, ENNReal.ofReal (Real.exp (b * (L₁ ω i₁ + Z₃ ω)))
        = ENNReal.ofReal (Real.exp (b * L₁ ω i₁)) * ENNReal.ofReal (Real.exp (b * Z₃ ω)) :=
      fun ω => by rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
    simp_rw [hpt]
    have hm1 : Measurable fun ω => ENNReal.ofReal (Real.exp (b * L₁ ω i₁)) := hm_ew.comp (hmL₁z i₁)
    have hm3 : Measurable fun ω => ENNReal.ofReal (Real.exp (b * Z₃ ω)) := hm_ew.comp hmZ₃
    have hind13 : IndepFun (fun ω => ENNReal.ofReal (Real.exp (b * L₁ ω i₁)))
        (fun ω => ENNReal.ofReal (Real.exp (b * Z₃ ω))) P :=
      hind₁₂₃.comp (hm_ew.comp (measurable_pi_apply i₁))
        (hm_ew.comp (hm_sup3.comp measurable_snd))
    rw [lintegral_mul_indep' hm1 hm3 hind13]
    have h1 : ∫⁻ ω, ENNReal.ofReal (Real.exp (b * L₁ ω i₁)) ∂P = ENNReal.ofReal (a / (a - b)) := by
      rw [← lintegral_map' hm_ew.aemeasurable (hL₁_law i₁).aemeasurable, (hL₁_law i₁).map_eq]
      exact expMeasure_lintegral_exp_pos ha hba
    have h3 := lintegral_exp_finSup_le ha hb.le hba hmL₃z hL₃_law hij₃
    rw [h1]
    exact (mul_le_mul_right h3 _).trans_eq (ENNReal.ofReal_mul (div_nonneg ha.le hab.le)).symm
  calc ∫⁻ w, expMeasure b ((Prod.mk · w) ⁻¹' {p : ℝ × ℝ | y < p.2 + p.1})
          ∂(P.map fun ω => L₁ ω i₁ + Z₃ ω)
      ≤ ∫⁻ w, ENNReal.ofReal (Real.exp (-b * y)) * ENNReal.ofReal (Real.exp (b * w))
          ∂(P.map fun ω => L₁ ω i₁ + Z₃ ω) := lintegral_mono hsec
    _ = ENNReal.ofReal (Real.exp (-b * y))
          * ∫⁻ ω, ENNReal.ofReal (Real.exp (b * (L₁ ω i₁ + Z₃ ω))) ∂P := by
        rw [lintegral_const_mul _ hm_ew, lintegral_map' hm_ew.aemeasurable hmW.aemeasurable]
    _ ≤ ENNReal.ofReal (Real.exp (-b * y))
          * ENNReal.ofReal ((a / (a - b))
              * (1 + (((j₃ - i₃).toNat + 1 : ℕ) : ℝ) * (b / (a - b)))) :=
        mul_le_mul_right hW_mgf _
    _ = ENNReal.ofReal ((a / (a - b)) * Real.exp (-b * y)
          + (((j₃ - i₃).toNat + 1 : ℕ) : ℝ)
              * ((a / (a - b)) * (b / (a - b)) * Real.exp (-b * y))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]; congr 1; ring

/-- **Chernoff linear-in-`(N₃ + 1)` single-tick tail bound for `max(diff, pos - dgap)` at ANY
`0 < th < min a b` (handles `a = b`, used for `asymmetricWifi`!).** -/
theorem comb3_sup_chernoff_single_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L₁ L₂ L₃ : Ω → ℤ → ℝ} {a b th : ℝ} (hth0 : 0 < th)
    (hthab : th < a) (hthb : th < b)
    (hmL₁ : Measurable L₁) (hmL₂ : Measurable L₂) (hmL₃ : Measurable L₃)
    (hL₁_iid : iIndepFun (fun z ω => L₁ ω z) P)
    (hL₁_law : ∀ z, HasLaw (fun ω => L₁ ω z) (expMeasure a) P)
    (hL₂_iid : iIndepFun (fun z ω => L₂ ω z) P)
    (hL₂_law : ∀ z, HasLaw (fun ω => L₂ ω z) (expMeasure b) P)
    (hL₃_law : ∀ z, HasLaw (fun ω => L₃ ω z) (expMeasure a) P)
    (hind₁₂₃ : IndepFun L₁ (fun ω => (L₂ ω, L₃ ω)) P) (hind₂₃ : IndepFun L₂ L₃ P)
    {i₁ j₁ i₂ j₂ i₃ j₃ : ℤ} (hij₃ : i₃ ≤ j₃) (c dgap : ℝ) :
    let S₃ := Finset.Icc i₃ j₃
    have hne₃ : S₃.Nonempty := Finset.nonempty_Icc.2 hij₃
    let Z₃ : Ω → ℝ := fun ω => S₃.sup' hne₃ (fun z => L₃ ω z)
    let K_d := (a ^ 2 / (a ^ 2 - th ^ 2)) * (b ^ 2 / (b ^ 2 - th ^ 2)) * Real.exp (-th * c)
    let K_p := (a / (a - th)) * (b / (b - th)) * Real.exp (-th * (c + dgap))
    P {ω | c < max ((L₁ ω i₁ - L₁ ω j₁) + (L₂ ω i₂ - L₂ ω j₂) + Z₃ ω)
        (L₁ ω i₁ + L₂ ω i₂ + Z₃ ω - dgap)}
      ≤ ENNReal.ofReal ((K_d + K_p)
          + (((j₃ - i₃).toNat + 1 : ℕ) : ℝ) * ((K_d + K_p) * (th / (a - th)))) := by
  intro S₃ hne₃ Z₃ K_d K_p
  have ha : 0 < a := hth0.trans hthab
  have hb : 0 < b := hth0.trans hthb
  have hmL₁z : ∀ z, Measurable fun ω => L₁ ω z := fun z => (measurable_pi_apply z).comp hmL₁
  have hmL₂z : ∀ z, Measurable fun ω => L₂ ω z := fun z => (measurable_pi_apply z).comp hmL₂
  have hmL₃z : ∀ z, Measurable fun ω => L₃ ω z := fun z => (measurable_pi_apply z).comp hmL₃
  have hm_sup3 : Measurable fun f3 : ℤ → ℝ => S₃.sup' hne₃ f3 := measurable_finset_sup' S₃ hne₃
  have hmZ₃ : Measurable Z₃ := hm_sup3.comp hmL₃
  have hm_e : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (th * x)) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
  have hcov : {ω | c < max ((L₁ ω i₁ - L₁ ω j₁) + (L₂ ω i₂ - L₂ ω j₂) + Z₃ ω)
        (L₁ ω i₁ + L₂ ω i₂ + Z₃ ω - dgap)}
      ⊆ {ω | c < (L₁ ω i₁ - L₁ ω j₁) + (L₂ ω i₂ - L₂ ω j₂) + Z₃ ω}
        ∪ {ω | c + dgap < L₁ ω i₁ + L₂ ω i₂ + Z₃ ω} := fun ω hω => by
    simp only [Set.mem_ofPred_eq, Set.mem_union, lt_max_iff] at hω ⊢
    rcases hω with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by linarith)
  have hmarkov : ∀ (X : Ω → ℝ) (t : ℝ), Measurable X →
      P {ω | t < X ω} ≤ ENNReal.ofReal (Real.exp (-th * t))
        * ∫⁻ ω, ENNReal.ofReal (Real.exp (th * X ω)) ∂P := fun X t hmX => by
    have h1 := mul_meas_ge_le_lintegral₀ (μ := P) (hm_e.comp hmX).aemeasurable
      (ENNReal.ofReal (Real.exp (th * t)))
    have hsub : {ω | t < X ω} ⊆ {ω | ENNReal.ofReal (Real.exp (th * t))
        ≤ ENNReal.ofReal (Real.exp (th * X ω))} := fun ω hω =>
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith [show t < X ω from hω]))
    have hmul := (mul_le_mul_right (measure_mono hsub) _).trans h1
    have hinv : ENNReal.ofReal (Real.exp (-th * t)) * ENNReal.ofReal (Real.exp (th * t)) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
        show -th * t + th * t = 0 by ring, Real.exp_zero, ENNReal.ofReal_one]
    calc P {ω | t < X ω}
        = ENNReal.ofReal (Real.exp (-th * t))
            * (ENNReal.ofReal (Real.exp (th * t)) * P {ω | t < X ω}) := by
          rw [← mul_assoc, hinv, one_mul]
      _ ≤ ENNReal.ofReal (Real.exp (-th * t)) * ∫⁻ ω, ENNReal.ofReal (Real.exp (th * X ω)) ∂P :=
          mul_le_mul_right hmul _
  have hsplit3 : ∀ (f1 f2 f3 : (ℤ → ℝ) → ℝ), Measurable f1 → Measurable f2 → Measurable f3 →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (th * (f1 (L₁ ω) + f2 (L₂ ω) + f3 (L₃ ω)))) ∂P
        = (∫⁻ ω, ENNReal.ofReal (Real.exp (th * f1 (L₁ ω))) ∂P)
          * ((∫⁻ ω, ENNReal.ofReal (Real.exp (th * f2 (L₂ ω))) ∂P)
            * (∫⁻ ω, ENNReal.ofReal (Real.exp (th * f3 (L₃ ω))) ∂P)) := by
    intro f1 f2 f3 hf1 hf2 hf3
    have hpt1 : ∀ ω, ENNReal.ofReal (Real.exp (th * (f1 (L₁ ω) + f2 (L₂ ω) + f3 (L₃ ω))))
        = ENNReal.ofReal (Real.exp (th * f1 (L₁ ω)))
          * ENNReal.ofReal (Real.exp (th * (f2 (L₂ ω) + f3 (L₃ ω)))) := fun ω => by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
    have hpt2 : ∀ ω, ENNReal.ofReal (Real.exp (th * (f2 (L₂ ω) + f3 (L₃ ω))))
        = ENNReal.ofReal (Real.exp (th * f2 (L₂ ω)))
          * ENNReal.ofReal (Real.exp (th * f3 (L₃ ω))) := fun ω => by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
    have hm1 : Measurable fun ω => ENNReal.ofReal (Real.exp (th * f1 (L₁ ω))) :=
      hm_e.comp (hf1.comp hmL₁)
    have hm23 : Measurable fun ω => ENNReal.ofReal (Real.exp (th * (f2 (L₂ ω) + f3 (L₃ ω)))) :=
      hm_e.comp ((hf2.comp hmL₂).add (hf3.comp hmL₃))
    have hm2 : Measurable fun ω => ENNReal.ofReal (Real.exp (th * f2 (L₂ ω))) :=
      hm_e.comp (hf2.comp hmL₂)
    have hm3 : Measurable fun ω => ENNReal.ofReal (Real.exp (th * f3 (L₃ ω))) :=
      hm_e.comp (hf3.comp hmL₃)
    simp_rw [hpt1]
    rw [lintegral_mul_indep' hm1 hm23 (hind₁₂₃.comp (hm_e.comp hf1)
        (hm_e.comp ((hf2.comp measurable_fst).add (hf3.comp measurable_snd))))]
    simp_rw [hpt2]
    rw [lintegral_mul_indep' hm2 hm3 (hind₂₃.comp (hm_e.comp hf2) (hm_e.comp hf3))]
  have hZ3 := lintegral_exp_finSup_le ha hth0.le hthab hmL₃z hL₃_law hij₃
  have h1d : ∫⁻ ω, ENNReal.ofReal (Real.exp (th * (L₁ ω i₁ - L₁ ω j₁))) ∂P
      ≤ ENNReal.ofReal (a ^ 2 / (a ^ 2 - th ^ 2)) := by
    by_cases h1 : i₁ = j₁
    · subst h1
      simp only [sub_self, mul_zero, Real.exp_zero, ENNReal.ofReal_one, lintegral_const,
        measure_univ, mul_one]
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal ((one_le_div (by nlinarith)).2 (by nlinarith))
    · exact (lintegral_exp_diff_eq ha hth0.le hthab (hL₁_law i₁) (hL₁_law j₁)
        (hL₁_iid.indepFun h1)).le
  have h2d : ∫⁻ ω, ENNReal.ofReal (Real.exp (th * (L₂ ω i₂ - L₂ ω j₂))) ∂P
      ≤ ENNReal.ofReal (b ^ 2 / (b ^ 2 - th ^ 2)) := by
    by_cases h2 : i₂ = j₂
    · subst h2
      simp only [sub_self, mul_zero, Real.exp_zero, ENNReal.ofReal_one, lintegral_const,
        measure_univ, mul_one]
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal ((one_le_div (by nlinarith)).2 (by nlinarith))
    · exact (lintegral_exp_diff_eq hb hth0.le hthb (hL₂_law i₂) (hL₂_law j₂)
        (hL₂_iid.indepFun h2)).le
  have h1p : ∫⁻ ω, ENNReal.ofReal (Real.exp (th * L₁ ω i₁)) ∂P = ENNReal.ofReal (a / (a - th)) := by
    rw [← lintegral_map' hm_e.aemeasurable (hL₁_law i₁).aemeasurable, (hL₁_law i₁).map_eq]
    exact expMeasure_lintegral_exp_pos ha hthab
  have h2p : ∫⁻ ω, ENNReal.ofReal (Real.exp (th * L₂ ω i₂)) ∂P = ENNReal.ofReal (b / (b - th)) := by
    rw [← lintegral_map' hm_e.aemeasurable (hL₂_law i₂).aemeasurable, (hL₂_law i₂).map_eq]
    exact expMeasure_lintegral_exp_pos hb hthb
  have hpart_d : P {ω | c < (L₁ ω i₁ - L₁ ω j₁) + (L₂ ω i₂ - L₂ ω j₂) + Z₃ ω}
      ≤ ENNReal.ofReal (K_d * (1 + (((j₃ - i₃).toNat + 1 : ℕ) : ℝ) * (th / (a - th)))) := by
    refine (hmarkov (fun ω => (L₁ ω i₁ - L₁ ω j₁) + (L₂ ω i₂ - L₂ ω j₂) + Z₃ ω) c
      ((((hmL₁z i₁).sub (hmL₁z j₁)).add ((hmL₂z i₂).sub (hmL₂z j₂))).add hmZ₃)).trans ?_
    have hsp := hsplit3 (fun f => f i₁ - f j₁) (fun f => f i₂ - f j₂) (fun f => S₃.sup' hne₃ f)
      ((measurable_pi_apply i₁).sub (measurable_pi_apply j₁))
      ((measurable_pi_apply i₂).sub (measurable_pi_apply j₂)) hm_sup3
    rw [hsp]
    refine (mul_le_mul_right (mul_le_mul' h1d (mul_le_mul' h2d hZ3)) _).trans_eq ?_
    have ha2 : 0 < a ^ 2 - th ^ 2 := by nlinarith
    have hb2 : 0 < b ^ 2 - th ^ 2 := by nlinarith
    have hZ_nn : 0 ≤ 1 + (((j₃ - i₃).toNat + 1 : ℕ) : ℝ) * (th / (a - th)) := by
      have : 0 < a - th := sub_pos.2 hthab; positivity
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]; congr 1; dsimp only [K_d]; ring
  have hpart_p : P {ω | c + dgap < L₁ ω i₁ + L₂ ω i₂ + Z₃ ω}
      ≤ ENNReal.ofReal (K_p * (1 + (((j₃ - i₃).toNat + 1 : ℕ) : ℝ) * (th / (a - th)))) := by
    refine (hmarkov (fun ω => L₁ ω i₁ + L₂ ω i₂ + Z₃ ω) (c + dgap)
      (((hmL₁z i₁).add (hmL₂z i₂)).add hmZ₃)).trans ?_
    have hsp := hsplit3 (fun f => f i₁) (fun f => f i₂) (fun f => S₃.sup' hne₃ f)
      (measurable_pi_apply i₁) (measurable_pi_apply i₂) hm_sup3
    rw [hsp, h1p, h2p]
    refine (mul_le_mul_right (mul_le_mul_right (mul_le_mul_right hZ3 _) _) _).trans_eq ?_
    have hat : 0 < a - th := sub_pos.2 hthab
    have hbt : 0 < b - th := sub_pos.2 hthb
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]; congr 1; dsimp only [K_p]; ring
  have hKd_nn : 0 ≤ K_d := by
    have : 0 < a ^ 2 - th ^ 2 := by nlinarith
    have : 0 < b ^ 2 - th ^ 2 := by nlinarith
    positivity
  have hKp_nn : 0 ≤ K_p := by
    have : 0 < a - th := sub_pos.2 hthab
    have : 0 < b - th := sub_pos.2 hthb
    positivity
  have hZ_nn : 0 ≤ 1 + (((j₃ - i₃).toNat + 1 : ℕ) : ℝ) * (th / (a - th)) := by
    have : 0 < a - th := sub_pos.2 hthab; positivity
  calc P {ω | c < max ((L₁ ω i₁ - L₁ ω j₁) + (L₂ ω i₂ - L₂ ω j₂) + Z₃ ω)
          (L₁ ω i₁ + L₂ ω i₂ + Z₃ ω - dgap)}
      ≤ P {ω | c < (L₁ ω i₁ - L₁ ω j₁) + (L₂ ω i₂ - L₂ ω j₂) + Z₃ ω}
          + P {ω | c + dgap < L₁ ω i₁ + L₂ ω i₂ + Z₃ ω} :=
        (measure_mono hcov).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (K_d * (1 + (((j₃ - i₃).toNat + 1 : ℕ) : ℝ) * (th / (a - th))))
          + ENNReal.ofReal (K_p * (1 + (((j₃ - i₃).toNat + 1 : ℕ) : ℝ) * (th / (a - th)))) :=
        add_le_add hpart_d hpart_p
    _ = ENNReal.ofReal ((K_d + K_p)
          + (((j₃ - i₃).toNat + 1 : ℕ) : ℝ) * ((K_d + K_p) * (th / (a - th)))) := by
        rw [← ENNReal.ofReal_add (mul_nonneg hKd_nn hZ_nn) (mul_nonneg hKp_nn hZ_nn)]
        congr 1; ring

/-- **Two-component `comb2_sup` single-tick tail bound (`hybridWiredWifi`, no `L₁`):**
for `0 < b < a`, independent `L₂ ~ Exp(b)`, `L₃ ~ Exp(a)`, `i₃ ≤ j₃`, `0 ≤ c`. -/
theorem comb2_sup_single_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L₂ L₃ : Ω → ℤ → ℝ} {a b : ℝ} (hb : 0 < b) (hba : b < a)
    (hmL₂ : Measurable L₂) (hmL₃ : Measurable L₃)
    (hL₂_iid : iIndepFun (fun z ω => L₂ ω z) P)
    (hL₂_law : ∀ z, HasLaw (fun ω => L₂ ω z) (expMeasure b) P)
    (hL₃_law : ∀ z, HasLaw (fun ω => L₃ ω z) (expMeasure a) P)
    (hind₂₃ : IndepFun L₂ L₃ P) {i₂ j₂ i₃ j₃ : ℤ} (hij₃ : i₃ ≤ j₃) {c : ℝ} (hc : 0 ≤ c)
    (dgap : ℝ) :
    let S₃ := Finset.Icc i₃ j₃
    have hne₃ : S₃.Nonempty := Finset.nonempty_Icc.2 hij₃
    let Z₃ : Ω → ℝ := fun ω => S₃.sup' hne₃ (fun z => L₃ ω z)
    let C₀ := (1 / 2) * Real.exp (-b * c) + Real.exp (-b * (c + dgap))
    let C₁ := max ((1 / 2) * (b / (a - b)) * Real.exp (-b * c)) (Real.exp (-a * c))
        + (b / (a - b)) * Real.exp (-b * (c + dgap))
    P {ω | c < max ((L₂ ω i₂ - L₂ ω j₂) + Z₃ ω) (L₂ ω i₂ + Z₃ ω - dgap)}
      ≤ ENNReal.ofReal (C₀ + (((j₃ - i₃).toNat + 1 : ℕ) : ℝ) * C₁) := by
  intro S₃ hne₃ Z₃ C₀ C₁
  have ha : 0 < a := hb.trans hba
  have hab : 0 < a - b := sub_pos.2 hba
  have hmL₂z : ∀ z, Measurable fun ω => L₂ ω z := fun z => (measurable_pi_apply z).comp hmL₂
  have hmL₃z : ∀ z, Measurable fun ω => L₃ ω z := fun z => (measurable_pi_apply z).comp hmL₃
  have hm_sup3 : Measurable fun f3 : ℤ → ℝ => S₃.sup' hne₃ f3 := measurable_finset_sup' S₃ hne₃
  have hmZ₃ : Measurable Z₃ := hm_sup3.comp hmL₃
  have hm_ew : Measurable fun w : ℝ => ENNReal.ofReal (Real.exp (b * w)) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
  have hZ₃_mgf := lintegral_exp_finSup_le ha hb.le hba hmL₃z hL₃_law hij₃
  have hcov : {ω | c < max ((L₂ ω i₂ - L₂ ω j₂) + Z₃ ω) (L₂ ω i₂ + Z₃ ω - dgap)}
      ⊆ {ω | c < (L₂ ω i₂ - L₂ ω j₂) + Z₃ ω} ∪ {ω | c + dgap < L₂ ω i₂ + Z₃ ω} := fun ω hω => by
    simp only [Set.mem_ofPred_eq, Set.mem_union, lt_max_iff] at hω ⊢
    rcases hω with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by linarith)
  have hpart1 : P {ω | c < (L₂ ω i₂ - L₂ ω j₂) + Z₃ ω}
      ≤ ENNReal.ofReal ((1 / 2) * Real.exp (-b * c)
          + (((j₃ - i₃).toNat + 1 : ℕ) : ℝ)
              * max ((1 / 2) * (b / (a - b)) * Real.exp (-b * c)) (Real.exp (-a * c))) := by
    by_cases h2 : i₂ = j₂
    · subst h2
      have hsub : {ω | c < (L₂ ω i₂ - L₂ ω i₂) + Z₃ ω} ⊆ ⋃ z ∈ S₃, {ω | c < L₃ ω z} := by
        intro ω hω; simp only [Set.mem_ofPred_eq, sub_self, zero_add] at hω
        obtain ⟨z, hzS, hzeq⟩ := Finset.exists_mem_eq_sup' hne₃ (fun z => L₃ ω z)
        exact Set.mem_iUnion₂.2 ⟨z, hzS, by simpa [Z₃, hzeq] using hω⟩
      have hcard : S₃.card = (j₃ - i₃).toNat + 1 := by simp only [S₃, Int.card_Icc]; omega
      calc P {ω | c < (L₂ ω i₂ - L₂ ω i₂) + Z₃ ω}
          ≤ ∑ z ∈ S₃, P {ω | c < L₃ ω z} :=
            (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
        _ = ∑ _z ∈ S₃, ENNReal.ofReal (Real.exp (-a * c)) := Finset.sum_congr rfl fun z _ => by
            have heq : {ω | c < L₃ ω z} = (fun ω => L₃ ω z) ⁻¹' Set.Ioi c := rfl
            rw [heq, ← Measure.map_apply_of_aemeasurable (hL₃_law z).aemeasurable measurableSet_Ioi,
              (hL₃_law z).map_eq, expMeasure_Ioi_eq ha hc]
        _ = ENNReal.ofReal ((((j₃ - i₃).toNat + 1 : ℕ) : ℝ) * Real.exp (-a * c)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by
            have hle : Real.exp (-a * c) ≤ max ((1 / 2) * (b / (a - b)) * Real.exp (-b * c))
                (Real.exp (-a * c)) := le_max_right _ _
            have hnn : 0 ≤ (((j₃ - i₃).toNat + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
            nlinarith [Real.exp_pos (-b * c)])
    · have hind_d : IndepFun (fun ω => L₂ ω i₂ - L₂ ω j₂) Z₃ P :=
        hind₂₃.comp ((measurable_pi_apply i₂).sub (measurable_pi_apply j₂)) hm_sup3
      have hmEv : MeasurableSet {p : ℝ × ℝ | c < p.1 + p.2} :=
        measurableSet_lt measurable_const (measurable_fst.add measurable_snd)
      have hpre : {ω | c < (L₂ ω i₂ - L₂ ω j₂) + Z₃ ω}
          = (fun ω => (L₂ ω i₂ - L₂ ω j₂, Z₃ ω)) ⁻¹' {p : ℝ × ℝ | c < p.1 + p.2} := rfl
      have hm2d : Measurable fun ω => L₂ ω i₂ - L₂ ω j₂ := (hmL₂z i₂).sub (hmL₂z j₂)
      rw [hpre, ← Measure.map_apply_of_aemeasurable (hm2d.prodMk hmZ₃).aemeasurable hmEv,
        (indepFun_iff_map_prod_eq_prod_map_map hm2d.aemeasurable hmZ₃.aemeasurable).1 hind_d,
        Measure.prod_apply_symm hmEv]
      have hsec : ∀ w : ℝ, (P.map fun ω => L₂ ω i₂ - L₂ ω j₂)
            ((Prod.mk · w) ⁻¹' {p : ℝ × ℝ | c < p.1 + p.2})
          ≤ ENNReal.ofReal ((1 / 2) * Real.exp (-b * c)) * ENNReal.ofReal (Real.exp (b * w)) := by
        intro w
        have hset : (Prod.mk · w) ⁻¹' {p : ℝ × ℝ | c < p.1 + p.2} = Set.Ioi (c - w) := by
          ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioi]
          constructor <;> intro h <;> linarith
        rw [hset, Measure.map_apply hm2d measurableSet_Ioi]
        refine (expDiff_tail_le_half_exp hb (hL₂_law i₂) (hL₂_law j₂) (hL₂_iid.indepFun h2)
          (c - w)).trans_eq ?_
        rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]; congr 3; ring
      calc ∫⁻ w, (P.map fun ω => L₂ ω i₂ - L₂ ω j₂)
              ((Prod.mk · w) ⁻¹' {p : ℝ × ℝ | c < p.1 + p.2}) ∂(P.map Z₃)
          ≤ ∫⁻ w, ENNReal.ofReal ((1 / 2) * Real.exp (-b * c)) * ENNReal.ofReal (Real.exp (b * w))
              ∂(P.map Z₃) := lintegral_mono hsec
        _ = ENNReal.ofReal ((1 / 2) * Real.exp (-b * c))
              * ∫⁻ ω, ENNReal.ofReal (Real.exp (b * Z₃ ω)) ∂P := by
            rw [lintegral_const_mul _ hm_ew, lintegral_map' hm_ew.aemeasurable hmZ₃.aemeasurable]
        _ ≤ ENNReal.ofReal ((1 / 2) * Real.exp (-b * c))
              * ENNReal.ofReal (1 + (((j₃ - i₃).toNat + 1 : ℕ) : ℝ) * (b / (a - b))) :=
            mul_le_mul_right hZ₃_mgf _
        _ ≤ _ := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hle : (1 / 2) * (b / (a - b)) * Real.exp (-b * c)
                ≤ max ((1 / 2) * (b / (a - b)) * Real.exp (-b * c)) (Real.exp (-a * c)) :=
              le_max_left _ _
            have hnn : 0 ≤ (((j₃ - i₃).toNat + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
            nlinarith
  have hpart2 : P {ω | c + dgap < L₂ ω i₂ + Z₃ ω}
      ≤ ENNReal.ofReal (Real.exp (-b * (c + dgap))
          + (((j₃ - i₃).toNat + 1 : ℕ) : ℝ) * ((b / (a - b)) * Real.exp (-b * (c + dgap)))) := by
    have hind_p : IndepFun (fun ω => L₂ ω i₂) Z₃ P := hind₂₃.comp (measurable_pi_apply i₂) hm_sup3
    have hmEv : MeasurableSet {p : ℝ × ℝ | c + dgap < p.1 + p.2} :=
      measurableSet_lt measurable_const (measurable_fst.add measurable_snd)
    have _ := isProbabilityMeasure_expMeasure hb
    have hpre : {ω | c + dgap < L₂ ω i₂ + Z₃ ω}
        = (fun ω => (L₂ ω i₂, Z₃ ω)) ⁻¹' {p : ℝ × ℝ | c + dgap < p.1 + p.2} := rfl
    rw [hpre, ← Measure.map_apply_of_aemeasurable ((hmL₂z i₂).prodMk hmZ₃).aemeasurable hmEv,
      (indepFun_iff_map_prod_eq_prod_map_map (hmL₂z i₂).aemeasurable hmZ₃.aemeasurable).1 hind_p,
      (hL₂_law i₂).map_eq, Measure.prod_apply_symm hmEv]
    have hsec : ∀ w : ℝ, expMeasure b ((Prod.mk · w) ⁻¹' {p : ℝ × ℝ | c + dgap < p.1 + p.2})
        ≤ ENNReal.ofReal (Real.exp (-b * (c + dgap))) * ENNReal.ofReal (Real.exp (b * w)) := by
      intro w
      have hset : (Prod.mk · w) ⁻¹' {p : ℝ × ℝ | c + dgap < p.1 + p.2}
          = Set.Ioi (c + dgap - w) := by
        ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioi]
        constructor <;> intro h <;> linarith
      rw [hset, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
        show -b * (c + dgap) + b * w = -b * (c + dgap - w) by ring]
      by_cases hyw : 0 ≤ c + dgap - w
      · rw [expMeasure_Ioi_eq hb hyw]
      · push Not at hyw
        refine prob_le_one.trans ?_; rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by nlinarith))
    calc ∫⁻ w, expMeasure b ((Prod.mk · w) ⁻¹' {p : ℝ × ℝ | c + dgap < p.1 + p.2}) ∂(P.map Z₃)
        ≤ ∫⁻ w, ENNReal.ofReal (Real.exp (-b * (c + dgap))) * ENNReal.ofReal (Real.exp (b * w))
            ∂(P.map Z₃) := lintegral_mono hsec
      _ = ENNReal.ofReal (Real.exp (-b * (c + dgap)))
            * ∫⁻ ω, ENNReal.ofReal (Real.exp (b * Z₃ ω)) ∂P := by
          rw [lintegral_const_mul _ hm_ew, lintegral_map' hm_ew.aemeasurable hmZ₃.aemeasurable]
      _ ≤ ENNReal.ofReal (Real.exp (-b * (c + dgap)))
            * ENNReal.ofReal (1 + (((j₃ - i₃).toNat + 1 : ℕ) : ℝ) * (b / (a - b))) :=
          mul_le_mul_right hZ₃_mgf _
      _ = _ := by rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]; congr 1; ring
  calc P {ω | c < max ((L₂ ω i₂ - L₂ ω j₂) + Z₃ ω) (L₂ ω i₂ + Z₃ ω - dgap)}
      ≤ P {ω | c < (L₂ ω i₂ - L₂ ω j₂) + Z₃ ω} + P {ω | c + dgap < L₂ ω i₂ + Z₃ ω} :=
        (measure_mono hcov).trans (measure_union_le _ _)
    _ ≤ _ := (add_le_add hpart1 hpart2).trans_eq (by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; dsimp only [C₀, C₁]; ring)

/-- **Two-component `comb2` single-tick tail bound (`mixedSpeakerWifi`, no `L₃`):**
for `0 < b < a`, independent `L₁ ~ Exp(a)`, `L₂ ~ Exp(b)`, `0 ≤ c`. -/
theorem comb2_single_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L₁ L₂ : Ω → ℤ → ℝ} {a b : ℝ} (hb : 0 < b) (hba : b < a)
    (hmL₁ : Measurable L₁) (hmL₂ : Measurable L₂)
    (hL₁_iid : iIndepFun (fun z ω => L₁ ω z) P)
    (hL₁_law : ∀ z, HasLaw (fun ω => L₁ ω z) (expMeasure a) P)
    (hL₂_iid : iIndepFun (fun z ω => L₂ ω z) P)
    (hL₂_law : ∀ z, HasLaw (fun ω => L₂ ω z) (expMeasure b) P)
    (hind₁₂ : IndepFun L₁ L₂ P) {i₁ j₁ i₂ j₂ : ℤ} {c : ℝ} (hc : 0 ≤ c) (dgap : ℝ) :
    P {ω | c < max ((L₁ ω i₁ - L₁ ω j₁) + (L₂ ω i₂ - L₂ ω j₂)) (L₁ ω i₁ + L₂ ω i₂ - dgap)}
      ≤ ENNReal.ofReal (max ((1 / 2) * (a ^ 2 / (a ^ 2 - b ^ 2)) * Real.exp (-b * c))
            ((1 / 2) * Real.exp (-a * c))
          + (a / (a - b)) * Real.exp (-b * (c + dgap))) := by
  have ha : 0 < a := hb.trans hba
  have hab : 0 < a - b := sub_pos.2 hba
  have ha2b2 : 0 < a ^ 2 - b ^ 2 := by nlinarith
  have hmL₁z : ∀ z, Measurable fun ω => L₁ ω z := fun z => (measurable_pi_apply z).comp hmL₁
  have hmL₂z : ∀ z, Measurable fun ω => L₂ ω z := fun z => (measurable_pi_apply z).comp hmL₂
  have hm_ew : Measurable fun w : ℝ => ENNReal.ofReal (Real.exp (b * w)) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
  have hcov : {ω | c < max ((L₁ ω i₁ - L₁ ω j₁) + (L₂ ω i₂ - L₂ ω j₂)) (L₁ ω i₁ + L₂ ω i₂ - dgap)}
      ⊆ {ω | c < (L₁ ω i₁ - L₁ ω j₁) + (L₂ ω i₂ - L₂ ω j₂)}
        ∪ {ω | c + dgap < L₁ ω i₁ + L₂ ω i₂} := fun ω hω => by
    simp only [Set.mem_ofPred_eq, Set.mem_union, lt_max_iff] at hω ⊢
    rcases hω with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by linarith)
  have hpart1 : P {ω | c < (L₁ ω i₁ - L₁ ω j₁) + (L₂ ω i₂ - L₂ ω j₂)}
      ≤ ENNReal.ofReal (max ((1 / 2) * (a ^ 2 / (a ^ 2 - b ^ 2)) * Real.exp (-b * c))
          ((1 / 2) * Real.exp (-a * c))) := by
    by_cases h2 : i₂ = j₂
    · subst h2
      simp only [sub_self, add_zero]
      by_cases h1 : i₁ = j₁
      · subst h1
        have hemp : {ω | c < L₁ ω i₁ - L₁ ω i₁} = ∅ := Set.eq_empty_of_forall_notMem fun ω h => by
          simp only [Set.mem_ofPred_eq, sub_self] at h; linarith
        rw [hemp, measure_empty]; exact bot_le
      · exact (expDiff_tail_le_half_exp ha (hL₁_law i₁) (hL₁_law j₁) (hL₁_iid.indepFun h1) c).trans
          (ENNReal.ofReal_le_ofReal (le_max_right _ _))
    · have hind_d : IndepFun (fun ω => L₂ ω i₂ - L₂ ω j₂) (fun ω => L₁ ω i₁ - L₁ ω j₁) P :=
        hind₁₂.symm.comp ((measurable_pi_apply i₂).sub (measurable_pi_apply j₂))
          ((measurable_pi_apply i₁).sub (measurable_pi_apply j₁))
      have hmEv : MeasurableSet {p : ℝ × ℝ | c < p.2 + p.1} :=
        measurableSet_lt measurable_const (measurable_snd.add measurable_fst)
      have hpre : {ω | c < (L₁ ω i₁ - L₁ ω j₁) + (L₂ ω i₂ - L₂ ω j₂)}
          = (fun ω => (L₂ ω i₂ - L₂ ω j₂, L₁ ω i₁ - L₁ ω j₁)) ⁻¹'
              {p : ℝ × ℝ | c < p.2 + p.1} := rfl
      have hm2d : Measurable fun ω => L₂ ω i₂ - L₂ ω j₂ := (hmL₂z i₂).sub (hmL₂z j₂)
      have hm1d : Measurable fun ω => L₁ ω i₁ - L₁ ω j₁ := (hmL₁z i₁).sub (hmL₁z j₁)
      rw [hpre, ← Measure.map_apply_of_aemeasurable (hm2d.prodMk hm1d).aemeasurable hmEv,
        (indepFun_iff_map_prod_eq_prod_map_map hm2d.aemeasurable hm1d.aemeasurable).1 hind_d,
        Measure.prod_apply_symm hmEv]
      have hsec : ∀ w : ℝ, (P.map fun ω => L₂ ω i₂ - L₂ ω j₂)
            ((Prod.mk · w) ⁻¹' {p : ℝ × ℝ | c < p.2 + p.1})
          ≤ ENNReal.ofReal ((1 / 2) * Real.exp (-b * c)) * ENNReal.ofReal (Real.exp (b * w)) := by
        intro w
        have hset : (Prod.mk · w) ⁻¹' {p : ℝ × ℝ | c < p.2 + p.1} = Set.Ioi (c - w) := by
          ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioi]
          constructor <;> intro h <;> linarith
        rw [hset, Measure.map_apply hm2d measurableSet_Ioi]
        refine (expDiff_tail_le_half_exp hb (hL₂_law i₂) (hL₂_law j₂) (hL₂_iid.indepFun h2)
          (c - w)).trans_eq ?_
        rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]; congr 3; ring
      have h1_le : ∫⁻ ω, ENNReal.ofReal (Real.exp (b * (L₁ ω i₁ - L₁ ω j₁))) ∂P
          ≤ ENNReal.ofReal (a ^ 2 / (a ^ 2 - b ^ 2)) := by
        by_cases h1 : i₁ = j₁
        · subst h1
          simp only [sub_self, mul_zero, Real.exp_zero, ENNReal.ofReal_one, lintegral_const,
            measure_univ, mul_one]
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal ((one_le_div ha2b2).2 (by nlinarith))
        · exact (lintegral_exp_diff_eq ha hb.le hba (hL₁_law i₁) (hL₁_law j₁)
            (hL₁_iid.indepFun h1)).le
      calc ∫⁻ w, (P.map fun ω => L₂ ω i₂ - L₂ ω j₂)
              ((Prod.mk · w) ⁻¹' {p : ℝ × ℝ | c < p.2 + p.1}) ∂(P.map fun ω => L₁ ω i₁ - L₁ ω j₁)
          ≤ ∫⁻ w, ENNReal.ofReal ((1 / 2) * Real.exp (-b * c)) * ENNReal.ofReal (Real.exp (b * w))
              ∂(P.map fun ω => L₁ ω i₁ - L₁ ω j₁) := lintegral_mono hsec
        _ = ENNReal.ofReal ((1 / 2) * Real.exp (-b * c))
              * ∫⁻ ω, ENNReal.ofReal (Real.exp (b * (L₁ ω i₁ - L₁ ω j₁))) ∂P := by
            rw [lintegral_const_mul _ hm_ew, lintegral_map' hm_ew.aemeasurable hm1d.aemeasurable]
        _ ≤ ENNReal.ofReal ((1 / 2) * Real.exp (-b * c))
              * ENNReal.ofReal (a ^ 2 / (a ^ 2 - b ^ 2)) := mul_le_mul_right h1_le _
        _ ≤ _ := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans_eq' (by ring))
  have hpart2 : P {ω | c + dgap < L₁ ω i₁ + L₂ ω i₂}
      ≤ ENNReal.ofReal ((a / (a - b)) * Real.exp (-b * (c + dgap))) := by
    have hind_p : IndepFun (fun ω => L₂ ω i₂) (fun ω => L₁ ω i₁) P :=
      hind₁₂.symm.comp (measurable_pi_apply i₂) (measurable_pi_apply i₁)
    have hmEv : MeasurableSet {p : ℝ × ℝ | c + dgap < p.2 + p.1} :=
      measurableSet_lt measurable_const (measurable_snd.add measurable_fst)
    have _ := isProbabilityMeasure_expMeasure ha
    have _ := isProbabilityMeasure_expMeasure hb
    have hpre : {ω | c + dgap < L₁ ω i₁ + L₂ ω i₂}
        = (fun ω => (L₂ ω i₂, L₁ ω i₁)) ⁻¹' {p : ℝ × ℝ | c + dgap < p.2 + p.1} := rfl
    rw [hpre, ← Measure.map_apply_of_aemeasurable ((hmL₂z i₂).prodMk (hmL₁z i₁)).aemeasurable hmEv,
      (indepFun_iff_map_prod_eq_prod_map_map (hmL₂z i₂).aemeasurable (hmL₁z i₁).aemeasurable).1
        hind_p, (hL₂_law i₂).map_eq, (hL₁_law i₁).map_eq, Measure.prod_apply_symm hmEv]
    have hsec : ∀ w : ℝ, expMeasure b ((Prod.mk · w) ⁻¹' {p : ℝ × ℝ | c + dgap < p.2 + p.1})
        ≤ ENNReal.ofReal (Real.exp (-b * (c + dgap))) * ENNReal.ofReal (Real.exp (b * w)) := by
      intro w
      have hset : (Prod.mk · w) ⁻¹' {p : ℝ × ℝ | c + dgap < p.2 + p.1}
          = Set.Ioi (c + dgap - w) := by
        ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioi]
        constructor <;> intro h <;> linarith
      rw [hset, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
        show -b * (c + dgap) + b * w = -b * (c + dgap - w) by ring]
      by_cases hyw : 0 ≤ c + dgap - w
      · rw [expMeasure_Ioi_eq hb hyw]
      · push Not at hyw
        refine prob_le_one.trans ?_; rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by nlinarith))
    calc ∫⁻ w, expMeasure b ((Prod.mk · w) ⁻¹' {p : ℝ × ℝ | c + dgap < p.2 + p.1}) ∂(expMeasure a)
        ≤ ∫⁻ w, ENNReal.ofReal (Real.exp (-b * (c + dgap))) * ENNReal.ofReal (Real.exp (b * w))
            ∂(expMeasure a) := lintegral_mono hsec
      _ = ENNReal.ofReal (Real.exp (-b * (c + dgap))) * ENNReal.ofReal (a / (a - b)) := by
          rw [lintegral_const_mul _ hm_ew, expMeasure_lintegral_exp_pos ha hba]
      _ = ENNReal.ofReal ((a / (a - b)) * Real.exp (-b * (c + dgap))) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
  calc P {ω | c < max ((L₁ ω i₁ - L₁ ω j₁) + (L₂ ω i₂ - L₂ ω j₂)) (L₁ ω i₁ + L₂ ω i₂ - dgap)}
      ≤ P {ω | c < (L₁ ω i₁ - L₁ ω j₁) + (L₂ ω i₂ - L₂ ω j₂)}
          + P {ω | c + dgap < L₁ ω i₁ + L₂ ω i₂} :=
        (measure_mono hcov).trans (measure_union_le _ _)
    _ ≤ _ := (add_le_add hpart1 hpart2).trans_eq
        (ENNReal.ofReal_add (le_max_of_le_right (by positivity)) (by positivity)).symm

/-- **Combined `comb3_sup` single-tick tail bound (`wifi`, `stockSpeakerWifi`):**
combines `diff3_sup_single_tail_le` and `pos3_sup_single_tail_le`. -/
theorem comb3_sup_single_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L₁ L₂ L₃ : Ω → ℤ → ℝ} {a b : ℝ} (hb : 0 < b) (hba : b < a)
    (hmL₁ : Measurable L₁) (hmL₂ : Measurable L₂) (hmL₃ : Measurable L₃)
    (hL₁_iid : iIndepFun (fun z ω => L₁ ω z) P)
    (hL₁_law : ∀ z, HasLaw (fun ω => L₁ ω z) (expMeasure a) P)
    (hL₂_iid : iIndepFun (fun z ω => L₂ ω z) P)
    (hL₂_law : ∀ z, HasLaw (fun ω => L₂ ω z) (expMeasure b) P)
    (hL₃_law : ∀ z, HasLaw (fun ω => L₃ ω z) (expMeasure a) P)
    (hind₁₂₃ : IndepFun L₁ (fun ω => (L₂ ω, L₃ ω)) P) (hind₂₃ : IndepFun L₂ L₃ P)
    {i₁ j₁ i₂ j₂ i₃ j₃ : ℤ} (hij₃ : i₃ ≤ j₃) {c : ℝ} (hc : 0 ≤ c) (dgap : ℝ) :
    let S₃ := Finset.Icc i₃ j₃
    have hne₃ : S₃.Nonempty := Finset.nonempty_Icc.2 hij₃
    let Z₃ : Ω → ℝ := fun ω => S₃.sup' hne₃ (fun z => L₃ ω z)
    let t₀ := (1 / 2) * (a ^ 2 / (a ^ 2 - b ^ 2)) * Real.exp (-b * c)
        + (a / (a - b)) * Real.exp (-b * (c + dgap))
    let t₁ := max ((1 / 2) * (a ^ 2 / (a ^ 2 - b ^ 2)) * (b / (a - b)) * Real.exp (-b * c))
          ((1 + (1 / 2) * a * c) * Real.exp (-a * c))
        + (a / (a - b)) * (b / (a - b)) * Real.exp (-b * (c + dgap))
    P {ω | c < max ((L₁ ω i₁ - L₁ ω j₁) + (L₂ ω i₂ - L₂ ω j₂) + Z₃ ω)
        (L₁ ω i₁ + L₂ ω i₂ + Z₃ ω - dgap)}
      ≤ ENNReal.ofReal (t₀ + (((j₃ - i₃).toNat + 1 : ℕ) : ℝ) * t₁) := by
  intro S₃ hne₃ Z₃ t₀ t₁
  have hcov : {ω | c < max ((L₁ ω i₁ - L₁ ω j₁) + (L₂ ω i₂ - L₂ ω j₂) + Z₃ ω)
        (L₁ ω i₁ + L₂ ω i₂ + Z₃ ω - dgap)}
      ⊆ {ω | c < (L₁ ω i₁ - L₁ ω j₁) + (L₂ ω i₂ - L₂ ω j₂) + Z₃ ω}
        ∪ {ω | c + dgap < L₁ ω i₁ + L₂ ω i₂ + Z₃ ω} := fun ω hω => by
    simp only [Set.mem_ofPred_eq, Set.mem_union, lt_max_iff] at hω ⊢
    rcases hω with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by linarith)
  have h1 := diff3_sup_single_tail_le hb hba hmL₁ hmL₂ hmL₃ hL₁_iid hL₁_law hL₂_iid hL₂_law
    hL₃_law hind₁₂₃ hind₂₃ (i₁ := i₁) (j₁ := j₁) (i₂ := i₂) (j₂ := j₂) hij₃ hc
  have h2 := pos3_sup_single_tail_le hb hba hmL₁ hmL₂ hmL₃ hL₁_law hL₂_law hL₃_law hind₁₂₃ hind₂₃
    (i₁ := i₁) (i₂ := i₂) hij₃ (c + dgap)
  have ha : 0 < a := hb.trans hba
  have hab : 0 < a - b := sub_pos.2 hba
  have ha2b2 : 0 < a ^ 2 - b ^ 2 := by nlinarith
  calc P {ω | c < max ((L₁ ω i₁ - L₁ ω j₁) + (L₂ ω i₂ - L₂ ω j₂) + Z₃ ω)
          (L₁ ω i₁ + L₂ ω i₂ + Z₃ ω - dgap)}
      ≤ P {ω | c < (L₁ ω i₁ - L₁ ω j₁) + (L₂ ω i₂ - L₂ ω j₂) + Z₃ ω}
          + P {ω | c + dgap < L₁ ω i₁ + L₂ ω i₂ + Z₃ ω} :=
        (measure_mono hcov).trans (measure_union_le _ _)
    _ ≤ _ := (add_le_add h1 h2).trans_eq (by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; dsimp only [t₀, t₁]; ring)

end CombSingleTick

end Unisono.Solutions.Adaptive
