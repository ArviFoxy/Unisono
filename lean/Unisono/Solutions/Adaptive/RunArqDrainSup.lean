/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunArqDrainMgf

/-!
# Stride `sup`-RX Jitter Bounds and Weighted `MaskInvariant` Coupling

Weighted exponential-moment bounds for `MaskInvariant` processes, continuous
summation-by-parts coupling (`measure_maskInv_add_real_gt_le`), and the exact
stride-`K` sub-product bound for `sup`-RX redrawn 3-jitter tails.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-! ## Section 3 — `sup`-RX Redrawn 3-Jitter Stride Bound & Weighted `MaskInvariant` Coupling -/

section SupJitterAndWeightedMaskInv

variable {H : Type} {R : ℕ}

/-- Closed-form positive 3-exponential tail (`posExp3Tail`):
`min 1 ((1 + a * x) * exp (-a * x) + (a / (a - b)) ^ 2 * exp (-b * x))`. -/
def posExp3Tail (a b x : ℝ) : ℝ :=
  min 1 ((1 + a * x) * Real.exp (-a * x) + (a / (a - b)) ^ 2 * Real.exp (-b * x))

theorem posExp3Tail_nonneg {a b x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) : 0 ≤ posExp3Tail a b x :=
  le_min zero_le_one (by positivity)

/-- **Exact first moment of `poissonMeasure lam` (`lintegral_poisson_add_one`):**
`∫⁻ n, (n + 1 : ℝ≥0∞) ∂(poissonMeasure lam) = ENNReal.ofReal (1 + (lam : ℝ))`. -/
theorem lintegral_poisson_add_one (lam : ℝ≥0) :
    ∫⁻ n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) ∂(poissonMeasure lam)
      = ENNReal.ofReal (1 + (lam : ℝ)) := by
  rw [lintegral_countable']
  simp_rw [poissonMeasure_singleton]
  have hterm2 : ∑' n : ℕ,
        ENNReal.ofReal (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ n / (n.factorial : ℝ)) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      (hasSum_one_poissonMeasure lam).summable, (hasSum_one_poissonMeasure lam).tsum_eq,
      ENNReal.ofReal_one]
  have hsplit : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞)
        * ENNReal.ofReal (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ n / (n.factorial : ℝ))
      = ENNReal.ofReal ((n : ℝ) * (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ n / (n.factorial : ℝ)))
        + ENNReal.ofReal (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ n / (n.factorial : ℝ)) := fun n => by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_add,
      Nat.cast_one, add_mul, one_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  simp_rw [hsplit]
  rw [tsum_add]
  have hterm1 : ∑' n : ℕ,
        ENNReal.ofReal ((n : ℝ) * (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ n / (n.factorial : ℝ)))
      = ENNReal.ofReal (lam : ℝ) := by
    rw [tsum_eq_zero_add' CompleteLattice.summable]
    simp only [Nat.cast_zero, zero_mul, ENNReal.ofReal_zero, zero_add]
    have hshift : ∀ k : ℕ,
        ENNReal.ofReal (((k + 1 : ℕ) : ℝ)
          * (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)))
        = ENNReal.ofReal (lam : ℝ)
          * ENNReal.ofReal (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ k / (k.factorial : ℝ)) := by
      intro k
      rw [← ENNReal.ofReal_mul lam.coe_nonneg]
      congr 1
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero k)
      field_simp [hk1]
    simp_rw [hshift, ENNReal.tsum_mul_left, hterm2, mul_one]
  rw [hterm1, hterm2, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add lam.coe_nonneg zero_le_one,
    add_comm]

open Classical in
/-- **Weighted set-restricted `MaskInvariant` coupling with variable-set `ChosenMessages`**
(`lintegral_set_exp_weighted_sum_of_maskInv_le`):
generalizes `lintegral_set_exp_sum_of_maskInv_vary_le` to arbitrary per-item nonnegative weights
`wt : κ → ℝ`:
`∫⁻ ω in D ⁻¹' F, ofReal (exp (θ * ∑ a ∈ S, if D ω ∈ (x a).sentIn univ (A a) then wt a else 0)) ∂P`
`≤ P (D ⁻¹' F) * ∏ a ∈ S, (1 + p a * ofReal (exp (θ * wt a) - 1))`. -/
theorem lintegral_set_exp_weighted_sum_of_maskInv_le [Finite H] [DecidableEq H]
    {m : Told H R} {f : Member m} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw H R} {T : Type} [LinearOrder T] [Countable T]
    {q : T → Draw H R → H × H → ℕ}
    (hD : Prior m f P D) (hq : ∀ t, KnownAt (q t) Set.univ) (hqm : ∀ t, Measurable (q t))
    (hmono : ∀ d, Monotone fun t => q t d) {κ : Type} [DecidableEq κ] (x : κ → ChosenMessage q)
    (hdis : ∀ a b, a ≠ b → ∀ t, Disjoint ((x a).isAt t) ((x b).isAt t))
    {A : κ → Set (ℝ × Bool)} (hA : ∀ a, MeasurableSet (A a))
    {p : κ → ℝ≥0∞} (hp : ∀ a, drawLaw f (x a).link (A a) ≤ p a)
    {wt : κ → ℝ} (hwt : ∀ a, 0 ≤ wt a)
    {F : Set (Draw H R)} (hF : MaskInvariant F) (S : Finset κ) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫⁻ ω in D ⁻¹' F, ENNReal.ofReal (Real.exp (θ * ∑ a ∈ S,
        if D ω ∈ (x a).sentIn Set.univ (A a) then wt a else 0)) ∂P
      ≤ P (D ⁻¹' F) * ∏ a ∈ S, (1 + p a * ENNReal.ofReal (Real.exp (θ * wt a) - 1)) := by
  let c : κ → ℝ≥0∞ := fun a => ENNReal.ofReal (Real.exp (θ * wt a) - 1)
  have he1 : ∀ a, 0 ≤ Real.exp (θ * wt a) - 1 := fun a =>
    sub_nonneg.2 (Real.one_le_exp (mul_nonneg hθ (hwt a)))
  have hsentM : ∀ a, MeasurableSet ((x a).sentIn Set.univ (A a)) := fun a => by
    have heq : (x a).sentIn Set.univ (A a)
        = ⋃ t : T, (x a).isAt t ∩ {d | drawOf (x a).link (q t d (x a).link) d ∈ A a} := by
      ext d; simp [ChosenMessage.sentIn]
    rw [heq]
    refine MeasurableSet.iUnion fun t => ((x a).known t).measurable.inter ?_
    have hdraw : Measurable fun d : Draw H R => drawOf (x a).link (q t d (x a).link) d :=
      (measurable_from_prod_countable_left (f := fun z : Draw H R × ℕ =>
        drawOf (x a).link z.2 z.1) fun n => measurable_drawOf (x a).link n).comp
        (measurable_id.prodMk ((measurable_pi_apply (x a).link).comp (hqm t)))
    exact hdraw (hA a)
  have hprod_eq : ∀ ω, (D ⁻¹' F).indicator (fun ω => ENNReal.ofReal (Real.exp (θ * ∑ a ∈ S,
          if D ω ∈ (x a).sentIn Set.univ (A a) then wt a else 0))) ω
      = ∑ U ∈ S.powerset, (∏ a ∈ U, c a)
          * (D ⁻¹' (F ∩ ⋂ a ∈ U, (x a).sentIn Set.univ (A a))).indicator
              (fun _ => (1 : ℝ≥0∞)) ω := fun ω => by
    have h1 : ENNReal.ofReal (Real.exp (θ * ∑ a ∈ S,
          if D ω ∈ (x a).sentIn Set.univ (A a) then wt a else 0))
        = ∏ a ∈ S, (1 + (D ⁻¹' (x a).sentIn Set.univ (A a)).indicator (fun _ => c a) ω) := by
      rw [Finset.mul_sum, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
      refine Finset.prod_congr rfl fun a _ => ?_
      by_cases ha : D ω ∈ (x a).sentIn Set.univ (A a)
      · rw [ite_eq_left ha,
          Set.indicator_of_mem (show ω ∈ D ⁻¹' (x a).sentIn Set.univ (A a) from ha),
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (he1 a), add_sub_cancel]
      · rw [ite_eq_right ha,
          Set.indicator_of_notMem (show ω ∉ D ⁻¹' (x a).sentIn Set.univ (A a) from ha), mul_zero,
          Real.exp_zero, ENNReal.ofReal_one, add_zero]
    by_cases hωF : D ω ∈ F
    · rw [Set.indicator_of_mem (show ω ∈ D ⁻¹' F from hωF), h1, Finset.prod_one_add]
      refine Finset.sum_congr rfl fun U _ => ?_
      by_cases hU : D ω ∈ ⋂ a ∈ U, (x a).sentIn Set.univ (A a)
      · have hmem : ω ∈ D ⁻¹' (F ∩ ⋂ a ∈ U, (x a).sentIn Set.univ (A a)) := ⟨hωF, hU⟩
        rw [Set.indicator_of_mem hmem, mul_one]
        exact Finset.prod_congr rfl fun a ha =>
          Set.indicator_of_mem (show ω ∈ D ⁻¹' (x a).sentIn Set.univ (A a) from
            Set.mem_iInter₂.1 hU a ha) _
      · have hnot : ω ∉ D ⁻¹' (F ∩ ⋂ a ∈ U, (x a).sentIn Set.univ (A a)) := fun h => hU h.2
        rw [Set.indicator_of_notMem hnot, mul_zero]
        simp only [Set.mem_iInter, not_forall] at hU
        obtain ⟨a₀, ha₀, hna⟩ := hU
        exact Finset.prod_eq_zero ha₀
          (Set.indicator_of_notMem (show ω ∉ D ⁻¹' (x a₀).sentIn Set.univ (A a₀) from hna) _)
    · rw [Set.indicator_of_notMem (show ω ∉ D ⁻¹' F from hωF)]
      exact (Finset.sum_eq_zero fun U _ => by
        rw [Set.indicator_of_notMem (fun (h : ω ∈ D ⁻¹' (F ∩ _)) => hωF h.1), mul_zero]).symm
  have hF_nm : NullMeasurableSet (D ⁻¹' F) P := hD.aemeasurable.nullMeasurable hF.1
  rw [← lintegral_indicator₀ hF_nm]
  simp_rw [hprod_eq]
  have hUm : ∀ U : Finset κ,
      NullMeasurableSet (D ⁻¹' (F ∩ ⋂ a ∈ U, (x a).sentIn Set.univ (A a))) P := fun U =>
    hD.aemeasurable.nullMeasurable
      (hF.1.inter (Finset.measurableSet_biInter U fun a _ => hsentM a))
  have hsum_aem : ∀ (Tset : Finset (Finset κ)) (g : Finset κ → Ω → ℝ≥0∞),
      (∀ U ∈ Tset, AEMeasurable (g U) P) →
      ∫⁻ ω, (∑ U ∈ Tset, g U ω) ∂P = ∑ U ∈ Tset, ∫⁻ ω, g U ω ∂P := by
    intro Tset g hg
    induction Tset using Finset.induction_on with
    | empty => simp
    | @insert U Tset hU ih =>
      simp_rw [Finset.sum_insert hU]
      rw [lintegral_add_left' (hg U (Finset.mem_insert_self U Tset)),
        ih fun V hV => hg V (Finset.mem_insert_of_mem hV)]
  rw [hsum_aem S.powerset (fun U ω => (∏ a ∈ U, c a)
      * (D ⁻¹' (F ∩ ⋂ a ∈ U, (x a).sentIn Set.univ (A a))).indicator (fun _ => (1 : ℝ≥0∞)) ω)
    fun U _ => aemeasurable_const.mul (aemeasurable_const.indicator₀ (hUm U))]
  calc ∑ U ∈ S.powerset, ∫⁻ ω, (∏ a ∈ U, c a)
          * (D ⁻¹' (F ∩ ⋂ a ∈ U, (x a).sentIn Set.univ (A a))).indicator
              (fun _ => (1 : ℝ≥0∞)) ω ∂P
      = ∑ U ∈ S.powerset, (∏ a ∈ U, c a)
          * P (D ⁻¹' (F ∩ ⋂ a ∈ U, (x a).sentIn Set.univ (A a))) := by
        refine Finset.sum_congr rfl fun U _ => ?_
        rw [lintegral_const_mul'' _ (aemeasurable_const.indicator₀ (hUm U)),
          lintegral_indicator₀ (hUm U), setLIntegral_one]
    _ ≤ ∑ U ∈ S.powerset, (∏ a ∈ U, c a) * (P (D ⁻¹' F) * ∏ a ∈ U, p a) := by
        refine Finset.sum_le_sum fun U _ => mul_le_mul_right ?_ _
        have hset : D ⁻¹' (F ∩ ⋂ a ∈ U, (x a).sentIn Set.univ (A a))
            = {ω | D ω ∈ F ∧ ∀ a ∈ U, D ω ∈ (x a).sentIn Set.univ (A a)} := by
          ext ω; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
        rw [hset]
        exact measure_chosen_sentIn_vary_le hD hq hqm hmono x hdis hA hp U hF
    _ = P (D ⁻¹' F) * ∑ U ∈ S.powerset, ∏ a ∈ U, (p a * c a) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun U _ => ?_
        rw [Finset.prod_mul_distrib]; ac_rfl
    _ = P (D ⁻¹' F) * ∏ a ∈ S, (1 + p a * c a) := by
        rw [Finset.prod_one_add (f := fun a => p a * c a) S]

/-- **Continuous summation-by-parts coupling of a `MaskInvariant` exponential tail with a
conditionally exponential-tailed real random variable** (`measure_maskInv_add_real_gt_le`):
if `X = X₀ ∘ D` is `MaskInvariant` with `∀ x, P {ω | x < X ω} ≤ ofReal (C_X * exp (-s * x))`
(`0 < s`), and `Y : Ω → ℝ` satisfies for every `MaskInvariant` set `F` and every `y ≥ 0`:
`P (D ⁻¹' F ∩ {ω | y < Y ω}) ≤ P (D ⁻¹' F) * ofReal (M_Y * exp (-θ * y))` (`s < θ`),
then for every step `h > 0` and threshold `T : ℝ`:
`P {ω | T < X ω + Y ω} ≤ ofReal (C_X * exp (-s * T) * (1 + M_Y * exp (s * h) * (1 - exp (-θ * h))`
`/ (1 - exp (-(θ - s) * h))))`. -/
theorem measure_maskInv_add_real_gt_le [Finite H] [DecidableEq H] {m : Told H R} {f : Member m}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Ω → Draw H R} (hD : Prior m f P D)
    {X₀ : Draw H R → ℝ} (hmX₀ : Measurable X₀) (hX₀_mask : ∀ c d, X₀ (maskDraw c d) = X₀ d)
    {Y : Ω → ℝ} {C_X s θ M_Y h T : ℝ} (hCX : 0 ≤ C_X) (hs : 0 < s) (hsθ : s < θ)
    (hMY : 0 ≤ M_Y) (hh : 0 < h)
    (hX_tail : ∀ x : ℝ, P {ω | x < X₀ (D ω)} ≤ ENNReal.ofReal (C_X * Real.exp (-s * x)))
    (hY_tail : ∀ (F : Set (Draw H R)), MaskInvariant F → ∀ y : ℝ, 0 ≤ y →
      P (D ⁻¹' F ∩ {ω | y < Y ω}) ≤ P (D ⁻¹' F) * ENNReal.ofReal (M_Y * Real.exp (-θ * y))) :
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
  have hFm : ∀ c, MaskInvariant (F_slice c) := fun c =>
    ⟨(measurableSet_lt measurable_const hmX₀).inter (measurableSet_le hmX₀ measurable_const),
      fun cfg d => by simp only [F_slice, Set.mem_ofPred_eq, hX₀_mask]⟩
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
    · right
      push Not at h0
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
    have h1 := hY_tail (F_slice c) (hFm c) ((c : ℝ) * h) (mul_nonneg (Nat.cast_nonneg c) hh.le)
    refine h1.trans_eq ?_
    rw [ENNReal.ofReal_mul hMY, show -θ * ((c : ℝ) * h) = -θ * h * (c : ℝ) by ring]
    ac_rfl
  set θh : ℝ := θ * h
  set sh : ℝ := s * h
  have hθh : 0 < θh := mul_pos hθ0 hh
  have hgap : 0 < θh - sh := by dsimp only [θh, sh]; nlinarith
  set r : ℝ := Real.exp (-(θh - sh))
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h1mr : 0 < 1 - r := sub_pos.2 hr1
  -- Summation by parts on `∑_{c < N} exp(-θh * c) * P (Dc c)`!
  have hpart_sum : ∀ N : ℕ,
      ∑ c ∈ Finset.range N, ENNReal.ofReal (Real.exp (-θh * (c : ℝ))) * P (Dc c)
        ≤ ENNReal.ofReal (C_X * Real.exp (-s * T) * Real.exp sh
            * ((1 - Real.exp (-θh)) / (1 - r))) := by
    intro N
    have hsbp : ∀ n : ℕ,
        ∑ c ∈ Finset.range n, ENNReal.ofReal (Real.exp (-θh * (c : ℝ))) * P (Dc c)
          ≤ ENNReal.ofReal (Real.exp (-θh * (n : ℝ))) * P (A n)
            + ∑ c ∈ Finset.range n,
                ENNReal.ofReal (Real.exp (-θh * (c : ℝ)) - Real.exp (-θh * ((c + 1 : ℕ) : ℝ)))
                  * P (A (c + 1)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hstep_w : ENNReal.ofReal (Real.exp (-θh * (n : ℝ)))
            = ENNReal.ofReal (Real.exp (-θh * (n : ℝ)) - Real.exp (-θh * ((n + 1 : ℕ) : ℝ)))
              + ENNReal.ofReal (Real.exp (-θh * ((n + 1 : ℕ) : ℝ))) := by
          have hle : Real.exp (-θh * ((n + 1 : ℕ) : ℝ)) ≤ Real.exp (-θh * (n : ℝ)) :=
            Real.exp_le_exp.2 (by push_cast; nlinarith)
          rw [← ENNReal.ofReal_add (sub_nonneg.2 hle) (Real.exp_pos _).le, sub_add_cancel]
        calc (∑ c ∈ Finset.range n, ENNReal.ofReal (Real.exp (-θh * (c : ℝ))) * P (Dc c))
                + ENNReal.ofReal (Real.exp (-θh * (n : ℝ))) * P (Dc n)
            ≤ (ENNReal.ofReal (Real.exp (-θh * (n : ℝ))) * P (A n)
                  + ∑ c ∈ Finset.range n,
                      ENNReal.ofReal (Real.exp (-θh * (c : ℝ)) - Real.exp (-θh * ((c + 1 : ℕ) : ℝ)))
                        * P (A (c + 1)))
                + ENNReal.ofReal (Real.exp (-θh * (n : ℝ))) * P (Dc n) := add_le_add ih le_rfl
          _ = ENNReal.ofReal (Real.exp (-θh * (n : ℝ))) * (P (Dc n) + P (A n))
                + ∑ c ∈ Finset.range n,
                    ENNReal.ofReal (Real.exp (-θh * (c : ℝ)) - Real.exp (-θh * ((c + 1 : ℕ) : ℝ)))
                      * P (A (c + 1)) := by rw [mul_add]; ac_rfl
          _ = ENNReal.ofReal (Real.exp (-θh * (n : ℝ))) * P (A (n + 1))
                + ∑ c ∈ Finset.range n,
                    ENNReal.ofReal (Real.exp (-θh * (c : ℝ)) - Real.exp (-θh * ((c + 1 : ℕ) : ℝ)))
                      * P (A (c + 1)) := by rw [hPD n]
          _ = ENNReal.ofReal (Real.exp (-θh * ((n + 1 : ℕ) : ℝ))) * P (A (n + 1))
                + (∑ c ∈ Finset.range n,
                    ENNReal.ofReal (Real.exp (-θh * (c : ℝ)) - Real.exp (-θh * ((c + 1 : ℕ) : ℝ)))
                      * P (A (c + 1))
                  + ENNReal.ofReal (Real.exp (-θh * (n : ℝ)) - Real.exp (-θh * ((n + 1 : ℕ) : ℝ)))
                      * P (A (n + 1))) := by rw [hstep_w, add_mul]; ac_rfl
    have hPA_le : ∀ k : ℕ, P (A k)
        ≤ ENNReal.ofReal (C_X * Real.exp (-s * T) * Real.exp (sh * (k : ℝ))) := fun k => by
      refine (hX_tail (T - (k : ℝ) * h)).trans_eq ?_
      congr 1; rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp only [sh]; ring
    have ha_ge : 1 - r ≤ 1 - Real.exp (-θh) := by
      have : Real.exp (-θh) ≤ r := Real.exp_le_exp.2 (by dsimp only [θh, sh]; nlinarith)
      linarith
    have h1me_nn : 0 ≤ 1 - Real.exp (-θh) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
    calc ∑ c ∈ Finset.range N, ENNReal.ofReal (Real.exp (-θh * (c : ℝ))) * P (Dc c)
        ≤ ENNReal.ofReal (Real.exp (-θh * (N : ℝ)))
              * ENNReal.ofReal (C_X * Real.exp (-s * T) * Real.exp (sh * (N : ℝ)))
          + ∑ c ∈ Finset.range N,
              ENNReal.ofReal (Real.exp (-θh * (c : ℝ)) - Real.exp (-θh * ((c + 1 : ℕ) : ℝ)))
                * ENNReal.ofReal (C_X * Real.exp (-s * T) * Real.exp (sh * ((c + 1 : ℕ) : ℝ))) :=
          (hsbp N).trans (add_le_add (mul_le_mul_right (hPA_le N) _)
            (Finset.sum_le_sum fun c _ => mul_le_mul_right (hPA_le (c + 1)) _))
      _ ≤ ENNReal.ofReal (C_X * Real.exp (-s * T) * Real.exp sh
            * (r ^ N + (1 - Real.exp (-θh)) * ∑ c ∈ Finset.range N, r ^ c)) := by
          have hfirst : ENNReal.ofReal (Real.exp (-θh * (N : ℝ)))
              * ENNReal.ofReal (C_X * Real.exp (-s * T) * Real.exp (sh * (N : ℝ)))
              ≤ ENNReal.ofReal (C_X * Real.exp (-s * T) * Real.exp sh * r ^ N) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
            refine ENNReal.ofReal_le_ofReal ?_
            have hrN : r ^ N = Real.exp (-θh * (N : ℝ)) * Real.exp (sh * (N : ℝ)) := by
              rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring
            have hesh : 1 ≤ Real.exp sh := Real.one_le_exp (by positivity)
            rw [hrN]
            have hnn : 0 ≤ C_X * Real.exp (-s * T)
                * (Real.exp (-θh * (N : ℝ)) * Real.exp (sh * (N : ℝ))) := by positivity
            nlinarith
          have hrest : ∑ c ∈ Finset.range N,
                ENNReal.ofReal (Real.exp (-θh * (c : ℝ)) - Real.exp (-θh * ((c + 1 : ℕ) : ℝ)))
                  * ENNReal.ofReal (C_X * Real.exp (-s * T) * Real.exp (sh * ((c + 1 : ℕ) : ℝ)))
              = ENNReal.ofReal (C_X * Real.exp (-s * T) * Real.exp sh
                  * ((1 - Real.exp (-θh)) * ∑ c ∈ Finset.range N, r ^ c)) := by
            have hterm_eq : ∀ c ∈ Finset.range N,
                ENNReal.ofReal (Real.exp (-θh * (c : ℝ)) - Real.exp (-θh * ((c + 1 : ℕ) : ℝ)))
                  * ENNReal.ofReal (C_X * Real.exp (-s * T) * Real.exp (sh * ((c + 1 : ℕ) : ℝ)))
                = ENNReal.ofReal (C_X * Real.exp (-s * T) * Real.exp sh
                    * (1 - Real.exp (-θh)) * r ^ c) := by
              intro c _
              have hle : Real.exp (-θh * ((c + 1 : ℕ) : ℝ)) ≤ Real.exp (-θh * (c : ℝ)) :=
                Real.exp_le_exp.2 (by push_cast; nlinarith)
              rw [← ENNReal.ofReal_mul (sub_nonneg.2 hle)]; congr 1
              have hdiff : Real.exp (-θh * (c : ℝ)) - Real.exp (-θh * ((c + 1 : ℕ) : ℝ))
                  = Real.exp (-θh * (c : ℝ)) * (1 - Real.exp (-θh)) := by
                have : Real.exp (-θh * ((c + 1 : ℕ) : ℝ))
                    = Real.exp (-θh * (c : ℝ)) * Real.exp (-θh) := by
                  rw [← Real.exp_add]; congr 1; push_cast; ring
                rw [this]; ring
              have hsh1 : Real.exp (sh * ((c + 1 : ℕ) : ℝ))
                  = Real.exp sh * Real.exp (sh * (c : ℝ)) := by
                rw [← Real.exp_add]; congr 1; push_cast; ring
              have hrc : r ^ c = Real.exp (-θh * (c : ℝ)) * Real.exp (sh * (c : ℝ)) := by
                rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring
              rw [hdiff, hsh1, hrc]; ring
            rw [Finset.sum_congr rfl hterm_eq,
              ← ENNReal.ofReal_sum_of_nonneg fun c _ => by positivity, ← Finset.mul_sum]
            congr 1; ring
          refine (add_le_add hfirst hrest.le).trans_eq ?_
          rw [← ENNReal.ofReal_add (by positivity)
            (mul_nonneg (by positivity) (mul_nonneg h1me_nn
              (Finset.sum_nonneg fun _ _ => pow_nonneg hr0.le _)))]
          congr 1; ring
      _ ≤ ENNReal.ofReal (C_X * Real.exp (-s * T) * Real.exp sh
            * ((1 - Real.exp (-θh)) / (1 - r))) := by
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
      _ ≤ ENNReal.ofReal (C_X * Real.exp (-s * T) * Real.exp sh * ((1 - Real.exp (-θh)) / (1 - r)))
            * ENNReal.ofReal M_Y := by
          refine mul_le_mul' ?_ le_rfl
          rw [ENNReal.tsum_eq_iSup_nat]; exact iSup_le hpart_sum
      _ = ENNReal.ofReal (C_X * Real.exp (-s * T)
            * (M_Y * Real.exp sh * (1 - Real.exp (-θh)) / (1 - r))) := by
          have h1me_nn : 0 ≤ 1 - Real.exp (-θh) :=
            sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hA0 : P (A 0) ≤ ENNReal.ofReal (C_X * Real.exp (-s * T)) := by
    simpa [A] using hX_tail T
  have h1me_nn : 0 ≤ 1 - Real.exp (-θh) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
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
        have heq : -(θ * h - s * h) = -(θ - s) * h := by ring
        rw [heq]; ring_nf

/-- **Stride-separated `sup`-RX redrawn 3-jitter sub-product bound**
(`measure_sup_redrawn3_subproduct_le`):
for three mutually independent redrawn exponential processes `(C₁, L₁)` (rate `r₁`, law `Exp(a)`),
`(C₂, L₂)` (rate `r₂`, law `Exp(b)`), `(C₃, L₃)` (rate `r₃`, law `Exp(a)`) with `0 < b < a`,
width `W ≥ 0`, and grid times `u : ℕ → Time` on a stride subset `S : Finset ℕ` whose consecutive
points satisfy `u m₁ + W ≤ u m₂` (and `Δ_sep ≤ u m₂ - (u m₁ + W)`):
defining `B m := {ω | d < L₁ ω ⌊C₁ ω (u m)⌋ + L₂ ω ⌊C₂ ω (u m)⌋ + sup L₃}` over
`[⌊C₃ ω (u m)⌋, ⌊C₃ ω (u m + W)⌋]`, we obtain the exact sub-product bound
`P (⋂ m ∈ S, B m) ≤ ENNReal.ofReal (p_nr + (1 + r₃ * W) * posExp3Tail a b d) ^ S.card`,
where `p_nr := exp (-r₁ * (Δ_sep + W)) + exp (-r₂ * (Δ_sep + W)) + exp (-r₃ * Δ_sep)`. -/
theorem measure_sup_redrawn3_subproduct_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {C₁ C₂ C₃ : Ω → Time → ℝ} {L₁ L₂ L₃ : Ω → ℤ → ℝ}
    {r₁ r₂ r₃ a b W Δ_sep d : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hr₃ : 0 ≤ r₃)
    (hb : 0 < b) (hba : b < a) (hW : 0 ≤ W) (hΔ : 0 ≤ Δ_sep) (hd : 0 ≤ d)
    (hmC₁ : Measurable C₁) (hmC₂ : Measurable C₂) (hmC₃ : Measurable C₃)
    (hmL₁ : Measurable L₁) (hmL₂ : Measurable L₂) (hmL₃ : Measurable L₃)
    (hmonoC₁ : ∀ ω, Monotone (C₁ ω)) (hmonoC₂ : ∀ ω, Monotone (C₂ ω))
    (hmonoC₃ : ∀ ω, Monotone (C₃ ω))
    (hC₁_ep : EpisodeProcess r₁ (Measure.dirac 1) C₁ P)
    (hC₂_ep : EpisodeProcess r₂ (Measure.dirac 1) C₂ P)
    (hC₃_ep : EpisodeProcess r₃ (Measure.dirac 1) C₃ P)
    (hL₁_iid : iIndepFun (fun z ω => L₁ ω z) P)
    (hL₁_law : ∀ z, HasLaw (fun ω => L₁ ω z) (expMeasure a) P)
    (hL₂_iid : iIndepFun (fun z ω => L₂ ω z) P)
    (hL₂_law : ∀ z, HasLaw (fun ω => L₂ ω z) (expMeasure b) P)
    (hL₃_iid : iIndepFun (fun z ω => L₃ ω z) P)
    (hL₃_law : ∀ z, HasLaw (fun ω => L₃ ω z) (expMeasure a) P)
    (hind_CL : IndepFun (fun ω => (C₁ ω, C₂ ω, C₃ ω)) (fun ω => (L₁ ω, L₂ ω, L₃ ω)) P)
    (hind_C₁_C₂₃ : IndepFun C₁ (fun ω => (C₂ ω, C₃ ω)) P)
    (hind_C₂_C₃ : IndepFun C₂ C₃ P)
    (hind_L₁_L₂₃ : IndepFun L₁ (fun ω => (L₂ ω, L₃ ω)) P)
    (hind_L₂_L₃ : IndepFun L₂ L₃ P)
    {u : ℕ → Time} (S : Finset ℕ)
    (hsep : ∀ m₁ ∈ S, ∀ m₂ ∈ S, m₁ < m₂ → u m₁ + W + Δ_sep ≤ u m₂) :
    let p_nr : ℝ := Real.exp (-r₁ * (Δ_sep + W)) + Real.exp (-r₂ * (Δ_sep + W))
      + Real.exp (-r₃ * Δ_sep)
    let q : ℝ := p_nr + (1 + r₃ * W) * posExp3Tail a b d
    P {ω | ∀ m ∈ S, ∃ k : ℤ,
        ⌊C₃ ω (u m)⌋ ≤ k ∧ k ≤ ⌊C₃ ω (u m + W)⌋
        ∧ d < L₁ ω ⌊C₁ ω (u m)⌋ + L₂ ω ⌊C₂ ω (u m)⌋ + L₃ ω k}
      ≤ ENNReal.ofReal q ^ S.card := by
  classical
  intro p_nr q
  have ha : 0 < a := hb.trans hba
  have htail_nn : 0 ≤ posExp3Tail a b d := posExp3Tail_nonneg ha hd
  -- Sort `S` as `seq : Fin S.card → ℕ` in strictly increasing order.
  let L_S := S.sort (· ≤ ·)
  have hlen : L_S.length = S.card := Finset.length_sort _
  let seq : Fin S.card → ℕ := fun i => L_S[i.1]'(by omega)
  have hseq_mem : ∀ i : Fin S.card, seq i ∈ S := fun i =>
    (Finset.mem_sort (· ≤ ·)).1 (List.getElem_mem _)
  have hseq_lt : ∀ i j : Fin S.card, i < j → seq i < seq j := fun i j hij => by
    have hpw : L_S.Pairwise (· < ·) :=
      ((Finset.pairwise_sort S (· ≤ ·)).and (Finset.sort_nodup _ _)).imp fun ⟨h1, h2⟩ =>
        lt_of_le_of_ne h1 h2
    exact List.pairwise_iff_getElem.1 hpw i.1 j.1 _ _ hij
  have hseq_gap : ∀ i j : Fin S.card, i < j → u (seq i) + W + Δ_sep ≤ u (seq j) :=
    fun i j hij => hsep _ (hseq_mem i) _ (hseq_mem j) (hseq_lt i j hij)
  -- For each `i : Fin S.card`, define the integer index tuple `g i` and freshness bit!
  -- `idxTuple ω i = (⌊C₁ ω (u (seq i))⌋, ⌊C₂ ω (u (seq i))⌋, ⌊C₃ ω (u (seq i))⌋,
  --                  (⌊C₃ ω (u (seq i) + W)⌋ - ⌊C₃ ω (u (seq i))⌋).toNat, fresh_i)`
  let idxType := Fin S.card → (ℤ × ℤ × ℤ × ℕ × Bool)
  have : Countable idxType := inferInstance
  let isFresh : Ω → Fin S.card → Bool := fun ω i =>
    if h : 0 < i.1 then
      let prev : Fin S.card := ⟨i.1 - 1, by omega⟩
      decide (⌊C₁ ω (u (seq prev))⌋ < ⌊C₁ ω (u (seq i))⌋
        ∧ ⌊C₂ ω (u (seq prev))⌋ < ⌊C₂ ω (u (seq i))⌋
        ∧ ⌊C₃ ω (u (seq prev) + W)⌋ < ⌊C₃ ω (u (seq i))⌋)
    else true
  let G : Ω → idxType := fun ω i =>
    (⌊C₁ ω (u (seq i))⌋, ⌊C₂ ω (u (seq i))⌋, ⌊C₃ ω (u (seq i))⌋,
      (⌊C₃ ω (u (seq i) + W)⌋ - ⌊C₃ ω (u (seq i))⌋).toNat, isFresh ω i)
  have hG_meas : Measurable G := by
    refine measurable_pi_iff.2 fun i => ?_
    have hm1 : Measurable fun ω => ⌊C₁ ω (u (seq i))⌋ :=
      Int.measurable_floor.comp ((measurable_pi_apply _).comp hmC₁)
    have hm2 : Measurable fun ω => ⌊C₂ ω (u (seq i))⌋ :=
      Int.measurable_floor.comp ((measurable_pi_apply _).comp hmC₂)
    have hm3 : Measurable fun ω => ⌊C₃ ω (u (seq i))⌋ :=
      Int.measurable_floor.comp ((measurable_pi_apply _).comp hmC₃)
    have hm3w : Measurable fun ω => ⌊C₃ ω (u (seq i) + W)⌋ :=
      Int.measurable_floor.comp ((measurable_pi_apply _).comp hmC₃)
    have hmn : Measurable fun ω => (⌊C₃ ω (u (seq i) + W)⌋ - ⌊C₃ ω (u (seq i))⌋).toNat :=
      (measurable_from_top (f := Int.toNat)).comp (hm3w.sub hm3)
    have hmf : Measurable fun ω => isFresh ω i := by
      dsimp only [isFresh]
      by_cases h0 : 0 < i.1
      · simp only [h0, ↓reduceDIte]
        have hp1 : Measurable fun ω => ⌊C₁ ω (u (seq ⟨i.1 - 1, by omega⟩))⌋ :=
          Int.measurable_floor.comp ((measurable_pi_apply _).comp hmC₁)
        have hp2 : Measurable fun ω => ⌊C₂ ω (u (seq ⟨i.1 - 1, by omega⟩))⌋ :=
          Int.measurable_floor.comp ((measurable_pi_apply _).comp hmC₂)
        have hp3 : Measurable fun ω => ⌊C₃ ω (u (seq ⟨i.1 - 1, by omega⟩) + W)⌋ :=
          Int.measurable_floor.comp ((measurable_pi_apply _).comp hmC₃)
        exact (measurable_of_countable (f := fun z : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) =>
            decide (z.1.1 < z.1.2 ∧ z.2.1.1 < z.2.1.2 ∧ z.2.2.1 < z.2.2.2))).comp
          ((hp1.prodMk hm1).prodMk ((hp2.prodMk hm2).prodMk (hp3.prodMk hm3)))
      · simp only [h0, ↓reduceDIte]; exact measurable_const
    exact hm1.prodMk (hm2.prodMk (hm3.prodMk (hmn.prodMk hmf)))
  let ValidG : idxType → Prop := fun g =>
    ∀ i j : Fin S.card, i < j → (g j).2.2.2.2 = true →
      (g i).1 < (g j).1 ∧ (g i).2.1 < (g j).2.1
      ∧ (g i).2.2.1 + ((g i).2.2.2.1 : ℤ) < (g j).2.2.1
  have hG_valid : ∀ ω, ValidG (G ω) := by
    intro ω i j hij hfj
    have hj0 : 0 < j.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) hij
    have hprev_le : i.1 ≤ j.1 - 1 := by omega
    let prev : Fin S.card := ⟨j.1 - 1, by omega⟩
    have hfj' : ⌊C₁ ω (u (seq prev))⌋ < ⌊C₁ ω (u (seq j))⌋
        ∧ ⌊C₂ ω (u (seq prev))⌋ < ⌊C₂ ω (u (seq j))⌋
        ∧ ⌊C₃ ω (u (seq prev) + W)⌋ < ⌊C₃ ω (u (seq j))⌋ := by
      dsimp only [G, isFresh] at hfj; rw [dite_eq_left hj0] at hfj
      exact of_decide_eq_true hfj
    have hup_le : u (seq i) ≤ u (seq prev) := by
      rcases eq_or_lt_of_le hprev_le with heq | hlt
      · have : i = prev := Fin.ext heq; rw [this]
      · linarith [hseq_gap i prev hlt]
    have h1 := Int.floor_mono (hmonoC₁ ω hup_le)
    have h2 := Int.floor_mono (hmonoC₂ ω hup_le)
    have h3 := Int.floor_mono (hmonoC₃ ω (show u (seq i) + W ≤ u (seq prev) + W by linarith))
    have h3_nn : 0 ≤ ⌊C₃ ω (u (seq i) + W)⌋ - ⌊C₃ ω (u (seq i))⌋ :=
      sub_nonneg.2 (Int.floor_mono (hmonoC₃ ω (by linarith)))
    have h3_eq : ⌊C₃ ω (u (seq i))⌋ + ((⌊C₃ ω (u (seq i) + W)⌋ - ⌊C₃ ω (u (seq i))⌋).toNat : ℤ)
        = ⌊C₃ ω (u (seq i) + W)⌋ := by
      rw [Int.toNat_of_nonneg h3_nn]; ring
    exact ⟨lt_of_le_of_lt h1 hfj'.1, lt_of_le_of_lt h2 hfj'.2.1, by
      dsimp only [G]; rw [h3_eq]; exact lt_of_le_of_lt h3 hfj'.2.2⟩
  -- For any fixed `g : idxType` with `ValidG g`, bound the `L`-side probability of the fresh ticks!
  let evAt : idxType → Fin S.card → Set Ω := fun g i =>
    {ω | ∃ k ∈ Finset.range ((g i).2.2.2.1 + 1),
      d < L₁ ω (g i).1 + L₂ ω (g i).2.1 + L₃ ω ((g i).2.2.1 + (k : ℤ))}
  have hsingle : ∀ (g : idxType) (i : Fin S.card),
      P (evAt g i) ≤ ENNReal.ofReal ((((g i).2.2.2.1 + 1 : ℕ) : ℝ) * posExp3Tail a b d) := by
    intro g i
    have hcov : evAt g i ⊆ ⋃ k ∈ Finset.range ((g i).2.2.2.1 + 1),
        {ω | d < L₁ ω (g i).1 + L₂ ω (g i).2.1 + L₃ ω ((g i).2.2.1 + (k : ℤ))} :=
      fun _ ⟨k, hk, hlt⟩ => Set.mem_biUnion (Finset.mem_coe.2 hk) hlt
    have hk_le : ∀ k : ℕ,
        P {ω | d < L₁ ω (g i).1 + L₂ ω (g i).2.1 + L₃ ω ((g i).2.2.1 + (k : ℤ))}
          ≤ ENNReal.ofReal (posExp3Tail a b d) := fun k => by
      rw [posExp3Tail, ENNReal.ofReal_min, ENNReal.ofReal_one]
      refine le_min prob_le_one ?_
      have h13 : IndepFun (fun ω => L₁ ω (g i).1) (fun ω => L₃ ω ((g i).2.2.1 + (k : ℤ))) P :=
        hind_L₁_L₂₃.comp (measurable_pi_apply _)
          ((measurable_pi_apply _).comp measurable_snd)
      have h13_2 : IndepFun (fun ω => L₁ ω (g i).1 + L₃ ω ((g i).2.2.1 + (k : ℤ)))
          (fun ω => L₂ ω (g i).2.1) P := by
        -- Prove `IndepFun (L₁, L₃) L₂ P` from `hind_L₁_L₂₃` and `hind_L₂_L₃`!
        have hind_13_2 : IndepFun (fun ω => (L₁ ω, L₃ ω)) L₂ P := by
          refine indepFun_iff_measure_inter_preimage_eq_mul.2 fun s13 s2 hs13 hs2 => ?_
          have _ : IsProbabilityMeasure (P.map L₁) :=
            (Measure.isProbabilityMeasure_map_iff hmL₁.aemeasurable).mpr inferInstance
          have _ : IsProbabilityMeasure (P.map L₂) :=
            (Measure.isProbabilityMeasure_map_iff hmL₂.aemeasurable).mpr inferInstance
          have _ : IsProbabilityMeasure (P.map L₃) :=
            (Measure.isProbabilityMeasure_map_iff hmL₃.aemeasurable).mpr inferInstance
          have h1 := (indepFun_iff_map_prod_eq_prod_map_map hmL₁.aemeasurable
            (hmL₂.prodMk hmL₃).aemeasurable).1 hind_L₁_L₂₃
          have h2 := (indepFun_iff_map_prod_eq_prod_map_map hmL₂.aemeasurable hmL₃.aemeasurable).1
            hind_L₂_L₃
          have hind_13 : IndepFun L₁ L₃ P := hind_L₁_L₂₃.comp measurable_id measurable_snd
          have h3 := (indepFun_iff_map_prod_eq_prod_map_map hmL₁.aemeasurable hmL₃.aemeasurable).1
            hind_13
          let S3 : Set ((ℤ → ℝ) × ((ℤ → ℝ) × (ℤ → ℝ))) := {p | (p.1, p.2.2) ∈ s13 ∧ p.2.1 ∈ s2}
          have hmS3 : MeasurableSet S3 :=
            (hs13.preimage (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).inter
              (hs2.preimage (measurable_fst.comp measurable_snd))
          have hpre : (fun ω => (L₁ ω, L₃ ω)) ⁻¹' s13 ∩ L₂ ⁻¹' s2
              = (fun ω => (L₁ ω, (L₂ ω, L₃ ω))) ⁻¹' S3 := rfl
          rw [hpre, ← Measure.map_apply (hmL₁.prodMk (hmL₂.prodMk hmL₃)) hmS3, h1, h2,
            Measure.prod_apply hmS3]
          have hsec : ∀ f1 : ℤ → ℝ,
              ((P.map L₂).prod (P.map L₃)) (Prod.mk f1 ⁻¹' S3)
                = P.map L₂ s2 * P.map L₃ (Prod.mk f1 ⁻¹' s13) := fun f1 => by
            have heq : Prod.mk f1 ⁻¹' S3 = s2 ×ˢ (Prod.mk f1 ⁻¹' s13) := by
              ext ⟨f2, f3⟩; simp [S3, and_comm]
            rw [heq, Measure.prod_prod]
          simp_rw [hsec]
          rw [lintegral_const_mul _ (measurable_measure_prodMk_left hs13), mul_comm,
            ← Measure.prod_apply hs13, ← h3,
            Measure.map_apply (hmL₁.prodMk hmL₃) hs13, Measure.map_apply hmL₂ hs2]
        exact hind_13_2.comp
          (((measurable_pi_apply (g i).1).comp measurable_fst).add
            ((measurable_pi_apply ((g i).2.2.1 + (k : ℤ))).comp measurable_snd))
          (measurable_pi_apply (g i).2.1)
      exact exact_tail_exp3_le hb hba (hL₁_law _) (hL₂_law _) (hL₃_law _) h13 h13_2 hd
    calc P (evAt g i)
        ≤ ∑ k ∈ Finset.range ((g i).2.2.2.1 + 1),
            P {ω | d < L₁ ω (g i).1 + L₂ ω (g i).2.1 + L₃ ω ((g i).2.2.1 + (k : ℤ))} :=
          (measure_mono hcov).trans (measure_biUnion_finset_le _ _)
      _ ≤ ∑ _k ∈ Finset.range ((g i).2.2.2.1 + 1), ENNReal.ofReal (posExp3Tail a b d) :=
          Finset.sum_le_sum fun k _ => hk_le k
      _ = ENNReal.ofReal ((((g i).2.2.2.1 + 1 : ℕ) : ℝ) * posExp3Tail a b d) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  -- For any `ValidG g`, the events `evAt g i` over `S_good g := {i | (g i).2.2.2.2 = true}` are
  -- mutually independent, giving `P (⋂ i ∈ S_good g, evAt g i) ≤ ∏ i ∈ S_good g, P (evAt g i)`!
  have hfixed_g : ∀ g : idxType, ValidG g →
      let S_good : Finset (Fin S.card) := Finset.univ.filter fun i => (g i).2.2.2.2 = true
      P (⋂ i ∈ S_good, evAt g i)
        ≤ ∏ i ∈ S_good, ENNReal.ofReal ((((g i).2.2.2.1 + 1 : ℕ) : ℝ) * posExp3Tail a b d) := by
    intro g hg S_good
    -- Factor `L₁, L₂, L₃` on disjoint index sets by `IndepFun` induction on `U ⊆ S_good`.
    have hind_ev : ∀ U : Finset (Fin S.card), U ⊆ S_good →
        P (⋂ i ∈ U, evAt g i) = ∏ i ∈ U, P (evAt g i) := by
      intro U hU
      induction U using Finset.induction_on with
      | empty => simp
      | @insert i U hiU ih =>
        rw [Finset.set_biInter_insert, Finset.prod_insert hiU]
        have hi_good : i ∈ S_good := hU (Finset.mem_insert_self i U)
        have hU_good : U ⊆ S_good := fun j hj => hU (Finset.mem_insert_of_mem hj)
        -- Disjoint index finsets `A1, B1` (`L₁`), `A2, B2` (`L₂`), `A3, B3` (`L₃`).
        let A1 : Finset ℤ := {(g i).1}
        let B1 : Finset ℤ := U.image fun j => (g j).1
        let A2 : Finset ℤ := {(g i).2.1}
        let B2 : Finset ℤ := U.image fun j => (g j).2.1
        let rng : Fin S.card → Finset ℤ := fun j =>
          (Finset.range ((g j).2.2.2.1 + 1)).image fun k : ℕ => (g j).2.2.1 + (k : ℤ)
        let A3 : Finset ℤ := rng i
        let B3 : Finset ℤ := U.biUnion rng
        have hdisj_ij : ∀ j ∈ U,
            (g i).1 ≠ (g j).1 ∧ (g i).2.1 ≠ (g j).2.1 ∧ Disjoint (rng i) (rng j) := by
          intro j hjU
          have hj_good : j ∈ S_good := hU_good hjU
          have hne : i ≠ j := fun h => hiU (h ▸ hjU)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · obtain ⟨h1, h2, h3⟩ := hg i j hlt (Finset.mem_filter.1 hj_good).2
            refine ⟨h1.ne, h2.ne, Finset.disjoint_left.2 fun z hz1 hz2 => ?_⟩
            obtain ⟨k1, hk1, rfl⟩ := Finset.mem_image.1 hz1
            obtain ⟨k2, hk2, heq⟩ := Finset.mem_image.1 hz2
            have := Finset.mem_range.1 hk1; omega
          · obtain ⟨h1, h2, h3⟩ := hg j i hgt (Finset.mem_filter.1 hi_good).2
            refine ⟨h1.ne', h2.ne', Finset.disjoint_left.2 fun z hz1 hz2 => ?_⟩
            obtain ⟨k1, hk1, rfl⟩ := Finset.mem_image.1 hz1
            obtain ⟨k2, hk2, heq⟩ := Finset.mem_image.1 hz2
            have := Finset.mem_range.1 hk2; omega
        have hAB1 : Disjoint A1 B1 := Finset.disjoint_left.2 fun z hz1 hz2 => by
          rw [Finset.mem_singleton] at hz1; subst hz1
          obtain ⟨j, hj, heq⟩ := Finset.mem_image.1 hz2
          exact (hdisj_ij j hj).1 heq.symm
        have hAB2 : Disjoint A2 B2 := Finset.disjoint_left.2 fun z hz1 hz2 => by
          rw [Finset.mem_singleton] at hz1; subst hz1
          obtain ⟨j, hj, heq⟩ := Finset.mem_image.1 hz2
          exact (hdisj_ij j hj).2.1 heq.symm
        have hAB3 : Disjoint A3 B3 := (Finset.disjoint_biUnion_right A3 U rng).2 fun j hj =>
          (hdisj_ij j hj).2.2
        -- Combine independent pairs `(L₁|_A1, L₁|_B1)`, `(L₂|_A2, L₂|_B2)`, `(L₃|_A3, L₃|_B3)`!
        let f1A : Ω → (A1 → ℝ) := fun ω z => L₁ ω z.1
        let f1B : Ω → (B1 → ℝ) := fun ω z => L₁ ω z.1
        let f2A : Ω → (A2 → ℝ) := fun ω z => L₂ ω z.1
        let f2B : Ω → (B2 → ℝ) := fun ω z => L₂ ω z.1
        let f3A : Ω → (A3 → ℝ) := fun ω z => L₃ ω z.1
        let f3B : Ω → (B3 → ℝ) := fun ω z => L₃ ω z.1
        have h1AB : IndepFun f1A f1B P :=
          hL₁_iid.indepFun_finset A1 B1 hAB1 fun z => (measurable_pi_apply z).comp hmL₁
        have h2AB : IndepFun f2A f2B P :=
          hL₂_iid.indepFun_finset A2 B2 hAB2 fun z => (measurable_pi_apply z).comp hmL₂
        have h3AB : IndepFun f3A f3B P :=
          hL₃_iid.indepFun_finset A3 B3 hAB3 fun z => (measurable_pi_apply z).comp hmL₃
        have hm1A : Measurable f1A :=
          measurable_pi_iff.2 fun z => (measurable_pi_apply z.1).comp hmL₁
        have hm1B : Measurable f1B :=
          measurable_pi_iff.2 fun z => (measurable_pi_apply z.1).comp hmL₁
        have hm2A : Measurable f2A :=
          measurable_pi_iff.2 fun z => (measurable_pi_apply z.1).comp hmL₂
        have hm2B : Measurable f2B :=
          measurable_pi_iff.2 fun z => (measurable_pi_apply z.1).comp hmL₂
        have hm3A : Measurable f3A :=
          measurable_pi_iff.2 fun z => (measurable_pi_apply z.1).comp hmL₃
        have hm3B : Measurable f3B :=
          measurable_pi_iff.2 fun z => (measurable_pi_apply z.1).comp hmL₃
        have hpair_ind : ∀ {α₁ β₁ α₂ β₂ : Type} [MeasurableSpace α₁] [MeasurableSpace β₁]
            [MeasurableSpace α₂] [MeasurableSpace β₂]
            {u₁ : Ω → α₁} {v₁ : Ω → β₁} {u₂ : Ω → α₂} {v₂ : Ω → β₂},
            Measurable u₁ → Measurable v₁ → Measurable u₂ → Measurable v₂ →
            IndepFun u₁ v₁ P → IndepFun u₂ v₂ P →
            IndepFun (fun ω => (u₁ ω, v₁ ω)) (fun ω => (u₂ ω, v₂ ω)) P →
            IndepFun (fun ω => (u₁ ω, u₂ ω)) (fun ω => (v₁ ω, v₂ ω)) P := by
          intro α₁ β₁ α₂ β₂ _ _ _ _ u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ h1 h2 h12
          have _ : IsProbabilityMeasure (P.map u₁) :=
            (Measure.isProbabilityMeasure_map_iff hu₁.aemeasurable).mpr inferInstance
          have _ : IsProbabilityMeasure (P.map v₁) :=
            (Measure.isProbabilityMeasure_map_iff hv₁.aemeasurable).mpr inferInstance
          have _ : IsProbabilityMeasure (P.map u₂) :=
            (Measure.isProbabilityMeasure_map_iff hu₂.aemeasurable).mpr inferInstance
          have _ : IsProbabilityMeasure (P.map v₂) :=
            (Measure.isProbabilityMeasure_map_iff hv₂.aemeasurable).mpr inferInstance
          refine indepFun_iff_measure_inter_preimage_eq_mul.2 fun sA sB hsA hsB => ?_
          have hm12 := (indepFun_iff_map_prod_eq_prod_map_map (hu₁.prodMk hv₁).aemeasurable
            (hu₂.prodMk hv₂).aemeasurable).1 h12
          have hm1 := (indepFun_iff_map_prod_eq_prod_map_map hu₁.aemeasurable hv₁.aemeasurable).1 h1
          have hm2 := (indepFun_iff_map_prod_eq_prod_map_map hu₂.aemeasurable hv₂.aemeasurable).1 h2
          have hu12 : IndepFun u₁ u₂ P := h12.comp measurable_fst measurable_fst
          have hv12 : IndepFun v₁ v₂ P := h12.comp measurable_snd measurable_snd
          have hmu :=
            (indepFun_iff_map_prod_eq_prod_map_map hu₁.aemeasurable hu₂.aemeasurable).1 hu12
          have hmv :=
            (indepFun_iff_map_prod_eq_prod_map_map hv₁.aemeasurable hv₂.aemeasurable).1 hv12
          let T4 : Set ((α₁ × β₁) × (α₂ × β₂)) := {p | (p.1.1, p.2.1) ∈ sA ∧ (p.1.2, p.2.2) ∈ sB}
          have hmT4 : MeasurableSet T4 :=
            (hsA.preimage ((measurable_fst.comp measurable_fst).prodMk
              (measurable_fst.comp measurable_snd))).inter
            (hsB.preimage ((measurable_snd.comp measurable_fst).prodMk
              (measurable_snd.comp measurable_snd)))
          have hpre : (fun ω => (u₁ ω, u₂ ω)) ⁻¹' sA ∩ (fun ω => (v₁ ω, v₂ ω)) ⁻¹' sB
              = (fun ω => ((u₁ ω, v₁ ω), (u₂ ω, v₂ ω))) ⁻¹' T4 := rfl
          rw [hpre, ← Measure.map_apply ((hu₁.prodMk hv₁).prodMk (hu₂.prodMk hv₂)) hmT4, hm12, hm1,
            hm2, Measure.prod_apply hmT4]
          have hsec : ∀ p : α₁ × β₁,
              ((P.map u₂).prod (P.map v₂)) (Prod.mk p ⁻¹' T4)
                = P.map u₂ (Prod.mk p.1 ⁻¹' sA) * P.map v₂ (Prod.mk p.2 ⁻¹' sB) := fun p => by
            have heq : Prod.mk p ⁻¹' T4 = (Prod.mk p.1 ⁻¹' sA) ×ˢ (Prod.mk p.2 ⁻¹' sB) := by
              ext ⟨x, y⟩; simp [T4]
            rw [heq, Measure.prod_prod]
          simp_rw [hsec]
          rw [lintegral_prod_mul (measurable_measure_prodMk_left hsA).aemeasurable
              (measurable_measure_prodMk_left hsB).aemeasurable,
            ← Measure.prod_apply hsA, ← Measure.prod_apply hsB, ← hmu, ← hmv,
            Measure.map_apply (hu₁.prodMk hu₂) hsA, Measure.map_apply (hv₁.prodMk hv₂) hsB]
        have h23_ind : IndepFun (fun ω => (f2A ω, f2B ω)) (fun ω => (f3A ω, f3B ω)) P :=
          hind_L₂_L₃.comp
            ((measurable_pi_iff.2 fun z : A2 => measurable_pi_apply z.1).prodMk
              (measurable_pi_iff.2 fun z : B2 => measurable_pi_apply z.1))
            ((measurable_pi_iff.2 fun z : A3 => measurable_pi_apply z.1).prodMk
              (measurable_pi_iff.2 fun z : B3 => measurable_pi_apply z.1))
        have h23AB := hpair_ind hm2A hm2B hm3A hm3B h2AB h3AB h23_ind
        have h1_23_ind : IndepFun (fun ω => (f1A ω, f1B ω))
            (fun ω => ((f2A ω, f3A ω), (f2B ω, f3B ω))) P := by
          let φ1 : (ℤ → ℝ) → (A1 → ℝ) × (B1 → ℝ) := fun g => (fun z => g z.1, fun z => g z.1)
          let φ2 : (ℤ → ℝ) × (ℤ → ℝ) → ((A2 → ℝ) × (A3 → ℝ)) × ((B2 → ℝ) × (B3 → ℝ)) :=
            fun p => ((fun z => p.1 z.1, fun z => p.2 z.1), (fun z => p.1 z.1, fun z => p.2 z.1))
          have hmφ1 : Measurable φ1 :=
            (measurable_pi_iff.2 fun z : A1 => measurable_pi_apply z.1).prodMk
              (measurable_pi_iff.2 fun z : B1 => measurable_pi_apply z.1)
          have hmφ2 : Measurable φ2 :=
            ((measurable_pi_iff.2 fun z : A2 =>
                (measurable_pi_apply z.1).comp measurable_fst).prodMk
              (measurable_pi_iff.2 fun z : A3 =>
                (measurable_pi_apply z.1).comp measurable_snd)).prodMk
            ((measurable_pi_iff.2 fun z : B2 =>
                (measurable_pi_apply z.1).comp measurable_fst).prodMk
              (measurable_pi_iff.2 fun z : B3 =>
                (measurable_pi_apply z.1).comp measurable_snd))
          exact hind_L₁_L₂₃.comp hmφ1 hmφ2
        have h123AB := hpair_ind hm1A hm1B (hm2A.prodMk hm3A) (hm2B.prodMk hm3B)
          h1AB h23AB h1_23_ind
        let sA : Set ((A1 → ℝ) × ((A2 → ℝ) × (A3 → ℝ))) :=
          {p | ∃ k : Fin ((g i).2.2.2.1 + 1),
            d < p.1 ⟨(g i).1, Finset.mem_singleton_self _⟩
              + p.2.1 ⟨(g i).2.1, Finset.mem_singleton_self _⟩
              + p.2.2 ⟨(g i).2.2.1 + (k.1 : ℤ),
                  Finset.mem_image.2 ⟨k.1, Finset.mem_range.2 k.2, rfl⟩⟩}
        let sB : Set ((B1 → ℝ) × ((B2 → ℝ) × (B3 → ℝ))) :=
          {p | ∀ j : U, ∃ k : Fin ((g j.1).2.2.2.1 + 1),
            d < p.1 ⟨(g j.1).1, Finset.mem_image.2 ⟨j.1, j.2, rfl⟩⟩
              + p.2.1 ⟨(g j.1).2.1, Finset.mem_image.2 ⟨j.1, j.2, rfl⟩⟩
              + p.2.2 ⟨(g j.1).2.2.1 + (k.1 : ℤ),
                  Finset.mem_biUnion.2 ⟨j.1, j.2,
                    Finset.mem_image.2 ⟨k.1, Finset.mem_range.2 k.2, rfl⟩⟩⟩}
        have hmsA : MeasurableSet sA := by
          have heq : sA = ⋃ k : Fin ((g i).2.2.2.1 + 1),
              {p | d < p.1 ⟨(g i).1, Finset.mem_singleton_self _⟩
                + p.2.1 ⟨(g i).2.1, Finset.mem_singleton_self _⟩
                + p.2.2 ⟨(g i).2.2.1 + (k.1 : ℤ),
                    Finset.mem_image.2 ⟨k.1, Finset.mem_range.2 k.2, rfl⟩⟩} := by
            ext p; simp [sA]
          rw [heq]; refine MeasurableSet.iUnion fun k => measurableSet_lt measurable_const ?_
          exact (((measurable_pi_apply (⟨(g i).1, Finset.mem_singleton_self _⟩ : A1)).comp
              measurable_fst).add
            ((measurable_pi_apply (⟨(g i).2.1, Finset.mem_singleton_self _⟩ : A2)).comp
              (measurable_fst.comp measurable_snd))).add
            ((measurable_pi_apply (⟨(g i).2.2.1 + (k.1 : ℤ),
                Finset.mem_image.2 ⟨k.1, Finset.mem_range.2 k.2, rfl⟩⟩ : A3)).comp
              (measurable_snd.comp measurable_snd))
        have hmsB : MeasurableSet sB := by
          have heq : sB = ⋂ j : U, ⋃ k : Fin ((g j.1).2.2.2.1 + 1),
              {p | d < p.1 ⟨(g j.1).1, Finset.mem_image.2 ⟨j.1, j.2, rfl⟩⟩
                + p.2.1 ⟨(g j.1).2.1, Finset.mem_image.2 ⟨j.1, j.2, rfl⟩⟩
                + p.2.2 ⟨(g j.1).2.2.1 + (k.1 : ℤ),
                    Finset.mem_biUnion.2 ⟨j.1, j.2,
                      Finset.mem_image.2 ⟨k.1, Finset.mem_range.2 k.2, rfl⟩⟩⟩} := by
            ext p; simp [sB]
          rw [heq]; refine MeasurableSet.iInter fun j => MeasurableSet.iUnion fun k =>
            measurableSet_lt measurable_const ?_
          exact (((measurable_pi_apply
              (⟨(g j.1).1, Finset.mem_image.2 ⟨j.1, j.2, rfl⟩⟩ : B1)).comp
              measurable_fst).add
            ((measurable_pi_apply
              (⟨(g j.1).2.1, Finset.mem_image.2 ⟨j.1, j.2, rfl⟩⟩ : B2)).comp
              (measurable_fst.comp measurable_snd))).add
            ((measurable_pi_apply (⟨(g j.1).2.2.1 + (k.1 : ℤ),
                Finset.mem_biUnion.2 ⟨j.1, j.2,
                  Finset.mem_image.2 ⟨k.1, Finset.mem_range.2 k.2, rfl⟩⟩⟩ : B3)).comp
              (measurable_snd.comp measurable_snd))
        have hpreA : (fun ω => (f1A ω, (f2A ω, f3A ω))) ⁻¹' sA = evAt g i := by
          ext ω; simp only [Set.mem_preimage, sA, evAt, Set.mem_ofPred_eq, f1A, f2A, f3A]
          exact ⟨fun ⟨k, h⟩ => ⟨k.1, Finset.mem_range.2 k.2, h⟩,
            fun ⟨k, hk, h⟩ => ⟨⟨k, Finset.mem_range.1 hk⟩, h⟩⟩
        have hpreB : (fun ω => (f1B ω, (f2B ω, f3B ω))) ⁻¹' sB = ⋂ j ∈ U, evAt g j := by
          ext ω
          simp only [Set.mem_preimage, sB, Set.mem_iInter, evAt, Set.mem_ofPred_eq, f1B, f2B, f3B]
          constructor
          · intro h j hj; obtain ⟨k, hk⟩ := h ⟨j, hj⟩; exact ⟨k.1, Finset.mem_range.2 k.2, hk⟩
          · intro h ⟨j, hj⟩; obtain ⟨k, hk, hlt⟩ := h j hj; exact ⟨⟨k, Finset.mem_range.1 hk⟩, hlt⟩
        rw [← hpreA, ← hpreB, indepFun_iff_measure_inter_preimage_eq_mul.1 h123AB _ _ hmsA hmsB,
          hpreA, hpreB, ih hU_good]
    rw [hind_ev S_good Finset.Subset.rfl]
    exact Finset.prod_le_prod fun i _ => hsingle g i
  -- Now integrate over the countable `G` via `IndepFun G (L₁, L₂, L₃)`!
  have hind_GL : IndepFun G (fun ω => (L₁ ω, L₂ ω, L₃ ω)) P := by
    let φG : ((Time → ℝ) × (Time → ℝ) × (Time → ℝ)) → idxType := fun p i =>
      (⌊p.1 (u (seq i))⌋, ⌊p.2.1 (u (seq i))⌋, ⌊p.2.2 (u (seq i))⌋,
        (⌊p.2.2 (u (seq i) + W)⌋ - ⌊p.2.2 (u (seq i))⌋).toNat,
        if h : 0 < i.1 then
          let prev : Fin S.card := ⟨i.1 - 1, by omega⟩
          decide (⌊p.1 (u (seq prev))⌋ < ⌊p.1 (u (seq i))⌋
            ∧ ⌊p.2.1 (u (seq prev))⌋ < ⌊p.2.1 (u (seq i))⌋
            ∧ ⌊p.2.2 (u (seq prev) + W)⌋ < ⌊p.2.2 (u (seq i))⌋)
        else true)
    have hmφG : Measurable φG := by
      refine measurable_pi_iff.2 fun i => ?_
      have hm1 : Measurable fun p : (Time → ℝ) × (Time → ℝ) × (Time → ℝ) => ⌊p.1 (u (seq i))⌋ :=
        Int.measurable_floor.comp ((measurable_pi_apply _).comp measurable_fst)
      have hm2 : Measurable fun p : (Time → ℝ) × (Time → ℝ) × (Time → ℝ) => ⌊p.2.1 (u (seq i))⌋ :=
        Int.measurable_floor.comp
          ((measurable_pi_apply _).comp (measurable_fst.comp measurable_snd))
      have hm3 : Measurable fun p : (Time → ℝ) × (Time → ℝ) × (Time → ℝ) => ⌊p.2.2 (u (seq i))⌋ :=
        Int.measurable_floor.comp
          ((measurable_pi_apply _).comp (measurable_snd.comp measurable_snd))
      have hm3w : Measurable fun p : (Time → ℝ) × (Time → ℝ) × (Time → ℝ) =>
          ⌊p.2.2 (u (seq i) + W)⌋ :=
        Int.measurable_floor.comp
          ((measurable_pi_apply _).comp (measurable_snd.comp measurable_snd))
      have hmn : Measurable fun p : (Time → ℝ) × (Time → ℝ) × (Time → ℝ) =>
          (⌊p.2.2 (u (seq i) + W)⌋ - ⌊p.2.2 (u (seq i))⌋).toNat :=
        (measurable_from_top (f := Int.toNat)).comp (hm3w.sub hm3)
      have hmf : Measurable fun p : (Time → ℝ) × (Time → ℝ) × (Time → ℝ) =>
          if h : 0 < i.1 then
            let prev : Fin S.card := ⟨i.1 - 1, by omega⟩
            decide (⌊p.1 (u (seq prev))⌋ < ⌊p.1 (u (seq i))⌋
              ∧ ⌊p.2.1 (u (seq prev))⌋ < ⌊p.2.1 (u (seq i))⌋
              ∧ ⌊p.2.2 (u (seq prev) + W)⌋ < ⌊p.2.2 (u (seq i))⌋)
          else true := by
        by_cases h0 : 0 < i.1
        · simp only [h0, ↓reduceDIte]
          have hp1 : Measurable fun p : (Time → ℝ) × (Time → ℝ) × (Time → ℝ) =>
              ⌊p.1 (u (seq ⟨i.1 - 1, by omega⟩))⌋ :=
            Int.measurable_floor.comp ((measurable_pi_apply _).comp measurable_fst)
          have hp2 : Measurable fun p : (Time → ℝ) × (Time → ℝ) × (Time → ℝ) =>
              ⌊p.2.1 (u (seq ⟨i.1 - 1, by omega⟩))⌋ :=
            Int.measurable_floor.comp
              ((measurable_pi_apply _).comp (measurable_fst.comp measurable_snd))
          have hp3 : Measurable fun p : (Time → ℝ) × (Time → ℝ) × (Time → ℝ) =>
              ⌊p.2.2 (u (seq ⟨i.1 - 1, by omega⟩) + W)⌋ :=
            Int.measurable_floor.comp
              ((measurable_pi_apply _).comp (measurable_snd.comp measurable_snd))
          exact (measurable_of_countable (f := fun z : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) =>
              decide (z.1.1 < z.1.2 ∧ z.2.1.1 < z.2.1.2 ∧ z.2.2.1 < z.2.2.2))).comp
            ((hp1.prodMk hm1).prodMk ((hp2.prodMk hm2).prodMk (hp3.prodMk hm3)))
        · simp only [h0, ↓reduceDIte]; exact measurable_const
      exact hm1.prodMk (hm2.prodMk (hm3.prodMk (hmn.prodMk hmf)))
    exact hind_CL.comp hmφG measurable_id
  -- Bound our target event by `⋃ g : idxType, {ω | G ω = g} ∩ ⋂ i ∈ S_good g, evAt g i`!
  have hcov_G : {ω | ∀ m ∈ S, ∃ k : ℤ, ⌊C₃ ω (u m)⌋ ≤ k ∧ k ≤ ⌊C₃ ω (u m + W)⌋
        ∧ d < L₁ ω ⌊C₁ ω (u m)⌋ + L₂ ω ⌊C₂ ω (u m)⌋ + L₃ ω k}
      ⊆ ⋃ g : idxType, {ω | G ω = g} ∩ (⋂ i ∈ Finset.univ.filter (fun i : Fin S.card =>
          (g i).2.2.2.2 = true), evAt g i) := by
    intro ω hω
    refine Set.mem_iUnion.2 ⟨G ω, rfl, Set.mem_iInter₂.2 fun i _ => ?_⟩
    obtain ⟨k, hk1, hk2, hlt⟩ := hω (seq i) (hseq_mem i)
    have hkn : (k - ⌊C₃ ω (u (seq i))⌋).toNat
        < (⌊C₃ ω (u (seq i) + W)⌋ - ⌊C₃ ω (u (seq i))⌋).toNat + 1 := by omega
    refine ⟨(k - ⌊C₃ ω (u (seq i))⌋).toNat, Finset.mem_range.2 hkn, ?_⟩
    have hkeq : ⌊C₃ ω (u (seq i))⌋ + ((k - ⌊C₃ ω (u (seq i))⌋).toNat : ℤ) = k := by
      rw [Int.toNat_of_nonneg (by omega)]; ring
    dsimp only [G]; rw [hkeq]; exact hlt
  -- Factor `P ({G = g} ∩ ⋂_{i ∈ S_good g} evAt g i) = P {G = g} * P (⋂_{i ∈ S_good g} evAt g i)`!
  let wG : idxType → ℝ≥0∞ := fun g =>
    ∏ i : Fin S.card,
      if (g i).2.2.2.2 = true
      then ENNReal.ofReal ((((g i).2.2.2.1 + 1 : ℕ) : ℝ) * posExp3Tail a b d)
      else 1
  have hterm_G : ∀ g : idxType,
      P ({ω | G ω = g} ∩ (⋂ i ∈ Finset.univ.filter (fun i : Fin S.card =>
          (g i).2.2.2.2 = true), evAt g i))
        ≤ P {ω | G ω = g} * wG g := by
    intro g
    by_cases hne : ∃ ω, G ω = g
    · obtain ⟨ω₀, hω₀⟩ := hne
      have hg : ValidG g := hω₀ ▸ hG_valid ω₀
      let S_good := Finset.univ.filter fun i : Fin S.card => (g i).2.2.2.2 = true
      let SL : Set ((ℤ → ℝ) × (ℤ → ℝ) × (ℤ → ℝ)) :=
        ⋂ i ∈ S_good, ⋃ k : Fin ((g i).2.2.2.1 + 1),
          {p | d < p.1 (g i).1 + p.2.1 (g i).2.1 + p.2.2 ((g i).2.2.1 + (k.1 : ℤ))}
      have hmSL : MeasurableSet SL := Finset.measurableSet_biInter _ fun i _ =>
        MeasurableSet.iUnion fun k => measurableSet_lt measurable_const
          ((((measurable_pi_apply (g i).1).comp measurable_fst).add
            ((measurable_pi_apply (g i).2.1).comp (measurable_fst.comp measurable_snd))).add
            ((measurable_pi_apply ((g i).2.2.1 + (k.1 : ℤ))).comp
              (measurable_snd.comp measurable_snd)))
      have hpreL : (fun ω => (L₁ ω, L₂ ω, L₃ ω)) ⁻¹' SL = ⋂ i ∈ S_good, evAt g i := by
        ext ω
        simp only [Set.mem_preimage, SL, Set.mem_iInter, Set.mem_iUnion, evAt, Set.mem_ofPred_eq]
        refine forall₂_congr fun i _ => ⟨fun ⟨k, h⟩ => ⟨k.1, Finset.mem_range.2 k.2, h⟩,
          fun ⟨k, hk, h⟩ => ⟨⟨k, Finset.mem_range.1 hk⟩, h⟩⟩
      rw [← hpreL, show {ω | G ω = g} = G ⁻¹' {g} from rfl,
        indepFun_iff_measure_inter_preimage_eq_mul.1 hind_GL _ _ (measurableSet_singleton g) hmSL,
        hpreL]
      have hwG_eq : wG g = ∏ i ∈ S_good,
          ENNReal.ofReal ((((g i).2.2.2.1 + 1 : ℕ) : ℝ) * posExp3Tail a b d) := by
        dsimp only [wG, S_good]
        rw [← Finset.prod_filter]
      rw [hwG_eq]
      exact mul_le_mul_right (hfixed_g g hg) _
    · have hemp : {ω | G ω = g} = ∅ := Set.eq_empty_of_forall_notMem fun ω hω => hne ⟨ω, hω⟩
      rw [hemp, Set.empty_inter, measure_empty, zero_mul]
  -- Now `∑' g, P {G = g} * wG g = ∫⁻ ω, wG (G ω) ∂P`!
  have hsum_eq : ∑' g : idxType, P {ω | G ω = g} * wG g = ∫⁻ ω, wG (G ω) ∂P := by
    have hpt : ∀ ω, wG (G ω) = ∑' g : idxType, ({ω' | G ω' = g}).indicator (fun _ => wG g) ω :=
      fun ω => by
        rw [tsum_eq_single (G ω) fun g hg => Set.indicator_of_notMem (by simp [Ne.symm hg]) _]
        simp
    simp_rw [hpt]
    symm
    rw [lintegral_tsum (f := fun g ω => ({ω' | G ω' = g}).indicator (fun _ => wG g) ω) fun g =>
      (measurable_const.indicator (hG_meas (measurableSet_singleton g))).aemeasurable]
    refine tsum_congr fun g => ?_
    have hmg : MeasurableSet {ω' | G ω' = g} := hG_meas (measurableSet_singleton g)
    rw [lintegral_indicator hmg, setLIntegral_const, mul_comm]
  let F_i : Fin S.card → Ω → ℝ≥0∞ := fun i ω =>
    (if isFresh ω i = false then (1 : ℝ≥0∞) else 0)
      + ENNReal.ofReal (((((⌊C₃ ω (u (seq i) + W)⌋ - ⌊C₃ ω (u (seq i))⌋).toNat + 1 : ℕ) : ℝ))
          * posExp3Tail a b d)
  have hpt_le : ∀ ω, wG (G ω) ≤ ∏ i : Fin S.card, F_i i ω := fun ω => by
    refine Finset.prod_le_prod fun i _ => ?_
    dsimp only [wG, G, F_i]
    by_cases hf : isFresh ω i = true
    · simp only [hf, ↓reduceIte, Bool.true_eq_false, zero_add]; exact le_rfl
    · have hf0 : isFresh ω i = false := Bool.eq_false_iff.2 hf
      simp only [hf0, Bool.false_eq_true, ↓reduceIte]; exact le_self_add
  -- Use a.s. integer values of unit-jump `C₃` so `⌊C₃(u+W)⌋ - ⌊C₃(u)⌋ = ⌊C₃(u+W) - C₃(u)⌋` a.s.
  have hInt_C : ∀ {r : ℝ} {C : Ω → Time → ℝ}, EpisodeProcess r (Measure.dirac 1) C P →
      ∀ t : Time, ∀ᵐ ω ∂P, ∃ z : ℤ, C ω t = (z : ℝ) := by
    intro r C hEp t
    have hnat : ∀ {a b : Time}, a ≤ b → ∀ᵐ ω ∂P, ∃ n : ℕ, C ω b - C ω a = (n : ℝ) := by
      intro a b hab
      have hlaw := hEp.law a b hab
      let Zset : Set ℝ := Set.range fun n : ℕ => (n : ℝ)
      have hmZ : MeasurableSet Zset := (Set.countable_range _).measurableSet
      have hsum_dirac : ∀ n : ℕ,
          GenerativeWorld.sumLaw (Measure.dirac (1 : ℝ)) n = Measure.dirac (n : ℝ) := by
        intro n; induction n with
        | zero => simp [GenerativeWorld.sumLaw]
        | succ n ih =>
          simp only [GenerativeWorld.sumLaw, ih, Measure.dirac_conv_dirac, Nat.cast_add,
            Nat.cast_one]
      have hcompl0 :
          GenerativeWorld.pauseLaw (Real.toNNReal (r * (b - a))) (Measure.dirac 1) Zsetᶜ = 0 := by
        rw [GenerativeWorld.pauseLaw, Measure.sum_apply _ hmZ.compl]
        refine tsum_eq_zero_iff.2 fun n => ?_
        simp only [smul_apply, smul_eq_mul, hsum_dirac n, Measure.dirac_apply' _ hmZ.compl]
        have hmem : (n : ℝ) ∈ Zset := ⟨n, rfl⟩
        simp [hmem]
      rw [ae_iff]
      have hpre : {ω | ¬ ∃ n : ℕ, C ω b - C ω a = (n : ℝ)}
          = (fun ω => C ω b - C ω a) ⁻¹' Zsetᶜ := by
        ext ω; simp [Zset, eq_comm]
      rw [hpre, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hmZ.compl, hlaw.map_eq,
        hcompl0]
    by_cases ht : 0 ≤ t
    · filter_upwards [hnat ht] with ω ⟨n, hn⟩
      rw [hEp.zero ω, sub_zero] at hn; exact ⟨n, by exact_mod_cast hn⟩
    · filter_upwards [hnat (le_of_not_ge ht)] with ω ⟨n, hn⟩
      rw [hEp.zero ω, zero_sub] at hn; exact ⟨-n, by push_cast; linarith⟩
  have hae_int3 : ∀ᵐ ω ∂P, ∀ i : Fin S.card,
      ∃ z : ℤ, C₃ ω (u (seq i)) = (z : ℝ) := by
    rw [ae_all_iff]; exact fun i => hInt_C hC₃_ep (u (seq i))
  -- Define pure-increment upper bound `F_inc i ω`:
  let isFreshInc : Ω → Fin S.card → Bool := fun ω i =>
    if h : 0 < i.1 then
      let prev : Fin S.card := ⟨i.1 - 1, by omega⟩
      decide (1 ≤ C₁ ω (u (seq i)) - C₁ ω (u (seq prev))
        ∧ 1 ≤ C₂ ω (u (seq i)) - C₂ ω (u (seq prev))
        ∧ 1 ≤ C₃ ω (u (seq i)) - C₃ ω (u (seq prev) + W))
    else true
  let F_inc : Fin S.card → Ω → ℝ≥0∞ := fun i ω =>
    (if isFreshInc ω i = false then (1 : ℝ≥0∞) else 0)
      + ENNReal.ofReal ((((⌊C₃ ω (u (seq i) + W) - C₃ ω (u (seq i))⌋.toNat + 1 : ℕ) : ℝ))
          * posExp3Tail a b d)
  have hle_inc_ae : ∀ᵐ ω ∂P, wG (G ω) ≤ ∏ i : Fin S.card, F_inc i ω := by
    filter_upwards [hae_int3] with ω hint3
    refine (hpt_le ω).trans (Finset.prod_le_prod fun i _ => add_le_add ?_ ?_)
    · by_cases hf : isFresh ω i = false
      · have hf' : isFreshInc ω i = false := by
          by_contra hne
          have ht : isFreshInc ω i = true := Bool.eq_true_of_not_eq_false hne
          have h0 : 0 < i.1 := by
            by_contra h0; dsimp only [isFresh] at hf; rw [dite_eq_right h0] at hf
            exact Bool.noConfusion hf
          dsimp only [isFreshInc] at ht; rw [dite_eq_left h0] at ht
          obtain ⟨h1, h2, h3⟩ := of_decide_eq_true ht
          have hlt1 : ⌊C₁ ω (u (seq ⟨i.1 - 1, by omega⟩))⌋ < ⌊C₁ ω (u (seq i))⌋ := by
            have ha := Int.floor_le (C₁ ω (u (seq ⟨i.1 - 1, by omega⟩)))
            have hb := Int.le_floor.2 (show ((⌊C₁ ω (u (seq ⟨i.1 - 1, by omega⟩))⌋ + 1 : ℤ) : ℝ)
              ≤ C₁ ω (u (seq i)) by push_cast; linarith)
            omega
          have hlt2 : ⌊C₂ ω (u (seq ⟨i.1 - 1, by omega⟩))⌋ < ⌊C₂ ω (u (seq i))⌋ := by
            have ha := Int.floor_le (C₂ ω (u (seq ⟨i.1 - 1, by omega⟩)))
            have hb := Int.le_floor.2 (show ((⌊C₂ ω (u (seq ⟨i.1 - 1, by omega⟩))⌋ + 1 : ℤ) : ℝ)
              ≤ C₂ ω (u (seq i)) by push_cast; linarith)
            omega
          have hlt3 : ⌊C₃ ω (u (seq ⟨i.1 - 1, by omega⟩) + W)⌋ < ⌊C₃ ω (u (seq i))⌋ := by
            have ha := Int.floor_le (C₃ ω (u (seq ⟨i.1 - 1, by omega⟩) + W))
            have hb := Int.le_floor.2 (show ((⌊C₃ ω (u (seq ⟨i.1 - 1, by omega⟩) + W)⌋ + 1 : ℤ) : ℝ)
              ≤ C₃ ω (u (seq i)) by push_cast; linarith)
            omega
          have ht' : isFresh ω i = true := by
            dsimp only [isFresh]; rw [dite_eq_left h0]; exact decide_eq_true ⟨hlt1, hlt2, hlt3⟩
          rw [ht'] at hf; exact Bool.noConfusion hf
        rw [ite_eq_left hf, ite_eq_left hf']
      · rw [ite_eq_right hf]; exact bot_le
    · obtain ⟨z, hz⟩ := hint3 i
      have heq : ⌊C₃ ω (u (seq i) + W)⌋ - ⌊C₃ ω (u (seq i))⌋
          = ⌊C₃ ω (u (seq i) + W) - C₃ ω (u (seq i))⌋ := by
        rw [hz, Int.floor_intCast, Int.floor_sub_intCast]
      rw [heq]
  -- Mutual independence of `F_inc` across `i : Fin S.card`!
  have hmF_inc : ∀ i : Fin S.card, Measurable (F_inc i) := fun i => by
    have hm_w : Measurable fun ω => ⌊C₃ ω (u (seq i) + W) - C₃ ω (u (seq i))⌋.toNat :=
      (measurable_from_top (f := Int.toNat)).comp (Int.measurable_floor.comp
        (((measurable_pi_apply _).comp hmC₃).sub ((measurable_pi_apply _).comp hmC₃)))
    have hm_f : Measurable fun ω => isFreshInc ω i := by
      dsimp only [isFreshInc]
      by_cases h0 : 0 < i.1
      · simp only [h0, ↓reduceDIte]
        have hm1 := ((measurable_pi_apply (u (seq i))).comp hmC₁).sub
          ((measurable_pi_apply (u (seq ⟨i.1 - 1, by omega⟩))).comp hmC₁)
        have hm2 := ((measurable_pi_apply (u (seq i))).comp hmC₂).sub
          ((measurable_pi_apply (u (seq ⟨i.1 - 1, by omega⟩))).comp hmC₂)
        have hm3 := ((measurable_pi_apply (u (seq i))).comp hmC₃).sub
          ((measurable_pi_apply (u (seq ⟨i.1 - 1, by omega⟩) + W)).comp hmC₃)
        have heq_b : (fun ω => decide (1 ≤ C₁ ω (u (seq i)) - C₁ ω (u (seq ⟨i.1 - 1, by omega⟩))
              ∧ 1 ≤ C₂ ω (u (seq i)) - C₂ ω (u (seq ⟨i.1 - 1, by omega⟩))
              ∧ 1 ≤ C₃ ω (u (seq i)) - C₃ ω (u (seq ⟨i.1 - 1, by omega⟩) + W)))
            = fun ω => if 1 ≤ C₁ ω (u (seq i)) - C₁ ω (u (seq ⟨i.1 - 1, by omega⟩))
              ∧ 1 ≤ C₂ ω (u (seq i)) - C₂ ω (u (seq ⟨i.1 - 1, by omega⟩))
              ∧ 1 ≤ C₃ ω (u (seq i)) - C₃ ω (u (seq ⟨i.1 - 1, by omega⟩) + W)
              then true else false := by
          funext ω; simp
        rw [heq_b]
        exact Measurable.ite
          ((measurableSet_le measurable_const hm1).inter
            ((measurableSet_le measurable_const hm2).inter (measurableSet_le measurable_const hm3)))
          measurable_const measurable_const
      · simp only [h0, ↓reduceDIte]; exact measurable_const
    exact (Measurable.ite (hm_f (measurableSet_singleton false))
        measurable_const measurable_const).add
      (ENNReal.measurable_ofReal.comp
        (((measurable_from_top (f := fun n : ℕ => ((n + 1 : ℕ) : ℝ))).comp hm_w).mul
          measurable_const))
  have hind_Finc : iIndepFun F_inc P := by
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
      intro U sets _
      have : U = ∅ := Finset.eq_empty_of_forall_notMem fun i _ => by have := i.2; omega
      subst this; simp
    · -- Monotone grids for `C₁`, `C₂` (`Fin S.card`) and `C₃` (`Fin (2 * S.card)`).
      let t12 : Fin S.card → Time := fun i => u (seq i)
      have ht12_mono : Monotone t12 := fun i j hij => by
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact le_rfl
        · linarith [hseq_gap i j hlt]
      let t3 : Fin (2 * S.card) → Time := fun k =>
        if k.1 % 2 = 0 then u (seq ⟨k.1 / 2, by omega⟩)
        else u (seq ⟨k.1 / 2, by omega⟩) + W
      have ht3_mono : Monotone t3 := fun k₁ k₂ hk => by
        dsimp only [t3]
        have hdiv : k₁.1 / 2 ≤ k₂.1 / 2 := Nat.div_le_div_right hk
        rcases eq_or_lt_of_le hdiv with heq | hlt
        · split_ifs with h1 h2
          · simp [heq]
          · simp [heq]; linarith
          · omega
          · simp [heq]
        · have hgap := hseq_gap ⟨k₁.1 / 2, by omega⟩ ⟨k₂.1 / 2, by omega⟩ hlt
          split_ifs <;> linarith
      have hind1_raw := hC₁_ep.increments (S.card - 1)
        (fun j : Fin (S.card - 1 + 1) => t12 ⟨j.1, by omega⟩)
        (fun i j hij => ht12_mono (show (⟨i.1, _⟩ : Fin S.card) ≤ ⟨j.1, _⟩ from hij))
      have hind2_raw := hC₂_ep.increments (S.card - 1)
        (fun j : Fin (S.card - 1 + 1) => t12 ⟨j.1, by omega⟩)
        (fun i j hij => ht12_mono (show (⟨i.1, _⟩ : Fin S.card) ≤ ⟨j.1, _⟩ from hij))
      have hind3_raw := hC₃_ep.increments (2 * S.card - 1)
        (fun j : Fin (2 * S.card - 1 + 1) => t3 ⟨j.1, by omega⟩)
        (fun i j hij => ht3_mono (show (⟨i.1, _⟩ : Fin (2 * S.card)) ≤ ⟨j.1, _⟩ from hij))
      let I1 : Fin S.card → Ω → ℝ := fun i ω =>
        if h : 0 < i.1 then C₁ ω (u (seq i)) - C₁ ω (u (seq ⟨i.1 - 1, by omega⟩)) else 0
      let I2 : Fin S.card → Ω → ℝ := fun i ω =>
        if h : 0 < i.1 then C₂ ω (u (seq i)) - C₂ ω (u (seq ⟨i.1 - 1, by omega⟩)) else 0
      let I3 : Fin S.card → Ω → ℝ × ℝ := fun i ω =>
        (if h : 0 < i.1 then C₃ ω (u (seq i)) - C₃ ω (u (seq ⟨i.1 - 1, by omega⟩) + W) else 0,
         C₃ ω (u (seq i) + W) - C₃ ω (u (seq i)))
      have hmI1 : ∀ i, Measurable (I1 i) := fun i => by
        dsimp only [I1]; split_ifs
        · exact ((measurable_pi_apply _).comp hmC₁).sub ((measurable_pi_apply _).comp hmC₁)
        · exact measurable_const
      have hmI2 : ∀ i, Measurable (I2 i) := fun i => by
        dsimp only [I2]; split_ifs
        · exact ((measurable_pi_apply _).comp hmC₂).sub ((measurable_pi_apply _).comp hmC₂)
        · exact measurable_const
      have hmI3 : ∀ i, Measurable (I3 i) := fun i => by
        refine Measurable.prodMk ?_ (((measurable_pi_apply _).comp hmC₃).sub
          ((measurable_pi_apply _).comp hmC₃))
        split_ifs
        · exact ((measurable_pi_apply _).comp hmC₃).sub ((measurable_pi_apply _).comp hmC₃)
        · exact measurable_const
      -- `I1` is `iIndepFun` (since `i = 0` is constant `0` and `i > 0` is `hind1_raw (i - 1)`)!
      have hind_const0 : ∀ {X_raw : Fin (S.card - 1) → Ω → ℝ}
          {X_ext : Fin S.card → Ω → ℝ},
          iIndepFun X_raw P → (∀ ω, X_ext ⟨0, hpos⟩ ω = 0) →
          (∀ (i : Fin S.card) (h : 0 < i.1), X_ext i = X_raw ⟨i.1 - 1, by omega⟩) →
          iIndepFun X_ext P := by
        intro X_raw X_ext hraw hzero hpos_eq
        refine iIndepFun_iff_measure_inter_preimage_eq_mul.2 fun U sets hsets => ?_
        by_cases h0U : (⟨0, hpos⟩ : Fin S.card) ∈ U
        · have hU_eq : U = insert ⟨0, hpos⟩ (U.erase ⟨0, hpos⟩) := (Finset.insert_erase h0U).symm
          rw [hU_eq, Finset.set_biInter_insert, Finset.prod_insert (Finset.notMem_erase _ _)]
          have hpre0 : X_ext ⟨0, hpos⟩ ⁻¹' sets ⟨0, hpos⟩
              = if (0 : ℝ) ∈ sets ⟨0, hpos⟩ then Set.univ else ∅ := by
            ext ω; simp [hzero ω]
          rw [hpre0]
          split_ifs with h0in
          · rw [Set.univ_inter, measure_univ, one_mul]
            let U' : Finset (Fin (S.card - 1)) := (U.erase ⟨0, hpos⟩).attach.image fun j =>
              ⟨j.1.1 - 1, by
                have hlt := j.1.2
                have hne := (Finset.mem_erase.1 j.2).1
                have : j.1.1 ≠ 0 := fun h => hne (Fin.ext h)
                omega⟩
            have hmul := iIndepFun_iff_measure_inter_preimage_eq_mul.1 hraw U'
              (sets := fun k => sets ⟨k.1 + 1, by have := k.2; omega⟩) (fun k hk => by
                obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hk
                have hjU := (Finset.mem_erase.1 j.2).2
                have hjne := (Finset.mem_erase.1 j.2).1
                have hjlt := j.1.2
                have hj0 : 0 < j.1.1 := Nat.pos_of_ne_zero fun h => hjne (Fin.ext h)
                have hjeq : (⟨j.1.1 - 1 + 1, by omega⟩ : Fin S.card) = j.1 :=
                  Fin.ext (by dsimp only; omega)
                rw [hjeq]; exact hsets j.1 hjU)
            have hL : (⋂ i ∈ U.erase ⟨0, hpos⟩, X_ext i ⁻¹' sets i)
                = ⋂ k ∈ U', X_raw k ⁻¹' sets ⟨k.1 + 1, by have := k.2; omega⟩ := by
              ext ω; simp only [Set.mem_iInter, Set.mem_preimage, U', Finset.mem_image,
                Finset.mem_attach, true_and, Subtype.exists]
              constructor
              · intro h k hk
                obtain ⟨j, hj, rfl⟩ := hk
                have hjlt := j.2
                have hj0 : 0 < j.1 :=
                  Nat.pos_of_ne_zero fun h0 => (Finset.mem_erase.1 hj).1 (Fin.ext h0)
                have hjeq : (⟨j.1 - 1 + 1, by omega⟩ : Fin S.card) = j :=
                  Fin.ext (by dsimp only; omega)
                rw [hjeq, ← hpos_eq j hj0]; exact h j hj
              · intro h j hj
                have hjlt := j.2
                have hj0 : 0 < j.1 :=
                  Nat.pos_of_ne_zero fun h0 => (Finset.mem_erase.1 hj).1 (Fin.ext h0)
                have hjeq : (⟨j.1 - 1 + 1, by omega⟩ : Fin S.card) = j :=
                  Fin.ext (by dsimp only; omega)
                rw [hpos_eq j hj0]
                simpa [hjeq] using h ⟨j.1 - 1, by omega⟩ ⟨j, hj, rfl⟩
            have hR : ∏ i ∈ U.erase ⟨0, hpos⟩, P (X_ext i ⁻¹' sets i)
                = ∏ k ∈ U', P (X_raw k ⁻¹' sets ⟨k.1 + 1, by have := k.2; omega⟩) := by
              rw [← Finset.prod_attach (U.erase ⟨0, hpos⟩)]
              dsimp only [U']
              rw [Finset.prod_image fun j₁ _ j₂ _ heq => Subtype.ext (Fin.ext (by
                have h1 : 0 < j₁.1.1 :=
                  Nat.pos_of_ne_zero fun h0 => (Finset.mem_erase.1 j₁.2).1 (Fin.ext h0)
                have h2 : 0 < j₂.1.1 :=
                  Nat.pos_of_ne_zero fun h0 => (Finset.mem_erase.1 j₂.2).1 (Fin.ext h0)
                have hv : j₁.1.1 - 1 = j₂.1.1 - 1 := congrArg Fin.val heq
                omega))]
              refine Finset.prod_congr rfl fun j _ => ?_
              have hjlt := j.1.2
              have hj0 : 0 < j.1.1 :=
                Nat.pos_of_ne_zero fun h0 => (Finset.mem_erase.1 j.2).1 (Fin.ext h0)
              have hjeq : (⟨j.1.1 - 1 + 1, by omega⟩ : Fin S.card) = j.1 :=
                Fin.ext (by dsimp only; omega)
              rw [hjeq, ← hpos_eq j.1 hj0]
            rw [hL, hmul, hR]
          · rw [Set.empty_inter, measure_empty, zero_mul]
        · let U' : Finset (Fin (S.card - 1)) := U.attach.image fun j =>
            ⟨j.1.1 - 1, by
              have hlt := j.1.2
              have hne0 : j.1.1 ≠ 0 := fun h => h0U ((Fin.ext h : j.1 = ⟨0, hpos⟩) ▸ j.2)
              omega⟩
          have hmul := iIndepFun_iff_measure_inter_preimage_eq_mul.1 hraw U'
            (sets := fun k => sets ⟨k.1 + 1, by have := k.2; omega⟩) (fun k hk => by
              obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hk
              have hjlt := j.1.2
              have hj0 : 0 < j.1.1 :=
                Nat.pos_of_ne_zero fun h0 => h0U ((Fin.ext h0 : j.1 = ⟨0, hpos⟩) ▸ j.2)
              have hjeq : (⟨j.1.1 - 1 + 1, by omega⟩ : Fin S.card) = j.1 :=
                Fin.ext (by dsimp only; omega)
              rw [hjeq]; exact hsets j.1 j.2)
          have hL : (⋂ i ∈ U, X_ext i ⁻¹' sets i)
              = ⋂ k ∈ U', X_raw k ⁻¹' sets ⟨k.1 + 1, by have := k.2; omega⟩ := by
            ext ω; simp only [Set.mem_iInter, Set.mem_preimage, U', Finset.mem_image,
              Finset.mem_attach, true_and, Subtype.exists]
            constructor
            · intro h k hk
              obtain ⟨j, hj, rfl⟩ := hk
              have hjlt := j.2
              have hj0 : 0 < j.1 :=
                Nat.pos_of_ne_zero fun h0 => h0U ((Fin.ext h0 : j = ⟨0, hpos⟩) ▸ hj)
              have hjeq : (⟨j.1 - 1 + 1, by omega⟩ : Fin S.card) = j :=
                Fin.ext (by dsimp only; omega)
              rw [hjeq, ← hpos_eq j hj0]; exact h j hj
            · intro h j hj
              have hjlt := j.2
              have hj0 : 0 < j.1 :=
                Nat.pos_of_ne_zero fun h0 => h0U ((Fin.ext h0 : j = ⟨0, hpos⟩) ▸ hj)
              have hjeq : (⟨j.1 - 1 + 1, by omega⟩ : Fin S.card) = j :=
                Fin.ext (by dsimp only; omega)
              rw [hpos_eq j hj0]
              simpa [hjeq] using h ⟨j.1 - 1, by omega⟩ ⟨j, hj, rfl⟩
          have hR : ∏ i ∈ U, P (X_ext i ⁻¹' sets i)
              = ∏ k ∈ U', P (X_raw k ⁻¹' sets ⟨k.1 + 1, by have := k.2; omega⟩) := by
            rw [← Finset.prod_attach U]
            dsimp only [U']
            rw [Finset.prod_image fun j₁ _ j₂ _ heq => Subtype.ext (Fin.ext (by
              have h1 : 0 < j₁.1.1 :=
                Nat.pos_of_ne_zero fun h0 => h0U ((Fin.ext h0 : j₁.1 = ⟨0, hpos⟩) ▸ j₁.2)
              have h2 : 0 < j₂.1.1 :=
                Nat.pos_of_ne_zero fun h0 => h0U ((Fin.ext h0 : j₂.1 = ⟨0, hpos⟩) ▸ j₂.2)
              have hv : j₁.1.1 - 1 = j₂.1.1 - 1 := congrArg Fin.val heq
              omega))]
            refine Finset.prod_congr rfl fun j _ => ?_
            have hjlt := j.1.2
            have hj0 : 0 < j.1.1 :=
              Nat.pos_of_ne_zero fun h0 => h0U ((Fin.ext h0 : j.1 = ⟨0, hpos⟩) ▸ j.2)
            have hjeq : (⟨j.1.1 - 1 + 1, by omega⟩ : Fin S.card) = j.1 :=
              Fin.ext (by dsimp only; omega)
            rw [hjeq, ← hpos_eq j.1 hj0]
          rw [hL, hmul, hR]
      have hI1_ind : iIndepFun I1 P := hind_const0 hind1_raw (fun _ => by simp [I1]) fun i hi => by
        funext ω; dsimp only [I1, t12]; rw [dite_eq_left hi]
        have heq : (⟨(⟨i.1 - 1, by omega⟩ : Fin (S.card - 1)).succ.1, by omega⟩ : Fin S.card) = i :=
          Fin.ext (by dsimp only [Fin.val_succ]; omega)
        rw [heq]; rfl
      have hI2_ind : iIndepFun I2 P := hind_const0 hind2_raw (fun _ => by simp [I2]) fun i hi => by
        funext ω; dsimp only [I2, t12]; rw [dite_eq_left hi]
        have heq : (⟨(⟨i.1 - 1, by omega⟩ : Fin (S.card - 1)).succ.1, by omega⟩ : Fin S.card) = i :=
          Fin.ext (by dsimp only [Fin.val_succ]; omega)
        rw [heq]; rfl
      have hI3_ind : iIndepFun I3 P := by
        let blk3 : Fin S.card → Finset (Fin (2 * S.card - 1)) := fun i =>
          if h : 0 < i.1 then {⟨2 * i.1 - 1, by omega⟩, ⟨2 * i.1, by omega⟩}
          else {⟨2 * i.1, by omega⟩}
        have hdisj3 : Pairwise fun i j : Fin S.card => Disjoint (blk3 i) (blk3 j) := by
          intro i j hne; rw [Finset.disjoint_left]
          intro k hk1 hk2
          dsimp only [blk3] at hk1 hk2
          have hne_val : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
          by_cases hi0 : 0 < i.1 <;> by_cases hj0 : 0 < j.1
          · rw [dite_eq_left hi0] at hk1; rw [dite_eq_left hj0] at hk2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk1 hk2
            rcases hk1 with rfl | rfl <;> rcases hk2 with h | h <;>
              (have := congrArg Fin.val h; dsimp only at this; omega)
          · rw [dite_eq_left hi0] at hk1; rw [dite_eq_right hj0] at hk2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk1 hk2
            rcases hk1 with rfl | rfl <;>
              (have := congrArg Fin.val hk2; dsimp only at this; omega)
          · rw [dite_eq_right hi0] at hk1; rw [dite_eq_left hj0] at hk2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk1 hk2
            subst hk1
            rcases hk2 with h | h <;>
              (have := congrArg Fin.val h; dsimp only at this; omega)
          · omega
        have hm3_raw : ∀ k : Fin (2 * S.card - 1), Measurable fun ω =>
            C₃ ω (t3 ⟨k.succ.1, by omega⟩) - C₃ ω (t3 ⟨k.castSucc.1, by omega⟩) := fun k =>
          ((measurable_pi_apply _).comp hmC₃).sub ((measurable_pi_apply _).comp hmC₃)
        let raw3 : Fin (2 * S.card - 1) → Ω → ℝ := fun k ω =>
          C₃ ω (t3 ⟨k.succ.1, by omega⟩) - C₃ ω (t3 ⟨k.castSucc.1, by omega⟩)
        have hI3_of_raw : ∀ (i : Fin S.card) (ω : Ω), I3 i ω =
            (if h : 0 < i.1 then raw3 ⟨2 * i.1 - 1, by omega⟩ ω else 0,
             raw3 ⟨2 * i.1, by omega⟩ ω) := fun i ω => by
          dsimp only [I3, raw3, t3]
          refine Prod.ext ?_ ?_
          · by_cases h0 : 0 < i.1
            · rw [dite_eq_left h0, dite_eq_left h0]
              have hodd : (2 * i.1 - 1) % 2 ≠ 0 := by omega
              have hev : (2 * i.1 - 1 + 1) % 2 = 0 := by omega
              have hd1 : (2 * i.1 - 1 + 1) / 2 = i.1 := by omega
              have hd2 : (2 * i.1 - 1) / 2 = i.1 - 1 := by omega
              simp only [Fin.val_succ, Fin.val_castSucc, hev, ↓reduceIte, hodd, hd1, hd2]
            · rw [dite_eq_right h0, dite_eq_right h0]
          · have hev : (2 * i.1) % 2 = 0 := by omega
            have hodd : (2 * i.1 + 1) % 2 ≠ 0 := by omega
            have hd1 : (2 * i.1 + 1) / 2 = i.1 := by omega
            have hd2 : (2 * i.1) / 2 = i.1 := by omega
            simp only [Fin.val_succ, Fin.val_castSucc, hev, ↓reduceIte, hodd, hd1, hd2]
        refine iIndepFun_iff_measure_inter_preimage_eq_mul.2 fun U sets hsets => ?_
        induction U using Finset.induction_on with
        | empty => simp
        | @insert i U hiU ih =>
          rw [Finset.set_biInter_insert, Finset.prod_insert hiU]
          have hdisj_iU : Disjoint (blk3 i) (U.biUnion blk3) :=
            (Finset.disjoint_biUnion_right (blk3 i) U blk3).2 fun j hj =>
              hdisj3 (fun h => hiU (h ▸ hj))
          have hind_pair : IndepFun (fun ω (k : blk3 i) => raw3 k.1 ω)
              (fun ω (k : U.biUnion blk3) => raw3 k.1 ω) P :=
            hind3_raw.indepFun_finset (blk3 i) (U.biUnion blk3) hdisj_iU hm3_raw
          let φi : (blk3 i → ℝ) → ℝ × ℝ := fun p =>
            (if h : 0 < i.1 then p ⟨⟨2 * i.1 - 1, by omega⟩, by simp [blk3, h]⟩ else 0,
             p ⟨⟨2 * i.1, by omega⟩, by dsimp only [blk3]; split_ifs <;> simp⟩)
          have hmφi : Measurable φi := Measurable.prodMk
            (by by_cases h0 : 0 < i.1
                · simp only [h0, ↓reduceDIte]; exact measurable_pi_apply _
                · simp only [h0, ↓reduceDIte]; exact measurable_const)
            (measurable_pi_apply _)
          let φU : (U.biUnion blk3 → ℝ) → (U → ℝ × ℝ) := fun p j =>
            (if h : 0 < j.1.1 then
                p ⟨⟨2 * j.1.1 - 1, by omega⟩,
                  Finset.mem_biUnion.2 ⟨j.1, j.2, by simp [blk3, h]⟩⟩
             else 0,
             p ⟨⟨2 * j.1.1, by omega⟩,
                Finset.mem_biUnion.2 ⟨j.1, j.2, by dsimp only [blk3]; split_ifs <;> simp⟩⟩)
          have hmφU : Measurable φU := measurable_pi_iff.2 fun j => Measurable.prodMk
            (by by_cases h0 : 0 < j.1.1
                · simp only [h0, ↓reduceDIte]; exact measurable_pi_apply _
                · simp only [h0, ↓reduceDIte]; exact measurable_const)
            (measurable_pi_apply _)
          have hind_iU := hind_pair.comp hmφi hmφU
          let sU : Set (U → ℝ × ℝ) := ⋂ j : U, (fun f : U → ℝ × ℝ => f j) ⁻¹' sets j.1
          have hmsU : MeasurableSet sU := MeasurableSet.iInter fun j =>
            (hsets j.1 (Finset.mem_insert_of_mem j.2)).preimage (measurable_pi_apply j)
          have hpre_i : (φi ∘ fun ω (k : blk3 i) => raw3 k.1 ω) ⁻¹' sets i = I3 i ⁻¹' sets i := by
            ext ω; simp only [Set.mem_preimage, Function.comp_apply, φi, hI3_of_raw i ω]
          have hpre_U : (φU ∘ fun ω (k : U.biUnion blk3) => raw3 k.1 ω) ⁻¹' sU
              = ⋂ j ∈ U, I3 j ⁻¹' sets j := by
            ext ω
            simp only [Set.mem_preimage, Function.comp_apply, sU, Set.mem_iInter, φU,
              Subtype.forall]
            refine forall₂_congr fun j hj => ?_; rw [hI3_of_raw j ω]
          rw [← hpre_i, ← hpre_U,
            indepFun_iff_measure_inter_preimage_eq_mul.1 hind_iU _ _
              (hsets i (Finset.mem_insert_self i U)) hmsU,
            hpre_i, hpre_U, ih fun j hj => hsets j (Finset.mem_insert_of_mem hj)]
      have hI23_ind : IndepFun (fun ω i => I2 i ω) (fun ω i => I3 i ω) P := by
        let ψ2 : (Time → ℝ) → (Fin S.card → ℝ) := fun g i =>
          if h : 0 < i.1 then g (u (seq i)) - g (u (seq ⟨i.1 - 1, by omega⟩)) else 0
        let ψ3 : (Time → ℝ) → (Fin S.card → ℝ × ℝ) := fun g i =>
          (if h : 0 < i.1 then g (u (seq i)) - g (u (seq ⟨i.1 - 1, by omega⟩) + W) else 0,
           g (u (seq i) + W) - g (u (seq i)))
        have hmψ2 : Measurable ψ2 := measurable_pi_iff.2 fun i => by
          by_cases h0 : 0 < i.1
          · simp only [ψ2, h0, ↓reduceDIte]
            exact (measurable_pi_apply _).sub (measurable_pi_apply _)
          · simp only [ψ2, h0, ↓reduceDIte]; exact measurable_const
        have hmψ3 : Measurable ψ3 := measurable_pi_iff.2 fun i => Measurable.prodMk
          (by by_cases h0 : 0 < i.1
              · simp only [h0, ↓reduceDIte]
                exact (measurable_pi_apply _).sub (measurable_pi_apply _)
              · simp only [h0, ↓reduceDIte]; exact measurable_const)
          ((measurable_pi_apply _).sub (measurable_pi_apply _))
        exact hind_C₂_C₃.comp hmψ2 hmψ3
      have hI23 := iIndepFun_prodMk (fun i => (hmI2 i).aemeasurable)
        (fun i => (hmI3 i).aemeasurable) hI2_ind hI3_ind hI23_ind
      have hI1_23_ind : IndepFun (fun ω i => I1 i ω) (fun ω i => (I2 i ω, I3 i ω)) P := by
        let ψ1 : (Time → ℝ) → (Fin S.card → ℝ) := fun g i =>
          if h : 0 < i.1 then g (u (seq i)) - g (u (seq ⟨i.1 - 1, by omega⟩)) else 0
        let ψ23 : (Time → ℝ) × (Time → ℝ) → (Fin S.card → ℝ × ℝ × ℝ) := fun p i =>
          (if h : 0 < i.1 then p.1 (u (seq i)) - p.1 (u (seq ⟨i.1 - 1, by omega⟩)) else 0,
           (if h : 0 < i.1 then p.2 (u (seq i)) - p.2 (u (seq ⟨i.1 - 1, by omega⟩) + W) else 0,
            p.2 (u (seq i) + W) - p.2 (u (seq i))))
        have hmψ1 : Measurable ψ1 := measurable_pi_iff.2 fun i => by
          by_cases h0 : 0 < i.1
          · simp only [ψ1, h0, ↓reduceDIte]
            exact (measurable_pi_apply _).sub (measurable_pi_apply _)
          · simp only [ψ1, h0, ↓reduceDIte]; exact measurable_const
        have hmψ23 : Measurable ψ23 := measurable_pi_iff.2 fun i => Measurable.prodMk
          (by by_cases h0 : 0 < i.1
              · simp only [h0, ↓reduceDIte]
                exact ((measurable_pi_apply _).comp measurable_fst).sub
                  ((measurable_pi_apply _).comp measurable_fst)
              · simp only [h0, ↓reduceDIte]; exact measurable_const)
          (Measurable.prodMk
            (by by_cases h0 : 0 < i.1
                · simp only [h0, ↓reduceDIte]
                  exact ((measurable_pi_apply _).comp measurable_snd).sub
                    ((measurable_pi_apply _).comp measurable_snd)
                · simp only [h0, ↓reduceDIte]; exact measurable_const)
            (((measurable_pi_apply _).comp measurable_snd).sub
              ((measurable_pi_apply _).comp measurable_snd)))
        exact hind_C₁_C₂₃.comp hmψ1 hmψ23
      have hI123 := iIndepFun_prodMk (fun i => (hmI1 i).aemeasurable)
        (fun i => ((hmI2 i).prodMk (hmI3 i)).aemeasurable) hI1_ind hI23 hI1_23_ind
      have hcomp := hI123.comp (fun (i : Fin S.card) (p : ℝ × (ℝ × (ℝ × ℝ))) =>
        (if (if 0 < i.1 then decide (1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2.1) else true) = false
          then (1 : ℝ≥0∞) else 0)
          + ENNReal.ofReal ((((⌊p.2.2.2⌋.toNat + 1 : ℕ) : ℝ)) * posExp3Tail a b d))
        (fun i => (Measurable.ite (by
          by_cases h0 : 0 < i.1
          · simp only [h0, ↓reduceIte]
            have hset : {p : ℝ × ℝ × ℝ × ℝ | decide (1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 1 ≤ p.2.2.1) = false}
                = ({p | 1 ≤ p.1} ∩ ({p | 1 ≤ p.2.1} ∩ {p | 1 ≤ p.2.2.1}))ᶜ := by
              ext p
              simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_inter_iff,
                decide_eq_false_iff_not]
            rw [hset]
            exact ((measurableSet_le measurable_const measurable_fst).inter
              ((measurableSet_le measurable_const (measurable_fst.comp measurable_snd)).inter
                (measurableSet_le measurable_const
                  (measurable_fst.comp (measurable_snd.comp measurable_snd))))).compl
          · simp only [h0, ↓reduceIte]
            have hemp : {p : ℝ × ℝ × ℝ × ℝ | true = false} = ∅ := by ext; simp
            rw [hemp]; exact MeasurableSet.empty)
          measurable_const measurable_const).add
          (ENNReal.measurable_ofReal.comp
            (((measurable_from_top (f := fun z : ℤ => ((z.toNat + 1 : ℕ) : ℝ))).comp
              (Int.measurable_floor.comp
                (measurable_snd.comp (measurable_snd.comp measurable_snd)))).mul
              measurable_const)))
      convert hcomp using 1
      funext i ω; dsimp only [F_inc, isFreshInc, I1, I2, I3, Function.comp_apply]
      by_cases h0 : 0 < i.1 <;> simp [h0]
  -- Bound each single-factor integral `∫⁻ ω, F_inc i ω ∂P ≤ ENNReal.ofReal q`!
  have hsingle_F : ∀ i : Fin S.card, ∫⁻ ω, F_inc i ω ∂P ≤ ENNReal.ofReal q := by
    intro i
    have hm1 : Measurable fun ω => if isFreshInc ω i = false then (1 : ℝ≥0∞) else 0 := by
      dsimp only [isFreshInc]
      by_cases h0 : 0 < i.1
      · simp only [h0, ↓reduceDIte]
        have h1 := ((measurable_pi_apply (u (seq i))).comp hmC₁).sub
          ((measurable_pi_apply (u (seq ⟨i.1 - 1, by omega⟩))).comp hmC₁)
        have h2 := ((measurable_pi_apply (u (seq i))).comp hmC₂).sub
          ((measurable_pi_apply (u (seq ⟨i.1 - 1, by omega⟩))).comp hmC₂)
        have h3 := ((measurable_pi_apply (u (seq i))).comp hmC₃).sub
          ((measurable_pi_apply (u (seq ⟨i.1 - 1, by omega⟩) + W)).comp hmC₃)
        exact Measurable.ite (by
          have hset : {ω | decide (1 ≤ C₁ ω (u (seq i)) - C₁ ω (u (seq ⟨i.1 - 1, by omega⟩))
                ∧ 1 ≤ C₂ ω (u (seq i)) - C₂ ω (u (seq ⟨i.1 - 1, by omega⟩))
                ∧ 1 ≤ C₃ ω (u (seq i)) - C₃ ω (u (seq ⟨i.1 - 1, by omega⟩) + W)) = false}
              = ({ω | 1 ≤ C₁ ω (u (seq i)) - C₁ ω (u (seq ⟨i.1 - 1, by omega⟩))}
                ∩ ({ω | 1 ≤ C₂ ω (u (seq i)) - C₂ ω (u (seq ⟨i.1 - 1, by omega⟩))}
                ∩ {ω | 1 ≤ C₃ ω (u (seq i)) - C₃ ω (u (seq ⟨i.1 - 1, by omega⟩) + W)}))ᶜ := by
            ext ω
            simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_inter_iff,
              decide_eq_false_iff_not]
          rw [hset]
          exact ((measurableSet_le measurable_const h1).inter
            ((measurableSet_le measurable_const h2).inter
              (measurableSet_le measurable_const h3))).compl)
          measurable_const measurable_const
      · simp only [h0, ↓reduceDIte]; exact measurable_const
    rw [lintegral_add_left hm1]
    have hpart1 : ∫⁻ ω, (if isFreshInc ω i = false then (1 : ℝ≥0∞) else 0) ∂P
        ≤ ENNReal.ofReal p_nr := by
      have heq : (fun ω => if isFreshInc ω i = false then (1 : ℝ≥0∞) else 0)
          = ({ω | isFreshInc ω i = false}).indicator (fun _ => (1 : ℝ≥0∞)) := by
        funext ω; by_cases h : isFreshInc ω i = false <;> simp [h]
      rw [heq]
      by_cases h0 : 0 < i.1
      · let prev : Fin S.card := ⟨i.1 - 1, by omega⟩
        have hgap := hseq_gap prev i (show prev < i by change i.1 - 1 < i.1; omega)
        have hcov_nr : {ω | isFreshInc ω i = false}
            ⊆ {ω | C₁ ω (u (seq i)) - C₁ ω (u (seq prev)) < 1}
              ∪ {ω | C₂ ω (u (seq i)) - C₂ ω (u (seq prev)) < 1}
              ∪ {ω | C₃ ω (u (seq i)) - C₃ ω (u (seq prev) + W) < 1} := by
          intro ω hω; dsimp only [isFreshInc, Set.mem_ofPred_eq] at hω
          rw [dite_eq_left h0, decide_eq_false_iff_not] at hω
          push Not at hω
          by_cases h1 : C₁ ω (u (seq i)) - C₁ ω (u (seq prev)) < 1
          · exact Or.inl (Or.inl h1)
          · by_cases h2 : C₂ ω (u (seq i)) - C₂ ω (u (seq prev)) < 1
            · exact Or.inl (Or.inr h2)
            · exact Or.inr (hω (not_lt.1 h1) (not_lt.1 h2))
        have hzero_law : ∀ {r : ℝ} {C : Ω → Time → ℝ} {a1 b1 len : ℝ},
            0 ≤ r → a1 + len ≤ b1 → 0 ≤ len →
            EpisodeProcess r (Measure.dirac 1) C P →
            P {ω | C ω b1 - C ω a1 < 1} ≤ ENNReal.ofReal (Real.exp (-r * len)) := by
          intro r C a1 b1 len hr hab hlen hEp
          have hlaw := hEp.law a1 b1 (by linarith)
          have hpre : {ω | C ω b1 - C ω a1 < 1} = (fun ω => C ω b1 - C ω a1) ⁻¹' Set.Iio 1 := rfl
          rw [hpre, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Iio,
            hlaw.map_eq, GenerativeWorld.pauseLaw, Measure.sum_apply _ measurableSet_Iio]
          have hsum_dirac : ∀ n : ℕ,
              GenerativeWorld.sumLaw (Measure.dirac (1 : ℝ)) n = Measure.dirac (n : ℝ) := by
            intro n; induction n with
            | zero => simp [GenerativeWorld.sumLaw]
            | succ n ih =>
              simp only [GenerativeWorld.sumLaw, ih, Measure.dirac_conv_dirac, Nat.cast_add,
                Nat.cast_one]
          rw [tsum_eq_single 0 fun n hn => by
            simp only [smul_apply, smul_eq_mul, hsum_dirac n,
              Measure.dirac_apply' _ measurableSet_Iio]
            have : ¬ ((n : ℝ) < 1) := not_lt.2 (by exact_mod_cast Nat.pos_of_ne_zero hn)
            simp [this]]
          simp only [smul_apply, smul_eq_mul, hsum_dirac 0, Nat.cast_zero,
            Measure.dirac_apply' _ measurableSet_Iio, Set.mem_Iio, zero_lt_one,
            Set.indicator_of_mem, Pi.one_apply, mul_one, poissonMeasure_singleton, pow_zero,
            Nat.factorial_zero, Nat.cast_one, div_one]
          rw [Real.coe_toNNReal _ (mul_nonneg hr (by linarith))]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith))
        have hnm_nr : MeasurableSet {ω | isFreshInc ω i = false} := by
          have := hm1 (measurableSet_singleton (1 : ℝ≥0∞))
          convert this using 1; ext ω; by_cases h : isFreshInc ω i = false <;> simp [h]
        rw [lintegral_indicator hnm_nr, setLIntegral_one]
        calc P {ω | isFreshInc ω i = false}
            ≤ P {ω | C₁ ω (u (seq i)) - C₁ ω (u (seq prev)) < 1}
              + P {ω | C₂ ω (u (seq i)) - C₂ ω (u (seq prev)) < 1}
              + P {ω | C₃ ω (u (seq i)) - C₃ ω (u (seq prev) + W) < 1} :=
              (measure_mono hcov_nr).trans ((measure_union_le _ _).trans
                (add_le_add (measure_union_le _ _) le_rfl))
          _ ≤ ENNReal.ofReal (Real.exp (-r₁ * (Δ_sep + W)))
              + ENNReal.ofReal (Real.exp (-r₂ * (Δ_sep + W)))
              + ENNReal.ofReal (Real.exp (-r₃ * Δ_sep)) :=
              add_le_add (add_le_add (hzero_law hr₁ (by linarith) (by linarith) hC₁_ep)
                (hzero_law hr₂ (by linarith) (by linarith) hC₂_ep))
                (hzero_law hr₃ (by linarith) hΔ hC₃_ep)
          _ = ENNReal.ofReal p_nr := by
              rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
                ← ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le]
      · have hemp : {ω | isFreshInc ω i = false} = ∅ := by
          ext ω; simp [isFreshInc, h0]
        rw [hemp, Set.indicator_empty, lintegral_zero]; exact bot_le
    have hpart2 : ∫⁻ ω, ENNReal.ofReal
            ((((⌊C₃ ω (u (seq i) + W) - C₃ ω (u (seq i))⌋.toNat + 1 : ℕ) : ℝ))
              * posExp3Tail a b d) ∂P
        ≤ ENNReal.ofReal ((1 + r₃ * W) * posExp3Tail a b d) := by
      have hlaw3 := hC₃_ep.law (u (seq i)) (u (seq i) + W) (by linarith)
      have hdiff : u (seq i) + W - u (seq i) = W := by ring
      rw [hdiff] at hlaw3
      let g3 : ℝ → ℝ≥0∞ := fun x =>
        ((⌊x⌋.toNat + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (posExp3Tail a b d)
      have hmg3 : Measurable g3 :=
        ((measurable_from_top (f := fun z : ℤ => ((z.toNat + 1 : ℕ) : ℝ≥0∞))).comp
          Int.measurable_floor).mul measurable_const
      have hpt3 : ∀ ω, ENNReal.ofReal
            ((((⌊C₃ ω (u (seq i) + W) - C₃ ω (u (seq i))⌋.toNat + 1 : ℕ) : ℝ))
              * posExp3Tail a b d)
          = g3 (C₃ ω (u (seq i) + W) - C₃ ω (u (seq i))) := fun ω => by
        dsimp only [g3]
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      simp_rw [hpt3]
      rw [← lintegral_map' hmg3.aemeasurable hlaw3.aemeasurable, hlaw3.map_eq,
        GenerativeWorld.pauseLaw, lintegral_sum_measure]
      have hsum_dirac : ∀ n : ℕ,
          GenerativeWorld.sumLaw (Measure.dirac (1 : ℝ)) n = Measure.dirac (n : ℝ) := by
        intro n; induction n with
        | zero => simp [GenerativeWorld.sumLaw]
        | succ n ih =>
          simp only [GenerativeWorld.sumLaw, ih, Measure.dirac_conv_dirac, Nat.cast_add,
            Nat.cast_one]
      have hterm_n : ∀ n : ℕ, ∫⁻ x, g3 x
            ∂(poissonMeasure (Real.toNNReal (r₃ * W)) {n}
              • GenerativeWorld.sumLaw (Measure.dirac 1) n)
          = poissonMeasure (Real.toNNReal (r₃ * W)) {n}
            * ((n + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (posExp3Tail a b d) := fun n => by
        rw [lintegral_smul_measure, smul_eq_mul, hsum_dirac n, lintegral_dirac' _ hmg3]
        dsimp only [g3]
        rw [Int.floor_natCast, Int.toNat_natCast, mul_assoc]
      simp_rw [hterm_n]
      rw [ENNReal.tsum_mul_right]
      have hpoi := lintegral_poisson_add_one (Real.toNNReal (r₃ * W))
      rw [lintegral_countable'] at hpoi
      have hrew : ∑' n : ℕ, poissonMeasure (Real.toNNReal (r₃ * W)) {n} * ((n + 1 : ℕ) : ℝ≥0∞)
          = ENNReal.ofReal (1 + r₃ * W) := by
        calc ∑' n : ℕ, poissonMeasure (Real.toNNReal (r₃ * W)) {n} * ((n + 1 : ℕ) : ℝ≥0∞)
            = ∑' n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) * poissonMeasure (Real.toNNReal (r₃ * W)) {n} :=
              tsum_congr fun n => mul_comm _ _
          _ = ENNReal.ofReal (1 + (Real.toNNReal (r₃ * W) : ℝ)) := hpoi
          _ = ENNReal.ofReal (1 + r₃ * W) := by
              rw [Real.coe_toNNReal _ (mul_nonneg hr₃ hW)]
      rw [hrew, ← ENNReal.ofReal_mul (by positivity)]
    calc _ ≤ ENNReal.ofReal p_nr + ENNReal.ofReal ((1 + r₃ * W) * posExp3Tail a b d) :=
          add_le_add hpart1 hpart2
      _ = ENNReal.ofReal q := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  calc P {ω | ∀ m ∈ S, ∃ k : ℤ, ⌊C₃ ω (u m)⌋ ≤ k ∧ k ≤ ⌊C₃ ω (u m + W)⌋
          ∧ d < L₁ ω ⌊C₁ ω (u m)⌋ + L₂ ω ⌊C₂ ω (u m)⌋ + L₃ ω k}
      ≤ P (⋃ g : idxType, {ω | G ω = g} ∩ (⋂ i ∈ Finset.univ.filter (fun i : Fin S.card =>
          (g i).2.2.2.2 = true), evAt g i)) := measure_mono hcov_G
    _ ≤ ∑' g : idxType, P ({ω | G ω = g} ∩ (⋂ i ∈ Finset.univ.filter (fun i : Fin S.card =>
          (g i).2.2.2.2 = true), evAt g i)) := measure_iUnion_le _
    _ ≤ ∑' g : idxType, P {ω | G ω = g} * wG g := tsum_le_tsum hterm_G
    _ = ∫⁻ ω, wG (G ω) ∂P := hsum_eq
    _ ≤ ∫⁻ ω, (∏ i : Fin S.card, F_inc i ω) ∂P := lintegral_mono_ae hle_inc_ae
    _ = ∏ i : Fin S.card, ∫⁻ ω, F_inc i ω ∂P :=
        lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind_Finc hmF_inc
    _ ≤ ∏ _i : Fin S.card, ENNReal.ofReal q := Finset.prod_le_prod fun i _ => hsingle_F i
    _ = ENNReal.ofReal q ^ S.card := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end SupJitterAndWeightedMaskInv

end Unisono.Solutions.Adaptive
