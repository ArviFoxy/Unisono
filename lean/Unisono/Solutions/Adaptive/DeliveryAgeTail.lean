/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.CodedCostBridgeV3
public import Unisono.Solutions.Adaptive.SubExpWitnessV3

/-!
# Forward Delivery-Age Tails, Ergodic `HasHybridRate` Combinators, and Generic Play Bounds

Algorithm-independent probabilistic and deterministic infrastructure for coded streaming
solutions in `StreamingWorld`:

* **Section 1 — Algebraic `HasHybridRate` Combinators:** almost-sure domination up to a finite
  transient (`HasHybridRate.of_ae_le`), additivity (`HasHybridRate.add`), nonnegative scaling
  (`HasHybridRate.const_mul`), and fixed-horizon time shifts (`HasHybridRate.shift_nat`).
* **Section 2 — Causal Delivery Before `.asked`:** for any `CodedSolution`, capture blocks handed
  before `.asked` are already queued (`coded_handed_lt_of_time_lt`) and in-flight messages arriving
  before `.asked` have already entered the receiver's view
  (`coded_inFlight_delivered_before_asked_mem_views`).
* **Section 3 — Forward Delivery Lag & Capture-Reference Staleness Tails:** deterministic timing
  and block-span bounds (`spkAskGap`, `capBlockSpanLo`, `capBlockSpanHi`, `captureAt_sub_bounds`,
  `captureAtM_block_bounds`, `out_sub_asked_le_spkAskGap`, `leastDelay_le_totalRoundTrip`,
  `deliveryAtM_eq_of_regular_shaped`, `builds_times_eq_AtM`), general independence and
  Foster–Lyapunov engines (`measure_indep_random_time_le`, `indepFun_prod_pair`,
  `subExpLaw_half_strict`, `lintegral_exp_half_backlogM_le_two`, `backlogM_add_le_max_backlogH`,
  `episode_past_indep_step`, `fosterLyapunov_inter_fail_le`, `indepFun_hasLaw_eval_predictable`),
  uniform exponential tail of `forwardDeliveryLag` (`streaming_forward_delivery_exp_tail`),
  sample-level and frame-level measurable dominators (`firstCapBlockGe`, `refAgeDom`,
  `frameUpperBlock`, `frameAgeSlack`, `refAgeFrameDom`, `refAgeFrameDomReal`), and their uniform
  exponential tails (including `ClusteredBurstLaw` links).
* **Section 4 — Shift-Ergodic & `L²`-Ergodic `HasHybridRate` Combinators:** lifts `limsup`
  index-average bounds, `L`-spaced negatively-correlated and independent `[0, 1]` sequences, and
  `shiftNat`-covariant observables into `HasHybridRate` on `accruedFrames` and `accruedOutputs`.
* **Section 5 — Generic Step-Bounded Missed-Sample & Discontinuity Bounds:** pathwise bounds
  (`missedAt_eq_zero_of_step_le`, `discontinuityAt_eq_one_iff_of_step_le`,
  `missedAt_le_of_muted_and_resume`, `sum_missedAt_le_of_muted_and_resume`) for any monotone
  step-bounded playback.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open MeasureTheory ProbabilityTheory Filter
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost
open scoped ENNReal NNReal Topology

/-! ## Section 1 — Algebraic `HasHybridRate` Combinators -/

section HasHybridRateAlgebra

variable {H : Type} {R : ℕ}

/-- Almost-sure domination up to an a.s.-finite transient `B(ω) < ⊤` transfers
`HasHybridRate` with zero rate increase. -/
theorem HasHybridRate.of_ae_le [DecidableEq H] {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {P : Measure Ω} {D : Ω → Draw H R}
    {X Y : Ω → ℕ → ℝ≥0∞} {r : ℝ≥0∞}
    (hY : HasHybridRate m P D Y r)
    (hle : ∀ᵐ ω ∂P, ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ N : ℕ, X ω N ≤ Y ω N + B) :
    HasHybridRate m P D X r := by
  obtain ⟨Jc, sc, ℓ, Γc, Jd, sd, Ad, hΓc, hAd, hdom, hrate⟩ := hY
  refine HasHybridRate.of_hybrid sc ℓ Γc sd Ad hΓc hAd ?_ hrate
  filter_upwards [hdom, hle] with ω ⟨B₁, hB₁, h₁⟩ ⟨B₂, hB₂, h₂⟩
  refine ⟨B₁ + B₂, ENNReal.add_ne_top.mpr ⟨hB₁, hB₂⟩, fun N => ?_⟩
  calc X ω N ≤ Y ω N + B₂ := h₂ N
    _ ≤ ((∑ j ∈ sc, ∑ i ∈ Finset.range N, Γc j ((Draw.shiftTime m (ℓ j))^[i] (D ω)))
          + (∑ j ∈ sd, Ad j ω N) + B₁) + B₂ := add_le_add (h₁ N) le_rfl
    _ = (∑ j ∈ sc, ∑ i ∈ Finset.range N, Γc j ((Draw.shiftTime m (ℓ j))^[i] (D ω)))
          + (∑ j ∈ sd, Ad j ω N) + (B₁ + B₂) := by ac_rfl

/-- Additivity of `HasHybridRate`: sums of processes satisfy `HasHybridRate`
with the sum of their rates. -/
theorem HasHybridRate.add [DecidableEq H] {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {P : Measure Ω} {D : Ω → Draw H R}
    {X₁ X₂ : Ω → ℕ → ℝ≥0∞} {r₁ r₂ : ℝ≥0∞}
    (h₁ : HasHybridRate m P D X₁ r₁) (h₂ : HasHybridRate m P D X₂ r₂) :
    HasHybridRate m P D (fun ω N => X₁ ω N + X₂ ω N) (r₁ + r₂) := by
  obtain ⟨Jc₁, sc₁, ℓ₁, Γc₁, Jd₁, sd₁, Ad₁, hΓc₁, hAd₁, hdom₁, hrate₁⟩ := h₁
  obtain ⟨Jc₂, sc₂, ℓ₂, Γc₂, Jd₂, sd₂, Ad₂, hΓc₂, hAd₂, hdom₂, hrate₂⟩ := h₂
  refine HasHybridRate.of_hybrid
    (sc₁.disjSum sc₂) (Sum.elim ℓ₁ ℓ₂) (Sum.elim Γc₁ Γc₂)
    (sd₁.disjSum sd₂) (Sum.elim Ad₁ Ad₂) ?_ ?_ ?_ ?_
  · intro j hj
    rcases Finset.mem_disjSum.mp hj with ⟨j₁, hj₁, rfl⟩ | ⟨j₂, hj₂, rfl⟩
    · exact hΓc₁ j₁ hj₁
    · exact hΓc₂ j₂ hj₂
  · intro j hj n
    rcases Finset.mem_disjSum.mp hj with ⟨j₁, hj₁, rfl⟩ | ⟨j₂, hj₂, rfl⟩
    · exact hAd₁ j₁ hj₁ n
    · exact hAd₂ j₂ hj₂ n
  · filter_upwards [hdom₁, hdom₂] with ω ⟨B₁, hB₁, hb₁⟩ ⟨B₂, hB₂, hb₂⟩
    refine ⟨B₁ + B₂, ENNReal.add_ne_top.mpr ⟨hB₁, hB₂⟩, fun N => ?_⟩
    rw [Finset.sum_disjSum, Finset.sum_disjSum]
    simp only [Sum.elim_inl, Sum.elim_inr]
    calc X₁ ω N + X₂ ω N
        ≤ ((∑ j ∈ sc₁, ∑ i ∈ Finset.range N, Γc₁ j ((Draw.shiftTime m (ℓ₁ j))^[i] (D ω)))
              + (∑ j ∈ sd₁, Ad₁ j ω N) + B₁)
          + ((∑ j ∈ sc₂, ∑ i ∈ Finset.range N, Γc₂ j ((Draw.shiftTime m (ℓ₂ j))^[i] (D ω)))
              + (∑ j ∈ sd₂, Ad₂ j ω N) + B₂) := add_le_add (hb₁ N) (hb₂ N)
      _ = _ := by ac_rfl
  · rw [Finset.sum_disjSum, Finset.sum_disjSum]
    simp only [Sum.elim_inl, Sum.elim_inr]
    calc ((∑ x ∈ sc₁, ∫⁻ ω, Γc₁ x (D ω) ∂P) + ∑ x ∈ sc₂, ∫⁻ ω, Γc₂ x (D ω) ∂P)
          + ((∑ x ∈ sd₁, ∫⁻ ω, limsup (fun n : ℕ => Ad₁ x ω n / (n : ℝ≥0∞)) atTop ∂P)
              + ∑ x ∈ sd₂, ∫⁻ ω, limsup (fun n : ℕ => Ad₂ x ω n / (n : ℝ≥0∞)) atTop ∂P)
        = ((∑ x ∈ sc₁, ∫⁻ ω, Γc₁ x (D ω) ∂P)
            + ∑ x ∈ sd₁, ∫⁻ ω, limsup (fun n : ℕ => Ad₁ x ω n / (n : ℝ≥0∞)) atTop ∂P)
          + ((∑ x ∈ sc₂, ∫⁻ ω, Γc₂ x (D ω) ∂P)
            + ∑ x ∈ sd₂, ∫⁻ ω, limsup (fun n : ℕ => Ad₂ x ω n / (n : ℝ≥0∞)) atTop ∂P) := by ac_rfl
      _ ≤ r₁ + r₂ := add_le_add hrate₁ hrate₂

private theorem limsup_const_mul_le_alg {a : ℝ≥0∞} (ha : a ≠ ⊤) (u : ℕ → ℝ≥0∞) :
    limsup (fun n : ℕ => a * u n) atTop ≤ a * limsup u atTop := by
  by_cases ha0 : a = 0
  · subst ha0; simp
  · rw [Filter.limsup_eq_iInf_iSup_of_nat, Filter.limsup_eq_iInf_iSup_of_nat,
      ENNReal.mul_iInf_of_ne ha0 ha]
    refine iInf_mono fun N => ?_
    rw [ENNReal.mul_iSup]
    exact iSup_mono fun n => by rw [ENNReal.mul_iSup]

/-- Scaling `HasHybridRate` by any finite nonnegative constant `a ≠ ⊤`. -/
theorem HasHybridRate.const_mul [DecidableEq H] {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {P : Measure Ω} {D : Ω → Draw H R}
    {X : Ω → ℕ → ℝ≥0∞} {r : ℝ≥0∞}
    (h : HasHybridRate m P D X r) {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    HasHybridRate m P D (fun ω N => a * X ω N) (a * r) := by
  obtain ⟨Jc, sc, ℓ, Γc, Jd, sd, Ad, hΓc, hAd, hdom, hrate⟩ := h
  refine HasHybridRate.of_hybrid sc ℓ (fun j d => a * Γc j d) sd (fun j ω n => a * Ad j ω n)
    (fun j hj => (hΓc j hj).const_mul a)
    (fun j hj n => (hAd j hj n).const_mul a) ?_ ?_
  · filter_upwards [hdom] with ω ⟨B, hB, hb⟩
    refine ⟨a * B, ENNReal.mul_ne_top ha hB, fun N => ?_⟩
    calc a * X ω N
        ≤ a * ((∑ j ∈ sc, ∑ i ∈ Finset.range N, Γc j ((Draw.shiftTime m (ℓ j))^[i] (D ω)))
            + (∑ j ∈ sd, Ad j ω N) + B) := mul_le_mul' le_rfl (hb N)
      _ = (∑ j ∈ sc, ∑ i ∈ Finset.range N, a * Γc j ((Draw.shiftTime m (ℓ j))^[i] (D ω)))
          + (∑ j ∈ sd, a * Ad j ω N) + a * B := by
          simp only [mul_add, Finset.mul_sum]
  · calc (∑ j ∈ sc, ∫⁻ ω, a * Γc j (D ω) ∂P)
          + (∑ j ∈ sd, ∫⁻ ω, limsup (fun n : ℕ => a * Ad j ω n / (n : ℝ≥0∞)) atTop ∂P)
        ≤ (∑ j ∈ sc, a * ∫⁻ ω, Γc j (D ω) ∂P)
          + (∑ j ∈ sd, a * ∫⁻ ω, limsup (fun n : ℕ => Ad j ω n / (n : ℝ≥0∞)) atTop ∂P) := by
          refine add_le_add ?_ ?_
          · refine Finset.sum_le_sum fun j _ => ?_
            rw [lintegral_const_mul' a _ ha]
          · refine Finset.sum_le_sum fun j _ => ?_
            rw [← lintegral_const_mul' a _ ha]
            refine lintegral_mono fun ω => ?_
            calc limsup (fun n : ℕ => a * Ad j ω n / (n : ℝ≥0∞)) atTop
                = limsup (fun n : ℕ => a * (Ad j ω n / (n : ℝ≥0∞))) atTop := by
                    congr 1; funext n; rw [mul_div_assoc]
              _ ≤ a * limsup (fun n : ℕ => Ad j ω n / (n : ℝ≥0∞)) atTop :=
                    limsup_const_mul_le_alg ha _
      _ = a * ((∑ j ∈ sc, ∫⁻ ω, Γc j (D ω) ∂P)
          + (∑ j ∈ sd, ∫⁻ ω, limsup (fun n : ℕ => Ad j ω n / (n : ℝ≥0∞)) atTop ∂P)) := by
          simp only [mul_add, Finset.mul_sum]
      _ ≤ a * r := mul_le_mul' le_rfl hrate

private theorem limsup_add_nat_div_le_succ (u : ℕ → ℝ≥0∞) (K : ℕ) :
    limsup (fun N : ℕ => u (N + K) / (N : ℝ≥0∞)) atTop
      ≤ limsup (fun n : ℕ => u (n + 1) / ((n + 1 : ℕ) : ℝ≥0∞)) atTop := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hLc => ?_
  by_cases hc_top : c = ⊤
  · subst hc_top; exact le_top
  obtain ⟨b, hLb, hbc⟩ := exists_between hLc
  have hb_top : b ≠ ⊤ := ne_top_of_lt hbc
  have hbc_r : b.toReal < c.toReal := (ENNReal.toReal_lt_toReal hb_top hc_top).mpr hbc
  have hdiff_pos : 0 < c.toReal - b.toReal := sub_pos.mpr hbc_r
  have hev := Filter.eventually_lt_of_limsup_lt hLb
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₁, hN₁⟩ := hev
  set N₂ : ℕ := Nat.ceil (b.toReal * (K : ℝ) / (c.toReal - b.toReal)) + 1
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  rw [Filter.eventually_atTop]
  refine ⟨max (max (N₁ + 1) 1) N₂, fun N hN => ?_⟩
  have hN1 : N₁ + 1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNpos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one
    (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN)
  have hN2 : N₂ ≤ N := le_trans (le_max_right _ _) hN
  have hNK_ne0 : ((N + K : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
  have hNK_top : ((N + K : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hu_le : u (N + K) ≤ b * ((N + K : ℕ) : ℝ≥0∞) := by
    have hlt := hN₁ (N + K - 1) (by omega)
    have hEq : N + K - 1 + 1 = N + K := by omega
    rw [hEq] at hlt
    exact (ENNReal.div_le_iff_le_mul (Or.inl hNK_ne0) (Or.inl hNK_top)).mp hlt.le
  have hdiv_le : u (N + K) / (N : ℝ≥0∞) ≤ b * ((N + K : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞) :=
    ENNReal.div_le_div_right hu_le (N : ℝ≥0∞)
  have hN_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hN2_r : b.toReal * (K : ℝ) / (c.toReal - b.toReal) ≤ (N : ℝ) := by
    have h1 : b.toReal * (K : ℝ) / (c.toReal - b.toReal)
        ≤ (Nat.ceil (b.toReal * (K : ℝ) / (c.toReal - b.toReal)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (b.toReal * (K : ℝ) / (c.toReal - b.toReal)) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (show Nat.ceil _ ≤ N by omega)
    exact h1.trans h2
  have hmul_r : b.toReal * (K : ℝ) ≤ (c.toReal - b.toReal) * (N : ℝ) := by
    have := (div_le_iff₀ hdiff_pos).mp hN2_r
    linarith
  have hfrac_r : b.toReal * ((N + K : ℕ) : ℝ) / (N : ℝ) ≤ c.toReal := by
    rw [div_le_iff₀ hN_r]
    push_cast
    linarith
  have hprod_eq : b * ((N + K : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞)
      = ENNReal.ofReal (b.toReal * ((N + K : ℕ) : ℝ) / (N : ℝ)) := by
    conv_lhs =>
      rw [← ENNReal.ofReal_toReal hb_top, ← ENNReal.ofReal_natCast (N + K),
        ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_div_of_pos hN_r]
  calc u (N + K) / (N : ℝ≥0∞)
      ≤ b * ((N + K : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞) := hdiv_le
    _ = ENNReal.ofReal (b.toReal * ((N + K : ℕ) : ℝ) / (N : ℝ)) := hprod_eq
    _ ≤ ENNReal.ofReal c.toReal := ENNReal.ofReal_le_ofReal hfrac_r
    _ = c := ENNReal.ofReal_toReal hc_top

private theorem limsup_add_nat_div_le (u : ℕ → ℝ≥0∞) (K : ℕ) :
    limsup (fun N : ℕ => u (N + K) / (N : ℝ≥0∞)) atTop
      ≤ limsup (fun n : ℕ => u n / (n : ℝ≥0∞)) atTop :=
  (limsup_add_nat_div_le_succ u K).trans (limsup_succ_div_le u)

/-- Shifting the horizon of a `HasHybridRate` process by a fixed constant `K : ℕ`
preserves the exact asymptotic rate bound `r`. -/
theorem HasHybridRate.shift_nat [DecidableEq H] [Countable H] {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) {X : Ω → ℕ → ℝ≥0∞} {r : ℝ≥0∞}
    (h : HasHybridRate m P D X r) (K : ℕ) :
    HasHybridRate m P D (fun ω N => X ω (N + K)) r := by
  obtain ⟨Jc, sc, ℓ, Γc, Jd, sd, Ad, hΓc, hAd, hdom, hrate⟩ := h
  let Ac : Jc → Ω → ℕ → ℝ≥0∞ := fun j ω N =>
    ∑ i ∈ Finset.range (N + K), Γc j ((Draw.shiftTime m (ℓ j))^[i] (D ω))
  let Ad' : Jd → Ω → ℕ → ℝ≥0∞ := fun j ω N => Ad j ω (N + K)
  refine HasHybridRate.of_discrete (sd := sc.disjSum sd) (Ad := Sum.elim Ac Ad') ?_ ?_ ?_
  · intro j hj N
    rcases Finset.mem_disjSum.mp hj with ⟨j₁, hj₁, rfl⟩ | ⟨j₂, hj₂, rfl⟩
    · refine Finset.aemeasurable_fun_sum (Finset.range (N + K)) fun i _ => ?_
      exact ((hΓc j₁ hj₁).comp ((measurable_shiftTime m (ℓ j₁)).iterate i)).comp_aemeasurable
        hD.aemeasurable
    · exact hAd j₂ hj₂ (N + K)
  · filter_upwards [hdom] with ω ⟨B, hB, hb⟩
    refine ⟨B, hB, fun N => ?_⟩
    rw [Finset.sum_disjSum]
    simpa only [Sum.elim_inl, Sum.elim_inr, Ac, Ad'] using hb (N + K)
  · rw [Finset.sum_disjSum]
    simp only [Sum.elim_inl, Sum.elim_inr]
    refine le_trans (add_le_add ?_ ?_) hrate
    · refine Finset.sum_le_sum fun j hj => ?_
      have hsingle : HasHybridRate m P D
          (fun ω N => ∑ i ∈ Finset.range N, Γc j ((Draw.shiftTime m (ℓ j))^[i] (D ω)))
          (∫⁻ ω, Γc j (D ω) ∂P) :=
        HasHybridRate.of_continuous ({j} : Finset Jc) ℓ Γc
          (fun k hk => by rw [Finset.mem_singleton.mp hk]; exact hΓc j hj)
          (Filter.Eventually.of_forall fun ω => ⟨0, by simp, fun N => by simp⟩)
          (by simp)
      obtain ⟨U, _, hU_ae, hU_int⟩ := hsingle.exists_ae_rate hD
      calc ∫⁻ ω, limsup (fun N : ℕ => Ac j ω N / (N : ℝ≥0∞)) atTop ∂P
          ≤ ∫⁻ ω, U ω ∂P := by
            refine lintegral_mono_ae ?_
            filter_upwards [hU_ae] with ω hω
            exact (limsup_add_nat_div_le_succ
              (fun n => ∑ i ∈ Finset.range n, Γc j ((Draw.shiftTime m (ℓ j))^[i] (D ω))) K).trans
              hω
        _ ≤ ∫⁻ ω, Γc j (D ω) ∂P := hU_int
    · refine Finset.sum_le_sum fun j _ => lintegral_mono fun ω => ?_
      exact limsup_add_nat_div_le (fun n => Ad j ω n) K


end HasHybridRateAlgebra

/-! ## Section 2 — Causal Delivery Before `.asked` for Any `CodedSolution` -/

section CausalDelivery

variable {H : Type} {R : ℕ}

private theorem coded_handle_views_eq [DecidableEq H] {Msg : Type} (σ : CodedSolution H R Msg)
    (w : World H R) (lookahead : ℕ+) (st : CodedState H R Msg) (h : H) (t : Time)
    (obs : Observation H R (Msg × CodedSend)) (h' : H) :
    (st.handle σ w lookahead h t obs).views h'
      = if h' = h then st.views h ++ [⟨(w.clock h).read t, obs⟩] else st.views h' := by
  have hsend : ∀ (sends : List (H × Msg × CodedSend)) (s : CodedState H R Msg),
      (s.sendAll w h t (st.held h ∪ obs.frames) sends).views = s.views := by
    intro sends; induction sends with
    | nil => intro _; rfl
    | cons _ _ ih => intro _; exact ih _
  show ((st.observe w h t obs).sendAll w h t _ _).views h' = _
  rw [hsend]
  simp only [CodedState.observe, Function.update_apply]

/-- If `w.source.handed b < (w.speaker r).asked b_out` and step `s` handles
`.asked r b_out`, then capture block `b` has already been handed before step `s`
(`b < (σ.states w lookahead s).handedNext`). -/
theorem coded_handed_lt_of_time_lt [DecidableEq H] {Msg : Type}
    (σ : CodedSolution H R Msg) (w : World H R) (lookahead : ℕ+)
    {r : Fin R} {b b_out s : ℕ}
    (hE : earliest ((σ.states w lookahead s).toState.key w)
        (σ.states w lookahead s).toState.due = some (.asked r b_out))
    (hlt : w.source.handed b < (w.speaker r).asked b_out) :
    b < (σ.states w lookahead s).handedNext := by
  set st := σ.states w lookahead s
  by_contra hge
  have hle_b : st.handedNext ≤ b := Nat.le_of_not_lt hge
  have hdue : Due.handed st.handedNext ∈ st.toState.due := by
    simp [State.due]
  have hmin := (earliest_spec (st.toState.key w) st.toState.due (.asked r b_out) hE).2
    (.handed st.handedNext) hdue
  have ht_le : (w.speaker r).asked b_out ≤ w.source.handed st.handedNext := hmin
  have hmono : w.source.handed st.handedNext ≤ w.source.handed b :=
    w.source.handed_mono hle_b
  linarith

private theorem coded_views_prefix_of_le [DecidableEq H] {Msg : Type}
    (σ : CodedSolution H R Msg) (w : World H R) (lookahead : ℕ+) (h : H)
    {s₁ s₂ : ℕ} (hle : s₁ ≤ s₂) :
    ∀ e ∈ (σ.states w lookahead s₁).views h, e ∈ (σ.states w lookahead s₂).views h := by
  induction hle with
  | refl => intro e he; exact he
  | @step m _ ih =>
      intro e he
      have hm := ih e he
      set st := σ.states w lookahead m
      change e ∈ (st.step σ w lookahead).views h
      unfold CodedState.step
      cases earliest (st.toState.key w) st.toState.due with
      | none => exact hm
      | some d =>
          cases d with
          | handed b =>
              rw [coded_handle_views_eq]; split_ifs with hh
              · subst hh; exact List.mem_append_left _ hm
              · exact hm
          | asked r b =>
              rw [coded_handle_views_eq]; split_ifs with hh
              · subst hh; exact List.mem_append_left _ hm
              · exact hm
          | arrival p =>
              dsimp only
              cases st.inFlight[p]? with
              | none => exact hm
              | some msg =>
                  rw [coded_handle_views_eq]; split_ifs with hh
                  · subst hh; exact List.mem_append_left _ hm
                  · exact hm
          | timer p =>
              dsimp only
              cases st.timers[p]? with
              | none => exact hm
              | some u =>
                  rw [coded_handle_views_eq]; split_ifs with hh
                  · subst hh; exact List.mem_append_left _ hm
                  · exact hm

private theorem coded_inFlight_step_mem_or_received [DecidableEq H] {Msg : Type}
    (σ : CodedSolution H R Msg) (w : World H R) (lookahead : ℕ+) (m : ℕ)
    {msg : InFlight H (Msg × CodedSend)}
    (hmem : msg ∈ (σ.states w lookahead m).inFlight) :
    msg ∈ (σ.states w lookahead (m + 1)).inFlight
      ∨ ∃ br, ⟨(w.clock msg.destination).read msg.arrival,
          .received msg.origin msg.contents br ((w.clock msg.destination).read msg.reached)⟩
          ∈ (σ.states w lookahead (m + 1)).views msg.destination := by
  set st := σ.states w lookahead m
  have hsend_keep : ∀ (h0 : H) (t0 : Time) (held : Finset ℕ)
      (sends : List (H × Msg × CodedSend)) (st0 : CodedState H R Msg),
      msg ∈ st0.inFlight → msg ∈ (st0.sendAll w h0 t0 held sends).inFlight := by
    intro h0 t0 held sends
    induction sends with
    | nil => intro st0 h; exact h
    | cons sd l ih =>
        intro st0 h
        refine ih _ ?_
        simp only [CodedState.send]
        cases w.network.deliver h0 sd.1 t0 (st0.sentCount h0 sd.1) with
        | none => exact h
        | some a => exact List.mem_append_left _ h
  show msg ∈ (st.step σ w lookahead).inFlight
      ∨ ∃ br, ⟨(w.clock msg.destination).read msg.arrival,
          .received msg.origin msg.contents br ((w.clock msg.destination).read msg.reached)⟩
          ∈ (st.step σ w lookahead).views msg.destination
  unfold CodedState.step
  cases hE : earliest (st.toState.key w) st.toState.due with
  | none => exact Or.inl hmem
  | some d =>
      cases d with
      | handed b => exact Or.inl (hsend_keep _ _ _ _ _ hmem)
      | asked r b => exact Or.inl (hsend_keep _ _ _ _ _ hmem)
      | timer p =>
          dsimp only
          cases st.timers[p]? with
          | none => exact Or.inl hmem
          | some u => exact Or.inl (hsend_keep _ _ _ _ _ hmem)
      | arrival p =>
          dsimp only
          cases hp : st.inFlight[p]? with
          | none => exact Or.inl hmem
          | some msg' =>
              by_cases hmeq : msg = msg'
              · subst hmeq
                right
                refine ⟨st.brought msg, ?_⟩
                rw [coded_handle_views_eq, ite_eq_left rfl]
                exact List.mem_append_right _ (List.mem_singleton_self _)
              · left
                refine hsend_keep _ _ _ _ _ ?_
                obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
                have hip : i ≠ p := fun heq => by
                  subst heq
                  rw [List.getElem?_eq_getElem hi, hget] at hp
                  exact hmeq (Option.some.inj hp)
                have hp_lt : p < st.inFlight.length := by
                  by_contra hge
                  rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hp; cases hp
                rcases lt_or_gt_of_ne hip with hlt | hgt
                · have hlen : i < (st.inFlight.eraseIdx p).length := by
                    rw [List.length_eraseIdx_of_lt hp_lt]; omega
                  have hget' : (st.inFlight.eraseIdx p)[i]'hlen = st.inFlight[i]'hi :=
                    List.getElem_eraseIdx_of_lt hlen hlt
                  rw [← hget, ← hget']
                  exact List.getElem_mem hlen
                · have hlen : i - 1 < (st.inFlight.eraseIdx p).length := by
                    rw [List.length_eraseIdx_of_lt hp_lt]; omega
                  have hget' : (st.inFlight.eraseIdx p)[i - 1]'hlen = st.inFlight[i]'hi := by
                    have hge : p ≤ i - 1 := by omega
                    rw [List.getElem_eraseIdx_of_ge hlen hge]
                    congr 1; omega
                  rw [← hget, ← hget']
                  exact List.getElem_mem hlen

/-- **In-flight causal delivery before `.asked`:** if `msg` is already in flight
at step `s₀ ≤ s` and `msg.arrival < (w.speaker r).asked b_out` where step `s`
handles `.asked r b_out`, then `msg` has already arrived and lies in
`(σ.states w lookahead s).views msg.destination`. -/
theorem coded_inFlight_delivered_before_asked_mem_views [DecidableEq H] {Msg : Type}
    (σ : CodedSolution H R Msg) (w : World H R) (lookahead : ℕ+)
    {r : Fin R} {b_out s₀ s : ℕ} {msg : InFlight H (Msg × CodedSend)}
    (hs : s₀ ≤ s) (hmem : msg ∈ (σ.states w lookahead s₀).inFlight)
    (hE : earliest ((σ.states w lookahead s).toState.key w)
        (σ.states w lookahead s).toState.due = some (.asked r b_out))
    (hlt : msg.arrival < (w.speaker r).asked b_out) :
    ∃ br, ⟨(w.clock msg.destination).read msg.arrival,
        .received msg.origin msg.contents br ((w.clock msg.destination).read msg.reached)⟩
        ∈ (σ.states w lookahead s).views msg.destination := by
  have hnot_in : msg ∉ (σ.states w lookahead s).inFlight := by
    intro hstill
    obtain ⟨p, hp, hget⟩ := List.mem_iff_getElem.mp hstill
    have hdue : Due.arrival p ∈ (σ.states w lookahead s).toState.due := by
      simp [State.due, hp]
    have hmin := (earliest_spec ((σ.states w lookahead s).toState.key w)
      (σ.states w lookahead s).toState.due (Due.asked r b_out) hE).2 (Due.arrival p) hdue
    have hle : (w.speaker r).asked b_out ≤ msg.arrival := by
      simpa [State.key, List.getElem?_eq_getElem hp, hget] using hmin
    linarith
  have hreach : ∀ k, s₀ ≤ k →
      msg ∈ (σ.states w lookahead k).inFlight
        ∨ ∃ br, ⟨(w.clock msg.destination).read msg.arrival,
            .received msg.origin msg.contents br ((w.clock msg.destination).read msg.reached)⟩
            ∈ (σ.states w lookahead k).views msg.destination := by
    intro k hk
    induction hk with
    | refl => exact Or.inl hmem
    | @step m _ ih =>
        rcases ih with hin | ⟨br, hv⟩
        · exact coded_inFlight_step_mem_or_received σ w lookahead m hin
        · exact Or.inr ⟨br, coded_views_prefix_of_le σ w lookahead msg.destination
            (Nat.le_succ m) _ hv⟩
  rcases hreach s hs with hin | hrec
  · exact absurd hin hnot_in
  · exact hrec

end CausalDelivery

/-! ## Section 3 — Exponential Tail of Forward Delivery Lag & Capture-Reference Age -/

section DeliveryAgeTailSection

variable {H : Type} {R : ℕ}

/-! ### 3.1 Deterministic Timing, Block-Span, and Least-Delay Bounds -/

/-- Deterministic upper bound on `(w.speaker r).out k - (w.speaker r).asked b_out`
for every sample `k ∈ (w.speaker r).block b_out` (independent of speaker host
pauses and playback device jitter). -/
def spkAskGap (m : Told H R) (r : Fin R) : ℝ :=
  Real.exp m.clockTolerance * (m.speakerLead r + (m.devBlockSize (some (m.device r)) : ℝ) / m.rate)

/-- Nonnegativity of `spkAskGap`. -/
theorem spkAskGap_nonneg (m : Told H R) (r : Fin R) : 0 ≤ spkAskGap m r := by
  unfold spkAskGap
  have h1 : 0 ≤ m.speakerLead r := (m.speakerLead_pos r).le
  have h2 : 0 ≤ (m.devBlockSize (some (m.device r)) : ℝ) / m.rate :=
    div_nonneg (Nat.cast_nonneg _) m.rate_pos.le
  exact mul_nonneg (Real.exp_pos _).le (add_nonneg h1 h2)

/-- Lower bound on the true-time duration of one capture block. -/
def capBlockSpanLo (m : Told H R) : ℝ :=
  Real.exp (-m.clockTolerance) * ((m.devBlockSize none : ℝ) / m.rate)

/-- Upper bound on the true-time duration of one capture block. -/
def capBlockSpanHi (m : Told H R) : ℝ :=
  Real.exp m.clockTolerance * ((m.devBlockSize none : ℝ) / m.rate)

/-- Positivity of `capBlockSpanLo`. -/
theorem capBlockSpanLo_pos (m : Told H R) : 0 < capBlockSpanLo m := by
  unfold capBlockSpanLo
  have hbs : (0 : ℝ) < (m.devBlockSize none : ℝ) := by
    exact_mod_cast m.devBlockSize_pos none
  exact mul_pos (Real.exp_pos _) (div_pos hbs m.rate_pos)

/-- Positivity of `capBlockSpanHi`. -/
theorem capBlockSpanHi_pos (m : Told H R) : 0 < capBlockSpanHi m := by
  unfold capBlockSpanHi
  have hbs : (0 : ℝ) < (m.devBlockSize none : ℝ) := by
    exact_mod_cast m.devBlockSize_pos none
  exact mul_pos (Real.exp_pos _) (div_pos hbs m.rate_pos)

/-- Deterministic frame-gap true-time bounds on `Draw.captureAt`: for any `n₁ ≤ n₂`,
`(n₂ - n₁) / m.rate * exp (-tol) ≤ captureAt n₂ - captureAt n₁ ≤ (n₂ - n₁) / m.rate * exp tol`. -/
theorem captureAt_sub_bounds {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Regular f) (hs : d.Shaped f) {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) :
    ((n₂ - n₁ : ℕ) : ℝ) / m.rate * Real.exp (-m.clockTolerance)
        ≤ d.captureAt f n₂ - d.captureAt f n₁
      ∧ d.captureAt f n₂ - d.captureAt f n₁
        ≤ ((n₂ - n₁ : ℕ) : ℝ) / m.rate * Real.exp m.clockTolerance := by
  have hadv : ∀ n, d.deviceReading f none (d.captureAt f n)
      = d.deviceReading f none (d.timeOf f m.sender f.captureStart) + (n : ℝ) / m.rate :=
        fun n => by
    unfold Draw.captureAt Draw.deviceTime
    exact clockAdvance_clockAdvanceTime
      (clockAdvance_surjective (hd.device_continuous none) (hd.device_top none) (hd.device_bot
        none)) _
  have hdiff : d.deviceReading f none (d.captureAt f n₂) - d.deviceReading f none (d.captureAt f n₁)
      = ((n₂ - n₁ : ℕ) : ℝ) / m.rate := by
    rw [hadv n₂, hadv n₁, Nat.cast_sub hle]
    ring
  have hmono : d.captureAt f n₁ ≤ d.captureAt f n₂ := by
    have hsm := clockAdvance_strictMono (hd.device_continuous none)
    by_contra hlt
    have hgt : d.captureAt f n₂ < d.captureAt f n₁ := lt_of_not_ge hlt
    have hlt2 : d.deviceReading f none (d.captureAt f n₂)
        < d.deviceReading f none (d.captureAt f n₁) := hsm hgt
    have hnn : 0 ≤ ((n₂ - n₁ : ℕ) : ℝ) / m.rate := div_nonneg (Nat.cast_nonneg _) m.rate_pos.le
    linarith
  have hmem := deviceReading_sub_mem hs none hmono
  rw [hdiff] at hmem
  have hexp_pos : 0 < Real.exp m.clockTolerance := Real.exp_pos _
  have hexp_neg : 0 < Real.exp (-m.clockTolerance) := Real.exp_pos _
  constructor
  · have h1 := mul_le_mul_of_nonneg_right hmem.2 hexp_neg.le
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h1
    exact h1
  · have h2 := mul_le_mul_of_nonneg_right hmem.1 hexp_pos.le
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h2
    exact h2

/-- Capture block-start and block-end spacing bounds on `Draw.captureAtM`. -/
theorem captureAtM_block_bounds {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Regular f) (hs : d.Shaped f) {b₁ b₂ : ℕ} (hle : b₁ ≤ b₂) :
    let bs := m.devBlockSize none
    ((b₂ - b₁ : ℕ) : ℝ) * capBlockSpanLo m
        ≤ d.captureAtM f (b₂ * bs) - d.captureAtM f (b₁ * bs)
      ∧ d.captureAtM f (b₂ * bs) - d.captureAtM f (b₁ * bs)
        ≤ ((b₂ - b₁ : ℕ) : ℝ) * capBlockSpanHi m
      ∧ ((b₂ - b₁ : ℕ) : ℝ) * capBlockSpanLo m
        ≤ d.captureAtM f ((b₂ + 1) * bs - 1) - d.captureAtM f ((b₁ + 1) * bs - 1)
      ∧ d.captureAtM f ((b₂ + 1) * bs - 1) - d.captureAtM f ((b₁ + 1) * bs - 1)
        ≤ ((b₂ - b₁ : ℕ) : ℝ) * capBlockSpanHi m := by
  set bs := m.devBlockSize none
  have hbs : 1 ≤ bs := m.devBlockSize_pos none
  have h1 := captureAt_sub_bounds hd hs (Nat.mul_le_mul_right bs hle)
  have h2 := captureAt_sub_bounds hd hs
    (Nat.sub_le_sub_right (Nat.mul_le_mul_right bs (Nat.add_le_add_right hle 1)) 1)
  have heq1 : b₂ * bs - b₁ * bs = (b₂ - b₁) * bs := (Nat.sub_mul b₂ b₁ bs).symm
  have heq2 : (b₂ + 1) * bs - 1 - ((b₁ + 1) * bs - 1) = (b₂ - b₁) * bs := by
    have hge1 : 1 ≤ (b₁ + 1) * bs := Nat.mul_pos (Nat.succ_pos _) hbs
    have hge2 : (b₁ + 1) * bs ≤ (b₂ + 1) * bs :=
      Nat.mul_le_mul_right bs (Nat.add_le_add_right hle 1)
    have hsub : (b₂ + 1) * bs - (b₁ + 1) * bs = (b₂ - b₁) * bs := by
      rw [← Nat.sub_mul]; congr 1; omega
    omega
  dsimp only
  rw [Draw.captureAtM_eq hd, Draw.captureAtM_eq hd, Draw.captureAtM_eq hd, Draw.captureAtM_eq hd]
  rw [heq1] at h1; rw [heq2] at h2
  push_cast at h1 h2
  dsimp only [bs] at h1 h2
  have hlo : ((b₂ - b₁ : ℕ) : ℝ) * capBlockSpanLo m
      = ((b₂ - b₁ : ℕ) : ℝ) * (m.devBlockSize none : ℝ) / m.rate
        * Real.exp (-m.clockTolerance) := by
    unfold capBlockSpanLo; ring
  have hhi : ((b₂ - b₁ : ℕ) : ℝ) * capBlockSpanHi m
      = ((b₂ - b₁ : ℕ) : ℝ) * (m.devBlockSize none : ℝ) / m.rate
        * Real.exp m.clockTolerance := by
    unfold capBlockSpanHi; ring
  rw [hlo, hhi]
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- Deterministic speaker ask-to-output gap on `Draw`: for every `k` in speaker
block `b_out` (`b_out * bs ≤ k < (b_out + 1) * bs`),
`d.outAtM f r k - d.askedAtM f r b_out ≤ spkAskGap m r`. -/
theorem outAtM_sub_askedAtM_le_spkAskGap {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Regular f) (hs : d.Shaped f) (r : Fin R) {b_out k : ℕ}
    (hk_hi : k < (b_out + 1) * m.devBlockSize (some (m.device r))) :
    d.outAtM f r k - d.askedAtM f r b_out ≤ spkAskGap m r := by
  set x := some (m.device r)
  set bs := m.devBlockSize x
  rw [Draw.outAtM_eq hd, Draw.askedAtM_eq hd hs]
  have hreq_le : d.requestAt f r b_out
      ≤ GenerativeWorld.handledAt (d.hostPaused (m.host r))
          (fifoMax (fun b' => d.requestAt f r b' + d.deviceJitter x b') b_out) := by
    unfold GenerativeWorld.handledAt
    have h1 : d.requestAt f r b_out ≤ d.requestAt f r b_out + d.deviceJitter x b_out :=
      le_add_of_nonneg_right (hs.deviceJitter_nonneg x b_out)
    have h2 := le_fifoMax (fun b' => d.requestAt f r b' + d.deviceJitter x b') b_out
    have h3 := StreamingWorld.backlog_nonneg (d.hostPaused (m.host r))
      (fifoMax (fun b' => d.requestAt f r b' + d.deviceJitter x b') b_out)
    linarith
  have hadv_out : d.deviceReading f x (d.outAt f r k)
      = d.deviceReading f x (d.timeOf f (m.host r) (f.speakerStart (m.device r)))
        + (k : ℝ) / m.rate := by
    unfold Draw.outAt Draw.deviceTime
    exact clockAdvance_clockAdvanceTime
      (clockAdvance_surjective (hd.device_continuous x) (hd.device_top x) (hd.device_bot x)) _
  have hadv_req : d.deviceReading f x (d.requestAt f r b_out)
      = d.deviceReading f x (d.timeOf f (m.host r) (f.speakerStart (m.device r)))
        + (((b_out * bs : ℕ) : ℝ) / m.rate - m.speakerLead r) := by
    unfold Draw.requestAt Draw.deviceTime
    exact clockAdvance_clockAdvanceTime
      (clockAdvance_surjective (hd.device_continuous x) (hd.device_top x) (hd.device_bot x)) _
  by_cases hle : d.requestAt f r b_out ≤ d.outAt f r k
  · have hmem := (deviceReading_sub_mem hs x hle).1
    have hdiff : d.deviceReading f x (d.outAt f r k) - d.deviceReading f x (d.requestAt f r b_out)
        ≤ m.speakerLead r + (bs : ℝ) / m.rate := by
      rw [hadv_out, hadv_req]
      have hk_r : (k : ℝ) ≤ ((b_out * bs + bs : ℕ) : ℝ) := by
        exact_mod_cast (show k ≤ b_out * bs + bs by rw [Nat.add_mul, one_mul] at hk_hi; omega)
      push_cast at hk_r ⊢
      have hdiv : ((k : ℝ) - (b_out : ℝ) * (bs : ℝ)) / m.rate ≤ (bs : ℝ) / m.rate :=
        div_le_div_of_nonneg_right (by linarith) m.rate_pos.le
      have hsub_div : (k : ℝ) / m.rate - (b_out : ℝ) * (bs : ℝ) / m.rate
          = ((k : ℝ) - (b_out : ℝ) * (bs : ℝ)) / m.rate := by ring
      linarith
    have hgap : d.outAt f r k - d.requestAt f r b_out ≤ spkAskGap m r := by
      have h1 := mul_le_mul_of_nonneg_left (hmem.trans hdiff) (Real.exp_pos m.clockTolerance).le
      have h2 : Real.exp m.clockTolerance * ((d.outAt f r k - d.requestAt f r b_out)
          * Real.exp (-m.clockTolerance)) = d.outAt f r k - d.requestAt f r b_out := by
        rw [mul_comm (d.outAt f r k - d.requestAt f r b_out), ← mul_assoc, ← Real.exp_add,
          add_neg_cancel, Real.exp_zero, one_mul]
      rw [h2] at h1
      exact h1
    linarith
  · linarith [spkAskGap_nonneg m r]

/-- World-level deterministic speaker ask-to-output gap: for `k ∈ (w.speaker r).block b_out`,
`(w.speaker r).out k - (w.speaker r).asked b_out ≤ spkAskGap m r`. -/
theorem out_sub_asked_le_spkAskGap {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}
    (hw : Devices m f d w) (hs : d.Shaped f) {r : Fin R} {b_out k : ℕ}
    (hk : k ∈ (w.speaker r).block b_out) :
    (w.speaker r).out k - (w.speaker r).asked b_out ≤ spkAskGap m r := by
  set x := some (m.device r)
  set bs := m.devBlockSize x
  obtain ⟨ρ, hρ_lead, hρ_ask⟩ := hw.speaker_asked r b_out
  have hρ_le : ρ b_out ≤ (w.speaker r).asked b_out := by
    rw [hρ_ask]
    have h1 : ρ b_out ≤ ρ b_out + d.deviceJitter x b_out :=
      le_add_of_nonneg_right (hs.deviceJitter_nonneg x b_out)
    have h2 := le_fifoMax (fun b' => ρ b' + d.deviceJitter x b') b_out
    have h3 := StreamingWorld.backlog_nonneg (d.hostPaused (w.host r))
      (fifoMax (fun b' => ρ b' + d.deviceJitter x b') b_out)
    linarith
  have hk_lt : k < (b_out + 1) * bs := by
    unfold PlaybackDevice.block at hk
    rw [List.mem_range'_1, hw.speaker_first r b_out, hw.speaker_first r (b_out + 1)] at hk
    dsimp only [bs, x]
    rw [Nat.add_mul, one_mul] at hk ⊢
    omega
  by_cases hle : ρ b_out ≤ (w.speaker r).out k
  · have hmem := (deviceReading_sub_mem hs x hle).1
    have hlead := hρ_lead b_out le_rfl
    have hso_k := hw.speaker_out r k
    have hso_f := hw.speaker_out r ((w.speaker r).first b_out)
    have hdiff : d.deviceReading f x ((w.speaker r).out k) - d.deviceReading f x (ρ b_out)
        ≤ m.speakerLead r + (bs : ℝ) / m.rate := by
      have hf := hw.speaker_first r b_out
      have hk_r : (k : ℝ) ≤ ((b_out * bs + bs : ℕ) : ℝ) := by
        exact_mod_cast (show k ≤ b_out * bs + bs by rw [Nat.add_mul, one_mul] at hk_lt; omega)
      push_cast at hk_r
      have hdiv : ((k : ℝ) - ((w.speaker r).first b_out : ℝ)) / m.rate ≤ (bs : ℝ) / m.rate := by
        rw [hf]; push_cast
        exact div_le_div_of_nonneg_right (by linarith) m.rate_pos.le
      have hsub_div : (k : ℝ) / m.rate - ((w.speaker r).first b_out : ℝ) / m.rate
          = ((k : ℝ) - ((w.speaker r).first b_out : ℝ)) / m.rate := by ring
      linarith
    have hgap : (w.speaker r).out k - ρ b_out ≤ spkAskGap m r := by
      have h1 := mul_le_mul_of_nonneg_left (hmem.trans hdiff) (Real.exp_pos m.clockTolerance).le
      have h2 : Real.exp m.clockTolerance * (((w.speaker r).out k - ρ b_out)
          * Real.exp (-m.clockTolerance)) = (w.speaker r).out k - ρ b_out := by
        rw [mul_comm ((w.speaker r).out k - ρ b_out), ← mul_assoc, ← Real.exp_add,
          add_neg_cancel, Real.exp_zero, one_mul]
      rw [h2] at h1
      exact h1
    linarith
  · linarith [spkAskGap_nonneg m r]

/-- One-way least delay is bounded by the member's `totalRoundTrip`. -/
theorem leastDelay_le_totalRoundTrip {m : Told H R} {f : Member m} {d : Draw H R}
    (hs : d.Shaped f) (i j : H) :
    Draw.leastDelay d f i j ≤ f.totalRoundTrip i j := by
  have hsum : Draw.leastDelay d f i j + Draw.leastDelay d f j i = f.totalRoundTrip i j := by
    unfold Draw.leastDelay Member.totalRoundTrip
    rw [f.roundTrip_symm j i]
    have hsw := hs.split_swap i j
    linear_combination f.roundTrip i j * hsw
  linarith [Draw.leastDelay_nonneg hs j i]

/-- Exact post-release delay decomposition in terms of `Draw.leastDelay`. -/
theorem observed_sub_released_eq {m : Told H R} (f : Member m) (d : Draw H R)
    (i j : H) (s : Time) (q : ℕ) :
    let lv := d.leaves i s
    let sb := GenerativeWorld.backlog (d.mediumStorm i) lv
    let chb := GenerativeWorld.backlog d.channelStorm (d.channelTime f i s)
    let jScale := 1 + (if 0 < sb then f.stormJitterFactor i j else 0)
      + (if 0 < chb then f.channelJitterFactor i j else 0)
    d.observed f i j s q - d.released i j s
      = Draw.leastDelay d f i j
        + f.stormCoupling i j * sb
        + f.channelCoupling i j * chb
        + d.txJitter i lv
        + jScale * d.jitter i j (d.released i j s)
        + d.pktJitter i j q
        + d.rxJitter j (d.arrivesAtRx f i j s q)
        + GenerativeWorld.backlog (d.hostPaused j) (d.reaches f i j s q) := by
  unfold Draw.observed Draw.reaches Draw.arrivesAtRx Draw.leastDelay
  dsimp only
  ring

/-- `Draw.deliveryAtM` equals `Draw.delivery` on every regular shaped draw
(no separate `Tame` hypothesis needed, via `backlogM_eq_backlog`). -/
theorem deliveryAtM_eq_of_regular_shaped {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Regular f) (hs : d.Shaped f) (i j : H) (s : Time) (q : ℕ) :
    d.deliveryAtM f i j s q = d.delivery f i j s q := by
  classical
  unfold Draw.deliveryAtM Draw.delivery Draw.lost
  rw [Draw.leavesAtM_eq hd hs, Draw.releasedAtM_eq hd hs, Draw.observedAtM_eq hd hs]
  have hbm : GenerativeWorld.backlogM (d.outage i j) (d.released i j s)
      = GenerativeWorld.backlog (d.outage i j) (d.released i j s) :=
    backlogM_eq_backlog (hs.outage_monotone i j) (hs.outage_right i j) _
  have hbmS : GenerativeWorld.backlogM (d.mediumStorm i) (d.leaves i s)
      = GenerativeWorld.backlog (d.mediumStorm i) (d.leaves i s) :=
    backlogM_eq_backlog (hs.mediumStorm_monotone i) (hs.mediumStorm_right i) _
  have hbmL : GenerativeWorld.backlogM (d.stormLoss i j) (d.leaves i s)
      = GenerativeWorld.backlog (d.stormLoss i j) (d.leaves i s) :=
    backlogM_eq_backlog (hs.stormLoss_monotone i j) (hs.stormLoss_right i j) _
  have hbmC : GenerativeWorld.backlogM d.channelStorm (d.channelTimeAtM f i s)
      = GenerativeWorld.backlog d.channelStorm (d.channelTime f i s) := by
    rw [Draw.channelTimeAtM_eq hd hs]
    exact backlogM_eq_backlog hs.channelStorm_monotone hs.channelStorm_right _
  rw [hbm, hbmS, hbmL, hbmC]
  convert rfl

/-- Exact equality of `World` capture/output/handed/asked times with the
measurable `AtM` versions on `Builds m f d w` + `d.Regular f ∧ d.Shaped f`. -/
theorem builds_times_eq_AtM {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}
    (hB : Builds m f d w) (hd : d.Regular f) (hs : d.Shaped f) :
    (∀ n, w.source.capture n = d.captureAtM f n)
    ∧ (∀ r k, (w.speaker r).out k = d.outAtM f r k)
    ∧ (∀ b, w.source.handed b = d.handedAtM f b)
    ∧ (∀ r b, (w.speaker r).asked b = d.askedAtM f r b) := by
  have hclock_inj : ∀ h, Function.Injective (d.reading f h) := fun h =>
    StrictMono.injective fun a b hab => by
      have := clockAdvance_strictMono (hd.clock_continuous h) hab
      rw [Draw.reading_eq, Draw.reading_eq]; linarith
  have hdev_inj : ∀ x, Function.Injective (d.deviceReading f x) := fun x =>
    (clockAdvance_strictMono (hd.device_continuous x)).injective
  have hcap : ∀ n, w.source.capture n = d.captureAtM f n := fun n => by
    rw [Draw.captureAtM_eq hd n]
    have hcap0 : w.source.capture 0 = d.timeOf f m.sender f.captureStart := by
      apply hclock_inj m.sender
      have h1 := hB.capture_start
      rw [hB.sender_eq, hB.clock] at h1
      rw [h1, Draw.reading_eq, Draw.timeOf,
        clockAdvance_clockAdvanceTime
          (clockAdvance_surjective (hd.clock_continuous m.sender)
            (hd.clock_top m.sender) (hd.clock_bot m.sender))]
      ring
    apply hdev_inj none
    have h1 := hB.capture n
    rw [hcap0] at h1
    change clockAdvance (d.deviceLogRateAt f none) (w.source.capture n)
      = clockAdvance (d.deviceLogRateAt f none) (d.captureAt f n)
    rw [Draw.captureAt, Draw.deviceTime,
      clockAdvance_clockAdvanceTime
        (clockAdvance_surjective (hd.device_continuous none)
          (hd.device_top none) (hd.device_bot none))]
    change clockAdvance (d.deviceLogRateAt f none) (w.source.capture n)
      - clockAdvance (d.deviceLogRateAt f none) (d.timeOf f m.sender f.captureStart)
      = (n : ℝ) / m.rate at h1
    linarith
  have hout : ∀ r k, (w.speaker r).out k = d.outAtM f r k := fun r k => by
    rw [Draw.outAtM_eq hd r k]
    have hout0 : (w.speaker r).out 0 = d.timeOf f (m.host r) (f.speakerStart (m.device r)) := by
      apply hclock_inj (m.host r)
      have h1 := hB.speaker_start r
      rw [hB.host_eq, hB.clock] at h1
      rw [h1, Draw.reading_eq, Draw.timeOf,
        clockAdvance_clockAdvanceTime
          (clockAdvance_surjective (hd.clock_continuous (m.host r))
            (hd.clock_top (m.host r)) (hd.clock_bot (m.host r)))]
      ring
    apply hdev_inj (some (m.device r))
    have h1 := hB.speaker_out r k
    rw [hout0] at h1
    change clockAdvance (d.deviceLogRateAt f (some (m.device r))) ((w.speaker r).out k)
      = clockAdvance (d.deviceLogRateAt f (some (m.device r))) (d.outAt f r k)
    rw [Draw.outAt, Draw.deviceTime,
      clockAdvance_clockAdvanceTime
        (clockAdvance_surjective (hd.device_continuous (some (m.device r)))
          (hd.device_top (some (m.device r))) (hd.device_bot (some (m.device r))))]
    change clockAdvance (d.deviceLogRateAt f (some (m.device r))) ((w.speaker r).out k)
      - clockAdvance (d.deviceLogRateAt f (some (m.device r)))
          (d.timeOf f (m.host r) (f.speakerStart (m.device r)))
      = (k : ℝ) / m.rate at h1
    linarith
  have hhand : ∀ b, w.source.handed b = d.handedAtM f b := fun b => by
    rw [Draw.handedAtM_eq hd hs, GenerativeWorld.handledAt]
    have h1 := hB.capture_handed b
    dsimp only at h1
    rw [h1, hB.sender_eq]
    have hq : fifoMax (fun b' => w.source.capture (w.source.first (b' + 1) - 1)
          + d.deviceJitter none b') b
        = fifoMax (fun b' => d.captureAt f ((b' + 1) * m.devBlockSize none - 1)
          + d.deviceJitter none b') b := by
      congr 1; funext b'; rw [hB.capture_first, hcap, Draw.captureAtM_eq hd]
    rw [hq]
  have hask : ∀ r b, (w.speaker r).asked b = d.askedAtM f r b := fun r b => by
    rw [Draw.askedAtM_eq hd hs, GenerativeWorld.handledAt]
    obtain ⟨ρ, hρ_lead, hρ_ask⟩ := hB.speaker_asked r b
    rw [hρ_ask, hB.host_eq]
    have hρ_eq : ∀ b' ≤ b, ρ b' = d.requestAt f r b' := fun b' hb' => by
      apply hdev_inj (some (m.device r))
      have h1 := hρ_lead b' hb'
      have h2 := hB.speaker_out r ((w.speaker r).first b')
      rw [hout r 0, Draw.outAtM_eq hd r 0] at h2
      have hout0 : d.outAt f r 0 = d.timeOf f (m.host r) (f.speakerStart (m.device r)) := by
        apply hdev_inj (some (m.device r))
        unfold Draw.outAt Draw.deviceTime
        simp only [Nat.cast_zero, zero_div, add_zero]
        exact clockAdvance_clockAdvanceTime
          (clockAdvance_surjective (hd.device_continuous (some (m.device r)))
            (hd.device_top (some (m.device r))) (hd.device_bot (some (m.device r)))) _
      rw [hout0, hB.speaker_first] at h2
      have h3 : d.deviceReading f (some (m.device r)) (d.requestAt f r b')
          = d.deviceReading f (some (m.device r))
              (d.timeOf f (m.host r) (f.speakerStart (m.device r)))
            + (((b' * m.devBlockSize (some (m.device r)) : ℕ) : ℝ) / m.rate - m.speakerLead r) := by
        unfold Draw.requestAt Draw.deviceTime
        exact clockAdvance_clockAdvanceTime
          (clockAdvance_surjective (hd.device_continuous (some (m.device r)))
            (hd.device_top (some (m.device r))) (hd.device_bot (some (m.device r)))) _
      rw [hB.speaker_first] at h1
      linarith
    have hq : fifoMax (fun b' => ρ b' + d.deviceJitter (some (m.device r)) b') b
        = fifoMax (fun b' => d.requestAt f r b' + d.deviceJitter (some (m.device r)) b') b := by
      unfold fifoMax
      refine Finset.sup'_congr _ rfl fun b' hb' => ?_
      rw [hρ_eq b' (Nat.le_of_lt_succ (Finset.mem_range.mp hb'))]
    rw [hq]
  exact ⟨hcap, hout, hhand, hask⟩

/-! ### 3.2 General Independence, Cramér Margin, and Foster–Lyapunov Engines -/

/-- **Random-time Tonelli conditioning:** if `T` and `Y` are independent and the
slice `{ω | (t, Y ω) ∈ S}` has probability `≤ c` for `(P.map T)`-almost every
`t`, then `P {ω | (T ω, Y ω) ∈ S} ≤ c`. -/
theorem measure_indep_random_time_le {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Ω → α} {Y : Ω → β} (hT : AEMeasurable T P) (hY : AEMeasurable Y P)
    (hind : IndepFun T Y P) {S : Set (α × β)} (hS : MeasurableSet S)
    {c : ℝ≥0∞} (hbound : ∀ᵐ t ∂(P.map T), P {ω | (t, Y ω) ∈ S} ≤ c) :
    P {ω | (T ω, Y ω) ∈ S} ≤ c := by
  have _ : IsProbabilityMeasure (P.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  have hmap : P {ω | (T ω, Y ω) ∈ S} = ((P.map T).prod (P.map Y)) S := by
    rw [← (indepFun_iff_map_prod_eq_prod_map_map hT hY).mp hind,
      Measure.map_apply_of_aemeasurable (hT.prodMk hY) hS]
    rfl
  rw [hmap, Measure.prod_apply hS]
  calc ∫⁻ t, (P.map Y) (Prod.mk t ⁻¹' S) ∂(P.map T)
      ≤ ∫⁻ _, c ∂(P.map T) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hbound] with t ht
        have hslice : MeasurableSet (Prod.mk t ⁻¹' S) :=
          hS.preimage (measurable_const.prodMk measurable_id)
        rw [Measure.map_apply_of_aemeasurable hY hslice]
        exact ht
    _ = c := by simp

/-- Combining two independent pairs `(A₁, B₁)` and `(A₂, B₂)` with internal
independence `IndepFun A₁ B₁` and `IndepFun A₂ B₂` yields
`IndepFun (A₁, A₂) (B₁, B₂)`. -/
theorem indepFun_prod_pair {Ω α₁ β₁ α₂ β₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α₁] [MeasurableSpace β₁] [MeasurableSpace α₂] [MeasurableSpace β₂]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A₁ : Ω → α₁} {B₁ : Ω → β₁} {A₂ : Ω → α₂} {B₂ : Ω → β₂}
    (hA₁ : AEMeasurable A₁ P) (hB₁ : AEMeasurable B₁ P)
    (hA₂ : AEMeasurable A₂ P) (hB₂ : AEMeasurable B₂ P)
    (h12 : IndepFun (fun ω => (A₁ ω, B₁ ω)) (fun ω => (A₂ ω, B₂ ω)) P)
    (h1 : IndepFun A₁ B₁ P) (h2 : IndepFun A₂ B₂ P) :
    IndepFun (fun ω => (A₁ ω, A₂ ω)) (fun ω => (B₁ ω, B₂ ω)) P := by
  have _ : IsProbabilityMeasure (P.map A₁) :=
    (Measure.isProbabilityMeasure_map_iff hA₁).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map B₁) :=
    (Measure.isProbabilityMeasure_map_iff hB₁).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map A₂) :=
    (Measure.isProbabilityMeasure_map_iff hA₂).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map B₂) :=
    (Measure.isProbabilityMeasure_map_iff hB₂).mpr inferInstance
  have hA12 : IndepFun A₁ A₂ P := h12.comp measurable_fst measurable_fst
  have hB12 : IndepFun B₁ B₂ P := h12.comp measurable_snd measurable_snd
  rw [indepFun_iff_map_prod_eq_prod_map_map (hA₁.prodMk hA₂) (hB₁.prodMk hB₂),
    (indepFun_iff_map_prod_eq_prod_map_map hA₁ hA₂).mp hA12,
    (indepFun_iff_map_prod_eq_prod_map_map hB₁ hB₂).mp hB12]
  let swap : (α₁ × β₁) × (α₂ × β₂) → (α₁ × α₂) × (β₁ × β₂) :=
    fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
  have hswap : Measurable swap :=
    (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
      (measurable_fst.snd.prodMk measurable_snd.snd)
  have hL : P.map (fun ω => ((A₁ ω, A₂ ω), (B₁ ω, B₂ ω)))
      = (((P.map A₁).prod (P.map B₁)).prod ((P.map A₂).prod (P.map B₂))).map swap := by
    rw [← (indepFun_iff_map_prod_eq_prod_map_map hA₁ hB₁).mp h1,
      ← (indepFun_iff_map_prod_eq_prod_map_map hA₂ hB₂).mp h2,
      ← (indepFun_iff_map_prod_eq_prod_map_map (hA₁.prodMk hB₁) (hA₂.prodMk hB₂)).mp h12,
      AEMeasurable.map_map_of_aemeasurable hswap.aemeasurable
        ((hA₁.prodMk hB₁).prodMk (hA₂.prodMk hB₂))]
    rfl
  rw [hL]
  symm
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.map_apply hswap (hs.prod ht), Measure.prod_apply (hswap (hs.prod ht))]
  have hinner : ∀ x : α₁ × β₁,
      ((P.map A₂).prod (P.map B₂)) (Prod.mk x ⁻¹' (swap ⁻¹' (s ×ˢ t)))
        = (P.map A₂) (Prod.mk x.1 ⁻¹' s) * (P.map B₂) (Prod.mk x.2 ⁻¹' t) := fun x => by
    have hrect : Prod.mk x ⁻¹' (swap ⁻¹' (s ×ˢ t))
        = (Prod.mk x.1 ⁻¹' s) ×ˢ (Prod.mk x.2 ⁻¹' t) := rfl
    rw [hrect, Measure.prod_prod]
  simp_rw [hinner]
  have hf1 : Measurable fun a₁ : α₁ => (P.map A₂) (Prod.mk a₁ ⁻¹' s) :=
    measurable_measure_prodMk_left hs
  have hf2 : Measurable fun b₁ : β₁ => (P.map B₂) (Prod.mk b₁ ⁻¹' t) :=
    measurable_measure_prodMk_left ht
  rw [lintegral_prod_mul hf1.aemeasurable hf2.aemeasurable,
    Measure.prod_apply hs, Measure.prod_apply ht]

/-- **Automatic strict Cramér margin at half tilt:** any `SubExpLaw μ θ M` with
`0 ≤ rate` and `rate * (M - 1) ≤ θ` automatically yields `M_half` with
`SubExpLaw μ (θ / 2) M_half` and **strict** drift margin `rate * (M_half - 1) < θ / 2`! -/
theorem subExpLaw_half_strict {μ : Measure ℝ} {θ M rate : ℝ}
    (hμ : SubExpLaw μ θ M) (hr0 : 0 ≤ rate) (hstab : rate * (M - 1) ≤ θ) :
    ∃ M_half : ℝ, SubExpLaw μ (θ / 2) M_half ∧ rate * (M_half - 1) < θ / 2 := by
  have _ : IsProbabilityMeasure μ := hμ.prob
  have hθ2 : 0 < θ / 2 := half_pos hμ.θ_pos
  have hpt : ∀ x : ℝ, Real.exp ((θ / 2) * x) ≤ (Real.exp (θ * x) + 1) / 2 := fun x => by
    have hsq : 0 ≤ (Real.exp ((θ / 2) * x) - 1) ^ 2 := sq_nonneg _
    have hexp : Real.exp (θ * x) = Real.exp ((θ / 2) * x) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    nlinarith
  have hint_half : Integrable (fun x : ℝ => Real.exp ((θ / 2) * x)) μ := by
    refine ((hμ.integrable.add (integrable_const (1 : ℝ))).div_const 2).mono'
      (by fun_prop : Measurable fun x : ℝ => Real.exp ((θ / 2) * x)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hpt x
  set M_half : ℝ := ∫ x, Real.exp ((θ / 2) * x) ∂μ
  have hsub : SubExpLaw μ (θ / 2) M_half :=
    { prob := hμ.prob
      nonneg := hμ.nonneg
      θ_pos := hθ2
      integrable := hint_half
      mgf_le := le_rfl }
  refine ⟨M_half, hsub, ?_⟩
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · simp [hθ2]
  · by_cases hpos : μ (Set.Ioi 0) = 0
    · have hae0 : ∀ᵐ x ∂μ, x = 0 := by
        have h1 : ∀ᵐ x ∂μ, ¬ x < 0 := ae_iff.mpr (by simpa [Set.Iio] using hμ.nonneg)
        have h2 : ∀ᵐ x ∂μ, ¬ 0 < x := ae_iff.mpr (by simpa [Set.Ioi] using hpos)
        filter_upwards [h1, h2] with x hx1 hx2
        linarith
      have hM1 : M_half = 1 := by
        have hcongr : (fun x : ℝ => Real.exp ((θ / 2) * x)) =ᵐ[μ] fun _ => (1 : ℝ) :=
          hae0.mono fun x hx => by simp [hx]
        rw [show M_half = ∫ x, Real.exp ((θ / 2) * x) ∂μ from rfl,
          integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]
      rw [hM1, sub_self, mul_zero]
      exact hθ2
    · set g : ℝ → ℝ := fun x => (Real.exp ((θ / 2) * x) - 1) ^ 2 / 2
      have hg_eq : ∀ x, g x = (Real.exp (θ * x) + 1) / 2 - Real.exp ((θ / 2) * x) := fun x => by
        have hexp : Real.exp (θ * x) = Real.exp ((θ / 2) * x) ^ 2 := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        dsimp only [g]; rw [hexp]; ring
      have hg_int : Integrable g μ := by
        have : g = fun x => (Real.exp (θ * x) + 1) / 2 - Real.exp ((θ / 2) * x) := funext hg_eq
        rw [this]
        exact ((hμ.integrable.add (integrable_const 1)).div_const 2).sub hint_half
      have hg_nn : 0 ≤ g := fun x => div_nonneg (sq_nonneg _) (by norm_num)
      have hg_supp : Set.Ioi (0 : ℝ) ⊆ Function.support g := fun x hx => by
        simp only [Function.mem_support, g, ne_eq, div_eq_zero_iff, sq_eq_zero_iff, sub_eq_zero]
        push Not
        refine ⟨?_, by norm_num⟩
        exact (Real.one_lt_exp_iff.mpr (mul_pos hθ2 hx)).ne'
      have hg_pos : 0 < ∫ x, g x ∂μ := by
        rw [integral_pos_iff_support_of_nonneg hg_nn hg_int]
        exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hpos) (measure_mono hg_supp)
      have hint_diff : ∫ x, g x ∂μ
          = ((∫ x, Real.exp (θ * x) ∂μ) + 1) / 2 - M_half := by
        simp_rw [hg_eq]
        have h1 : Integrable (fun x : ℝ => (Real.exp (θ * x) + 1) / 2) μ :=
          (hμ.integrable.add (integrable_const (1 : ℝ))).div_const 2
        rw [integral_sub h1 hint_half,
          integral_div, integral_add hμ.integrable (integrable_const (1 : ℝ)),
          integral_const, probReal_univ, one_smul]
      have hM_lt : M_half < (M + 1) / 2 := by linarith [hμ.mgf_le, hg_pos, hint_diff]
      nlinarith

/-- Self-contained Tonelli layer-cake identity for a nonnegative `AEMeasurable`
real random variable `g : Ω → ℝ`. -/
private theorem lintegral_ofReal_eq_meas_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Ω → ℝ} (hg : AEMeasurable g P) :
    ∫⁻ ω, ENNReal.ofReal (g ω) ∂P
      = ∫⁻ u in Set.Ioi (0 : ℝ), P {ω | u < g ω} ∂volume := by
  have h1 : ∀ ω, ENNReal.ofReal (g ω)
      = ∫⁻ u in Set.Ioi (0 : ℝ), Set.indicator {p : Ω × ℝ | p.2 < g p.1} (fun _ =>
        (1 : ℝ≥0∞)) (ω, u)
          ∂volume := fun ω => by
    have hset : (fun u => Set.indicator {p : Ω × ℝ | p.2 < g p.1} (fun _ => (1 : ℝ≥0∞)) (ω, u))
        = Set.indicator (Set.Iio (g ω)) (fun _ => (1 : ℝ≥0∞)) := by
      funext u; by_cases h : u < g ω <;> simp [h]
    rw [hset, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      setLIntegral_one, show Set.Iio (g ω) ∩ Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) (g ω) by
        ext u; simp [and_comm],
      Real.volume_Ioo, sub_zero]
  simp_rw [h1]
  have hmeas_set : NullMeasurableSet {p : Ω × ℝ | p.2 < g p.1}
      (P.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    have hgm : AEMeasurable (fun p : Ω × ℝ => g p.1) (P.prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
      hg.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hlt : NullMeasurableSet {p : Ω × ℝ | p.2 < hgm.mk (fun p => g p.1) p}
        (P.prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
      (measurableSet_lt measurable_snd hgm.measurable_mk).nullMeasurableSet
    refine hlt.congr ?_
    filter_upwards [hgm.ae_eq_mk] with p hp
    simp only [hp]
  have hjoint : AEMeasurable
      (fun p : Ω × ℝ => Set.indicator {p : Ω × ℝ | p.2 < g p.1} (fun _ => (1 : ℝ≥0∞)) p)
      (P.prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
    aemeasurable_const.indicator₀ hmeas_set
  rw [lintegral_lintegral_swap hjoint]
  refine setLIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  have hset : (fun ω => Set.indicator {p : Ω × ℝ | p.2 < g p.1} (fun _ => (1 : ℝ≥0∞)) (ω, u))
      = Set.indicator {ω | u < g ω} (fun _ => (1 : ℝ≥0∞)) := by
    funext ω; by_cases h : u < g ω <;> simp [h]
  have hmu : NullMeasurableSet {ω | u < g ω} P := hg.nullMeasurable measurableSet_Ioi
  rw [hset, lintegral_indicator₀ hmu, setLIntegral_one]

/-- **Universal half-tilt exponential moment of stationary Lindley backlog:**
for ANY compound-Poisson episode process `X` with `SubExpLaw μ θ M` and
`rate * (M - 1) ≤ θ`, `∫⁻ ω, ofReal (exp ((θ / 2) * backlogM (X ω) t)) ∂P ≤ 2`. -/
theorem lintegral_exp_half_backlogM_le_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {rate θ M : ℝ} {μ : Measure ℝ} {X : Ω → ℝ → ℝ}
    (hX : EpisodeProcess rate μ X P) (hμ : SubExpLaw μ θ M) (hstab : rate * (M - 1) ≤ θ)
    (t : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp ((θ / 2) * backlogM (X ω) t)) ∂P ≤ 2 := by
  have _ : IsProbabilityMeasure P := hX.prob
  have hBm : AEMeasurable (fun ω => backlogM (X ω) t) P := by
    rw [show (fun ω => backlogM (X ω) t)
        = fun ω => ⨆ q : {q : ℚ // 0 ≤ q}, X ω t - X ω (t - (q : ℚ)) - (q : ℚ) from
      funext fun ω => backlogM_eq_iSup (hX.rightContinuous ω) t]
    exact AEMeasurable.iSup fun _ =>
      ((hX.aemeasurable_eval t).sub (hX.aemeasurable_eval _)).sub_const _
  set g : Ω → ℝ := fun ω => Real.exp ((θ / 2) * backlogM (X ω) t)
  have hg : AEMeasurable g P :=
    (by fun_prop : Measurable fun x : ℝ => Real.exp ((θ / 2) * x)).comp_aemeasurable hBm
  rw [lintegral_ofReal_eq_meas_lt hg]
  have hsplit : ∫⁻ u in Set.Ioi (0 : ℝ), P {ω | u < g ω} ∂volume
      = (∫⁻ u in Set.Ioc (0 : ℝ) 1, P {ω | u < g ω} ∂volume)
        + ∫⁻ u in Set.Ioi (1 : ℝ), P {ω | u < g ω} ∂volume := by
    rw [← lintegral_union (A := Set.Ioc (0 : ℝ) 1) (B := Set.Ioi (1 : ℝ)) measurableSet_Ioi
      (Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h1.2 h2),
      Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)]
  rw [hsplit]
  have h1 : ∫⁻ u in Set.Ioc (0 : ℝ) 1, P {ω | u < g ω} ∂volume ≤ 1 := by
    calc ∫⁻ u in Set.Ioc (0 : ℝ) 1, P {ω | u < g ω} ∂volume
        ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) 1, (1 : ℝ≥0∞) ∂volume :=
          setLIntegral_mono' measurableSet_Ioc fun _ _ => prob_le_one
      _ = 1 := by simp [Real.volume_Ioc]
  have h2 : ∫⁻ u in Set.Ioi (1 : ℝ), P {ω | u < g ω} ∂volume ≤ 1 := by
    have hpt : ∀ u ∈ Set.Ioi (1 : ℝ),
        P {ω | u < g ω} ≤ ENNReal.ofReal (u ^ (-2 : ℝ)) := by
      intro u hu
      have hu1 : (1 : ℝ) < u := hu
      have hu0 : 0 < u := lt_trans zero_lt_one hu1
      have hlog0 : 0 ≤ 2 / θ * Real.log u :=
        mul_nonneg (div_nonneg (by norm_num) hμ.θ_pos.le) (Real.log_nonneg hu1.le)
      have hsub : {ω | u < g ω} ⊆ {ω | 2 / θ * Real.log u < backlogM (X ω) t} := by
        intro ω hω
        have hlt2 : Real.log u < (θ / 2) * backlogM (X ω) t := by
          rw [← Real.log_exp ((θ / 2) * backlogM (X ω) t)]
          exact Real.log_lt_log hu0 hω
        have hθne : θ ≠ 0 := hμ.θ_pos.ne'
        have : 2 / θ * Real.log u < 2 / θ * ((θ / 2) * backlogM (X ω) t) :=
          mul_lt_mul_of_pos_left hlt2 (div_pos two_pos hμ.θ_pos)
        have hcancel : 2 / θ * ((θ / 2) * backlogM (X ω) t) = backlogM (X ω) t := by
          field_simp [hθne]
        rwa [hcancel] at this
      have htail := (measure_mono hsub).trans
        (measure_backlogM_gt_le_of_subExp hX hμ hstab t hlog0)
      have heq : Real.exp (-θ * (2 / θ * Real.log u)) = u ^ (-2 : ℝ) := by
        have hθne : θ ≠ 0 := hμ.θ_pos.ne'
        rw [show -θ * (2 / θ * Real.log u) = Real.log u * (-2 : ℝ) by field_simp [hθne],
          Real.rpow_def_of_pos hu0]
      rwa [heq] at htail
    have hint : ∫⁻ u in Set.Ioi (1 : ℝ), ENNReal.ofReal (u ^ (-2 : ℝ)) ∂volume = 1 := by
      have hInt := integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one
      have hI : IntegrableOn (fun u : ℝ => u ^ (-2 : ℝ)) (Set.Ioi (1 : ℝ)) volume :=
        integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
      rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_restrict_of_forall_mem measurableSet_Ioi
        fun u hu => Real.rpow_nonneg (lt_trans zero_lt_one hu).le _), hInt]
      norm_num
    calc ∫⁻ u in Set.Ioi (1 : ℝ), P {ω | u < g ω} ∂volume
        ≤ ∫⁻ u in Set.Ioi (1 : ℝ), ENNReal.ofReal (u ^ (-2 : ℝ)) ∂volume :=
          setLIntegral_mono' measurableSet_Ioi hpt
      _ = 1 := hint
  have h11 : (1 : ℝ≥0∞) + 1 = 2 := one_add_one_eq_two
  exact (add_le_add h1 h2).trans_eq h11

/-- **Exact Lindley one-step upper bound using windowed backlog `backlogH`:**
for any monotone right-continuous path `X`, `t : ℝ`, and `W ≥ 0`,
`backlogM X (t + W) ≤ max (backlogM X t + (X (t + W) - X t) - W) (backlogH X W (t + W))`. -/
theorem backlogM_add_le_max_backlogH {X : ℝ → ℝ} (hmono : Monotone X)
    (hright : ∀ u, ContinuousWithinAt X (Set.Ici u) u) (t : ℝ) {W : ℝ} (hW : 0 ≤ W) :
    backlogM X (t + W)
      ≤ max (backlogM X t + (X (t + W) - X t) - W) (backlogH X W (t + W)) := by
  rw [backlogM_eq_backlog hmono hright (t + W), backlogM_eq_backlog hmono hright t]
  have hH_nn : 0 ≤ backlogH X W (t + W) :=
    le_csSup (bddAbove_backlogH_set hmono W (t + W))
      ⟨t + W, ⟨by linarith, le_rfl⟩, by ring⟩
  unfold GenerativeWorld.backlog
  by_cases hb : BddAbove {x | ∃ s ≤ t + W, x = X (t + W) - X s - (t + W - s)}
  · refine csSup_le ⟨0, t + W, le_rfl, by ring⟩ ?_
    rintro x ⟨s, hs, rfl⟩
    by_cases hst : t ≤ s
    · refine le_trans ?_ (le_max_right _ _)
      exact le_csSup (bddAbove_backlogH_set hmono W (t + W))
        ⟨s, ⟨by linarith, hs⟩, rfl⟩
    · refine le_trans ?_ (le_max_left _ _)
      have hst' : s ≤ t := le_of_not_ge hst
      have hb_t : BddAbove {x | ∃ u ≤ t, x = X t - X u - (t - u)} := by
        obtain ⟨B, hB⟩ := hb
        refine ⟨B - (X (t + W) - X t - W), ?_⟩
        rintro y ⟨u, hu, rfl⟩
        have hmem := hB ⟨u, hu.trans (by linarith), rfl⟩
        linarith
      have hle_t : X t - X s - (t - s)
          ≤ sSup {x | ∃ u ≤ t, x = X t - X u - (t - u)} :=
        le_csSup hb_t ⟨s, hst', rfl⟩
      linarith
  · rw [Real.sSup_of_not_bddAbove hb]
    exact hH_nn.trans (le_max_right _ _)

/-- **Independence of initial Lindley backlog and subsequent window pairs:**
for an episode process `X`, `t₀ : ℝ`, `W ≥ 0`, and `k : ℕ`, the initial
`backlogM (X ω) t₀` together with the first `k` window pairs
`(X(s_{j+1}) - X(s_j), backlogH X W (s_{j+1}))` is independent of the `k`-th
window pair `(X(s_{k+1}) - X(s_k), backlogH X W (s_{k+1}))`. -/
theorem episode_past_indep_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {rate : ℝ} {μ : Measure ℝ} {X : Ω → ℝ → ℝ}
    (hX : EpisodeProcess rate μ X P) (t₀ : ℝ) {W : ℝ} (hW : 0 ≤ W) (k : ℕ) :
    let step : ℕ → Ω → ℝ × ℝ := fun j ω =>
      (X ω (t₀ + ((j + 1 : ℕ) : ℝ) * W) - X ω (t₀ + (j : ℝ) * W),
       backlogH (X ω) W (t₀ + ((j + 1 : ℕ) : ℝ) * W))
    IndepFun (fun ω => (backlogM (X ω) t₀, fun j : Fin k => step j.val ω)) (step k) P := by
  classical
  have _ : IsProbabilityMeasure P := hX.prob
  let Idx : Type := {q : ℚ // 0 ≤ q} ⊕ WindowOffset W ⊕ Unit
  let bTime : ℕ → ℝ := fun n => t₀ + (n : ℝ) * W
  let V : (n : ℕ) → Idx → Ω → ℝ := fun n idx ω =>
    match n with
    | 0 =>
        match idx with
        | Sum.inl q => X ω t₀ - X ω (t₀ - ((q.1 : ℚ) : ℝ))
        | _ => 0
    | m + 1 =>
        match idx with
        | Sum.inl _ => 0
        | Sum.inr (Sum.inl q) =>
            X ω (bTime (m + 1)) - X ω (bTime (m + 1) - ((q.1 : ℚ) : ℝ))
        | Sum.inr (Sum.inr ()) =>
            X ω (bTime (m + 1)) - X ω (bTime m)
  have hVm : ∀ n idx, AEMeasurable (V n idx) P := fun n idx => by
    cases n with
    | zero =>
        cases idx with
        | inl q => exact (hX.aemeasurable_eval _).sub (hX.aemeasurable_eval _)
        | inr _ => exact aemeasurable_const
    | succ m =>
        cases idx with
        | inl _ => exact aemeasurable_const
        | inr x =>
            cases x with
            | inl _ => exact (hX.aemeasurable_eval _).sub (hX.aemeasurable_eval _)
            | inr _ => exact (hX.aemeasurable_eval _).sub (hX.aemeasurable_eval _)
  have hfin : ∀ (I : Finset ℕ) (J : (n : I) → Finset Idx),
      iIndepFun (fun (n : I) ω (idx : J n) => V n idx ω) P := by
    intro I J
    let ptsOf : (n : ℕ) → Idx → ℝ := fun n idx =>
      match n with
      | 0 =>
          match idx with
          | Sum.inl q => t₀ - ((q.1 : ℚ) : ℝ)
          | _ => t₀
      | m + 1 =>
          match idx with
          | Sum.inl _ => bTime (m + 1)
          | Sum.inr (Sum.inl q) => bTime (m + 1) - ((q.1 : ℚ) : ℝ)
          | Sum.inr (Sum.inr ()) => bTime m
    let J' : I → Finset ℝ := fun n => (J n).image (ptsOf n)
    let a0 : ℝ :=
      if h0 : (0 : ℕ) ∈ I then
        (insert t₀ (J' ⟨0, h0⟩)).min' (Finset.insert_nonempty _ _)
      else t₀
    let aTime : ℕ → ℝ := fun n =>
      match n with
      | 0 => a0
      | m + 1 => bTime m
    have hdisj : ∀ n₁ n₂, n₁ < n₂ → bTime n₁ ≤ aTime n₂ := fun n₁ n₂ hlt => by
      cases n₂ with
      | zero => omega
      | succ m =>
          dsimp only [aTime, bTime]
          have hle : (n₁ : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show n₁ ≤ m by omega)
          nlinarith
    have hJ : ∀ n : I, ∀ s ∈ J' n, aTime n ≤ s ∧ s ≤ bTime n := fun n s hs => by
      obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hs
      rcases n with ⟨nval, hnI⟩
      cases nval with
      | zero =>
          dsimp only [aTime, bTime, ptsOf]
          have hmem_ins : ptsOf 0 idx ∈ insert t₀ (J' ⟨0, hnI⟩) :=
            Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨idx, hidx, rfl⟩)
          have hmin_le : a0 ≤ ptsOf 0 idx := by
            dsimp only [a0]; rw [dite_eq_left hnI]; exact Finset.min'_le _ _ hmem_ins
          cases idx with
          | inl q =>
              have hq0 : (0 : ℝ) ≤ ((q.1 : ℚ) : ℝ) := by exact_mod_cast q.2
              exact ⟨hmin_le, by simp [hq0]⟩
          | inr _ => exact ⟨hmin_le, by simp⟩
      | succ m =>
          dsimp only [aTime, bTime, ptsOf]
          cases idx with
          | inl _ => exact ⟨by push_cast; nlinarith, le_rfl⟩
          | inr x =>
              cases x with
              | inl q =>
                  have hq0 : (0 : ℝ) ≤ ((q.1 : ℚ) : ℝ) := by exact_mod_cast q.2.1
                  exact ⟨by push_cast; linarith [q.2.2], by linarith⟩
              | inr _ => exact ⟨le_rfl, by push_cast; nlinarith⟩
    have hwin := iIndepFun_window_increments (X := fun t ω => X ω t) hX.increments
      (fun t => hX.aemeasurable_eval t) I (a := aTime) (b := bTime) hdisj J' hJ
    let ρ : (n : I) → (J' n → ℝ) → (J n → ℝ) := fun n v idx =>
      match n.1 with
      | 0 =>
          match idx.1 with
          | Sum.inl _ => v ⟨ptsOf n.1 idx.1, Finset.mem_image_of_mem _ idx.2⟩
          | _ => 0
      | _ + 1 =>
          match idx.1 with
          | Sum.inl _ => 0
          | Sum.inr _ => v ⟨ptsOf n.1 idx.1, Finset.mem_image_of_mem _ idx.2⟩
    have hρ : ∀ n : I, Measurable (ρ n) := fun n => by
      refine measurable_pi_iff.mpr fun idx => ?_
      rcases n with ⟨nval, hnI⟩
      rcases idx with ⟨idxVal, hidxJ⟩
      cases nval with
      | zero =>
          cases idxVal with
          | inl _ => exact measurable_pi_apply _
          | inr _ => exact measurable_const
      | succ _ =>
          cases idxVal with
          | inl _ => exact measurable_const
          | inr _ => exact measurable_pi_apply _
    have hcomp := hwin.comp ρ hρ
    refine hcomp.congr fun n => Eventually.of_forall fun ω => funext fun idx => ?_
    rcases n with ⟨nval, hnI⟩
    rcases idx with ⟨idxVal, hidxJ⟩
    cases nval with
    | zero =>
        cases idxVal with
        | inl q => simp [ρ, V, ptsOf, bTime]
        | inr _ => simp [ρ, V]
    | succ m =>
        cases idxVal with
        | inl _ => simp [ρ, V]
        | inr x =>
            cases x with
            | inl q => simp [ρ, V, ptsOf, bTime]
            | inr _ => simp [ρ, V, ptsOf, bTime]
  have hV : iIndepFun (fun (n : ℕ) ω (idx : Idx) => V n idx ω) P :=
    iIndepFun.iIndepFun_process₀ hVm hfin
  let Φ0 : (Idx → ℝ) → ℝ := fun v => ⨆ q : {q : ℚ // 0 ≤ q}, (v (Sum.inl q) - ((q.1 : ℚ) : ℝ))
  let Φs : (Idx → ℝ) → ℝ × ℝ := fun v =>
    (v (Sum.inr (Sum.inr ())),
     ⨆ q : WindowOffset W, (v (Sum.inr (Sum.inl q)) - ((q.1 : ℚ) : ℝ)))
  have hΦ0 : Measurable Φ0 :=
    Measurable.iSup fun q => (measurable_pi_apply (Sum.inl q)).sub measurable_const
  have hΦs : Measurable Φs :=
    (measurable_pi_apply (Sum.inr (Sum.inr ()))).prodMk
      (Measurable.iSup fun q => (measurable_pi_apply (Sum.inr (Sum.inl q))).sub measurable_const)
  have hdisj_fin : Disjoint (Finset.range (k + 1)) ({k + 1} : Finset ℕ) := by
    rw [Finset.disjoint_singleton_right, Finset.mem_range]; omega
  have hV_aem : ∀ n : ℕ, AEMeasurable (fun ω (idx : Idx) => V n idx ω) P := fun n =>
    aemeasurable_pi_iff.mpr fun idx => hVm n idx
  have hind_raw := hV.indepFun_finset₀ (Finset.range (k + 1)) {k + 1} hdisj_fin hV_aem
  let leftMap : ((n : Finset.range (k + 1)) → Idx → ℝ) → ℝ × (Fin k → ℝ × ℝ) := fun f =>
    (Φ0 (f ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩),
     fun j : Fin k => Φs (f ⟨j.val + 1, Finset.mem_range.mpr (Nat.add_lt_add_right j.isLt 1)⟩))
  let rightMap : ((n : ({k + 1} : Finset ℕ)) → Idx → ℝ) → ℝ × ℝ := fun f =>
    Φs (f ⟨k + 1, Finset.mem_singleton_self _⟩)
  have hleft : Measurable leftMap :=
    (hΦ0.comp (measurable_pi_apply _)).prodMk
      (measurable_pi_iff.mpr fun j => hΦs.comp (measurable_pi_apply _))
  have hright : Measurable rightMap := hΦs.comp (measurable_pi_apply _)
  refine (hind_raw.comp hleft hright).congr (Eventually.of_forall fun ω => ?_)
    (Eventually.of_forall fun ω => ?_)
  · refine Prod.ext ?_ (funext fun j => Prod.ext rfl ?_)
    · simp only [Function.comp_apply, leftMap, Φ0, V]
      exact (backlogM_eq_iSup (hX.rightContinuous ω) t₀).symm
    · simp only [Function.comp_apply, leftMap, Φs, V, bTime]
      exact (backlogH_eq_iSup (hX.monotone ω) (hX.rightContinuous ω) hW _).symm
  · refine Prod.ext rfl ?_
    simp only [Function.comp_apply, rightMap, Φs, V, bTime]
    exact (backlogH_eq_iSup (hX.monotone ω) (hX.rightContinuous ω) hW _).symm

/-- **Abstract Foster–Lyapunov Geometric Stopping Theorem
(`fosterLyapunov_inter_fail_le`):**
for any Markov/driven recursion `Z 0 = Z₀`, `Z (j + 1) = step (Z j) (E j)` where
each innovation `E j` is independent of `(Z₀, E 0, …, E (j - 1))`, if the
Lyapunov potential `1 + V` contracts by factor `γ` on failure (`fail z e`), then
`P {ω | ∀ j < M, fail (Z j ω) (E j ω)} ≤ γ ^ M * ∫⁻ ω, (1 + V (Z₀ ω)) ∂P`. -/
theorem fosterLyapunov_inter_fail_le {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z₀ : Ω → α} {E : ℕ → Ω → β} {step : α → β → α}
    (hZ₀ : AEMeasurable Z₀ P) (hE : ∀ j, AEMeasurable (E j) P)
    (hstep : Measurable (Function.uncurry step))
    (hind : ∀ k, IndepFun (fun ω => (Z₀ ω, fun j : Fin k => E j.val ω)) (E k) P)
    {V : α → ℝ≥0∞} (hV : Measurable V)
    {fail : α → β → Prop} [∀ z e, Decidable (fail z e)]
    (hfail : MeasurableSet {p : α × β | fail p.1 p.2})
    {γ : ℝ≥0∞}
    (hdrift : ∀ k (z : α),
      ∫⁻ ω, (1 + V (step z (E k ω))) * (if fail z (E k ω) then 1 else 0) ∂P
        ≤ γ * (1 + V z)) :
    let Z : ℕ → Ω → α := fun k ω => Nat.rec (Z₀ ω) (fun j acc => step acc (E j ω)) k
    ∀ M : ℕ, P {ω | ∀ j < M, fail (Z j ω) (E j ω)} ≤ γ ^ M * ∫⁻ ω, (1 + V (Z₀ ω)) ∂P := by
  dsimp only
  let Z : ℕ → Ω → α := fun k ω => Nat.rec (Z₀ ω) (fun j acc => step acc (E j ω)) k
  let prefixState : ∀ k, α × (Fin k → β) → α × ℝ≥0∞ := fun k =>
    Nat.rec (fun p => (p.1, 1))
      (fun m rec p =>
        let prev := rec (p.1, fun j : Fin m => p.2 j.castSucc)
        let ek := p.2 (Fin.last m)
        (step prev.1 ek, prev.2 * (if fail prev.1 ek then 1 else 0))) k
  have hpref_m : ∀ k, Measurable (prefixState k) := fun k => by
    induction k with
    | zero => exact measurable_fst.prodMk measurable_const
    | succ m ih =>
        have hproj : Measurable fun p : α × (Fin (m + 1) → β) =>
            (p.1, fun j : Fin m => p.2 j.castSucc) :=
          measurable_fst.prodMk (measurable_pi_iff.mpr fun j =>
            (measurable_pi_apply j.castSucc).comp measurable_snd)
        have hrec := ih.comp hproj
        have hek : Measurable fun p : α × (Fin (m + 1) → β) => p.2 (Fin.last m) :=
          (measurable_pi_apply (Fin.last m)).comp measurable_snd
        have h2 : Measurable fun p : α × (Fin (m + 1) → β) =>
            if fail (prefixState m (p.1, fun j : Fin m => p.2 j.castSucc)).1
              (p.2 (Fin.last m)) then (1 : ℝ≥0∞) else 0 :=
          Measurable.ite (hfail.preimage (hrec.fst.prodMk hek)) measurable_const measurable_const
        exact (hstep.comp (hrec.fst.prodMk hek)).prodMk (hrec.snd.mul h2)
  have hpref_eq : ∀ k ω,
      prefixState k (Z₀ ω, fun j : Fin k => E j.val ω)
        = (Z k ω, if ∀ j < k, fail (Z j ω) (E j ω) then 1 else 0) := fun k ω => by
    induction k with
    | zero => simp [prefixState, Z]
    | succ m ih =>
        change (step (prefixState m (Z₀ ω, fun j : Fin m => E j.val ω)).1 (E m ω),
            (prefixState m (Z₀ ω, fun j : Fin m => E j.val ω)).2
              * (if fail (prefixState m (Z₀ ω, fun j : Fin m =>
                E j.val ω)).1 (E m ω) then 1 else 0))
          = (step (Z m ω) (E m ω), if ∀ j < m + 1, fail (Z j ω) (E j ω) then 1 else 0)
        rw [ih]
        refine Prod.ext rfl ?_
        dsimp only
        by_cases h1 : ∀ j < m, fail (Z j ω) (E j ω)
        · rw [ite_eq_left h1, one_mul]
          by_cases h2 : fail (Z m ω) (E m ω)
          · have hall : ∀ j < m + 1, fail (Z j ω) (E j ω) := fun j hj => by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
              · exact h1 j hlt
              · exact h2
            rw [ite_eq_left h2, ite_eq_left hall]
          · have hnot : ¬ ∀ j < m + 1, fail (Z j ω) (E j ω) := fun hall =>
              h2 (hall m (Nat.lt_succ_self m))
            rw [ite_eq_right h2, ite_eq_right hnot]
        · have hnot : ¬ ∀ j < m + 1, fail (Z j ω) (E j ω) := fun hall =>
            h1 fun j hj => hall j (Nat.lt_succ_of_lt hj)
          rw [ite_eq_right h1, zero_mul, ite_eq_right hnot]
  let Φ : ℕ → Ω → ℝ≥0∞ := fun k ω =>
    (1 + V (Z k ω)) * (if ∀ j < k, fail (Z j ω) (E j ω) then 1 else 0)
  have hstep_int : ∀ k, ∫⁻ ω, Φ (k + 1) ω ∂P ≤ γ * ∫⁻ ω, Φ k ω ∂P := fun k => by
    set Past : Ω → α × ℝ≥0∞ := fun ω => prefixState k (Z₀ ω, fun j : Fin k => E j.val ω)
    have hPast_aem : AEMeasurable Past P :=
      (hpref_m k).comp_aemeasurable (hZ₀.prodMk (aemeasurable_pi_iff.mpr fun j => hE j.val))
    have hPast_ind : IndepFun Past (E k) P := (hind k).comp (hpref_m k) measurable_id
    have _ : IsProbabilityMeasure (P.map Past) :=
      (Measure.isProbabilityMeasure_map_iff hPast_aem).mpr inferInstance
    have _ : IsProbabilityMeasure (P.map (E k)) :=
      (Measure.isProbabilityMeasure_map_iff (hE k)).mpr inferInstance
    let G : (α × ℝ≥0∞) × β → ℝ≥0∞ := fun p =>
      p.1.2 * ((1 + V (step p.1.1 p.2)) * (if fail p.1.1 p.2 then 1 else 0))
    have hG : Measurable G :=
      measurable_fst.snd.mul
        ((measurable_const.add (hV.comp (hstep.comp (measurable_fst.fst.prodMk
          measurable_snd)))).mul
          (Measurable.ite (hfail.preimage (measurable_fst.fst.prodMk measurable_snd))
            measurable_const measurable_const))
    have hΦ_eq : ∀ ω, Φ (k + 1) ω = G (Past ω, E k ω) := fun ω => by
      dsimp only [Φ, G, Past]
      rw [hpref_eq k ω]
      dsimp only
      by_cases h1 : ∀ j < k, fail (Z j ω) (E j ω)
      · rw [ite_eq_left h1, one_mul]
        by_cases h2 : fail (Z k ω) (E k ω)
        · have hall : ∀ j < k + 1, fail (Z j ω) (E j ω) := fun j hj => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · exact h1 j hlt
            · exact h2
          rw [ite_eq_left h2, ite_eq_left hall]
        · have hnot : ¬ ∀ j < k + 1, fail (Z j ω) (E j ω) := fun hall =>
            h2 (hall k (Nat.lt_succ_self k))
          rw [ite_eq_right h2, ite_eq_right hnot, mul_zero]
      · have hnot : ¬ ∀ j < k + 1, fail (Z j ω) (E j ω) := fun hall =>
          h1 fun j hj => hall j (Nat.lt_succ_of_lt hj)
        rw [ite_eq_right h1, ite_eq_right hnot, mul_zero, zero_mul]
    simp_rw [hΦ_eq]
    rw [← lintegral_map' hG.aemeasurable (hPast_aem.prodMk (hE k)),
      (indepFun_iff_map_prod_eq_prod_map_map hPast_aem (hE k)).mp hPast_ind,
      lintegral_prod G hG.aemeasurable]
    have hslice : ∀ p : α × ℝ≥0∞,
        ∫⁻ e, G (p, e) ∂(P.map (E k)) ≤ γ * ((1 + V p.1) * p.2) := fun p => by
      have hG_p : Measurable fun e : β =>
          (1 + V (step p.1 e)) * (if fail p.1 e then 1 else 0) :=
        (measurable_const.add (hV.comp (hstep.comp (measurable_const.prodMk measurable_id)))).mul
          (Measurable.ite (hfail.preimage (measurable_const.prodMk measurable_id))
            measurable_const measurable_const)
      change ∫⁻ e, p.2 * ((1 + V (step p.1 e)) * (if fail p.1 e then 1 else 0)) ∂(P.map (E k)) ≤ _
      rw [lintegral_const_mul _ hG_p, lintegral_map' hG_p.aemeasurable (hE k)]
      calc p.2 * ∫⁻ ω, (1 + V (step p.1 (E k ω))) * (if fail p.1 (E k ω) then 1 else 0) ∂P
          ≤ p.2 * (γ * (1 + V p.1)) := mul_le_mul' le_rfl (hdrift k p.1)
        _ = γ * ((1 + V p.1) * p.2) := by ring
    have hpull : ∫⁻ p, (1 + V p.1) * p.2 ∂(P.map Past) = ∫⁻ ω, Φ k ω ∂P := by
      have hm : Measurable fun p : α × ℝ≥0∞ => (1 + V p.1) * p.2 :=
        (measurable_const.add (hV.comp measurable_fst)).mul measurable_snd
      rw [lintegral_map' hm.aemeasurable hPast_aem]
      refine lintegral_congr fun ω => ?_
      dsimp only [Past, Φ]; rw [hpref_eq k ω]
    calc ∫⁻ p, ∫⁻ e, G (p, e) ∂(P.map (E k)) ∂(P.map Past)
        ≤ ∫⁻ p, γ * ((1 + V p.1) * p.2) ∂(P.map Past) := lintegral_mono hslice
      _ = γ * ∫⁻ p, (1 + V p.1) * p.2 ∂(P.map Past) :=
          lintegral_const_mul _ ((measurable_const.add (hV.comp measurable_fst)).mul measurable_snd)
      _ = γ * ∫⁻ ω, Φ k ω ∂P := by rw [hpull]
  have hind_M : ∀ M : ℕ, ∫⁻ ω, Φ M ω ∂P ≤ γ ^ M * ∫⁻ ω, (1 + V (Z₀ ω)) ∂P := fun M => by
    induction M with
    | zero => simp [Φ, Z]
    | succ m ih =>
        calc ∫⁻ ω, Φ (m + 1) ω ∂P
            ≤ γ * ∫⁻ ω, Φ m ω ∂P := hstep_int m
          _ ≤ γ * (γ ^ m * ∫⁻ ω, (1 + V (Z₀ ω)) ∂P) := mul_le_mul' le_rfl ih
          _ = γ ^ (m + 1) * ∫⁻ ω, (1 + V (Z₀ ω)) ∂P := by rw [pow_succ', mul_assoc]
  intro M
  have hmeas_set : NullMeasurableSet {ω | ∀ j < M, fail (Z j ω) (E j ω)} P := by
    have hPast_aem : AEMeasurable (fun ω => prefixState M (Z₀ ω, fun j : Fin M => E j.val ω)) P :=
      (hpref_m M).comp_aemeasurable (hZ₀.prodMk (aemeasurable_pi_iff.mpr fun j => hE j.val))
    have heq : {ω | ∀ j < M, fail (Z j ω) (E j ω)}
        = (fun ω => (prefixState M (Z₀ ω, fun j : Fin M => E j.val ω)).2) ⁻¹' {1} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, hpref_eq M ω]
      split_ifs with h
      · exact ⟨fun _ => rfl, fun _ => h⟩
      · exact ⟨fun hc => absurd hc h, fun h01 => by norm_num at h01⟩
    rw [heq]
    exact (measurable_snd.comp_aemeasurable hPast_aem).nullMeasurable (measurableSet_singleton 1)
  have hpt : Set.indicator {ω | ∀ j < M, fail (Z j ω) (E j ω)} (fun _ => (1 : ℝ≥0∞)) ≤ Φ M := by
    intro ω
    by_cases h : ∀ j < M, fail (Z j ω) (E j ω)
    · rw [Set.indicator_of_mem h]
      simp only [Φ, ite_eq_left h, mul_one]
      exact le_self_add
    · rw [Set.indicator_of_notMem h]; exact zero_le
  calc P {ω | ∀ j < M, fail (Z j ω) (E j ω)}
      = ∫⁻ ω, Set.indicator {ω | ∀ j < M, fail (Z j ω) (E j ω)} (fun _ => (1 : ℝ≥0∞)) ω ∂P := by
        rw [lintegral_indicator₀ hmeas_set, setLIntegral_one]
    _ ≤ ∫⁻ ω, Φ M ω ∂P := lintegral_mono hpt
    _ ≤ γ ^ M * ∫⁻ ω, (1 + V (Z₀ ω)) ∂P := hind_M M

/-! ### 3.3 Predictable Reindexing, Oscillator Conditioning & Four-Queue Foster–Lyapunov Tail -/

/-- If `A` is independent of `B` and `(A, B)` is independent of `C`, then `(A, C)` is
independent of `B`. -/
private theorem indepFun_pair_right_of_indep {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Ω → α} {B : Ω → β} {C : Ω → γ}
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) (hC : AEMeasurable C P)
    (hAB : IndepFun A B P) (hABC : IndepFun (fun ω => (A ω, B ω)) C P) :
    IndepFun (fun ω => (A ω, C ω)) B P := by
  have hC_const : IndepFun C (fun _ : Ω => ()) P := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t _ _
    rcases Set.eq_empty_or_nonempty t with rfl | ⟨u, hu⟩
    · simp
    · have ht : t = Set.univ := Set.eq_univ_of_forall fun x => by cases x; cases u; exact hu
      simp [ht]
  have h1 := indepFun_prod_pair hA hB hC aemeasurable_const
    (hABC.comp measurable_id (measurable_id.prodMk measurable_const)) hAB hC_const
  exact h1.comp measurable_id measurable_fst

/-- Every deterministic sequence `Q : ℕ → ℕ` is trivially `IsPredictable` with respect to
any side information `G` and sequence `X`. -/
theorem isPredictable_const {Ω α γ : Type*} [MeasurableSpace α]
    [MeasurableSpace γ] (G : Ω → γ) (X : Ω → ℕ → α) (q : ℕ) :
    IsPredictable G X (fun _ => q) := by
  intro j
  by_cases h : q = j
  · subst h
    have : {ω : Ω | q = q} = Set.univ := by ext; simp
    rw [this]; exact @MeasurableSet.univ Ω (MeasurableSpace.comap (pastOf G X q) inferInstance)
  · have : {ω : Ω | q = j} = ∅ := by ext; simp [h]
    rw [this]; exact @MeasurableSet.empty Ω (MeasurableSpace.comap (pastOf G X j) inferInstance)

/-- **Joint optional skipping:** if `X : Ω → ℕ → α` is i.i.d. with law `μ` independent of
side information `G : Ω → γ`, and `Q 0 < Q 1 < …` are `IsPredictable G X`, then
`Y ω k := X ω (Q k ω)` is i.i.d. with law `μ` AND independent of `G`. -/
theorem indepFun_hasLaw_eval_predictable {Ω α γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace γ] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure α} [IsProbabilityMeasure μ] {G : Ω → γ} {X : Ω → ℕ → α}
    (hG : AEMeasurable G P) (hX : ∀ j, HasLaw (fun ω => X ω j) μ P)
    (hind : ∀ j, IndepFun (fun ω => X ω j) (pastOf G X j) P)
    {Q : ℕ → Ω → ℕ} (hQ : ∀ k, IsPredictable G X (Q k)) (hmono : ∀ k ω, Q k ω < Q (k + 1) ω) :
    IndepFun G (fun ω k => X ω (Q k ω)) P
      ∧ HasLaw (fun ω k => X ω (Q k ω)) (Measure.infinitePi fun _ : ℕ => μ) P := by
  have hpast : ∀ j, AEMeasurable (pastOf G X j) P := fun j =>
    hG.prodMk (aemeasurable_pi_iff.mpr fun i => (hX i).aemeasurable)
  have hnull : ∀ j S, MeasurableSet[MeasurableSpace.comap (pastOf G X j) inferInstance] S →
      NullMeasurableSet S P := fun j S hS => by
    obtain ⟨T, hT, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hS
    exact (hpast j).nullMeasurable hT
  have hlt : ∀ ω k k', k < k' → Q k ω < Q k' ω := fun ω =>
    strictMono_nat_of_lt_succ fun k => hmono k ω
  -- First prove joint factorization on every prefix cylinder intersected with `G ⁻¹' B`.
  have hpref : ∀ (B : Set γ), MeasurableSet B → ∀ (n : ℕ) (A : ℕ → Set α),
      (∀ k, MeasurableSet (A k)) →
      P (G ⁻¹' B ∩ {ω | ∀ k < n, X ω (Q k ω) ∈ A k})
        = P (G ⁻¹' B) * ∏ k ∈ Finset.range n, μ (A k) := by
    intro B hB n A hA
    induction n with
    | zero => simp
    | succ n ih =>
        set E := G ⁻¹' B ∩ {ω | ∀ k < n, X ω (Q k ω) ∈ A k} with hE
        have hB_past : ∀ j,
            MeasurableSet[MeasurableSpace.comap (pastOf G X j) inferInstance] (G ⁻¹' B) :=
          fun j => MeasurableSpace.measurableSet_comap.mpr
            ⟨B ×ˢ Set.univ, hB.prod MeasurableSet.univ, by ext ω; simp [pastOf]⟩
        have hS : ∀ j, MeasurableSet[MeasurableSpace.comap (pastOf G X j) inferInstance]
            ({ω | Q n ω = j} ∩ E) := by
          intro j
          have heq : {ω | Q n ω = j} ∩ E
              = ({ω | Q n ω = j} ∩ G ⁻¹' B) ∩ ⋂ k ∈ Finset.range n,
                  ⋃ i ∈ Finset.range j, ({ω | Q k ω = i} ∩ {ω | X ω i ∈ A k}) := by
            ext ω
            simp only [hE, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_iInter,
              Set.mem_iUnion, Finset.mem_range]
            constructor
            · rintro ⟨hj, hBg, h⟩
              exact ⟨⟨hj, hBg⟩, fun k hk => ⟨Q k ω, hj ▸ hlt ω k n hk, rfl, h k hk⟩⟩
            · rintro ⟨⟨hj, hBg⟩, h⟩
              refine ⟨hj, hBg, fun k hk => ?_⟩
              obtain ⟨i, -, hi, hx⟩ := h k hk
              rw [hi]; exact hx
          rw [heq]
          refine ((hQ n j).inter (hB_past j)).inter (Finset.measurableSet_biInter _ fun k _ =>
            Finset.measurableSet_biUnion _ fun i hi => ?_)
          have hi' := Finset.mem_range.mp hi
          exact (comap_pastOf_mono G X hi'.le _ (hQ k i)).inter
            (measurableSet_eval_pastOf G X hi' (hA k))
        have hdisj : Pairwise (Function.onFun Disjoint fun j => {ω | Q n ω = j} ∩ E) :=
          fun a b hab => Set.disjoint_left.mpr fun ω ha hb => hab (ha.1.symm.trans hb.1)
        have hsplit : G ⁻¹' B ∩ {ω | ∀ k < n + 1, X ω (Q k ω) ∈ A k}
            = ⋃ j, ({ω | Q n ω = j} ∩ E) ∩ (fun ω => X ω j) ⁻¹' A n := by
          ext ω
          simp only [hE, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
          constructor
          · rintro ⟨hBg, h⟩
            exact ⟨Q n ω, ⟨rfl, hBg, fun k hk => h k (Nat.lt_succ_of_lt hk)⟩,
              h n (Nat.lt_succ_self n)⟩
          · rintro ⟨j, ⟨hj, hBg, h⟩, hx⟩
            refine ⟨hBg, fun k hk => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
            · exact h k hk
            · rw [hj]; exact hx
        have hE_eq : E = ⋃ j, {ω | Q n ω = j} ∩ E := by
          ext ω
          simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
          exact ⟨fun h => ⟨Q n ω, rfl, h⟩, fun ⟨_, _, h⟩ => h⟩
        have hterm : ∀ j, P (({ω | Q n ω = j} ∩ E) ∩ (fun ω => X ω j) ⁻¹' A n)
            = P ({ω | Q n ω = j} ∩ E) * μ (A n) := fun j => by
          obtain ⟨T, hT, hTeq⟩ := MeasurableSpace.measurableSet_comap.mp (hS j)
          rw [← hTeq, Set.inter_comm, (hind j).measure_inter_preimage_eq_mul _ _ (hA n) hT,
            ← Measure.map_apply_of_aemeasurable (hX j).aemeasurable (hA n), (hX j).map_eq,
            mul_comm]
        rw [hsplit, measure_iUnion₀ ((hdisj.mono fun a b h =>
            h.mono Set.inter_subset_left Set.inter_subset_left).mono fun _ _ h => h.aedisjoint)
          (fun j => (hnull j _ (hS j)).inter ((hX j).aemeasurable.nullMeasurable (hA n)))]
        simp_rw [hterm]
        rw [ENNReal.tsum_mul_right, ← measure_iUnion₀ (hdisj.mono fun _ _ h => h.aedisjoint)
          (fun j => hnull j _ (hS j)), ← hE_eq, ih, mul_assoc, Finset.prod_range_succ]
  set Y : Ω → ℕ → α := fun ω k => X ω (Q k ω)
  have hY_aem : AEMeasurable Y P := by
    refine aemeasurable_pi_iff.mpr fun k => ?_
    have hQm : AEMeasurable (Q k) P := by
      refine NullMeasurable.aemeasurable fun s _ => ?_
      have heq : Q k ⁻¹' s = ⋃ j ∈ s, {ω | Q k ω = j} := by ext ω; simp
      rw [heq]
      exact NullMeasurableSet.biUnion (Set.to_countable s) fun j _ => hnull j _ (hQ k j)
    have hproj : AEMeasurable (fun ω => (Q k ω, fun j => X ω j)) P :=
      hQm.prodMk (aemeasurable_pi_iff.mpr fun j => (hX j).aemeasurable)
    have heval : Measurable fun p : ℕ × (ℕ → α) => p.2 p.1 :=
      measurable_from_prod_countable_right fun j => measurable_pi_apply j
    exact heval.comp_aemeasurable hproj
  have hprod : P.map (fun ω => (G ω, Y ω))
      = (P.map G).prod (Measure.infinitePi fun _ : ℕ => μ) := by
    have _ : IsProbabilityMeasure (P.map G) :=
      (Measure.isProbabilityMeasure_map_iff hG).mpr inferInstance
    symm
    refine Measure.prod_eq fun B C hB hC => ?_
    rw [Measure.map_apply_of_aemeasurable (hG.prodMk hY_aem) (hB.prod hC),
      Measure.map_apply_of_aemeasurable hG hB]
    have hpre : (fun ω => (G ω, Y ω)) ⁻¹' (B ×ˢ C) = G ⁻¹' B ∩ Y ⁻¹' C := rfl
    rw [hpre]
    by_cases hPB : P (G ⁻¹' B) = 0
    · have hle : P (G ⁻¹' B ∩ Y ⁻¹' C) ≤ P (G ⁻¹' B) := measure_mono Set.inter_subset_left
      rw [hPB, zero_mul]
      exact le_antisymm (hle.trans_eq hPB) zero_le
    · set PB := P (G ⁻¹' B)
      have hPB_top : PB ≠ ⊤ := measure_ne_top P _
      set ν : Measure (ℕ → α) := (PB⁻¹ • P.restrict (G ⁻¹' B)).map Y
      have hY_res : AEMeasurable Y (PB⁻¹ • P.restrict (G ⁻¹' B)) :=
        (hY_aem.mono_measure Measure.restrict_le_self).mono_ac Measure.smul_absolutelyContinuous
      have hν_prob : IsProbabilityMeasure ν := by
        constructor
        rw [Measure.map_apply_of_aemeasurable hY_res MeasurableSet.univ, Set.preimage_univ,
          smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
          ENNReal.inv_mul_cancel hPB hPB_top]
      have hν_eq : ν = Measure.infinitePi fun _ : ℕ => μ := by
        refine Measure.eq_infinitePi _ fun s t ht => ?_
        rw [Measure.map_apply_of_aemeasurable hY_res
            (MeasurableSet.pi s.countable_toSet fun i _ => ht i),
          smul_apply, smul_eq_mul, Measure.restrict_apply₀' (hG.nullMeasurable hB)]
        set n := s.sup id + 1
        let A : ℕ → Set α := fun k => if hk : k ∈ s then t k else Set.univ
        have hAm : ∀ k, MeasurableSet (A k) := fun k => by
          dsimp only [A]; split_ifs with hk
          · exact ht k
          · exact MeasurableSet.univ
        have hset : Y ⁻¹' Set.pi (↑s) t ∩ G ⁻¹' B
            = G ⁻¹' B ∩ {ω | ∀ k < n, X ω (Q k ω) ∈ A k} := by
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi, Finset.mem_coe,
            Set.mem_ofPred_eq, Y, A]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨h2, fun k _ => ?_⟩
            split_ifs with hk
            · exact h1 k hk
            · exact Set.mem_univ _
          · rintro ⟨h2, h1⟩
            refine ⟨fun k hk => ?_, h2⟩
            have hkn : k < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
            have := h1 k hkn
            rwa [dite_eq_left hk] at this
        have hprod_eq : ∏ k ∈ Finset.range n, μ (A k) = ∏ k ∈ s, μ (t k) := by
          have hs_sub : s ⊆ Finset.range n := fun k hk =>
            Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
          rw [← Finset.prod_subset hs_sub fun k _ hks => by simp [A, hks]]
          exact Finset.prod_congr rfl fun k hk => by simp [A, hk]
        rw [hset, hpref B hB n A hAm, hprod_eq, ← mul_assoc,
          ENNReal.inv_mul_cancel hPB hPB_top, one_mul]
      have hC_eval : ν C = (Measure.infinitePi fun _ : ℕ => μ) C := congrArg (· C) hν_eq
      rw [Measure.map_apply_of_aemeasurable hY_res hC, smul_apply, smul_eq_mul,
        Measure.restrict_apply₀' (hG.nullMeasurable hB), Set.inter_comm] at hC_eval
      calc P (G ⁻¹' B ∩ Y ⁻¹' C)
          = PB * (PB⁻¹ * P (G ⁻¹' B ∩ Y ⁻¹' C)) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel hPB hPB_top, one_mul]
        _ = PB * (Measure.infinitePi fun _ : ℕ => μ) C := by rw [hC_eval]
  have hY_law : HasLaw Y (Measure.infinitePi fun _ : ℕ => μ) P := by
    refine ⟨hY_aem, ?_⟩
    have h2 := congrArg (Measure.map Prod.snd) hprod
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (hG.prodMk hY_aem),
      Measure.map_snd_prod] at h2
    have h1 : (P.map G) Set.univ = 1 := by
      rw [Measure.map_apply_of_aemeasurable hG MeasurableSet.univ, Set.preimage_univ, measure_univ]
    simpa [Function.comp_def, h1] using h2
  refine ⟨(indepFun_iff_map_prod_eq_prod_map_map hG hY_aem).mpr ?_, hY_law⟩
  rw [hprod, hY_law.map_eq]

/-- Default dummy value for each `StreamingWorld.Part` (used to build subset-restricted draws). -/
private def defaultPartVal : (p : Part H R) → p.Val
  | .split _ => 0
  | .offset _ => 0
  | .logRate _ => 0
  | .wander _ _ => fun _ => 0
  | .deviceLogRate _ => 0
  | .deviceWander _ _ => fun _ => 0
  | .reportError _ => fun _ => 0
  | .deviceJitter _ => fun _ => 0
  | .jitterCount _ _ => fun _ => 0
  | .jitterLevel _ _ => fun _ => 0
  | .linkPaused _ _ => fun _ => 0
  | .outage _ _ => fun _ => 0
  | .dropped _ _ _ => false
  | .hostPaused _ => fun _ => 0
  | .reportQuant _ => fun _ => 0
  | .reportOutlier _ => fun _ => 0
  | .txJitterCount _ => fun _ => 0
  | .txJitterLevel _ => fun _ => 0
  | .rxJitterCount _ => fun _ => 0
  | .rxJitterLevel _ => fun _ => 0
  | .pktJitter _ _ => fun _ => 0
  | .mediumStorm _ => fun _ => 0
  | .stormLoss _ _ => fun _ => 0
  | .channelStorm => fun _ => 0

/-- Measurable draw built from a subset `S : Set (Part H R)` of parts (filling parts outside
`S` with deterministic defaults). -/
private def drawOfSubsetParts [DecidableEq H] (S : Set (Part H R))
    (v : (p : S) → p.1.Val) : Draw H R := by
  classical
  exact Draw.ofParts fun p => if hp : p ∈ S then v ⟨p, hp⟩ else defaultPartVal p

private theorem measurable_drawOfSubsetParts [DecidableEq H] (S : Set (Part H R)) :
    Measurable (drawOfSubsetParts (H := H) (R := R) S) := by
  classical
  unfold drawOfSubsetParts
  refine measurable_ofParts.comp (measurable_pi_iff.mpr fun p => ?_)
  split_ifs with hp
  · exact measurable_pi_apply (⟨p, hp⟩ : S)
  · exact measurable_const

/-- The oscillator parts of a draw (sufficient to determine all `captureAtM` and `outAtM`). -/
def oscParts (H : Type) (R : ℕ) : Set (Part H R) :=
  {p | (∃ h, p = .offset h) ∨ (∃ h, p = .logRate h) ∨ (∃ h k, p = .wander h k)
    ∨ (∃ x, p = .deviceLogRate x) ∨ (∃ x k, p = .deviceWander x k)}

/-- All parts of a draw EXCEPT the drops and per-message jitter of directed link `(a, b)`. -/
def nonDropPktParts (a b : H) : Set (Part H R) :=
  {p | (∀ q, p ≠ .dropped a b q) ∧ p ≠ .pktJitter a b}

/-- Convenience wrapper for the tuple of all parts of `d` outside `(dropped a b, pktJitter a b)`. -/
def nonDropPktVal (a b : H) (d : Draw H R) : (p : nonDropPktParts (R := R) a b) → p.1.Val :=
  fun p => d.part (GenerativeWorld.refOrientation H) p.1

private theorem drawOfSubsetParts_osc_helpers [DecidableEq H] {m : Told H R} (f : Member m)
    {S : Set (Part H R)} (hS : oscParts H R ⊆ S) (d : Draw H R) :
    let d' := drawOfSubsetParts S fun p => d.part (GenerativeWorld.refOrientation H) p.1
    (∀ h c, d'.timeOfM f h c = d.timeOfM f h c)
      ∧ (∀ x t, d'.deviceReadingM f x t = d.deviceReadingM f x t)
      ∧ (∀ x t, d'.deviceReadingAtM f x t = d.deviceReadingAtM f x t) := by
  set d' := drawOfSubsetParts S fun p => d.part (GenerativeWorld.refOrientation H) p.1
  have hoff : ∀ h, d'.offset h = d.offset h := fun h => by
    have hm : Part.offset (R := R) h ∈ S := hS (Or.inl ⟨h, rfl⟩)
    simp [d', drawOfSubsetParts, Draw.ofParts, hm, Draw.part]
  have hlr : ∀ h, d'.logRate h = d.logRate h := fun h => by
    have hm : Part.logRate (R := R) h ∈ S := hS (Or.inr (Or.inl ⟨h, rfl⟩))
    simp [d', drawOfSubsetParts, Draw.ofParts, hm, Draw.part]
  have hw : ∀ h k, d'.wander h k = d.wander h k := fun h k => by
    have hm : Part.wander (R := R) h k ∈ S := hS (Or.inr (Or.inr (Or.inl ⟨h, k, rfl⟩)))
    simp [d', drawOfSubsetParts, Draw.ofParts, hm, Draw.part]
  have hdlr : ∀ x, d'.deviceLogRate x = d.deviceLogRate x := fun x => by
    have hm : Part.deviceLogRate (H := H) x ∈ S := hS (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, rfl⟩))))
    simp [d', drawOfSubsetParts, Draw.ofParts, hm, Draw.part]
  have hdw : ∀ x k, d'.deviceWander x k = d.deviceWander x k := fun x k => by
    have hm : Part.deviceWander (H := H) x k ∈ S :=
      hS (Or.inr (Or.inr (Or.inr (Or.inr ⟨x, k, rfl⟩))))
    simp [d', drawOfSubsetParts, Draw.ofParts, hm, Draw.part]
  have hca : ∀ h t, d'.clockAdvanceM f h t = d.clockAdvanceM f h t := fun h t => by
    unfold Draw.clockAdvanceM Draw.logRateAtM; simp only [hlr, hw]
  have hdr : ∀ x t, d'.deviceReadingM f x t = d.deviceReadingM f x t := fun x t => by
    unfold Draw.deviceReadingM Draw.deviceLogRateAtM; simp only [hdlr, hdw]
  refine ⟨fun h c => ?_, hdr, fun x t => ?_⟩
  · unfold Draw.timeOfM
    rw [hoff h, show d'.clockAdvanceM f h = d.clockAdvanceM f h from funext (hca h)]
  · unfold Draw.deviceReadingAtM
    simp only [hdr]

private theorem drawOfSubsetParts_captureAtM [DecidableEq H] {m : Told H R} (f : Member m)
    {S : Set (Part H R)} (hS : oscParts H R ⊆ S) (d : Draw H R) (n : ℕ) :
    (drawOfSubsetParts S fun p => d.part (GenerativeWorld.refOrientation H) p.1).captureAtM f n
      = d.captureAtM f n := by
  have h := drawOfSubsetParts_osc_helpers f hS d
  unfold Draw.captureAtM
  rw [show (drawOfSubsetParts S fun p =>
    d.part (GenerativeWorld.refOrientation H) p.1).deviceReadingM f none
      = d.deviceReadingM f none from funext (h.2.1 none), h.1, h.2.2]

private theorem drawOfSubsetParts_outAtM [DecidableEq H] {m : Told H R} (f : Member m)
    {S : Set (Part H R)} (hS : oscParts H R ⊆ S) (d : Draw H R)
    (r : Fin R) (k : ℕ) :
    (drawOfSubsetParts S fun p => d.part (GenerativeWorld.refOrientation H) p.1).outAtM f r k
      = d.outAtM f r k := by
  have h := drawOfSubsetParts_osc_helpers f hS d
  unfold Draw.outAtM
  rw [show (drawOfSubsetParts S fun p =>
    d.part (GenerativeWorld.refOrientation H) p.1).deviceReadingM f
      (some (m.device r)) = d.deviceReadingM f (some (m.device r)) from
        funext (h.2.1 (some (m.device r))), h.1, h.2.2]

/-- **Zero-arrival lower bound for compound-Poisson `pauseLaw`:**
`ENNReal.ofReal (Real.exp (-(count : ℝ))) ≤ pauseLaw count F {0}`. -/
private theorem pauseLaw_singleton_zero_ge (count : ℝ≥0) (F : Measure ℝ) :
    ENNReal.ofReal (Real.exp (-(count : ℝ))) ≤ GenerativeWorld.pauseLaw count F {0} := by
  have h1 := Measure.le_sum
    (fun n : ℕ => poissonMeasure count {n} • GenerativeWorld.sumLaw F n) 0 {0}
  have h2 : (poissonMeasure count {0} • GenerativeWorld.sumLaw F 0) {0}
      = ENNReal.ofReal (Real.exp (-(count : ℝ))) := by
    rw [smul_apply, smul_eq_mul, poissonMeasure_singleton]
    simp [GenerativeWorld.sumLaw]
  exact h2 ▸ h1

private theorem lintegral_finset_sum_aemeas {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {P : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ≥0∞} (hf : ∀ i ∈ s, AEMeasurable (f i) P) :
    ∫⁻ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫⁻ ω, f i ω ∂P := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [lintegral_add_left' (hf a (Finset.mem_insert_self a s)),
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- **Capture-FIFO geometric exponential moment:** for an i.i.d. sequence `D_dev : Ω → ℕ → ℝ`
with `SubExpLaw μ θd Md` (`0 < δ_lo`), the discounted FIFO maximum over any finite block
range `[b₁, b₂]` (`b₁ ≤ b₂`) satisfies
`∫⁻ ω, ofReal (exp (θd * max_{b' ∈ [b₁, b₂]} (D_dev ω b' - (b₂ - b') * δ_lo))) ∂P ≤ ofReal (Md / (1
- exp (-θd * δ_lo)))`. -/
private theorem lintegral_exp_fifoExcess_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} {θd Md δ_lo : ℝ}
    (hμ : SubExpLaw μ θd Md) (hδ : 0 < δ_lo)
    {D_dev : Ω → ℕ → ℝ} (hD : HasLaw D_dev (Measure.infinitePi fun _ : ℕ => μ) P)
    (hnn : ∀ ω b, 0 ≤ D_dev ω b) {b₁ b₂ : ℕ} (hle : b₁ ≤ b₂) :
    let J : Ω → ℝ := fun ω =>
      (Finset.Icc b₁ b₂).fold max 0 fun b' => D_dev ω b' - ((b₂ - b' : ℕ) : ℝ) * δ_lo
    ∫⁻ ω, ENNReal.ofReal (Real.exp (θd * J ω)) ∂P
      ≤ ENNReal.ofReal (Md / (1 - Real.exp (-θd * δ_lo))) := by
  dsimp only
  set J : Ω → ℝ := fun ω =>
    (Finset.Icc b₁ b₂).fold max 0 fun b' => D_dev ω b' - ((b₂ - b' : ℕ) : ℝ) * δ_lo
  set r : ℝ := Real.exp (-θd * δ_lo)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [hμ.θ_pos, hδ])
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt1
  have hMd_nn : 0 ≤ Md := by
    have h0 : (0 : ℝ) ≤ ∫ x, Real.exp (θd * x) ∂μ :=
      integral_nonneg fun _ => (Real.exp_pos _).le
    exact h0.trans hμ.mgf_le
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (θd * J ω))
      ≤ ∑ b' ∈ Finset.Icc b₁ b₂,
          ENNReal.ofReal (r ^ (b₂ - b') * Real.exp (θd * D_dev ω b')) := fun ω => by
    have hfold_le : ∀ (s : Finset ℕ) (g : ℕ → ℝ),
        Real.exp (θd * s.fold max 0 g) ≤ max 1 (∑ b' ∈ s, Real.exp (θd * g b')) := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.fold_insert ha, Finset.sum_insert ha, mul_max_of_nonneg _ _ hμ.θ_pos.le,
            Real.exp_monotone.map_max]
          refine max_le ?_ (ih.trans (max_le_max_left 1 (le_add_of_nonneg_left (Real.exp_pos
            _).le)))
          exact (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)).trans
            (le_max_right 1 _)
    have hterm : ∀ b' ∈ Finset.Icc b₁ b₂,
        Real.exp (θd * (D_dev ω b' - ((b₂ - b' : ℕ) : ℝ) * δ_lo))
          = r ^ (b₂ - b') * Real.exp (θd * D_dev ω b') := fun b' _ => by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1; ring
    have hsum_ge1 : 1 ≤ ∑ b' ∈ Finset.Icc b₁ b₂, r ^ (b₂ - b') * Real.exp (θd * D_dev ω b') := by
      have hb2 : b₂ ∈ Finset.Icc b₁ b₂ := Finset.mem_Icc.mpr ⟨hle, le_rfl⟩
      have hsingle : (1 : ℝ) ≤ r ^ (b₂ - b₂) * Real.exp (θd * D_dev ω b₂) := by
        rw [Nat.sub_self, pow_zero, one_mul]
        exact Real.one_le_exp (mul_nonneg hμ.θ_pos.le (hnn ω b₂))
      exact hsingle.trans (Finset.single_le_sum
        (f := fun b' => r ^ (b₂ - b') * Real.exp (θd * D_dev ω b'))
        (fun b' _ => mul_nonneg (pow_nonneg hr_pos.le _) (Real.exp_pos _).le) hb2)
    have hle_sum : Real.exp (θd * J ω)
        ≤ ∑ b' ∈ Finset.Icc b₁ b₂, r ^ (b₂ - b') * Real.exp (θd * D_dev ω b') := by
      have h1 := hfold_le (Finset.Icc b₁ b₂) (fun b' => D_dev ω b' - ((b₂ - b' : ℕ) : ℝ) * δ_lo)
      rw [Finset.sum_congr rfl hterm, max_eq_right hsum_ge1] at h1
      exact h1
    calc ENNReal.ofReal (Real.exp (θd * J ω))
        ≤ ENNReal.ofReal (∑ b' ∈ Finset.Icc b₁ b₂, r ^ (b₂ - b') * Real.exp (θd * D_dev ω b')) :=
          ENNReal.ofReal_le_ofReal hle_sum
      _ = ∑ b' ∈ Finset.Icc b₁ b₂,
            ENNReal.ofReal (r ^ (b₂ - b') * Real.exp (θd * D_dev ω b')) :=
          ENNReal.ofReal_sum_of_nonneg fun _ _ =>
            mul_nonneg (pow_nonneg hr_pos.le _) (Real.exp_pos _).le
  have _ : IsProbabilityMeasure μ := hμ.prob
  have hterm_int : ∀ b' : ℕ,
      ∫⁻ ω, ENNReal.ofReal (r ^ (b₂ - b') * Real.exp (θd * D_dev ω b')) ∂P
        ≤ ENNReal.ofReal (r ^ (b₂ - b') * Md) := fun b' => by
    have hlaw : HasLaw (fun ω => D_dev ω b') μ P :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) b').hasLaw.fun_comp hD
    have hexp_m : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (θd * x)) := by fun_prop
    have hr_nn : 0 ≤ r ^ (b₂ - b') := pow_nonneg hr_pos.le _
    calc ∫⁻ ω, ENNReal.ofReal (r ^ (b₂ - b') * Real.exp (θd * D_dev ω b')) ∂P
        = ∫⁻ ω, ENNReal.ofReal (r ^ (b₂ - b')) * ENNReal.ofReal (Real.exp (θd * D_dev ω b')) ∂P :=
          by
          refine lintegral_congr fun ω => ENNReal.ofReal_mul hr_nn
      _ = ENNReal.ofReal (r ^ (b₂ - b')) * ∫⁻ ω, ENNReal.ofReal (Real.exp (θd * D_dev ω b')) ∂P :=
          lintegral_const_mul'' _ (hexp_m.comp_aemeasurable hlaw.aemeasurable)
      _ = ENNReal.ofReal (r ^ (b₂ - b')) * ∫⁻ x, ENNReal.ofReal (Real.exp (θd * x)) ∂μ := by
          rw [hlaw.lintegral_comp hexp_m.aemeasurable]
      _ ≤ ENNReal.ofReal (r ^ (b₂ - b')) * ENNReal.ofReal Md :=
          mul_le_mul' le_rfl hμ.lintegral_exp_le
      _ = ENNReal.ofReal (r ^ (b₂ - b') * Md) := (ENNReal.ofReal_mul hr_nn).symm
  have hgeom : ∑ b' ∈ Finset.Icc b₁ b₂, r ^ (b₂ - b') ≤ 1 / (1 - r) := by
    have hsub : ∑ b' ∈ Finset.Icc b₁ b₂, r ^ (b₂ - b')
        ≤ ∑ k ∈ Finset.range (b₂ - b₁ + 1), r ^ k := by
      have hinj : ∀ b' ∈ Finset.Icc b₁ b₂, b₂ - b' ∈ Finset.range (b₂ - b₁ + 1) := fun b' hb' => by
        rw [Finset.mem_Icc] at hb'; rw [Finset.mem_range]; omega
      have hmap : ∑ b' ∈ Finset.Icc b₁ b₂, r ^ (b₂ - b')
          = ∑ k ∈ (Finset.Icc b₁ b₂).image (fun b' => b₂ - b'), r ^ k := by
        symm
        refine Finset.sum_image fun x hx y hy hxy => ?_
        rw [Finset.mem_coe, Finset.mem_Icc] at hx hy; omega
      rw [hmap]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hinj)
        fun _ _ _ => pow_nonneg hr_pos.le _
    have hgeo : ∑ k ∈ Finset.range (b₂ - b₁ + 1), r ^ k ≤ 1 / (1 - r) := by
      rw [geom_sum_eq hr_lt1.ne]
      have hnum : r ^ (b₂ - b₁ + 1) - 1 = -(1 - r ^ (b₂ - b₁ + 1)) := by ring
      have hden : r - 1 = -(1 - r) := by ring
      rw [hnum, hden, neg_div_neg_eq]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le (b₂ - b₁ + 1)]) h1r_pos.le
    exact hsub.trans hgeo
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (θd * J ω)) ∂P
      ≤ ∫⁻ ω, ∑ b' ∈ Finset.Icc b₁ b₂,
          ENNReal.ofReal (r ^ (b₂ - b') * Real.exp (θd * D_dev ω b')) ∂P :=
        lintegral_mono hpt
    _ = ∑ b' ∈ Finset.Icc b₁ b₂,
          ∫⁻ ω, ENNReal.ofReal (r ^ (b₂ - b') * Real.exp (θd * D_dev ω b')) ∂P :=
        lintegral_finset_sum_aemeas _ fun b' _ => by
          have hg : Measurable fun x : ℝ => ENNReal.ofReal (r ^ (b₂ - b') * Real.exp (θd * x)) := by
            fun_prop
          exact hg.comp_aemeasurable ((measurable_pi_apply b').comp_aemeasurable hD.aemeasurable)
    _ ≤ ∑ b' ∈ Finset.Icc b₁ b₂, ENNReal.ofReal (r ^ (b₂ - b') * Md) :=
        Finset.sum_le_sum fun b' _ => hterm_int b'
    _ = ENNReal.ofReal (∑ b' ∈ Finset.Icc b₁ b₂, r ^ (b₂ - b') * Md) :=
        (ENNReal.ofReal_sum_of_nonneg fun _ _ => mul_nonneg (pow_nonneg hr_pos.le _) hMd_nn).symm
    _ ≤ ENNReal.ofReal (Md / (1 - r)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Finset.sum_mul, div_eq_mul_inv, mul_comm Md]
        have h1 : (∑ b' ∈ Finset.Icc b₁ b₂, r ^ (b₂ - b')) * Md ≤ (1 / (1 - r)) * Md :=
          mul_le_mul_of_nonneg_right hgeom hMd_nn
        simpa [one_div] using h1

/-- Regular capture-block spacing condition on an oscillator capture-end sequence `capEnd`. -/
private def GoodCap (m : Told H R) (capEnd : ℕ → ℝ) : Prop :=
  ∀ b₁ b₂, b₁ ≤ b₂ →
    ((b₂ - b₁ : ℕ) : ℝ) * capBlockSpanLo m ≤ capEnd b₂ - capEnd b₁
    ∧ capEnd b₂ - capEnd b₁ ≤ ((b₂ - b₁ : ℕ) : ℝ) * capBlockSpanHi m

private theorem measurableSet_goodCap (m : Told H R) :
    MeasurableSet {capEnd : ℕ → ℝ | GoodCap m capEnd} := by
  have heq : {capEnd : ℕ → ℝ | GoodCap m capEnd}
      = ⋂ b₁ : ℕ, ⋂ b₂ : ℕ, if b₁ ≤ b₂ then
          {c : ℕ → ℝ | ((b₂ - b₁ : ℕ) : ℝ) * capBlockSpanLo m ≤ c b₂ - c b₁}
            ∩ {c : ℕ → ℝ | c b₂ - c b₁ ≤ ((b₂ - b₁ : ℕ) : ℝ) * capBlockSpanHi m}
        else Set.univ := by
    ext c; simp only [GoodCap, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro h b₁ b₂; split_ifs with hle; exact h b₁ b₂ hle; trivial
    · intro h b₁ b₂ hle; have := h b₁ b₂; rwa [ite_eq_left hle] at this
  rw [heq]
  refine MeasurableSet.iInter fun b₁ => MeasurableSet.iInter fun b₂ => ?_
  split_ifs
  · exact (measurableSet_le measurable_const ((measurable_pi_apply b₂).sub (measurable_pi_apply
      b₁))).inter
      (measurableSet_le ((measurable_pi_apply b₂).sub (measurable_pi_apply b₁)) measurable_const)
  · exact MeasurableSet.univ

/-- First capture block `≥ b₀` whose capture end reaches `capEnd b₀ + j * W_step + W_drain`. -/
private def epBlock (W_drain W_step : ℝ) (b₀ : ℕ) (capEnd : ℕ → ℝ) (j : ℕ) : ℕ := by
  classical
  let target : ℝ := capEnd b₀ + (j : ℝ) * W_step + W_drain
  exact if h : ∃ b : ℕ, b₀ ≤ b ∧ target ≤ capEnd b then Nat.find h else b₀

private def epPrevBlock (W_drain W_step : ℝ) (b₀ : ℕ) (capEnd : ℕ → ℝ) : ℕ → ℕ
  | 0 => b₀
  | j + 1 => epBlock W_drain W_step b₀ capEnd j

private theorem measurable_epBlock (W_drain W_step : ℝ) (j : ℕ) :
    Measurable fun p : ℕ × (ℕ → ℝ) => epBlock W_drain W_step p.1 p.2 j := by
  refine measurable_from_prod_countable_right fun b₀ => ?_
  refine measurable_to_countable' fun n => ?_
  let target : (ℕ → ℝ) → ℝ := fun c => c b₀ + (j : ℝ) * W_step + W_drain
  have ht : Measurable target :=
    ((measurable_pi_apply b₀).add measurable_const).add measurable_const
  have hex_m : MeasurableSet {c : ℕ → ℝ | ∃ b : ℕ, b₀ ≤ b ∧ target c ≤ c b} := by
    have heq : {c : ℕ → ℝ | ∃ b : ℕ, b₀ ≤ b ∧ target c ≤ c b}
        = ⋃ b : ℕ, if b₀ ≤ b then {c : ℕ → ℝ | target c ≤ c b} else ∅ := by
      ext c; simp
    rw [heq]
    refine MeasurableSet.iUnion fun b => ?_
    split_ifs
    · exact measurableSet_le ht (measurable_pi_apply b)
    · exact MeasurableSet.empty
  have hpre : (fun c => epBlock W_drain W_step b₀ c j) ⁻¹' {n}
      = ({c | ∃ b : ℕ, b₀ ≤ b ∧ target c ≤ c b}
          ∩ {c | b₀ ≤ n ∧ target c ≤ c n}
          ∩ ⋂ k ∈ Finset.range n, {c | ¬ (b₀ ≤ k ∧ target c ≤ c k)})
        ∪ ({c | ∃ b : ℕ, b₀ ≤ b ∧ target c ≤ c b}ᶜ ∩ {c | b₀ = n}) := by
    ext c
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_compl_iff, Set.mem_iInter, Finset.mem_range, Set.mem_ofPred_eq, epBlock, target]
    by_cases hex : ∃ b : ℕ, b₀ ≤ b ∧ c b₀ + (j : ℝ) * W_step + W_drain ≤ c b
    · rw [dite_eq_left hex]
      simp only [hex, not_true_eq_false, false_and, or_false, true_and]
      rw [Nat.find_eq_iff]
    · rw [dite_eq_right hex]
      simp [hex]
  rw [hpre]
  refine ((hex_m.inter ?_).inter (Finset.measurableSet_biInter _ fun k _ => ?_)).union
    (hex_m.compl.inter ?_)
  · by_cases h : b₀ ≤ n
    · have : {c : ℕ → ℝ | b₀ ≤ n ∧ target c ≤ c n} = {c : ℕ → ℝ | target c ≤ c n} := by
        ext c; simp [h]
      rw [this]; exact measurableSet_le ht (measurable_pi_apply n)
    · have : {c : ℕ → ℝ | b₀ ≤ n ∧ target c ≤ c n} = ∅ := by ext c; simp [h]
      rw [this]; exact MeasurableSet.empty
  · by_cases h : b₀ ≤ k
    · have : {c : ℕ → ℝ | ¬ (b₀ ≤ k ∧ target c ≤ c k)} = {c : ℕ → ℝ | target c ≤ c k}ᶜ := by
        ext c; simp [h]
      rw [this]; exact (measurableSet_le ht (measurable_pi_apply k)).compl
    · have : {c : ℕ → ℝ | ¬ (b₀ ≤ k ∧ target c ≤ c k)} = Set.univ := by ext c; simp [h]
      rw [this]; exact MeasurableSet.univ
  · by_cases h : b₀ = n
    · have : {c : ℕ → ℝ | b₀ = n} = Set.univ := by ext c; simp [h]
      rw [this]; exact MeasurableSet.univ
    · have : {c : ℕ → ℝ | b₀ = n} = ∅ := by ext c; simp [h]
      rw [this]; exact MeasurableSet.empty

private theorem epBlock_spec {m : Told H R} {capEnd : ℕ → ℝ} (hgood : GoodCap m capEnd)
    {W_drain B_dev : ℝ} (hWd : 1 ≤ W_drain) (hBd : 0 ≤ B_dev) (b₀ j : ℕ) :
    let W_step := W_drain + capBlockSpanHi m + B_dev
    let b := epBlock W_drain W_step b₀ capEnd j
    let b_prev := epPrevBlock W_drain W_step b₀ capEnd j
    b_prev < b
      ∧ capEnd b₀ + (j : ℝ) * W_step + W_drain ≤ capEnd b
      ∧ capEnd b < capEnd b₀ + ((j + 1 : ℕ) : ℝ) * W_step - B_dev
      ∧ W_drain ≤ capEnd b - capEnd b_prev := by
  dsimp only
  set W_step := W_drain + capBlockSpanHi m + B_dev
  have hWs_pos : 0 < W_step := by linarith [capBlockSpanHi_pos m]
  have hlo_pos : 0 < capBlockSpanLo m := capBlockSpanLo_pos m
  have hex : ∀ i : ℕ, ∃ b : ℕ, b₀ ≤ b ∧ capEnd b₀ + (i : ℝ) * W_step + W_drain ≤ capEnd b := by
    intro i
    set d : ℕ := ⌈((i : ℝ) * W_step + W_drain) / capBlockSpanLo m⌉₊
    refine ⟨b₀ + d, Nat.le_add_right _ _, ?_⟩
    have h1 := (hgood b₀ (b₀ + d) (Nat.le_add_right _ _)).1
    rw [Nat.add_sub_cancel_left] at h1
    have h2 : ((i : ℝ) * W_step + W_drain) / capBlockSpanLo m ≤ (d : ℝ) := Nat.le_ceil _
    have h3 : (i : ℝ) * W_step + W_drain ≤ (d : ℝ) * capBlockSpanLo m :=
      (div_le_iff₀ hlo_pos).mp h2
    linarith
  have hbounds : ∀ i : ℕ,
      b₀ < epBlock W_drain W_step b₀ capEnd i
      ∧ capEnd b₀ + (i : ℝ) * W_step + W_drain ≤ capEnd (epBlock W_drain W_step b₀ capEnd i)
      ∧ capEnd (epBlock W_drain W_step b₀ capEnd i)
          < capEnd b₀ + ((i + 1 : ℕ) : ℝ) * W_step - B_dev := by
    intro i
    have hspec := Nat.find_spec (hex i)
    have hdef : epBlock W_drain W_step b₀ capEnd i = Nat.find (hex i) := by
      unfold epBlock; exact dite_eq_left (hex i)
    rw [hdef]
    have hgt : b₀ < Nat.find (hex i) := by
      rcases eq_or_lt_of_le hspec.1 with heq | hlt
      · exfalso
        have hle := hspec.2
        rw [← heq] at hle
        have : 0 ≤ (i : ℝ) * W_step := mul_nonneg (Nat.cast_nonneg i) hWs_pos.le
        linarith
      · exact hlt
    have hprev_lt : capEnd (Nat.find (hex i) - 1) < capEnd b₀ + (i : ℝ) * W_step + W_drain := by
      have hmin := Nat.find_min (hex i) (show Nat.find (hex i) - 1 < Nat.find (hex i) by omega)
      push Not at hmin
      exact hmin (by omega)
    have hstep := (hgood (Nat.find (hex i) - 1) (Nat.find (hex i)) (by omega)).2
    have hsub1 : Nat.find (hex i) - (Nat.find (hex i) - 1) = 1 := by omega
    rw [hsub1, Nat.cast_one, one_mul] at hstep
    refine ⟨hgt, hspec.2, ?_⟩
    push_cast
    linarith
  have hb := hbounds j
  cases j with
  | zero =>
      simp only [epPrevBlock, Nat.cast_zero, zero_mul, add_zero] at hb ⊢
      exact ⟨hb.1, hb.2.1, hb.2.2, by linarith [hb.2.1]⟩
  | succ k =>
      have hk := hbounds k
      simp only [epPrevBlock]
      have hlt_cap : capEnd (epBlock W_drain W_step b₀ capEnd k)
          < capEnd (epBlock W_drain W_step b₀ capEnd (k + 1)) := by
        linarith [hk.2.2, hb.2.1]
      have hlt_idx : epBlock W_drain W_step b₀ capEnd k
          < epBlock W_drain W_step b₀ capEnd (k + 1) := by
        by_contra hge
        have h1 := (hgood _ _ (not_lt.mp hge)).1
        have hnn : 0 ≤ ((epBlock W_drain W_step b₀ capEnd k
            - epBlock W_drain W_step b₀ capEnd (k + 1) : ℕ) : ℝ) * capBlockSpanLo m :=
          mul_nonneg (Nat.cast_nonneg _) hlo_pos.le
        linarith
      exact ⟨hlt_idx, hb.2.1, hb.2.2, by linarith [hk.2.2, hb.2.1]⟩

/-- Almost-sure comparison `backlogH (X ω) W t ≤ backlogM (X ω) t` for any sub-exponential
episode process with `rate * (M - 1) ≤ θ`. -/
private theorem ae_backlogH_le_backlogM {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {rate θ M : ℝ} {μ : Measure ℝ} {X : Ω → ℝ → ℝ}
    (hX : EpisodeProcess rate μ X P) (hμ : SubExpLaw μ θ M) (hstab : rate * (M - 1) ≤ θ)
    {W : ℝ} (hW : 0 ≤ W) (t : ℝ) :
    ∀ᵐ ω ∂P, backlogH (X ω) W t ≤ backlogM (X ω) t := by
  obtain ⟨M', hμ', hst'⟩ := subExpLaw_half_strict hμ hX.rate_nonneg hstab
  filter_upwards [ae_tame_of_subExp hX hμ' hst'] with ω htame
  rw [backlogM_eq_backlog (hX.monotone ω) (hX.rightContinuous ω) t]
  exact backlogH_le_backlog hW t (bddAbove_of_tame (hX.monotone ω) htame t)

/-- Measurability helper for finite max folds `s.fold max 0 (fun i => g i v)`. -/
private theorem measurable_finset_fold_max_zero {ι γ : Type*} [DecidableEq ι] [MeasurableSpace γ]
    (s : Finset ι) {g : ι → γ → ℝ} (hg : ∀ i ∈ s, Measurable (g i)) :
    Measurable fun v : γ => s.fold max 0 (fun i => g i v) := by
  induction s using Finset.induction_on with
  | empty => exact measurable_const
  | insert a s ha ih =>
      have : (fun v : γ => (insert a s).fold max 0 (fun i => g i v))
          = fun v => max (g a v) (s.fold max 0 (fun i => g i v)) :=
        funext fun v => Finset.fold_insert ha
      rw [this]
      exact (hg a (Finset.mem_insert_self a s)).max
        (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private theorem le_finset_fold_max_zero {ι : Type*} [DecidableEq ι] (s : Finset ι) (g : ι → ℝ)
    {x : ι} (hx : x ∈ s) : g x ≤ s.fold max 0 g := by
  induction s using Finset.induction_on with
  | empty => exact absurd hx (Finset.notMem_empty _)
  | insert a s ha ih =>
      rw [Finset.fold_insert ha]
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact le_max_left _ _
      · exact (ih hxs).trans (le_max_right _ _)

private theorem finset_attach_fold_max_eq {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → ℝ) (g : {x // x ∈ s} → ℝ) (hfg : ∀ x (hx : x ∈ s), g ⟨x, hx⟩ = f x) :
    s.attach.fold max 0 g = s.fold max 0 f := by
  have h1 : s.attach.fold max 0 g = s.attach.fold max 0 (f ∘ Subtype.val) :=
    Finset.fold_congr fun x _ => hfg x.1 x.2
  have h2 : (s.attach.image Subtype.val).fold max 0 f = s.attach.fold max 0 (f ∘ Subtype.val) :=
    Finset.fold_image fun _ _ _ _ h => Subtype.ext h
  rw [Finset.attach_image_val] at h2
  exact h1.trans h2.symm

private theorem fifoMax_le_of_forall (f : ℕ → ℝ) (b : ℕ) (c : ℝ)
    (h : ∀ b' ≤ b, f b' ≤ c) : fifoMax f b ≤ c := by
  unfold fifoMax
  exact Finset.sup'_le _ _ fun b' hb' => h b' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb'))

/-- Helper 1 for Foster–Lyapunov: episode-by-episode independence of the capture-FIFO
innovations `(C₀_dom, J 0, …, J (k - 1)) ⟂ᵢ J k`. -/
private theorem fixedCap_dev_past_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {D_dev : Ω → ℕ → ℝ} (hD : HasLaw D_dev (Measure.infinitePi fun _ : ℕ => μ) P)
    {δ_lo : ℝ} {b₀ : ℕ} {bIdx bPrev : ℕ → ℕ}
    (hbPrev0 : bPrev 0 = b₀) (hbPrevS : ∀ j, bPrev (j + 1) = bIdx j)
    (hstep_lt : ∀ j, bPrev j < bIdx j) (k : ℕ) :
    let C₀ : Ω → ℝ := fun ω =>
      (Finset.Icc 0 b₀).fold max 0 fun b' => D_dev ω b' - ((b₀ - b' : ℕ) : ℝ) * δ_lo
    let J : ℕ → Ω → ℝ := fun j ω =>
      (Finset.Icc (bPrev j + 1) (bIdx j)).fold max 0 fun b' =>
        D_dev ω b' - ((bIdx j - b' : ℕ) : ℝ) * δ_lo
    IndepFun (fun ω => (C₀ ω, fun j : Fin k => J j.val ω)) (J k) P := by
  dsimp only
  have hiind : iIndepFun (fun (b' : ℕ) ω => D_dev ω b') P :=
    iIndepFun_of_hasLaw_infinitePi hD
  have hstrict : StrictMono bIdx := strictMono_nat_of_lt_succ fun j => by
    rw [← hbPrevS j]; exact hstep_lt (j + 1)
  have hgt : ∀ j, b₀ < bIdx j := fun j => by
    induction j with
    | zero => rw [← hbPrev0]; exact hstep_lt 0
    | succ m ih => exact lt_trans ih (by rw [← hbPrevS m]; exact hstep_lt (m + 1))
  set S_past : Finset ℕ := Finset.Icc 0 (bPrev k)
  set S_cur : Finset ℕ := Finset.Icc (bPrev k + 1) (bIdx k)
  have hdisj : Disjoint S_past S_cur := Finset.disjoint_left.mpr fun x hx1 hx2 => by
    rw [Finset.mem_Icc] at hx1 hx2; omega
  have hraw := hiind.indepFun_finset₀ S_past S_cur hdisj fun b' =>
    (measurable_pi_apply b').comp_aemeasurable hD.aemeasurable
  have hb0_le : b₀ ≤ bPrev k := by
    cases k with
    | zero => rw [hbPrev0]
    | succ m => rw [hbPrevS m]; exact (hgt m).le
  have hsub_j : ∀ j : Fin k, Finset.Icc (bPrev j.val + 1) (bIdx j.val) ⊆ S_past := by
    intro j x hx
    rw [Finset.mem_Icc] at hx ⊢
    rcases k with _ | m
    · exact absurd j.isLt (Nat.not_lt_zero _)
    · rw [hbPrevS m]
      have hle : bIdx j.val ≤ bIdx m := hstrict.monotone (by omega)
      omega
  let φ : (S_past → ℝ) → ℝ × (Fin k → ℝ) := fun v =>
    ((Finset.Icc 0 b₀).attach.fold max 0 fun b' =>
        v ⟨b'.1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_Icc.mp b'.2).2.trans hb0_le⟩⟩
          - ((b₀ - b'.1 : ℕ) : ℝ) * δ_lo,
     fun j : Fin k =>
        (Finset.Icc (bPrev j.val + 1) (bIdx j.val)).attach.fold max 0 fun b' =>
          v ⟨b'.1, hsub_j j b'.2⟩ - ((bIdx j.val - b'.1 : ℕ) : ℝ) * δ_lo)
  let ψ : (S_cur → ℝ) → ℝ := fun v =>
    S_cur.attach.fold max 0 fun b' => v b' - ((bIdx k - b'.1 : ℕ) : ℝ) * δ_lo
  have hφ : Measurable φ :=
    (measurable_finset_fold_max_zero _ fun _ _ =>
      (measurable_pi_apply _).sub measurable_const).prodMk
      (measurable_pi_iff.mpr fun _ =>
        measurable_finset_fold_max_zero _ fun _ _ => (measurable_pi_apply _).sub measurable_const)
  have hψ : Measurable ψ :=
    measurable_finset_fold_max_zero _ fun _ _ => (measurable_pi_apply _).sub measurable_const
  refine (hraw.comp hφ hψ).congr (Eventually.of_forall fun ω => ?_)
    (Eventually.of_forall fun ω => ?_)
  · refine Prod.ext ?_ (funext fun j => ?_)
    · dsimp only [Function.comp_apply, φ]
      exact finset_attach_fold_max_eq _ _ _ fun _ _ => rfl
    · dsimp only [Function.comp_apply, φ]
      exact finset_attach_fold_max_eq _ _ _ fun _ _ => rfl
  · dsimp only [Function.comp_apply, ψ]
    exact finset_attach_fold_max_eq _ _ _ fun _ _ => rfl

/-- Helper 2 for Foster–Lyapunov: one-step exponential drift bound for a single episode
queue coordinate at half tilt `θ / 2`. -/
private theorem fixedCap_ep_coord_drift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {rate θ M M' δ W_drain W_step : ℝ} {μ : Measure ℝ} {X : Ω → ℝ → ℝ}
    (hX : EpisodeProcess rate μ X P) (hμ : SubExpLaw μ θ M) (hst : rate * (M - 1) ≤ θ)
    (hμ' : SubExpLaw μ (θ / 2) M') (hδ_pos : 0 < δ) (hδi : δ ≤ θ / 2 - rate * (M' - 1))
    (hWd_ep : Real.exp (-δ * W_drain) ≤ 1 / 4) (hWs_ge : W_drain ≤ W_step) (hWs_pos : 0 < W_step)
    (t_prev zi : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp ((θ / 2) *
        max (zi + (X ω (t_prev + W_step) - X ω t_prev) - W_step)
          (backlogH (X ω) W_step (t_prev + W_step)))) ∂P
      ≤ ENNReal.ofReal (1 / 4) * ENNReal.ofReal (Real.exp ((θ / 2) * zi)) + 2 := by
  have _ := hX.prob
  have hθ2 : 0 < θ / 2 := half_pos hμ.θ_pos
  set t_cur : ℝ := t_prev + W_step
  set Δ : Ω → ℝ := fun ω => X ω t_cur - X ω t_prev
  have hΔ_law : HasLaw Δ (GenerativeWorld.pauseLaw (Real.toNNReal (rate * W_step)) μ) P := by
    have hsub_t : t_cur - t_prev = W_step := by ring
    have h := hX.law t_prev t_cur (by linarith)
    rwa [hsub_t] at h
  have hpt : ∀ᵐ ω ∂P, ENNReal.ofReal (Real.exp ((θ / 2) *
        max (zi + Δ ω - W_step) (backlogH (X ω) W_step t_cur)))
      ≤ ENNReal.ofReal (Real.exp ((θ / 2) * zi - (θ / 2) * W_step))
          * ENNReal.ofReal (Real.exp ((θ / 2) * Δ ω))
        + ENNReal.ofReal (Real.exp ((θ / 2) * backlogM (X ω) t_cur)) := by
    filter_upwards [ae_backlogH_le_backlogM hX hμ hst hWs_pos.le t_cur] with ω hH_le
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_max_of_nonneg _ _ hθ2.le, Real.exp_monotone.map_max]
    refine max_le ?_ ?_
    · have heq : Real.exp ((θ / 2) * (zi + Δ ω - W_step))
          = Real.exp ((θ / 2) * zi - (θ / 2) * W_step) * Real.exp ((θ / 2) * Δ ω) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [heq]; exact le_add_of_nonneg_right (Real.exp_pos _).le
    · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hH_le hθ2.le)).trans
        (le_add_of_nonneg_left (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
  have hexp_m : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp ((θ / 2) * x)) := by fun_prop
  have hΔ_int : ∫⁻ ω, ENNReal.ofReal (Real.exp ((θ / 2) * Δ ω)) ∂P
      ≤ ENNReal.ofReal (Real.exp (rate * W_step * (M' - 1))) := by
    rw [hΔ_law.lintegral_comp hexp_m.aemeasurable]
    have hpl := pauseLaw_lintegral_exp_le (Real.toNNReal (rate * W_step)) hμ'
    have hnn : 0 ≤ rate * W_step := mul_nonneg hX.rate_nonneg hWs_pos.le
    rwa [Real.coe_toNNReal _ hnn] at hpl
  have hterm1 : ENNReal.ofReal (Real.exp ((θ / 2) * zi - (θ / 2) * W_step))
        * ENNReal.ofReal (Real.exp (rate * W_step * (M' - 1)))
      ≤ ENNReal.ofReal (1 / 4) * ENNReal.ofReal (Real.exp ((θ / 2) * zi)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Real.exp_add]
    have hstep_le : δ * W_drain ≤ (θ / 2 - rate * (M' - 1)) * W_step :=
      (mul_le_mul_of_nonneg_left hWs_ge hδ_pos.le).trans
        (mul_le_mul_of_nonneg_right hδi hWs_pos.le)
    calc Real.exp ((θ / 2) * zi - (θ / 2) * W_step + rate * W_step * (M' - 1))
        ≤ Real.exp (-δ * W_drain + (θ / 2) * zi) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-δ * W_drain) * Real.exp ((θ / 2) * zi) := Real.exp_add _ _
      _ ≤ (1 / 4) * Real.exp ((θ / 2) * zi) :=
          mul_le_mul_of_nonneg_right hWd_ep (Real.exp_pos _).le
  have hmΔ : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp ((θ / 2) * Δ ω))) P :=
    hexp_m.comp_aemeasurable hΔ_law.aemeasurable
  have hm1 : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp ((θ / 2) * zi - (θ / 2) * W_step))
      * ENNReal.ofReal (Real.exp ((θ / 2) * Δ ω))) P :=
    aemeasurable_const.mul hmΔ
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp ((θ / 2) *
          max (zi + Δ ω - W_step) (backlogH (X ω) W_step t_cur))) ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal (Real.exp ((θ / 2) * zi - (θ / 2) * W_step))
          * ENNReal.ofReal (Real.exp ((θ / 2) * Δ ω))
          + ENNReal.ofReal (Real.exp ((θ / 2) * backlogM (X ω) t_cur))) ∂P :=
        lintegral_mono_ae hpt
    _ = ENNReal.ofReal (Real.exp ((θ / 2) * zi - (θ / 2) * W_step))
          * (∫⁻ ω, ENNReal.ofReal (Real.exp ((θ / 2) * Δ ω)) ∂P)
          + ∫⁻ ω, ENNReal.ofReal (Real.exp ((θ / 2) * backlogM (X ω) t_cur)) ∂P := by
        rw [lintegral_add_left' hm1, lintegral_const_mul'' _ hmΔ]
    _ ≤ ENNReal.ofReal (Real.exp ((θ / 2) * zi - (θ / 2) * W_step))
          * ENNReal.ofReal (Real.exp (rate * W_step * (M' - 1))) + 2 :=
        add_le_add (mul_le_mul' le_rfl hΔ_int) (lintegral_exp_half_backlogM_le_two hX hμ hst t_cur)
    _ ≤ ENNReal.ofReal (1 / 4) * ENNReal.ofReal (Real.exp ((θ / 2) * zi)) + 2 :=
        add_le_add hterm1 le_rfl

/-- Helper 3 for Foster–Lyapunov: deterministic zero-backlog inference when a monotone
right-continuous path starts with `backlogM X t_prev ≤ W_drain` and has zero arrivals on
`[t_prev, t_cur]`. -/
private theorem backlogM_eq_zero_of_no_arrivals {X : ℝ → ℝ} (hmono : Monotone X)
    (hright : ∀ u, ContinuousWithinAt X (Set.Ici u) u) {t_prev t_cur W_drain q : ℝ}
    (hB0 : backlogM X t_prev ≤ W_drain) (hΔ0 : X t_cur - X t_prev = 0)
    (hq_ge : t_prev + W_drain ≤ q) (hq_le : q ≤ t_cur) (hWd : 0 ≤ W_drain) :
    backlogM X q = 0 := by
  have hW_nn : 0 ≤ q - t_prev := by linarith
  have hconst : ∀ u, t_prev ≤ u → u ≤ t_cur → X u = X t_prev := fun u h1 h2 => by
    have hle1 : X t_prev ≤ X u := hmono h1
    have hle2 : X u ≤ X t_cur := hmono h2
    linarith
  have hH0 : backlogH X (q - t_prev) q = 0 := by
    rw [backlogH_eq_iSup hmono hright hW_nn q]
    have : Nonempty (WindowOffset (q - t_prev)) := ⟨⟨0, le_rfl, by simpa using hW_nn⟩⟩
    refine le_antisymm (ciSup_le fun r => ?_) ?_
    · have hr0 : (0 : ℝ) ≤ (r.1 : ℚ) := by exact_mod_cast r.2.1
      rw [hconst q (by linarith) hq_le, hconst (q - (r.1 : ℚ)) (by linarith [r.2.2]) (by linarith)]
      linarith
    · have h0 : (0 : ℝ) = X q - X (q - ((0 : ℚ) : ℝ)) - ((0 : ℚ) : ℝ) := by simp
      rw [h0]
      have hbdd : BddAbove (Set.range fun r : WindowOffset (q - t_prev) =>
          X q - X (q - (r.1 : ℚ)) - (r.1 : ℚ)) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨r, rfl⟩
        dsimp only
        have hr0 : (0 : ℝ) ≤ (r.1 : ℚ) := by exact_mod_cast r.2.1
        rw [hconst q (by linarith) hq_le, hconst (q - (r.1
          : ℚ)) (by linarith [r.2.2]) (by linarith)]
        linarith
      exact le_ciSup (f := fun r : WindowOffset (q - t_prev) =>
        X q - X (q - (r.1 : ℚ)) - (r.1 : ℚ)) hbdd ⟨0, le_rfl, by simpa using hW_nn⟩
  have hbm := backlogM_add_le_max_backlogH hmono hright t_prev hW_nn
  rw [add_sub_cancel, hconst q (by linarith) hq_le, sub_self, hH0] at hbm
  have hle0 : backlogM X q ≤ 0 := hbm.trans (max_le (by linarith) le_rfl)
  have hge0 : 0 ≤ backlogM X q := by
    rw [backlogM_eq_backlog hmono hright q]; exact StreamingWorld.backlog_nonneg X q
  linarith

/-- Helper 4 for Foster–Lyapunov: measurable episode-summary projection on a path `ℝ → ℝ`. -/
private def epPathSummary (t₀ W_step : ℝ) (k : ℕ) (x : ℝ → ℝ) :
    (ℝ × (Fin k → ℝ × ℝ)) × (ℝ × ℝ) :=
  ((⨆ q : {q : ℚ // 0 ≤ q}, x t₀ - x (t₀ - (q.1 : ℚ)) - (q.1 : ℚ),
    fun j : Fin k =>
      let tp := t₀ + (j.val : ℝ) * W_step
      let tc := t₀ + ((j.val + 1 : ℕ) : ℝ) * W_step
      (x tc - x tp, ⨆ q : WindowOffset W_step, x tc - x (tc - (q.1 : ℚ)) - (q.1 : ℚ))),
   (let tp := t₀ + (k : ℝ) * W_step
    let tc := t₀ + ((k + 1 : ℕ) : ℝ) * W_step
    (x tc - x tp, ⨆ q : WindowOffset W_step, x tc - x (tc - (q.1 : ℚ)) - (q.1 : ℚ))))

private theorem measurable_epPathSummary (t₀ W_step : ℝ) (k : ℕ) :
    Measurable (epPathSummary t₀ W_step k) := by
  unfold epPathSummary
  refine ((Measurable.iSup fun q : {q : ℚ // 0 ≤ q} =>
      ((measurable_pi_apply t₀).sub (measurable_pi_apply (t₀ - (q.1 : ℚ)))).sub_const _).prodMk
    (measurable_pi_iff.mpr fun j : Fin k =>
      ((measurable_pi_apply (t₀ + ((j.val + 1 : ℕ) : ℝ) * W_step)).sub
        (measurable_pi_apply (t₀ + (j.val : ℝ) * W_step))).prodMk
      (Measurable.iSup fun q : WindowOffset W_step =>
        ((measurable_pi_apply (t₀ + ((j.val + 1 : ℕ) : ℝ) * W_step)).sub
          (measurable_pi_apply (t₀ + ((j.val + 1 : ℕ) : ℝ) * W_step - (q.1
            : ℚ)))).sub_const _))).prodMk
    (((measurable_pi_apply (t₀ + ((k + 1 : ℕ) : ℝ) * W_step)).sub
      (measurable_pi_apply (t₀ + (k : ℝ) * W_step))).prodMk
    (Measurable.iSup fun q : WindowOffset W_step =>
      ((measurable_pi_apply (t₀ + ((k + 1 : ℕ) : ℝ) * W_step)).sub
        (measurable_pi_apply (t₀ + ((k + 1 : ℕ) : ℝ) * W_step - (q.1 : ℚ)))).sub_const _))

private theorem epPathSummary_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {rate : ℝ} {μ : Measure ℝ} {X : Ω → ℝ → ℝ} (hX : EpisodeProcess rate μ X P)
    (t₀ : ℝ) {W_step : ℝ} (hW : 0 ≤ W_step) (k : ℕ) (ω : Ω) :
    epPathSummary t₀ W_step k (X ω) =
      ((backlogM (X ω) t₀, fun j : Fin k =>
          (X ω (t₀ + ((j.val + 1 : ℕ) : ℝ) * W_step) - X ω (t₀ + (j.val : ℝ) * W_step),
           backlogH (X ω) W_step (t₀ + ((j.val + 1 : ℕ) : ℝ) * W_step))),
       (X ω (t₀ + ((k + 1 : ℕ) : ℝ) * W_step) - X ω (t₀ + (k : ℝ) * W_step),
        backlogH (X ω) W_step (t₀ + ((k + 1 : ℕ) : ℝ) * W_step))) := by
  unfold epPathSummary
  refine Prod.ext (Prod.ext (backlogM_eq_iSup (hX.rightContinuous ω) t₀).symm (funext fun j =>
    Prod.ext rfl (backlogH_eq_iSup (hX.monotone ω) (hX.rightContinuous ω) hW _).symm))
    (Prod.ext rfl (backlogH_eq_iSup (hX.monotone ω) (hX.rightContinuous ω) hW _).symm)

/-- Helper 5 for Foster–Lyapunov: algebra for the 2-case Lyapunov contraction inequality. -/
private theorem lyapunov_drift_combine {ε R_thr p_succ S_z : ℝ}
    (hε : ε = p_succ / R_thr) (hR : 0 < R_thr) (hp : 0 < p_succ) (hp2 : p_succ ≤ 1 / 2)
    (hS_pos : 0 < S_z) {A B : ℝ≥0∞}
    (hB : B ≤ ENNReal.ofReal (1 / 4) * ENNReal.ofReal (ε * S_z) + ENNReal.ofReal (p_succ / 4))
    (hbig : R_thr < S_z → A ≤ 1 + B)
    (hsmall : S_z ≤ R_thr → A ≤ ENNReal.ofReal (1 - p_succ) + B) :
    A ≤ ENNReal.ofReal (1 - p_succ / 4) * (1 + ENNReal.ofReal (ε * S_z)) := by
  have hε_pos : 0 < ε := by rw [hε]; exact div_pos hp hR
  have hεR : ε * R_thr = p_succ := by rw [hε]; exact div_mul_cancel₀ p_succ hR.ne'
  by_cases hgt : R_thr < S_z
  · refine (hbig hgt).trans ((add_le_add le_rfl hB).trans ?_)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by norm_num) (by positivity),
      ← ENNReal.ofReal_add (by norm_num) (by positivity),
      ← ENNReal.ofReal_mul (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hεS : p_succ < ε * S_z := by nlinarith only [hεR, hε_pos, hgt]
    nlinarith only [hp, hp2, hεS]
  · have hle : S_z ≤ R_thr := not_lt.mp hgt
    refine (hsmall hle).trans ((add_le_add le_rfl hB).trans ?_)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by linarith) (by positivity),
      ← ENNReal.ofReal_add (by norm_num) (by positivity),
      ← ENNReal.ofReal_mul (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hεS : ε * S_z ≤ p_succ := by nlinarith only [hεR, hε_pos, hle]
    nlinarith only [hp, hp2, hεS, hε_pos, hS_pos]

/-- Mutual independence of the 5 non-drop driving processes in the 5-queue Foster–Lyapunov bound. -/
private def shiftChPath (c : ℝ) (x : Time → ℝ) : Time → ℝ := fun t => x (t + c) - x c

private theorem measurable_shiftChPath (c : ℝ) : Measurable (shiftChPath c) :=
  measurable_pi_iff.mpr fun t => (measurable_pi_apply (t + c)).sub (measurable_pi_apply c)

private theorem shiftChPath_right {x : Time → ℝ}
    (hr : ∀ t, ContinuousWithinAt x (Set.Ici t) t) (c : ℝ) :
    ∀ t, ContinuousWithinAt (shiftChPath c x) (Set.Ici t) t := fun t =>
  ((hr (t + c)).comp (f := fun u => u + c)
    (continuousWithinAt_id.add continuousWithinAt_const)
    fun _ hs => by simp only [Set.mem_Ici] at hs ⊢; linarith).sub continuousWithinAt_const

private theorem backlogM_shiftChPath {x : Time → ℝ}
    (hr : ∀ t, ContinuousWithinAt x (Set.Ici t) t) (c q : ℝ) :
    backlogM (shiftChPath c x) q = backlogM x (q + c) := by
  rw [backlogM_eq_iSup (shiftChPath_right hr c) q, backlogM_eq_iSup hr (q + c)]
  refine iSup_congr fun u => ?_
  unfold shiftChPath
  have hsub : q - (u.1 : ℝ) + c = q + c - (u.1 : ℝ) := by ring
  rw [hsub]; ring

private theorem streaming_channelStorm_shift_episode {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) (c : ℝ) :
    EpisodeProcess f.channelStormRate f.channelStormLaw
      (fun ω => shiftChPath c (D ω).channelStorm) P := by
  have h := streaming_channelStorm_episode hD
  refine ⟨h.prob, h.rate_nonneg, fun ω => by simp [shiftChPath],
    fun ω s t hst => sub_le_sub_right (h.monotone ω (by linarith)) _,
    fun ω => shiftChPath_right (h.rightContinuous ω) c, ?_, fun s t hst => ?_⟩
  · intro n t ht
    have hi := h.increments n (fun k => t k + c) fun k l hkl => by linarith only [ht hkl]
    have heq : (fun (i : Fin n) ω => shiftChPath c (D ω).channelStorm (t i.succ)
          - shiftChPath c (D ω).channelStorm (t i.castSucc))
        = (fun (i : Fin n) ω => (D ω).channelStorm (t i.succ + c)
          - (D ω).channelStorm (t i.castSucc + c)) := by
      funext i ω; simp only [shiftChPath]; ring
    rwa [heq]
  · have hl := h.law (s + c) (t + c) (by linarith only [hst])
    have hsub : (t + c) - (s + c) = t - s := by ring
    have heq : (fun ω => shiftChPath c (D ω).channelStorm t - shiftChPath c (D ω).channelStorm s)
        = (fun ω => (D ω).channelStorm (t + c) - (D ω).channelStorm (s + c)) := by
      funext ω; simp only [shiftChPath]; ring
    rw [hsub] at hl; rwa [heq]

private theorem fixedCap_fiveQueue_parts_indep [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) (a b_h : H) :
    IndepFun (fun ω => (D ω).deviceJitter none) (fun ω => (D ω).hostPaused a) P
      ∧ IndepFun (fun ω => ((D ω).deviceJitter none, (D ω).hostPaused a))
          (fun ω => (D ω).linkPaused a b_h) P
      ∧ IndepFun (fun ω => (((D ω).deviceJitter none, (D ω).hostPaused a),
          (D ω).linkPaused a b_h)) (fun ω => (D ω).outage a b_h) P
      ∧ IndepFun (fun ω => ((((D ω).deviceJitter none, (D ω).hostPaused a),
          (D ω).linkPaused a b_h), (D ω).outage a b_h)) (fun ω => (D ω).mediumStorm a) P
      ∧ IndepFun (fun ω => (((((D ω).deviceJitter none, (D ω).hostPaused a),
          (D ω).linkPaused a b_h), (D ω).outage a b_h), (D ω).mediumStorm a))
          (fun ω => (D ω).channelStorm) P := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (hD.independent (GenerativeWorld.refOrientation H)).indepFun
      (i := Part.deviceJitter none) (j := Part.hostPaused a) (by intro h; cases h)
  · let S : Set (Part H R) := {Part.deviceJitter none, Part.hostPaused a}
    let T : Set (Part H R) := {Part.linkPaused a b_h}
    have hdisj : Disjoint S T := Set.disjoint_left.mpr fun p hp1 hp2 => by
      simp only [S, T, Set.mem_insert_iff, Set.mem_singleton_iff] at hp1 hp2
      rcases hp1 with rfl | rfl <;> cases hp2
    exact streaming_indepFun_parts hD hdisj
      (φ := fun v : (p : S) → p.1.Val =>
        (v ⟨.deviceJitter none, Or.inl rfl⟩, v ⟨.hostPaused a, Or.inr rfl⟩))
      (ψ := fun v : (p : T) → p.1.Val => v ⟨.linkPaused a b_h, rfl⟩)
      ((measurable_pi_apply _).prodMk (measurable_pi_apply _)) (measurable_pi_apply _)
  · let S : Set (Part H R) := {Part.deviceJitter none, Part.hostPaused a, Part.linkPaused a b_h}
    let T : Set (Part H R) := {Part.outage a b_h}
    have hdisj : Disjoint S T := Set.disjoint_left.mpr fun p hp1 hp2 => by
      simp only [S, T, Set.mem_insert_iff, Set.mem_singleton_iff] at hp1 hp2
      rcases hp1 with rfl | rfl | rfl <;> cases hp2
    exact streaming_indepFun_parts hD hdisj
      (φ := fun v : (p : S) → p.1.Val =>
        ((v ⟨.deviceJitter none, Or.inl rfl⟩, v ⟨.hostPaused a, Or.inr (Or.inl rfl)⟩),
          v ⟨.linkPaused a b_h, Or.inr (Or.inr rfl)⟩))
      (ψ := fun v : (p : T) → p.1.Val => v ⟨.outage a b_h, rfl⟩)
      (((measurable_pi_apply _).prodMk (measurable_pi_apply _)).prodMk (measurable_pi_apply _))
      (measurable_pi_apply _)
  · let S : Set (Part H R) :=
      {Part.deviceJitter none, Part.hostPaused a, Part.linkPaused a b_h, Part.outage a b_h}
    let T : Set (Part H R) := {Part.mediumStorm a}
    have hdisj : Disjoint S T := Set.disjoint_left.mpr fun p hp1 hp2 => by
      simp only [S, T, Set.mem_insert_iff, Set.mem_singleton_iff] at hp1 hp2
      rcases hp1 with rfl | rfl | rfl | rfl <;> cases hp2
    exact streaming_indepFun_parts hD hdisj
      (φ := fun v : (p : S) → p.1.Val =>
        (((v ⟨.deviceJitter none, Or.inl rfl⟩, v ⟨.hostPaused a, Or.inr (Or.inl rfl)⟩),
          v ⟨.linkPaused a b_h, Or.inr (Or.inr (Or.inl rfl))⟩),
          v ⟨.outage a b_h, Or.inr (Or.inr (Or.inr rfl))⟩))
      (ψ := fun v : (p : T) → p.1.Val => v ⟨.mediumStorm a, rfl⟩)
      ((((measurable_pi_apply _).prodMk (measurable_pi_apply _)).prodMk
        (measurable_pi_apply _)).prodMk (measurable_pi_apply _))
      (measurable_pi_apply _)
  · let S : Set (Part H R) :=
      {Part.deviceJitter none, Part.hostPaused a, Part.linkPaused a b_h, Part.outage a b_h,
        Part.mediumStorm a}
    let T : Set (Part H R) := {Part.channelStorm}
    have hdisj : Disjoint S T := Set.disjoint_left.mpr fun p hp1 hp2 => by
      simp only [S, T, Set.mem_insert_iff, Set.mem_singleton_iff] at hp1 hp2
      rcases hp1 with rfl | rfl | rfl | rfl | rfl <;> cases hp2
    exact streaming_indepFun_parts hD hdisj
      (φ := fun v : (p : S) → p.1.Val =>
        ((((v ⟨.deviceJitter none, Or.inl rfl⟩, v ⟨.hostPaused a, Or.inr (Or.inl rfl)⟩),
          v ⟨.linkPaused a b_h, Or.inr (Or.inr (Or.inl rfl))⟩),
          v ⟨.outage a b_h, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩),
          v ⟨.mediumStorm a, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩))
      (ψ := fun v : (p : T) → p.1.Val => v ⟨.channelStorm, rfl⟩)
      (((((measurable_pi_apply _).prodMk (measurable_pi_apply _)).prodMk
        (measurable_pi_apply _)).prodMk (measurable_pi_apply _)).prodMk (measurable_pi_apply _))
      (measurable_pi_apply _)

/-- Past-step independence for all 7 combined coordinates in the 6-queue Foster–Lyapunov bound. -/
private theorem fixedCap_fiveQueue_past_indep [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) (a b_h : H) (c_ch : ℝ) {Y₁ : Ω → ℕ → Bool}
    (hY₁_law : HasLaw Y₁ (Measure.infinitePi fun _ : ℕ => dropLaw (f.lossProbability a b_h)) P)
    (hY₁_ind : IndepFun
      (fun ω => ((D ω).deviceJitter none, (D ω).hostPaused a,
        (D ω).linkPaused a b_h, (D ω).outage a b_h, (D ω).mediumStorm a, (D ω).channelStorm)) Y₁ P)
    {W_drain B_dev : ℝ} (hWd1 : 1 ≤ W_drain) (hBd0 : 0 ≤ B_dev)
    {b₀ : ℕ} {capEnd : ℕ → ℝ} (hgood : GoodCap m capEnd) (k : ℕ) :
    let W_step := W_drain + capBlockSpanHi m + B_dev
    let t₀ := capEnd b₀
    let bIdx := fun j => epBlock W_drain W_step b₀ capEnd j
    let bPrev := fun j => epPrevBlock W_drain W_step b₀ capEnd j
    let τ_prev := fun j => t₀ + (j : ℝ) * W_step
    let τ := fun j => t₀ + ((j + 1 : ℕ) : ℝ) * W_step
    let X₁ := fun ω => (D ω).hostPaused a
    let X₂ := fun ω => (D ω).linkPaused a b_h
    let X₃ := fun ω => (D ω).outage a b_h
    let X₄ := fun ω => (D ω).mediumStorm a
    let X₅ := fun ω => shiftChPath c_ch (D ω).channelStorm
    let C₀_dom := fun ω => (Finset.Icc 0 b₀).fold max 0 fun b' =>
      (D ω).deviceJitter none b' - ((b₀ - b' : ℕ) : ℝ) * capBlockSpanLo m
    let J := fun j ω => (Finset.Icc (bPrev j + 1) (bIdx j)).fold max 0 fun b' =>
      (D ω).deviceJitter none b' - ((bIdx j - b' : ℕ) : ℝ) * capBlockSpanLo m
    let Z₀ : Ω → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ := fun ω =>
      (C₀_dom ω, backlogM (X₁ ω) t₀, backlogM (X₂ ω) t₀, backlogM (X₃ ω) t₀,
        backlogM (X₄ ω) t₀, backlogM (X₅ ω) t₀)
    let E : ℕ → Ω → ℝ × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × Bool := fun j ω =>
      (J j ω,
        (X₁ ω (τ j) - X₁ ω (τ_prev j), backlogH (X₁ ω) W_step (τ j)),
        (X₂ ω (τ j) - X₂ ω (τ_prev j), backlogH (X₂ ω) W_step (τ j)),
        (X₃ ω (τ j) - X₃ ω (τ_prev j), backlogH (X₃ ω) W_step (τ j)),
        (X₄ ω (τ j) - X₄ ω (τ_prev j), backlogH (X₄ ω) W_step (τ j)),
        (X₅ ω (τ j) - X₅ ω (τ_prev j), backlogH (X₅ ω) W_step (τ j)),
        Y₁ ω (bIdx j))
    IndepFun (fun ω => (Z₀ ω, fun j : Fin k => E j.val ω)) (E k) P := by
  have _ := hD.prob
  set W_step : ℝ := W_drain + capBlockSpanHi m + B_dev
  have hWs_pos : 0 < W_step := by linarith [capBlockSpanHi_pos m]
  let t₀ : ℝ := capEnd b₀
  let bIdx : ℕ → ℕ := fun j => epBlock W_drain W_step b₀ capEnd j
  let bPrev : ℕ → ℕ := fun j => epPrevBlock W_drain W_step b₀ capEnd j
  let τ_prev : ℕ → ℝ := fun j => t₀ + (j : ℝ) * W_step
  let τ : ℕ → ℝ := fun j => t₀ + ((j + 1 : ℕ) : ℝ) * W_step
  let X₁ : Ω → ℝ → ℝ := fun ω => (D ω).hostPaused a
  let X₂ : Ω → ℝ → ℝ := fun ω => (D ω).linkPaused a b_h
  let X₃ : Ω → ℝ → ℝ := fun ω => (D ω).outage a b_h
  let X₄ : Ω → ℝ → ℝ := fun ω => (D ω).mediumStorm a
  let X₅ : Ω → ℝ → ℝ := fun ω => shiftChPath c_ch (D ω).channelStorm
  have hX₁ := streaming_hostPaused_episode hD a
  have hX₂ := streaming_linkPaused_episode hD a b_h
  have hX₃ := streaming_outage_episode hD a b_h
  have hX₄ := streaming_mediumStorm_episode hD a
  have hX₅ := streaming_channelStorm_shift_episode hD c_ch
  obtain ⟨hpart_12, hpart_12_3, hpart_123_4, hpart_1234_5, hpart_12345_6⟩ :=
    fixedCap_fiveQueue_parts_indep hD a b_h
  have hY₁_iind : iIndepFun (fun (b' : ℕ) ω => Y₁ ω b') P :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi (μ := fun _ : ℕ => dropLaw (f.lossProbability a b_h))
      (fun j => (measurePreserving_eval_infinitePi
        (fun _ : ℕ => dropLaw (f.lossProbability a b_h)) j).hasLaw.fun_comp hY₁_law)
      hY₁_law.aemeasurable).mpr hY₁_law
  have hbIdx_strict : StrictMono bIdx := strictMono_nat_of_lt_succ fun j =>
    (epBlock_spec hgood hWd1 hBd0 b₀ (j + 1)).1
  let Φ_dev : (ℕ → ℝ) → (ℝ × (Fin k → ℝ)) × ℝ := fun v =>
    (((Finset.Icc 0 b₀).fold max 0 fun b' => v b' - ((b₀ - b' : ℕ) : ℝ) * capBlockSpanLo m,
      fun j : Fin k => (Finset.Icc (bPrev j.val + 1) (bIdx j.val)).fold max 0 fun b' =>
        v b' - ((bIdx j.val - b' : ℕ) : ℝ) * capBlockSpanLo m),
     (Finset.Icc (bPrev k + 1) (bIdx k)).fold max 0 fun b' =>
        v b' - ((bIdx k - b' : ℕ) : ℝ) * capBlockSpanLo m)
  have hΦ_dev : Measurable Φ_dev :=
    ((measurable_finset_fold_max_zero _ fun _ _ =>
      (measurable_pi_apply _).sub measurable_const).prodMk
      (measurable_pi_iff.mpr fun _ =>
        measurable_finset_fold_max_zero _ fun _ _ =>
          (measurable_pi_apply _).sub measurable_const)).prodMk
      (measurable_finset_fold_max_zero _ fun _ _ => (measurable_pi_apply _).sub measurable_const)
  let Φ := epPathSummary t₀ W_step k
  have hΦ : Measurable Φ := measurable_epPathSummary t₀ W_step k
  let Φ_ch := Φ ∘ shiftChPath c_ch
  have hΦ_ch : Measurable Φ_ch := hΦ.comp (measurable_shiftChPath c_ch)
  let Φ_Y : (ℕ → Bool) → (Fin k → Bool) × Bool := fun v =>
    (fun j : Fin k => v (bIdx j.val), v (bIdx k))
  have hΦ_Y : Measurable Φ_Y :=
    (measurable_pi_iff.mpr fun j => measurable_pi_apply (bIdx j.val)).prodMk
      (measurable_pi_apply (bIdx k))
  have h1 := fixedCap_dev_past_indep (hD.deviceJitter_law none) (δ_lo := capBlockSpanLo m)
    (b₀ := b₀) (bIdx := bIdx) (bPrev := bPrev) rfl (fun _ => rfl)
    (fun j => (epBlock_spec hgood hWd1 hBd0 b₀ j).1) k
  have h2 : IndepFun (fun ω => (Φ (X₁ ω)).1) (fun ω => (Φ (X₁ ω)).2) P :=
    (episode_past_indep_step hX₁ t₀ hWs_pos.le k).congr
      (Eventually.of_forall fun ω => by dsimp only [Φ]; rw [epPathSummary_eq hX₁ t₀ hWs_pos.le k])
      (Eventually.of_forall fun ω => by dsimp only [Φ]; rw [epPathSummary_eq hX₁ t₀ hWs_pos.le k])
  have h3 : IndepFun (fun ω => (Φ (X₂ ω)).1) (fun ω => (Φ (X₂ ω)).2) P :=
    (episode_past_indep_step hX₂ t₀ hWs_pos.le k).congr
      (Eventually.of_forall fun ω => by dsimp only [Φ]; rw [epPathSummary_eq hX₂ t₀ hWs_pos.le k])
      (Eventually.of_forall fun ω => by dsimp only [Φ]; rw [epPathSummary_eq hX₂ t₀ hWs_pos.le k])
  have h4 : IndepFun (fun ω => (Φ (X₃ ω)).1) (fun ω => (Φ (X₃ ω)).2) P :=
    (episode_past_indep_step hX₃ t₀ hWs_pos.le k).congr
      (Eventually.of_forall fun ω => by dsimp only [Φ]; rw [epPathSummary_eq hX₃ t₀ hWs_pos.le k])
      (Eventually.of_forall fun ω => by dsimp only [Φ]; rw [epPathSummary_eq hX₃ t₀ hWs_pos.le k])
  have h4s : IndepFun (fun ω => (Φ (X₄ ω)).1) (fun ω => (Φ (X₄ ω)).2) P :=
    (episode_past_indep_step hX₄ t₀ hWs_pos.le k).congr
      (Eventually.of_forall fun ω => by dsimp only [Φ]; rw [epPathSummary_eq hX₄ t₀ hWs_pos.le k])
      (Eventually.of_forall fun ω => by dsimp only [Φ]; rw [epPathSummary_eq hX₄ t₀ hWs_pos.le k])
  have h4c : IndepFun (fun ω => (Φ_ch (D ω).channelStorm).1)
      (fun ω => (Φ_ch (D ω).channelStorm).2) P :=
    (episode_past_indep_step hX₅ t₀ hWs_pos.le k).congr
      (Eventually.of_forall fun ω => by
        dsimp only [Φ_ch, Φ, Function.comp_def]; rw [epPathSummary_eq hX₅ t₀ hWs_pos.le k])
      (Eventually.of_forall fun ω => by
        dsimp only [Φ_ch, Φ, Function.comp_def]; rw [epPathSummary_eq hX₅ t₀ hWs_pos.le k])
  have h5 : IndepFun (fun ω (j : Fin k) => Y₁ ω (bIdx j.val)) (fun ω => Y₁ ω (bIdx k)) P := by
    set Sp : Finset ℕ := (Finset.range k).image bIdx
    have hd : Disjoint Sp {bIdx k} := Finset.disjoint_singleton_right.mpr fun h => by
      obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp h
      have := hbIdx_strict (Finset.mem_range.mp hj); omega
    have hr := hY₁_iind.indepFun_finset₀ Sp {bIdx k} hd fun b' =>
      (measurable_pi_apply b').comp_aemeasurable hY₁_law.aemeasurable
    let φ : (Sp → Bool) → (Fin k → Bool) := fun v j =>
      v ⟨bIdx j.val, Finset.mem_image.mpr ⟨j.val, Finset.mem_range.mpr j.isLt, rfl⟩⟩
    let ψ : (({bIdx k} : Finset ℕ) → Bool) → Bool :=
      fun v => v ⟨bIdx k, Finset.mem_singleton_self _⟩
    exact hr.comp (φ := φ) (ψ := ψ) (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)
      (measurable_pi_apply _)
  have hm_dev := hΦ_dev.comp_aemeasurable (hD.deviceJitter_law none).aemeasurable
  have hm1 := hΦ.comp_aemeasurable (hD.hostPaused_law a).aemeasurable_path
  have hm2 := hΦ.comp_aemeasurable (hD.linkPaused_law a b_h).aemeasurable_path
  have hm3 := hΦ.comp_aemeasurable (hD.outage_law a b_h).aemeasurable_path
  have hm4 := hΦ.comp_aemeasurable (hD.mediumStorm_law a).aemeasurable_path
  have hm5 := hΦ_ch.comp_aemeasurable hD.channelStorm_law.aemeasurable_path
  have hmY := hΦ_Y.comp_aemeasurable hY₁_law.aemeasurable
  have hc12 := indepFun_prod_pair hm_dev.fst hm_dev.snd hm1.fst hm1.snd
    (hpart_12.comp hΦ_dev hΦ) h1 h2
  have hc123 := indepFun_prod_pair (hm_dev.fst.prodMk hm1.fst) (hm_dev.snd.prodMk hm1.snd)
    hm2.fst hm2.snd (hpart_12_3.comp
      (show Measurable fun p : (ℕ → ℝ) × (Time → ℝ) =>
          (((Φ_dev p.1).1, (Φ p.2).1), ((Φ_dev p.1).2, (Φ p.2).2)) from
        ((hΦ_dev.fst.comp measurable_fst).prodMk (hΦ.fst.comp measurable_snd)).prodMk
          ((hΦ_dev.snd.comp measurable_fst).prodMk (hΦ.snd.comp measurable_snd))) hΦ) hc12 h3
  have hc1234 := indepFun_prod_pair
    ((hm_dev.fst.prodMk hm1.fst).prodMk hm2.fst) ((hm_dev.snd.prodMk hm1.snd).prodMk hm2.snd)
    hm3.fst hm3.snd (hpart_123_4.comp
      (show Measurable fun p : ((ℕ → ℝ) × (Time → ℝ)) × (Time → ℝ) =>
          ((((Φ_dev p.1.1).1, (Φ p.1.2).1), (Φ p.2).1),
           (((Φ_dev p.1.1).2, (Φ p.1.2).2), (Φ p.2).2)) from
        (((hΦ_dev.fst.comp measurable_fst.fst).prodMk (hΦ.fst.comp measurable_fst.snd)).prodMk
          (hΦ.fst.comp measurable_snd)).prodMk
        (((hΦ_dev.snd.comp measurable_fst.fst).prodMk (hΦ.snd.comp measurable_fst.snd)).prodMk
          (hΦ.snd.comp measurable_snd))) hΦ) hc123 h4
  have hc12345 := indepFun_prod_pair
    (((hm_dev.fst.prodMk hm1.fst).prodMk hm2.fst).prodMk hm3.fst)
    (((hm_dev.snd.prodMk hm1.snd).prodMk hm2.snd).prodMk hm3.snd)
    hm4.fst hm4.snd (hpart_1234_5.comp
      (show Measurable fun p : (((ℕ → ℝ) × (Time → ℝ)) × (Time → ℝ)) × (Time → ℝ) =>
          (((((Φ_dev p.1.1.1).1, (Φ p.1.1.2).1), (Φ p.1.2).1), (Φ p.2).1),
           ((((Φ_dev p.1.1.1).2, (Φ p.1.1.2).2), (Φ p.1.2).2), (Φ p.2).2)) from
        ((((hΦ_dev.fst.comp measurable_fst.fst.fst).prodMk
          (hΦ.fst.comp measurable_fst.fst.snd)).prodMk
          (hΦ.fst.comp measurable_fst.snd)).prodMk (hΦ.fst.comp measurable_snd)).prodMk
        ((((hΦ_dev.snd.comp measurable_fst.fst.fst).prodMk
          (hΦ.snd.comp measurable_fst.fst.snd)).prodMk
          (hΦ.snd.comp measurable_fst.snd)).prodMk (hΦ.snd.comp measurable_snd))) hΦ) hc1234 h4s
  have hc123456 := indepFun_prod_pair
    ((((hm_dev.fst.prodMk hm1.fst).prodMk hm2.fst).prodMk hm3.fst).prodMk hm4.fst)
    ((((hm_dev.snd.prodMk hm1.snd).prodMk hm2.snd).prodMk hm3.snd).prodMk hm4.snd)
    hm5.fst hm5.snd (hpart_12345_6.comp
      (show Measurable fun p : ((((ℕ → ℝ) × (Time → ℝ)) × (Time → ℝ)) × (Time → ℝ)) × (Time → ℝ) =>
          ((((((Φ_dev p.1.1.1.1).1, (Φ p.1.1.1.2).1), (Φ p.1.1.2).1), (Φ p.1.2).1), (Φ p.2).1),
           (((((Φ_dev p.1.1.1.1).2, (Φ p.1.1.1.2).2), (Φ p.1.1.2).2), (Φ p.1.2).2), (Φ p.2).2))
        from
        (((((hΦ_dev.fst.comp measurable_fst.fst.fst.fst).prodMk
          (hΦ.fst.comp measurable_fst.fst.fst.snd)).prodMk
          (hΦ.fst.comp measurable_fst.fst.snd)).prodMk
          (hΦ.fst.comp measurable_fst.snd)).prodMk (hΦ.fst.comp measurable_snd)).prodMk
        (((((hΦ_dev.snd.comp measurable_fst.fst.fst.fst).prodMk
          (hΦ.snd.comp measurable_fst.fst.fst.snd)).prodMk
          (hΦ.snd.comp measurable_fst.fst.snd)).prodMk
          (hΦ.snd.comp measurable_fst.snd)).prodMk (hΦ.snd.comp measurable_snd)))
      hΦ_ch) hc12345 h4c
  have hcAll := indepFun_prod_pair
    (((((hm_dev.fst.prodMk hm1.fst).prodMk hm2.fst).prodMk hm3.fst).prodMk hm4.fst).prodMk hm5.fst)
    (((((hm_dev.snd.prodMk hm1.snd).prodMk hm2.snd).prodMk hm3.snd).prodMk hm4.snd).prodMk hm5.snd)
    hmY.fst hmY.snd (hY₁_ind.comp
      (show Measurable fun p : (ℕ → ℝ) × (Time → ℝ) × (Time → ℝ) × (Time → ℝ)
            × (Time → ℝ) × (Time → ℝ) =>
          (((((((Φ_dev p.1).1, (Φ p.2.1).1), (Φ p.2.2.1).1), (Φ p.2.2.2.1).1),
              (Φ p.2.2.2.2.1).1), (Φ_ch p.2.2.2.2.2).1),
           ((((((Φ_dev p.1).2, (Φ p.2.1).2), (Φ p.2.2.1).2), (Φ p.2.2.2.1).2),
              (Φ p.2.2.2.2.1).2), (Φ_ch p.2.2.2.2.2).2))
        from
        ((((((hΦ_dev.fst.comp measurable_fst).prodMk (hΦ.fst.comp measurable_snd.fst)).prodMk
          (hΦ.fst.comp measurable_snd.snd.fst)).prodMk
          (hΦ.fst.comp measurable_snd.snd.snd.fst)).prodMk
          (hΦ.fst.comp measurable_snd.snd.snd.snd.fst)).prodMk
          (hΦ_ch.fst.comp measurable_snd.snd.snd.snd.snd)).prodMk
        ((((((hΦ_dev.snd.comp measurable_fst).prodMk (hΦ.snd.comp measurable_snd.fst)).prodMk
          (hΦ.snd.comp measurable_snd.snd.fst)).prodMk
          (hΦ.snd.comp measurable_snd.snd.snd.fst)).prodMk
          (hΦ.snd.comp measurable_snd.snd.snd.snd.fst)).prodMk
          (hΦ_ch.snd.comp measurable_snd.snd.snd.snd.snd))) hΦ_Y)
    hc123456 h5
  let reL : ((((((ℝ × (Fin k → ℝ)) × (ℝ × (Fin k → ℝ × ℝ))) × (ℝ × (Fin k → ℝ × ℝ)))
        × (ℝ × (Fin k → ℝ × ℝ))) × (ℝ × (Fin k → ℝ × ℝ))) × (ℝ × (Fin k → ℝ × ℝ)))
        × (Fin k → Bool)
      → (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)
        × (Fin k → ℝ × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × Bool) := fun p =>
    ((p.1.1.1.1.1.1.1, p.1.1.1.1.1.2.1, p.1.1.1.1.2.1, p.1.1.1.2.1, p.1.1.2.1, p.1.2.1),
     fun j => (p.1.1.1.1.1.1.2 j, p.1.1.1.1.1.2.2 j, p.1.1.1.1.2.2 j, p.1.1.1.2.2 j,
       p.1.1.2.2 j, p.1.2.2 j, p.2 j))
  let reR : (((((ℝ × (ℝ × ℝ)) × (ℝ × ℝ)) × (ℝ × ℝ)) × (ℝ × ℝ)) × (ℝ × ℝ)) × Bool
      → ℝ × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × Bool := fun p =>
    (p.1.1.1.1.1.1, p.1.1.1.1.1.2, p.1.1.1.1.2, p.1.1.1.2, p.1.1.2, p.1.2, p.2)
  have hreL : Measurable reL :=
    (measurable_fst.fst.fst.fst.fst.fst.fst.prodMk
      (measurable_fst.fst.fst.fst.fst.snd.fst.prodMk
      (measurable_fst.fst.fst.fst.snd.fst.prodMk
      (measurable_fst.fst.fst.snd.fst.prodMk
      (measurable_fst.fst.snd.fst.prodMk measurable_fst.snd.fst))))).prodMk
    (measurable_pi_iff.mpr fun j =>
      ((measurable_pi_apply j).comp measurable_fst.fst.fst.fst.fst.fst.snd).prodMk
      (((measurable_pi_apply j).comp measurable_fst.fst.fst.fst.fst.snd.snd).prodMk
      (((measurable_pi_apply j).comp measurable_fst.fst.fst.fst.snd.snd).prodMk
      (((measurable_pi_apply j).comp measurable_fst.fst.fst.snd.snd).prodMk
      (((measurable_pi_apply j).comp measurable_fst.fst.snd.snd).prodMk
      (((measurable_pi_apply j).comp measurable_fst.snd.snd).prodMk
        ((measurable_pi_apply j).comp measurable_snd)))))))
  have hreR : Measurable reR :=
    measurable_fst.fst.fst.fst.fst.fst.prodMk (measurable_fst.fst.fst.fst.fst.snd.prodMk
      (measurable_fst.fst.fst.fst.snd.prodMk (measurable_fst.fst.fst.snd.prodMk
        (measurable_fst.fst.snd.prodMk (measurable_fst.snd.prodMk measurable_snd)))))
  refine (hcAll.comp hreL hreR).congr (Eventually.of_forall fun ω => ?_)
    (Eventually.of_forall fun ω => ?_)
  · simp only [Function.comp_apply, reL, Φ_dev, Φ_Y, Φ_ch, Φ,
      epPathSummary_eq hX₁ t₀ hWs_pos.le k, epPathSummary_eq hX₂ t₀ hWs_pos.le k,
      epPathSummary_eq hX₃ t₀ hWs_pos.le k, epPathSummary_eq hX₄ t₀ hWs_pos.le k,
      epPathSummary_eq hX₅ t₀ hWs_pos.le k]; rfl
  · simp only [Function.comp_apply, reR, Φ_dev, Φ_Y, Φ_ch, Φ,
      epPathSummary_eq hX₁ t₀ hWs_pos.le k, epPathSummary_eq hX₂ t₀ hWs_pos.le k,
      epPathSummary_eq hX₃ t₀ hWs_pos.le k, epPathSummary_eq hX₄ t₀ hWs_pos.le k,
      epPathSummary_eq hX₅ t₀ hWs_pos.le k]; rfl

/-- 7-way probability factorization for a quiet-slot success event in the 6-queue bound. -/
private theorem fixedCap_fiveQueue_succ_fac {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V0 : Ω → ℕ → ℝ} {X₁ X₂ X₃ X₄ X₅ : Ω → Time → ℝ} {Y₁ : Ω → ℕ → Bool}
    (hpart_12 : IndepFun V0 X₁ P)
    (hpart_12_3 : IndepFun (fun ω => (V0 ω, X₁ ω)) X₂ P)
    (hpart_123_4 : IndepFun (fun ω => ((V0 ω, X₁ ω), X₂ ω)) X₃ P)
    (hpart_1234_5 : IndepFun (fun ω => (((V0 ω, X₁ ω), X₂ ω), X₃ ω)) X₄ P)
    (hpart_12345_6 : IndepFun (fun ω => ((((V0 ω, X₁ ω), X₂ ω), X₃ ω), X₄ ω)) X₅ P)
    (hY₁_ind : IndepFun (fun ω => (V0 ω, X₁ ω, X₂ ω, X₃ ω, X₄ ω, X₅ ω)) Y₁ P)
    {f_J : (ℕ → ℝ) → ℝ} (hf_J : Measurable f_J)
    {f_Δ f_Δ₅ : (Time → ℝ) → ℝ} (hf_Δ : Measurable f_Δ) (hf_Δ₅ : Measurable f_Δ₅)
    (B_dev : ℝ) (b_k : ℕ) :
    P {ω | f_J (V0 ω) ≤ B_dev ∧ f_Δ (X₁ ω) = 0 ∧ f_Δ (X₂ ω) = 0
        ∧ f_Δ (X₃ ω) = 0 ∧ f_Δ (X₄ ω) = 0 ∧ f_Δ₅ (X₅ ω) = 0 ∧ Y₁ ω b_k = false}
      = P {ω | f_J (V0 ω) ≤ B_dev} * P {ω | f_Δ (X₁ ω) = 0}
        * P {ω | f_Δ (X₂ ω) = 0} * P {ω | f_Δ (X₃ ω) = 0}
        * P {ω | f_Δ (X₄ ω) = 0} * P {ω | f_Δ₅ (X₅ ω) = 0} * P {ω | Y₁ ω b_k = false} := by
  have h12 := (hpart_12.comp hf_J hf_Δ).measure_inter_preimage_eq_mul
    (Set.Iic B_dev) {0} measurableSet_Iic (measurableSet_singleton 0)
  have h123 := (hpart_12_3.comp (hf_J.prodMap hf_Δ) hf_Δ).measure_inter_preimage_eq_mul
    (Set.Iic B_dev ×ˢ {0}) {0} (measurableSet_Iic.prod (measurableSet_singleton 0))
    (measurableSet_singleton 0)
  have h1234 := (hpart_123_4.comp ((hf_J.prodMap hf_Δ).prodMap hf_Δ)
    hf_Δ).measure_inter_preimage_eq_mul ((Set.Iic B_dev ×ˢ {0}) ×ˢ {0}) {0}
    ((measurableSet_Iic.prod (measurableSet_singleton 0)).prod (measurableSet_singleton 0))
    (measurableSet_singleton 0)
  have h12345 := (hpart_1234_5.comp (((hf_J.prodMap hf_Δ).prodMap hf_Δ).prodMap hf_Δ)
    hf_Δ).measure_inter_preimage_eq_mul (((Set.Iic B_dev ×ˢ {0}) ×ˢ {0}) ×ˢ {0}) {0}
    (((measurableSet_Iic.prod (measurableSet_singleton 0)).prod
      (measurableSet_singleton 0)).prod (measurableSet_singleton 0))
    (measurableSet_singleton 0)
  have h123456 := (hpart_12345_6.comp ((((hf_J.prodMap hf_Δ).prodMap hf_Δ).prodMap hf_Δ).prodMap
    hf_Δ) hf_Δ₅).measure_inter_preimage_eq_mul ((((Set.Iic B_dev ×ˢ {0}) ×ˢ {0}) ×ˢ {0}) ×ˢ {0}) {0}
    ((((measurableSet_Iic.prod (measurableSet_singleton 0)).prod
      (measurableSet_singleton 0)).prod (measurableSet_singleton 0)).prod
      (measurableSet_singleton 0)) (measurableSet_singleton 0)
  have h1234567 := (hY₁_ind.comp
    (show Measurable fun p : (ℕ → ℝ) × (Time → ℝ) × (Time → ℝ) × (Time → ℝ)
          × (Time → ℝ) × (Time → ℝ) =>
        (((((f_J p.1, f_Δ p.2.1), f_Δ p.2.2.1), f_Δ p.2.2.2.1), f_Δ p.2.2.2.2.1),
          f_Δ₅ p.2.2.2.2.2) from
      (((((hf_J.comp measurable_fst).prodMk (hf_Δ.comp measurable_snd.fst)).prodMk
        (hf_Δ.comp measurable_snd.snd.fst)).prodMk
        (hf_Δ.comp measurable_snd.snd.snd.fst)).prodMk
        (hf_Δ.comp measurable_snd.snd.snd.snd.fst)).prodMk
        (hf_Δ₅.comp measurable_snd.snd.snd.snd.snd))
    (measurable_pi_apply b_k)).measure_inter_preimage_eq_mul
    (((((Set.Iic B_dev ×ˢ {0}) ×ˢ {0}) ×ˢ {0}) ×ˢ {0}) ×ˢ {0}) {false}
    (((((measurableSet_Iic.prod (measurableSet_singleton 0)).prod
      (measurableSet_singleton 0)).prod (measurableSet_singleton 0)).prod
      (measurableSet_singleton 0)).prod (measurableSet_singleton 0)) (measurableSet_singleton false)
  dsimp only [Function.comp_def, Prod.map] at h12 h123 h1234 h12345 h123456 h1234567
  have heq : {ω | f_J (V0 ω) ≤ B_dev ∧ f_Δ (X₁ ω) = 0 ∧ f_Δ (X₂ ω) = 0
        ∧ f_Δ (X₃ ω) = 0 ∧ f_Δ (X₄ ω) = 0 ∧ f_Δ₅ (X₅ ω) = 0 ∧ Y₁ ω b_k = false}
      = ((fun ω => (((((f_J (V0 ω), f_Δ (X₁ ω)), f_Δ (X₂ ω)), f_Δ (X₃ ω)),
            f_Δ (X₄ ω)), f_Δ₅ (X₅ ω)))
          ⁻¹' (((((Set.Iic B_dev ×ˢ {0}) ×ˢ {0}) ×ˢ {0}) ×ˢ {0}) ×ˢ {0}))
        ∩ ((fun ω => Y₁ ω b_k) ⁻¹' {false}) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod,
      Set.mem_Iic, Set.mem_singleton_iff]; tauto
  rw [heq, h1234567]
  have e5 : (fun ω => (((((f_J (V0 ω), f_Δ (X₁ ω)), f_Δ (X₂ ω)), f_Δ (X₃ ω)),
        f_Δ (X₄ ω)), f_Δ₅ (X₅ ω)))
      ⁻¹' (((((Set.Iic B_dev ×ˢ {0}) ×ˢ {0}) ×ˢ {0}) ×ˢ {0}) ×ˢ {0})
      = (fun ω => ((((f_J (V0 ω), f_Δ (X₁ ω)), f_Δ (X₂ ω)), f_Δ (X₃ ω)), f_Δ (X₄ ω)))
          ⁻¹' ((((Set.Iic B_dev ×ˢ {0}) ×ˢ {0}) ×ˢ {0}) ×ˢ {0})
        ∩ ((fun ω => f_Δ₅ (X₅ ω)) ⁻¹' {0}) := rfl
  have e4 : (fun ω => ((((f_J (V0 ω), f_Δ (X₁ ω)), f_Δ (X₂ ω)), f_Δ (X₃ ω)), f_Δ (X₄ ω)))
      ⁻¹' ((((Set.Iic B_dev ×ˢ {0}) ×ˢ {0}) ×ˢ {0}) ×ˢ {0})
      = (fun ω => (((f_J (V0 ω), f_Δ (X₁ ω)), f_Δ (X₂ ω)), f_Δ (X₃ ω)))
          ⁻¹' (((Set.Iic B_dev ×ˢ {0}) ×ˢ {0}) ×ˢ {0})
        ∩ ((fun ω => f_Δ (X₄ ω)) ⁻¹' {0}) := rfl
  have e3 : (fun ω => (((f_J (V0 ω), f_Δ (X₁ ω)), f_Δ (X₂ ω)), f_Δ (X₃ ω)))
      ⁻¹' (((Set.Iic B_dev ×ˢ {0}) ×ˢ {0}) ×ˢ {0})
      = (fun ω => ((f_J (V0 ω), f_Δ (X₁ ω)), f_Δ (X₂ ω)))
          ⁻¹' ((Set.Iic B_dev ×ˢ {0}) ×ˢ {0}) ∩ ((fun ω => f_Δ (X₃ ω)) ⁻¹' {0}) := rfl
  have e2 : (fun ω => ((f_J (V0 ω), f_Δ (X₁ ω)), f_Δ (X₂ ω)))
      ⁻¹' ((Set.Iic B_dev ×ˢ {0}) ×ˢ {0})
      = (fun ω => (f_J (V0 ω), f_Δ (X₁ ω)))
          ⁻¹' (Set.Iic B_dev ×ˢ {0}) ∩ ((fun ω => f_Δ (X₂ ω)) ⁻¹' {0}) := rfl
  have e1 : (fun ω => (f_J (V0 ω), f_Δ (X₁ ω))) ⁻¹' (Set.Iic B_dev ×ˢ {0})
      = ((fun ω => f_J (V0 ω)) ⁻¹' Set.Iic B_dev) ∩ ((fun ω => f_Δ (X₁ ω)) ⁻¹' {0}) := rfl
  rw [e5, h123456, e4, h12345, e3, h1234, e2, h123, e1, h12]; rfl

/-- **Fixed-oscillator 6-queue + drop Foster–Lyapunov exponential tail:**
there exist universal constants `W_drain ≥ 1`, `B_dev ≥ 0`, `η > 0` (independent of
`(b₀, capEnd) ∈ GoodCap m`) such that for EVERY `(b₀, capEnd)` with `GoodCap m capEnd`
and EVERY `M_ep : ℕ`, the probability that all `M_ep` episodes fail to produce a
zero-backlog, zero-outage, zero-storm, zero-channel-storm, un-dropped block release
`q_j ≤ capEnd b₀ + (j + 1) * W_step` is at most `ENNReal.ofReal (2 * Real.exp (-η * M_ep))`. -/
private theorem fixedCap_fiveQueue_quiet_slot_exp_tail [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) {θ M θd Md : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M)
    (hsubS : SubExpLaw (f.stormLaw m.sender) θ M) (hstS : f.stormRate m.sender * (M - 1) ≤ θ)
    (hsubC : SubExpLaw f.channelStormLaw θ M) (hstC : f.channelStormRate * (M - 1) ≤ θ)
    (hdev : SubExpLaw (f.deviceJitterLaw none) θd Md) (a b_h : H) (ha : a = m.sender)
    {Y₁ : Ω → ℕ → Bool}
    (hY₁_law : HasLaw Y₁ (Measure.infinitePi fun _ : ℕ => dropLaw (f.lossProbability a b_h)) P)
    (hY₁_ind : IndepFun
      (fun ω => ((D ω).deviceJitter none, (D ω).hostPaused a,
        (D ω).linkPaused a b_h, (D ω).outage a b_h, (D ω).mediumStorm a, (D ω).channelStorm))
      Y₁ P) :
    ∃ (W_drain B_dev η : ℝ), 1 ≤ W_drain ∧ 0 ≤ B_dev ∧ 0 < η ∧
      let W_step := W_drain + capBlockSpanHi m + B_dev
      ∀ (b₀ : ℕ) (capEnd : ℕ → ℝ), GoodCap m capEnd → ∀ M_ep : ℕ,
        P {ω | ∀ j < M_ep,
            let b := epBlock W_drain W_step b₀ capEnd j
            let q := fifoMax (fun b' => capEnd b' + (D ω).deviceJitter none b') b
            ¬ (q ≤ capEnd b₀ + ((j + 1 : ℕ) : ℝ) * W_step
              ∧ backlogM ((D ω).hostPaused a) q = 0
              ∧ backlogM ((D ω).linkPaused a b_h) q = 0
              ∧ backlogM ((D ω).outage a b_h) q = 0
              ∧ backlogM ((D ω).mediumStorm a) q = 0
              ∧ backlogM (D ω).channelStorm (q + (1 / 2) * f.roundTrip m.sender m.sender) = 0
              ∧ Y₁ ω b = false)}
          ≤ ENNReal.ofReal (2 * Real.exp (-η * (M_ep : ℝ))) := by
  have hsubSa : SubExpLaw (f.stormLaw a) θ M := ha ▸ hsubS
  have hstSa : f.stormRate a * (M - 1) ≤ θ := ha ▸ hstS
  set c_ch : ℝ := (1 / 2) * f.roundTrip m.sender m.sender
  have _ := hD.prob
  have hθ2 : 0 < θ / 2 := half_pos (hsub.host a).θ_pos
  have hθd : 0 < θd := hdev.θ_pos
  have hδlo : 0 < capBlockSpanLo m := capBlockSpanLo_pos m
  obtain ⟨M₁', hsub₁', hst₁'⟩ := subExpLaw_half_strict (hsub.host a) (f.hostPauseRate_nonneg a)
    (hst.host a)
  obtain ⟨M₂', hsub₂', hst₂'⟩ := subExpLaw_half_strict (hsub.link a b_h)
    (f.linkPauseRate_nonneg a b_h) (hst.link a b_h)
  obtain ⟨M₃', hsub₃', hst₃'⟩ := subExpLaw_half_strict (hsub.outage a b_h)
    (f.outageRate_nonneg a b_h) (hst.outage a b_h)
  obtain ⟨M₄', hsub₄', hst₄'⟩ := subExpLaw_half_strict hsubSa (f.stormRate_nonneg a) hstSa
  obtain ⟨M₅', hsub₅', hst₅'⟩ := subExpLaw_half_strict hsubC f.channelStormRate_nonneg hstC
  set δ : ℝ := min (θ / 2 - f.hostPauseRate a * (M₁' - 1))
    (min (θ / 2 - f.linkPauseRate a b_h * (M₂' - 1))
      (min (θ / 2 - f.outageRate a b_h * (M₃' - 1))
        (min (θ / 2 - f.stormRate a * (M₄' - 1)) (θ / 2 - f.channelStormRate * (M₅' - 1)))))
  have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hst₁')
    (lt_min (sub_pos.mpr hst₂')
      (lt_min (sub_pos.mpr hst₃') (lt_min (sub_pos.mpr hst₄') (sub_pos.mpr hst₅'))))
  have h1r_pos : 0 < 1 - Real.exp (-θd * capBlockSpanLo m) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hMd_pos : 0 < Md := by
    have _ := hdev.prob
    have h0 : (1 : ℝ) ≤ ∫ x, Real.exp (θd * x) ∂(f.deviceJitterLaw none) := by
      have hae : ∀ᵐ x ∂(f.deviceJitterLaw none), (1 : ℝ) ≤ Real.exp (θd * x) := by
        have hnn : ∀ᵐ x ∂(f.deviceJitterLaw none), ¬ x < 0 :=
          ae_iff.mpr (by simpa [Set.Iio] using hdev.nonneg)
        filter_upwards [hnn] with x hx; exact Real.one_le_exp (mul_nonneg hθd.le (not_lt.mp hx))
      calc (1 : ℝ) = ∫ _, (1 : ℝ) ∂(f.deviceJitterLaw none) := by simp
        _ ≤ ∫ x, Real.exp (θd * x) ∂(f.deviceJitterLaw none) :=
            integral_mono_ae (integrable_const 1) hdev.integrable hae
    linarith [hdev.mgf_le]
  set K_d : ℝ := Md / (1 - Real.exp (-θd * capBlockSpanLo m))
  have hKd_pos : 0 < K_d := div_pos hMd_pos h1r_pos
  set B_dev : ℝ := max 0 (Real.log (2 * K_d) / θd)
  have hBd0 : 0 ≤ B_dev := le_max_left _ _
  have hBd_tail : K_d * Real.exp (-θd * B_dev) ≤ 1 / 2 := by
    have h1 : Real.log (2 * K_d) ≤ θd * B_dev := by
      linarith [(div_le_iff₀ hθd).mp (le_max_right (0 : ℝ) (Real.log (2 * K_d) / θd))]
    have h2 : 2 * K_d ≤ Real.exp (θd * B_dev) := by
      rw [← Real.exp_log (by linarith : 0 < 2 * K_d)]; exact Real.exp_le_exp.mpr h1
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; linarith
  set R_thr : ℝ := 4 * (K_d + 10)
  have hR_pos : 0 < R_thr := by linarith
  set θ_min : ℝ := min θd (θ / 2)
  have hθm_pos : 0 < θ_min := lt_min hθd hθ2
  set W_drain : ℝ := max 1 (max (Real.log 4 / min θd δ) (Real.log R_thr / θ_min))
  have hWd1 : 1 ≤ W_drain := le_max_left _ _
  have hWd_exp : ∀ c > 0, min θd δ ≤ c → Real.exp (-c * W_drain) ≤ 1 / 4 := fun c _ hc => by
    have hm : 0 < min θd δ := lt_min hθd hδ_pos
    have hlog_le : Real.log 4 / min θd δ ≤ W_drain :=
      (le_max_left (Real.log 4 / min θd δ) (Real.log R_thr / θ_min)).trans (le_max_right 1 _)
    have h1 : Real.log 4 ≤ min θd δ * W_drain := by linarith [(div_le_iff₀ hm).mp hlog_le]
    have h2 : Real.log 4 ≤ c * W_drain := h1.trans (mul_le_mul_of_nonneg_right hc (by linarith))
    have h3 : (4 : ℝ) ≤ Real.exp (c * W_drain) := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 4)]; exact Real.exp_le_exp.mpr h2
    rw [neg_mul, Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by norm_num; exact h3)
  have hWd_d : Real.exp (-θd * W_drain) ≤ 1 / 4 := hWd_exp θd hθd (min_le_left _ _)
  have hWd_ep : Real.exp (-δ * W_drain) ≤ 1 / 4 := hWd_exp δ hδ_pos (min_le_right _ _)
  have hR_le_exp : R_thr ≤ Real.exp (θ_min * W_drain) := by
    have hlog_le : Real.log R_thr / θ_min ≤ W_drain :=
      (le_max_right (Real.log 4 / min θd δ) (Real.log R_thr / θ_min)).trans (le_max_right 1 _)
    have h1 : Real.log R_thr ≤ θ_min * W_drain := by linarith [(div_le_iff₀ hθm_pos).mp hlog_le]
    rw [← Real.exp_log hR_pos]; exact Real.exp_le_exp.mpr h1
  set W_step : ℝ := W_drain + capBlockSpanHi m + B_dev
  have hWs_ge : W_drain ≤ W_step := by linarith [capBlockSpanHi_pos m]
  have hWs_pos : 0 < W_step := by linarith
  set q_loss : ℝ := f.lossProbability a b_h
  have hq0 : 0 ≤ q_loss := f.lossProbability_nonneg a b_h
  have hq1 : q_loss < 1 := f.lossProbability_lt_one a b_h
  set rateSum : ℝ :=
    f.hostPauseRate a + f.linkPauseRate a b_h + f.outageRate a b_h + f.stormRate a
      + f.channelStormRate
  have hrS0 : 0 ≤ rateSum := add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (f.hostPauseRate_nonneg a) (f.linkPauseRate_nonneg a b_h)) (f.outageRate_nonneg a b_h))
    (f.stormRate_nonneg a)) f.channelStormRate_nonneg
  set p_succ : ℝ := (1 / 2) * (1 - q_loss) * Real.exp (-rateSum * W_step)
  have hp_pos : 0 < p_succ :=
    mul_pos (mul_pos (by norm_num) (sub_pos.mpr hq1)) (Real.exp_pos _)
  have hp_le_half : p_succ ≤ 1 / 2 := by
    have h3 : (1 - q_loss) * Real.exp (-rateSum * W_step) ≤ 1 * 1 :=
      mul_le_mul (by linarith) (Real.exp_le_one_iff.mpr (by nlinarith)) (Real.exp_pos _).le (by
        norm_num)
    show (1 / 2) * (1 - q_loss) * Real.exp (-rateSum * W_step) ≤ 1 / 2
    rw [mul_assoc]; linarith
  set ε : ℝ := p_succ / R_thr
  have hε_pos : 0 < ε := div_pos hp_pos hR_pos
  set η : ℝ := p_succ / 4
  refine ⟨W_drain, B_dev, η, hWd1, hBd0, div_pos hp_pos (by norm_num), ?_⟩
  dsimp only
  intro b₀ capEnd hgood M_ep
  let t₀ : ℝ := capEnd b₀
  let bIdx : ℕ → ℕ := fun j => epBlock W_drain W_step b₀ capEnd j
  let bPrev : ℕ → ℕ := fun j => epPrevBlock W_drain W_step b₀ capEnd j
  let τ_prev : ℕ → ℝ := fun j => t₀ + (j : ℝ) * W_step
  let τ : ℕ → ℝ := fun j => t₀ + ((j + 1 : ℕ) : ℝ) * W_step
  have hτ_eq : ∀ j, τ j = τ_prev j + W_step := fun j => by simp only [τ, τ_prev]; push_cast; ring
  let X₁ : Ω → ℝ → ℝ := fun ω => (D ω).hostPaused a
  let X₂ : Ω → ℝ → ℝ := fun ω => (D ω).linkPaused a b_h
  let X₃ : Ω → ℝ → ℝ := fun ω => (D ω).outage a b_h
  let X₄ : Ω → ℝ → ℝ := fun ω => (D ω).mediumStorm a
  let X₅ : Ω → ℝ → ℝ := fun ω => shiftChPath c_ch (D ω).channelStorm
  have hX₁ := streaming_hostPaused_episode hD a
  have hX₂ := streaming_linkPaused_episode hD a b_h
  have hX₃ := streaming_outage_episode hD a b_h
  have hX₄ := streaming_mediumStorm_episode hD a
  have hX₅ := streaming_channelStorm_shift_episode hD c_ch
  let C₀_dom : Ω → ℝ := fun ω =>
    (Finset.Icc 0 b₀).fold max 0 fun b' =>
      (D ω).deviceJitter none b' - ((b₀ - b' : ℕ) : ℝ) * capBlockSpanLo m
  let J : ℕ → Ω → ℝ := fun j ω =>
    (Finset.Icc (bPrev j + 1) (bIdx j)).fold max 0 fun b' =>
      (D ω).deviceJitter none b' - ((bIdx j - b' : ℕ) : ℝ) * capBlockSpanLo m
  let Z₀ : Ω → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ := fun ω =>
    (C₀_dom ω, backlogM (X₁ ω) t₀, backlogM (X₂ ω) t₀, backlogM (X₃ ω) t₀,
      backlogM (X₄ ω) t₀, backlogM (X₅ ω) t₀)
  let E : ℕ → Ω → ℝ × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × Bool := fun j ω =>
    (J j ω,
      (X₁ ω (τ j) - X₁ ω (τ_prev j), backlogH (X₁ ω) W_step (τ j)),
      (X₂ ω (τ j) - X₂ ω (τ_prev j), backlogH (X₂ ω) W_step (τ j)),
      (X₃ ω (τ j) - X₃ ω (τ_prev j), backlogH (X₃ ω) W_step (τ j)),
      (X₄ ω (τ j) - X₄ ω (τ_prev j), backlogH (X₄ ω) W_step (τ j)),
      (X₅ ω (τ j) - X₅ ω (τ_prev j), backlogH (X₅ ω) W_step (τ j)),
      Y₁ ω (bIdx j))
  let step : (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)
      → (ℝ × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × Bool)
      → (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) := fun z e =>
    (max (z.1 - W_drain) e.1,
     max (z.2.1 + e.2.1.1 - W_step) e.2.1.2,
     max (z.2.2.1 + e.2.2.1.1 - W_step) e.2.2.1.2,
     max (z.2.2.2.1 + e.2.2.2.1.1 - W_step) e.2.2.2.1.2,
     max (z.2.2.2.2.1 + e.2.2.2.2.1.1 - W_step) e.2.2.2.2.1.2,
     max (z.2.2.2.2.2 + e.2.2.2.2.2.1.1 - W_step) e.2.2.2.2.2.1.2)
  let fail : (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)
      → (ℝ × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × Bool) → Prop :=
    fun z e =>
      ¬ (z.1 ≤ W_drain ∧ z.2.1 ≤ W_drain ∧ z.2.2.1 ≤ W_drain ∧ z.2.2.2.1 ≤ W_drain
        ∧ z.2.2.2.2.1 ≤ W_drain ∧ z.2.2.2.2.2 ≤ W_drain ∧ e.1 ≤ B_dev ∧ e.2.1.1 = 0
        ∧ e.2.2.1.1 = 0 ∧ e.2.2.2.1.1 = 0 ∧ e.2.2.2.2.1.1 = 0 ∧ e.2.2.2.2.2.1.1 = 0
        ∧ e.2.2.2.2.2.2 = false)
  let V : (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) → ℝ≥0∞ := fun z =>
    ENNReal.ofReal ε * (ENNReal.ofReal (Real.exp (θd * z.1))
      + ENNReal.ofReal (Real.exp ((θ / 2) * z.2.1))
      + ENNReal.ofReal (Real.exp ((θ / 2) * z.2.2.1))
      + ENNReal.ofReal (Real.exp ((θ / 2) * z.2.2.2.1))
      + ENNReal.ofReal (Real.exp ((θ / 2) * z.2.2.2.2.1))
      + ENNReal.ofReal (Real.exp ((θ / 2) * z.2.2.2.2.2)))
  have hC₀_m : AEMeasurable C₀_dom P :=
    (measurable_finset_fold_max_zero _ fun b' _ => (measurable_pi_apply b').sub measurable_const)
      |>.comp_aemeasurable (hD.deviceJitter_law none).aemeasurable
  have hJ_m : ∀ j, AEMeasurable (J j) P := fun j =>
    (measurable_finset_fold_max_zero _ fun b' _ => (measurable_pi_apply b').sub measurable_const)
      |>.comp_aemeasurable (hD.deviceJitter_law none).aemeasurable
  have hB_m : ∀ {rate μ X} (_ : EpisodeProcess rate μ X P) (t : ℝ),
      AEMeasurable (fun ω => backlogM (X ω) t) P := by
    intro rate μ X hX t
    rw [show (fun ω => backlogM (X ω) t)
        = fun ω => ⨆ q : {q : ℚ // 0 ≤ q}, X ω t - X ω (t - (q : ℚ)) - (q : ℚ) from
      funext fun ω => backlogM_eq_iSup (hX.rightContinuous ω) t]
    exact AEMeasurable.iSup fun _ =>
      ((hX.aemeasurable_eval t).sub (hX.aemeasurable_eval _)).sub_const _
  have hH_m : ∀ {rate μ X} (_ : EpisodeProcess rate μ X P) (t : ℝ),
      AEMeasurable (fun ω => backlogH (X ω) W_step t) P := by
    intro rate μ X hX t
    rw [show (fun ω => backlogH (X ω) W_step t)
        = fun ω => ⨆ q : WindowOffset W_step, X ω t - X ω (t - (q.1 : ℚ)) - (q.1 : ℚ) from
      funext fun ω => backlogH_eq_iSup (hX.monotone ω) (hX.rightContinuous ω) hWs_pos.le t]
    exact AEMeasurable.iSup fun _ =>
      ((hX.aemeasurable_eval t).sub (hX.aemeasurable_eval _)).sub_const _
  have hZ₀_m : AEMeasurable Z₀ P :=
    hC₀_m.prodMk ((hB_m hX₁ t₀).prodMk ((hB_m hX₂ t₀).prodMk
      ((hB_m hX₃ t₀).prodMk ((hB_m hX₄ t₀).prodMk (hB_m hX₅ t₀)))))
  have hE_m : ∀ j, AEMeasurable (E j) P := fun j =>
    (hJ_m j).prodMk
      ((((hX₁.aemeasurable_eval (τ j)).sub (hX₁.aemeasurable_eval (τ_prev j))).prodMk (hH_m hX₁ (τ
        j))).prodMk
      ((((hX₂.aemeasurable_eval (τ j)).sub (hX₂.aemeasurable_eval (τ_prev j))).prodMk (hH_m hX₂ (τ
        j))).prodMk
      ((((hX₃.aemeasurable_eval (τ j)).sub (hX₃.aemeasurable_eval (τ_prev j))).prodMk (hH_m hX₃ (τ
        j))).prodMk
      ((((hX₄.aemeasurable_eval (τ j)).sub (hX₄.aemeasurable_eval (τ_prev j))).prodMk (hH_m hX₄ (τ
        j))).prodMk
      ((((hX₅.aemeasurable_eval (τ j)).sub (hX₅.aemeasurable_eval (τ_prev j))).prodMk (hH_m hX₅ (τ
        j))).prodMk
      ((measurable_pi_apply (bIdx j)).comp_aemeasurable hY₁_law.aemeasurable))))))
  have hstep_m : Measurable (Function.uncurry step) :=
    (((measurable_fst.fst.sub measurable_const).max measurable_snd.fst).prodMk
    ((((measurable_fst.snd.fst.add measurable_snd.snd.fst.fst).sub measurable_const).max
      measurable_snd.snd.fst.snd).prodMk
    ((((measurable_fst.snd.snd.fst.add measurable_snd.snd.snd.fst.fst).sub measurable_const).max
      measurable_snd.snd.snd.fst.snd).prodMk
    ((((measurable_fst.snd.snd.snd.fst.add measurable_snd.snd.snd.snd.fst.fst).sub
      measurable_const).max measurable_snd.snd.snd.snd.fst.snd).prodMk
    ((((measurable_fst.snd.snd.snd.snd.fst.add measurable_snd.snd.snd.snd.snd.fst.fst).sub
      measurable_const).max measurable_snd.snd.snd.snd.snd.fst.snd).prodMk
    (((measurable_fst.snd.snd.snd.snd.snd.add measurable_snd.snd.snd.snd.snd.snd.fst.fst).sub
      measurable_const).max measurable_snd.snd.snd.snd.snd.snd.fst.snd))))))
  have hm_exp : ∀ c : ℝ, Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (c * x)) := fun c =>
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
  have hmV_0 : Measurable fun w : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => ENNReal.ofReal (Real.exp (θd * w.1)) :=
    (hm_exp θd).comp measurable_fst
  have hmV_1 : Measurable fun w : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
      ENNReal.ofReal (Real.exp ((θ / 2) * w.2.1)) :=
    (hm_exp (θ / 2)).comp measurable_snd.fst
  have hmV_2 : Measurable fun w : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
      ENNReal.ofReal (Real.exp ((θ / 2) * w.2.2.1)) :=
    (hm_exp (θ / 2)).comp measurable_snd.snd.fst
  have hmV_3 : Measurable fun w : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
      ENNReal.ofReal (Real.exp ((θ / 2) * w.2.2.2.1)) :=
    (hm_exp (θ / 2)).comp measurable_snd.snd.snd.fst
  have hmV_4 : Measurable fun w : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
      ENNReal.ofReal (Real.exp ((θ / 2) * w.2.2.2.2.1)) :=
    (hm_exp (θ / 2)).comp measurable_snd.snd.snd.snd.fst
  have hmV_5 : Measurable fun w : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
      ENNReal.ofReal (Real.exp ((θ / 2) * w.2.2.2.2.2)) :=
    (hm_exp (θ / 2)).comp measurable_snd.snd.snd.snd.snd
  have hmV_01 : Measurable fun w : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
      ENNReal.ofReal (Real.exp (θd * w.1)) + ENNReal.ofReal (Real.exp ((θ / 2) * w.2.1)) :=
    hmV_0.add hmV_1
  have hmV_012 : Measurable fun w : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
      ENNReal.ofReal (Real.exp (θd * w.1)) + ENNReal.ofReal (Real.exp ((θ / 2) * w.2.1))
        + ENNReal.ofReal (Real.exp ((θ / 2) * w.2.2.1)) :=
    hmV_01.add hmV_2
  have hmV_0123 : Measurable fun w : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
      ENNReal.ofReal (Real.exp (θd * w.1)) + ENNReal.ofReal (Real.exp ((θ / 2) * w.2.1))
        + ENNReal.ofReal (Real.exp ((θ / 2) * w.2.2.1))
        + ENNReal.ofReal (Real.exp ((θ / 2) * w.2.2.2.1)) :=
    hmV_012.add hmV_3
  have hmV_01234 : Measurable fun w : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
      ENNReal.ofReal (Real.exp (θd * w.1)) + ENNReal.ofReal (Real.exp ((θ / 2) * w.2.1))
        + ENNReal.ofReal (Real.exp ((θ / 2) * w.2.2.1))
        + ENNReal.ofReal (Real.exp ((θ / 2) * w.2.2.2.1))
        + ENNReal.ofReal (Real.exp ((θ / 2) * w.2.2.2.2.1)) :=
    hmV_0123.add hmV_4
  have hmV_012345 : Measurable fun w : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
      ENNReal.ofReal (Real.exp (θd * w.1)) + ENNReal.ofReal (Real.exp ((θ / 2) * w.2.1))
        + ENNReal.ofReal (Real.exp ((θ / 2) * w.2.2.1))
        + ENNReal.ofReal (Real.exp ((θ / 2) * w.2.2.2.1))
        + ENNReal.ofReal (Real.exp ((θ / 2) * w.2.2.2.2.1))
        + ENNReal.ofReal (Real.exp ((θ / 2) * w.2.2.2.2.2)) :=
    hmV_01234.add hmV_5
  have hV_m : Measurable V := measurable_const.mul hmV_012345
  have hfail_m : MeasurableSet
      {p : (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)
          × (ℝ × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × Bool) |
        fail p.1 p.2} := by
    let P_t := (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)
      × (ℝ × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × Bool)
    have hgood_m : MeasurableSet {p : P_t |
        p.1.1 ≤ W_drain ∧ p.1.2.1 ≤ W_drain ∧ p.1.2.2.1 ≤ W_drain ∧ p.1.2.2.2.1 ≤ W_drain
          ∧ p.1.2.2.2.2.1 ≤ W_drain ∧ p.1.2.2.2.2.2 ≤ W_drain ∧ p.2.1 ≤ B_dev ∧ p.2.2.1.1 = 0
          ∧ p.2.2.2.1.1 = 0 ∧ p.2.2.2.2.1.1 = 0 ∧ p.2.2.2.2.2.1.1 = 0 ∧ p.2.2.2.2.2.2.1.1 = 0
          ∧ p.2.2.2.2.2.2.2 = false} := by
      have h1 : MeasurableSet {p : P_t | p.1.1 ≤ W_drain} :=
        measurableSet_le measurable_fst.fst measurable_const
      have h2 : MeasurableSet {p : P_t | p.1.2.1 ≤ W_drain} :=
        measurableSet_le measurable_fst.snd.fst measurable_const
      have h3 : MeasurableSet {p : P_t | p.1.2.2.1 ≤ W_drain} :=
        measurableSet_le measurable_fst.snd.snd.fst measurable_const
      have h4 : MeasurableSet {p : P_t | p.1.2.2.2.1 ≤ W_drain} :=
        measurableSet_le measurable_fst.snd.snd.snd.fst measurable_const
      have h5 : MeasurableSet {p : P_t | p.1.2.2.2.2.1 ≤ W_drain} :=
        measurableSet_le measurable_fst.snd.snd.snd.snd.fst measurable_const
      have h5c : MeasurableSet {p : P_t | p.1.2.2.2.2.2 ≤ W_drain} :=
        measurableSet_le measurable_fst.snd.snd.snd.snd.snd measurable_const
      have h6 : MeasurableSet {p : P_t | p.2.1 ≤ B_dev} :=
        measurableSet_le measurable_snd.fst measurable_const
      have h7 : MeasurableSet {p : P_t | p.2.2.1.1 = 0} :=
        (measurableSet_singleton (0 : ℝ)).preimage measurable_snd.snd.fst.fst
      have h8 : MeasurableSet {p : P_t | p.2.2.2.1.1 = 0} :=
        (measurableSet_singleton (0 : ℝ)).preimage measurable_snd.snd.snd.fst.fst
      have h9 : MeasurableSet {p : P_t | p.2.2.2.2.1.1 = 0} :=
        (measurableSet_singleton (0 : ℝ)).preimage measurable_snd.snd.snd.snd.fst.fst
      have h10 : MeasurableSet {p : P_t | p.2.2.2.2.2.1.1 = 0} :=
        (measurableSet_singleton (0 : ℝ)).preimage measurable_snd.snd.snd.snd.snd.fst.fst
      have h10c : MeasurableSet {p : P_t | p.2.2.2.2.2.2.1.1 = 0} :=
        (measurableSet_singleton (0 : ℝ)).preimage measurable_snd.snd.snd.snd.snd.snd.fst.fst
      have h11 : MeasurableSet {p : P_t | p.2.2.2.2.2.2.2 = false} :=
        (measurableSet_singleton false).preimage measurable_snd.snd.snd.snd.snd.snd.snd
      convert (((((((((((h1.inter h2).inter h3).inter h4).inter h5).inter h5c).inter h6).inter
        h7).inter h8).inter h9).inter h10).inter h10c).inter h11 using 1
      ext p; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
    simpa [fail, Set.compl_def] using hgood_m.compl
  obtain ⟨hpart_12, hpart_12_3, hpart_123_4, hpart_1234_5, hpart_12345_6⟩ :=
    fixedCap_fiveQueue_parts_indep hD a b_h
  have hind : ∀ k, IndepFun (fun ω => (Z₀ ω, fun j : Fin k => E j.val ω)) (E k) P := fun k =>
    fixedCap_fiveQueue_past_indep hD a b_h c_ch hY₁_law hY₁_ind hWd1 hBd0 hgood k
  -- Drift condition for `V`.
  have hdrift : ∀ k (z : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ),
      ∫⁻ ω, (1 + V (step z (E k ω))) * (if fail z (E k ω) then 1 else 0) ∂P
        ≤ ENNReal.ofReal (1 - η) * (1 + V z) := by
    intro k z
    set S_z : ℝ := Real.exp (θd * z.1) + Real.exp ((θ / 2) * z.2.1)
      + Real.exp ((θ / 2) * z.2.2.1) + Real.exp ((θ / 2) * z.2.2.2.1)
      + Real.exp ((θ / 2) * z.2.2.2.2.1) + Real.exp ((θ / 2) * z.2.2.2.2.2)
    have hVz_eq : V z = ENNReal.ofReal (ε * S_z) := by
      simp only [V, S_z]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul hε_pos.le]
    have hV_step : ∫⁻ ω, V (step z (E k ω)) ∂P
        ≤ ENNReal.ofReal (1 / 4) * ENNReal.ofReal (ε * S_z) + ENNReal.ofReal (p_succ / 4) := by
      have hc0 : ∫⁻ ω, ENNReal.ofReal (Real.exp (θd * max (z.1 - W_drain) (J k ω))) ∂P
          ≤ ENNReal.ofReal (1 / 4) * ENNReal.ofReal (Real.exp (θd * z.1)) + ENNReal.ofReal K_d := by
        have hpt : ∀ ω, ENNReal.ofReal (Real.exp (θd * max (z.1 - W_drain) (J k ω)))
            ≤ ENNReal.ofReal (Real.exp (-θd * W_drain) * Real.exp (θd * z.1))
              + ENNReal.ofReal (Real.exp (θd * J k ω)) := fun ω => by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_max_of_nonneg _ _ hθd.le, Real.exp_monotone.map_max]
          refine max_le ?_ (le_add_of_nonneg_left (by positivity))
          rw [show Real.exp (θd * (z.1 - W_drain))
            = Real.exp (-θd * W_drain) * Real.exp (θd * z.1) by
            rw [← Real.exp_add]; congr 1; ring]
          exact le_add_of_nonneg_right (by positivity)
        calc ∫⁻ ω, ENNReal.ofReal (Real.exp (θd * max (z.1 - W_drain) (J k ω))) ∂P
            ≤ ∫⁻ ω, (ENNReal.ofReal (Real.exp (-θd * W_drain) * Real.exp (θd * z.1))
                + ENNReal.ofReal (Real.exp (θd * J k ω))) ∂P := lintegral_mono hpt
          _ = ENNReal.ofReal (Real.exp (-θd * W_drain) * Real.exp (θd * z.1))
                + ∫⁻ ω, ENNReal.ofReal (Real.exp (θd * J k ω)) ∂P := by
              rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
          _ ≤ ENNReal.ofReal (1 / 4) * ENNReal.ofReal (Real.exp (θd * z.1)) + ENNReal.ofReal K_d :=
            by
              refine add_le_add ?_ (lintegral_exp_fifoExcess_le hdev hδlo (hD.deviceJitter_law none)
                (fun ω b => hD.deviceJitter_nonneg ω none b)
                (Nat.succ_le_of_lt (epBlock_spec hgood hWd1 hBd0 b₀ k).1))
              rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
              exact mul_le_mul' (ENNReal.ofReal_le_ofReal hWd_d) le_rfl
      have hc1 : ∫⁻ ω, ENNReal.ofReal (Real.exp ((θ / 2) *
            max (z.2.1 + (X₁ ω (τ k) - X₁ ω (τ_prev k)) - W_step)
              (backlogH (X₁ ω) W_step (τ k)))) ∂P
          ≤ ENNReal.ofReal (1 / 4) * ENNReal.ofReal (Real.exp ((θ / 2) * z.2.1)) + 2 := by
        rw [hτ_eq k]
        exact fixedCap_ep_coord_drift hX₁ (hsub.host a) (hst.host a) hsub₁' hδ_pos
          (min_le_left _ _) hWd_ep hWs_ge hWs_pos (τ_prev k) z.2.1
      have hc2 : ∫⁻ ω, ENNReal.ofReal (Real.exp ((θ / 2) *
            max (z.2.2.1 + (X₂ ω (τ k) - X₂ ω (τ_prev k)) - W_step)
              (backlogH (X₂ ω) W_step (τ k)))) ∂P
          ≤ ENNReal.ofReal (1 / 4) * ENNReal.ofReal (Real.exp ((θ / 2) * z.2.2.1)) + 2 := by
        rw [hτ_eq k]
        exact fixedCap_ep_coord_drift hX₂ (hsub.link a b_h) (hst.link a b_h) hsub₂' hδ_pos
          ((min_le_right _ _).trans (min_le_left _ _)) hWd_ep hWs_ge hWs_pos (τ_prev k) z.2.2.1
      have hc3 : ∫⁻ ω, ENNReal.ofReal (Real.exp ((θ / 2) *
            max (z.2.2.2.1 + (X₃ ω (τ k) - X₃ ω (τ_prev k)) - W_step)
              (backlogH (X₃ ω) W_step (τ k)))) ∂P
          ≤ ENNReal.ofReal (1 / 4) * ENNReal.ofReal (Real.exp ((θ / 2) * z.2.2.2.1)) + 2 := by
        rw [hτ_eq k]
        exact fixedCap_ep_coord_drift hX₃ (hsub.outage a b_h) (hst.outage a b_h) hsub₃' hδ_pos
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
          hWd_ep hWs_ge hWs_pos (τ_prev k) z.2.2.2.1
      have hc4 : ∫⁻ ω, ENNReal.ofReal (Real.exp ((θ / 2) *
            max (z.2.2.2.2.1 + (X₄ ω (τ k) - X₄ ω (τ_prev k)) - W_step)
              (backlogH (X₄ ω) W_step (τ k)))) ∂P
          ≤ ENNReal.ofReal (1 / 4) * ENNReal.ofReal (Real.exp ((θ / 2) * z.2.2.2.2.1)) + 2 := by
        rw [hτ_eq k]
        exact fixedCap_ep_coord_drift hX₄ hsubSa hstSa hsub₄' hδ_pos
          ((min_le_right _ _).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_left _ _))))
          hWd_ep hWs_ge hWs_pos (τ_prev k) z.2.2.2.2.1
      have hc5 : ∫⁻ ω, ENNReal.ofReal (Real.exp ((θ / 2) *
            max (z.2.2.2.2.2 + (X₅ ω (τ k) - X₅ ω (τ_prev k)) - W_step)
              (backlogH (X₅ ω) W_step (τ k)))) ∂P
          ≤ ENNReal.ofReal (1 / 4) * ENNReal.ofReal (Real.exp ((θ / 2) * z.2.2.2.2.2)) + 2 := by
        rw [hτ_eq k]
        exact fixedCap_ep_coord_drift hX₅ hsubC hstC hsub₅' hδ_pos
          ((min_le_right _ _).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_right _ _))))
          hWd_ep hWs_ge hWs_pos (τ_prev k) z.2.2.2.2.2
      have hms : ∀ (g : (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) → ℝ≥0∞), Measurable g →
          AEMeasurable (fun ω => g (step z (E k ω))) P := fun g hg =>
        (hg.comp (hstep_m.comp (measurable_const.prodMk measurable_id))).comp_aemeasurable (hE_m k)
      have hm0 := hms _ hmV_0
      have hm01 := hms _ hmV_01
      have hm012 := hms _ hmV_012
      have hm0123 := hms _ hmV_0123
      have hm01234 := hms _ hmV_01234
      have hm012345 := hms _ hmV_012345
      have h10 : ENNReal.ofReal K_d + 2 + 2 + 2 + 2 + 2 = ENNReal.ofReal (K_d + 10) := by
        rw [ENNReal.ofReal_add hKd_pos.le (by norm_num)]
        have : (2 : ℝ≥0∞) + 2 + 2 + 2 + 2 = ENNReal.ofReal 10 := by
          rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, ENNReal.ofReal_natCast]; norm_num
        rw [← this]; ring
      have hεK : ε * (K_d + 10) = p_succ / 4 := by simp only [ε, R_thr]; field_simp [hR_pos.ne']
      calc ∫⁻ ω, V (step z (E k ω)) ∂P
          = ENNReal.ofReal ε * (∫⁻ ω, ENNReal.ofReal (Real.exp (θd * (step z (E k ω)).1)) ∂P
              + ∫⁻ ω, ENNReal.ofReal (Real.exp ((θ / 2) * (step z (E k ω)).2.1)) ∂P
              + ∫⁻ ω, ENNReal.ofReal (Real.exp ((θ / 2) * (step z (E k ω)).2.2.1)) ∂P
              + ∫⁻ ω, ENNReal.ofReal (Real.exp ((θ / 2) * (step z (E k ω)).2.2.2.1)) ∂P
              + ∫⁻ ω, ENNReal.ofReal (Real.exp ((θ / 2) * (step z (E k ω)).2.2.2.2.1)) ∂P
              + ∫⁻ ω, ENNReal.ofReal (Real.exp ((θ / 2) * (step z (E k ω)).2.2.2.2.2)) ∂P) := by
            dsimp only [V]
            rw [lintegral_const_mul'' _ hm012345, lintegral_add_left' hm01234,
              lintegral_add_left' hm0123, lintegral_add_left' hm012, lintegral_add_left' hm01,
              lintegral_add_left' hm0]
        _ ≤ ENNReal.ofReal ε * (ENNReal.ofReal (1 / 4) * (ENNReal.ofReal (Real.exp (θd * z.1))
              + ENNReal.ofReal (Real.exp ((θ / 2) * z.2.1))
              + ENNReal.ofReal (Real.exp ((θ / 2) * z.2.2.1))
              + ENNReal.ofReal (Real.exp ((θ / 2) * z.2.2.2.1))
              + ENNReal.ofReal (Real.exp ((θ / 2) * z.2.2.2.2.1))
              + ENNReal.ofReal (Real.exp ((θ / 2) * z.2.2.2.2.2))) + ENNReal.ofReal (K_d + 10)) :=
            by
              refine mul_le_mul' le_rfl ((add_le_add (add_le_add (add_le_add (add_le_add
                (add_le_add hc0 hc1) hc2) hc3) hc4) hc5).trans_eq ?_)
              rw [← h10]; ring
        _ = ENNReal.ofReal (1 / 4) * ENNReal.ofReal (ε * S_z) + ENNReal.ofReal (p_succ / 4) := by
            have hVmul
              : ENNReal.ofReal ε * (ENNReal.ofReal (1 / 4) * (ENNReal.ofReal (Real.exp (θd * z.1))
                  + ENNReal.ofReal (Real.exp ((θ / 2) * z.2.1))
                  + ENNReal.ofReal (Real.exp ((θ / 2) * z.2.2.1))
                  + ENNReal.ofReal (Real.exp ((θ / 2) * z.2.2.2.1))
                  + ENNReal.ofReal (Real.exp ((θ / 2) * z.2.2.2.2.1))
                  + ENNReal.ofReal (Real.exp ((θ / 2) * z.2.2.2.2.2))))
                = ENNReal.ofReal (1 / 4) * V z := by
              dsimp only [V]; ring
            rw [mul_add, hVmul, hVz_eq, ← ENNReal.ofReal_mul hε_pos.le, hεK]
    rw [hVz_eq]
    refine lyapunov_drift_combine rfl hR_pos hp_pos hp_le_half (by positivity
      : 0 < S_z) hV_step ?_ ?_
    · intro _
      calc ∫⁻ ω, (1 + V (step z (E k ω))) * (if fail z (E k ω) then 1 else 0) ∂P
          ≤ ∫⁻ ω, (1 + V (step z (E k ω))) ∂P := lintegral_mono fun ω => by split_ifs <;> simp
        _ = 1 + ∫⁻ ω, V (step z (E k ω)) ∂P := by
            rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    · intro hS_le
      have hWd0 : 0 ≤ W_drain := by linarith only [hWd1]
      have hz1 : z.1 ≤ W_drain := by
        have h1 : θd * z.1 ≤ θ_min * W_drain := Real.exp_le_exp.mp
          ((by dsimp only [S_z]; linarith only [Real.exp_pos ((θ / 2) * z.2.1),
            Real.exp_pos ((θ / 2) * z.2.2.1), Real.exp_pos ((θ / 2) * z.2.2.2.1),
            Real.exp_pos ((θ / 2) * z.2.2.2.2.1), Real.exp_pos ((θ / 2) * z.2.2.2.2.2)] :
              Real.exp (θd * z.1) ≤ S_z).trans (hS_le.trans hR_le_exp))
        nlinarith only [h1, hθd,
          mul_le_mul_of_nonneg_right (min_le_left θd (θ / 2)) hWd0]
      have hz_ep : ∀ zi, Real.exp ((θ / 2) * zi) ≤ S_z → zi ≤ W_drain := fun zi hzi => by
        have h1 : (θ / 2) * zi ≤ θ_min * W_drain :=
          Real.exp_le_exp.mp (hzi.trans (hS_le.trans hR_le_exp))
        nlinarith only [h1, hθ2,
          mul_le_mul_of_nonneg_right (min_le_right θd (θ / 2)) hWd0]
      have hz2 := hz_ep z.2.1 (by
        dsimp only [S_z]; linarith only [Real.exp_pos (θd * z.1),
          Real.exp_pos ((θ / 2) * z.2.2.1), Real.exp_pos ((θ / 2) * z.2.2.2.1),
          Real.exp_pos ((θ / 2) * z.2.2.2.2.1), Real.exp_pos ((θ / 2) * z.2.2.2.2.2)])
      have hz3 := hz_ep z.2.2.1 (by
        dsimp only [S_z]; linarith only [Real.exp_pos (θd * z.1),
          Real.exp_pos ((θ / 2) * z.2.1), Real.exp_pos ((θ / 2) * z.2.2.2.1),
          Real.exp_pos ((θ / 2) * z.2.2.2.2.1), Real.exp_pos ((θ / 2) * z.2.2.2.2.2)])
      have hz4 := hz_ep z.2.2.2.1 (by
        dsimp only [S_z]; linarith only [Real.exp_pos (θd * z.1),
          Real.exp_pos ((θ / 2) * z.2.1), Real.exp_pos ((θ / 2) * z.2.2.1),
          Real.exp_pos ((θ / 2) * z.2.2.2.2.1), Real.exp_pos ((θ / 2) * z.2.2.2.2.2)])
      have hz5 := hz_ep z.2.2.2.2.1 (by
        dsimp only [S_z]; linarith only [Real.exp_pos (θd * z.1),
          Real.exp_pos ((θ / 2) * z.2.1), Real.exp_pos ((θ / 2) * z.2.2.1),
          Real.exp_pos ((θ / 2) * z.2.2.2.1), Real.exp_pos ((θ / 2) * z.2.2.2.2.2)])
      have hz6 := hz_ep z.2.2.2.2.2 (by
        dsimp only [S_z]; linarith only [Real.exp_pos (θd * z.1),
          Real.exp_pos ((θ / 2) * z.2.1), Real.exp_pos ((θ / 2) * z.2.2.1),
          Real.exp_pos ((θ / 2) * z.2.2.2.1), Real.exp_pos ((θ / 2) * z.2.2.2.2.1)])
      have hP_J : ENNReal.ofReal (1 / 2) ≤ P {ω | J k ω ≤ B_dev} := by
        have hcomp : P {ω | B_dev < J k ω} ≤ ENNReal.ofReal (1 / 2) := by
          have hsub_ev : {ω | B_dev < J k ω}
              ⊆ {ω | ENNReal.ofReal (Real.exp (θd * B_dev))
                  ≤ ENNReal.ofReal (Real.exp (θd * J k ω))} := fun ω hω =>
            ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left (le_of_lt hω) hθd.le))
          have hmark := (mul_le_mul' le_rfl (measure_mono hsub_ev)).trans
            ((mul_meas_ge_le_lintegral₀ ((hm_exp θd).comp_aemeasurable (hJ_m k)) _).trans
              (lintegral_exp_fifoExcess_le hdev hδlo (hD.deviceJitter_law none)
                (fun ω b => hD.deviceJitter_nonneg ω none b)
                (Nat.succ_le_of_lt (epBlock_spec hgood hWd1 hBd0 b₀ k).1)))
          have hpos_e : ENNReal.ofReal (Real.exp (θd * B_dev)) ≠ 0 := by
            simpa using Real.exp_pos (θd * B_dev)
          calc P {ω | B_dev < J k ω}
              = (ENNReal.ofReal (Real.exp (θd * B_dev)))⁻¹
                  * (ENNReal.ofReal (Real.exp (θd * B_dev)) * P {ω | B_dev < J k ω}) := by
                rw [← mul_assoc, ENNReal.inv_mul_cancel hpos_e ENNReal.ofReal_ne_top, one_mul]
            _ ≤ (ENNReal.ofReal (Real.exp (θd * B_dev)))⁻¹ * ENNReal.ofReal K_d :=
                mul_le_mul' le_rfl hmark
            _ = ENNReal.ofReal (K_d * Real.exp (-θd * B_dev)) := by
                rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
                  ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.exp_pos _).le), ← Real.exp_neg,
                  mul_comm, neg_mul]
            _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal hBd_tail
        have hnm_J : NullMeasurableSet {ω | J k ω ≤ B_dev} P :=
          (hJ_m k).nullMeasurable measurableSet_Iic
        have hsum1 : P {ω | J k ω ≤ B_dev} + P {ω | B_dev < J k ω} = 1 := by
          rw [show {ω | B_dev < J k ω} = {ω | J k ω ≤ B_dev}ᶜ by ext ω; simp,
            measure_add_measure_compl₀ hnm_J, measure_univ]
        have hhalf : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
        exact (ENNReal.add_le_add_iff_right (measure_ne_top P _)).mp
          (by rw [hsum1, ← hhalf]; exact add_le_add le_rfl hcomp)
      have hP_ep0 : ∀ {rate μ X} (_ : EpisodeProcess rate μ X P),
          ENNReal.ofReal (Real.exp (-rate * W_step)) ≤ P {ω | X ω (τ k) - X ω (τ_prev k) = 0} := by
        intro rate μ X hX
        have hlaw := hX.law (τ_prev k) (τ k) (by rw [hτ_eq k]; linarith)
        rw [show τ k - τ_prev k = W_step by rw [hτ_eq k]; ring] at hlaw
        rw [hlaw.measure_eq (p := fun x => x = 0) (measurableSet_singleton 0)]
        have hge := pauseLaw_singleton_zero_ge (Real.toNNReal (rate * W_step)) μ
        rwa [Real.coe_toNNReal _ (mul_nonneg hX.rate_nonneg hWs_pos.le), ← neg_mul] at hge
      have hP_Y : P {ω | Y₁ ω (bIdx k) = false} = ENNReal.ofReal (1 - q_loss) := by
        have hlaw : HasLaw (fun ω => Y₁ ω (bIdx k)) (dropLaw q_loss) P :=
          (measurePreserving_eval_infinitePi (fun _ : ℕ => dropLaw q_loss) (bIdx k)).hasLaw.fun_comp
            hY₁_law
        rw [hlaw.measure_eq (p := fun b => b = false) (measurableSet_singleton false)]
        simp [dropLaw]
      have hP_succ : ENNReal.ofReal p_succ ≤ P {ω | ¬ fail z (E k ω)} := by
        let f_J : (ℕ → ℝ) → ℝ := fun v => (Finset.Icc (bPrev k + 1) (bIdx k)).fold max 0 fun b' =>
          v b' - ((bIdx k - b' : ℕ) : ℝ) * capBlockSpanLo m
        let f_Δ : (Time → ℝ) → ℝ := fun x => x (τ k) - x (τ_prev k)
        let f_Δ₅ : (Time → ℝ) → ℝ := fun x =>
          shiftChPath c_ch x (τ k) - shiftChPath c_ch x (τ_prev k)
        have hf_J : Measurable f_J :=
          measurable_finset_fold_max_zero _ fun _ _ => (measurable_pi_apply _).sub measurable_const
        have hf_Δ : Measurable f_Δ := (measurable_pi_apply _).sub (measurable_pi_apply _)
        have hf_Δ₅ : Measurable f_Δ₅ := hf_Δ.comp (measurable_shiftChPath c_ch)
        have hfac : P {ω | ¬ fail z (E k ω)}
            = P {ω | J k ω ≤ B_dev} * P {ω | X₁ ω (τ k) - X₁ ω (τ_prev k) = 0}
              * P {ω | X₂ ω (τ k) - X₂ ω (τ_prev k) = 0}
              * P {ω | X₃ ω (τ k) - X₃ ω (τ_prev k) = 0}
              * P {ω | X₄ ω (τ k) - X₄ ω (τ_prev k) = 0}
              * P {ω | X₅ ω (τ k) - X₅ ω (τ_prev k) = 0}
              * P {ω | Y₁ ω (bIdx k) = false} := by
          have heq : {ω | ¬ fail z (E k ω)}
              = {ω | f_J ((D ω).deviceJitter none) ≤ B_dev ∧ f_Δ (X₁ ω) = 0 ∧ f_Δ (X₂ ω) = 0
                  ∧ f_Δ (X₃ ω) = 0 ∧ f_Δ (X₄ ω) = 0 ∧ f_Δ₅ (D ω).channelStorm = 0
                  ∧ Y₁ ω (bIdx k) = false} := by
            ext ω; simp only [fail, not_not, Set.mem_ofPred_eq, E, f_J, f_Δ, f_Δ₅, J, X₅,
              hz1, hz2, hz3, hz4, hz5, hz6, true_and]
          rw [heq]
          exact fixedCap_fiveQueue_succ_fac hpart_12 hpart_12_3 hpart_123_4 hpart_1234_5
            hpart_12345_6 hY₁_ind hf_J hf_Δ hf_Δ₅ B_dev (bIdx k)
        rw [hfac, hP_Y]
        refine le_trans ?_ (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul'
          (mul_le_mul' hP_J (hP_ep0 hX₁)) (hP_ep0 hX₂)) (hP_ep0 hX₃)) (hP_ep0 hX₄)) (hP_ep0 hX₅))
          le_rfl)
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hm
          : Real.exp (-f.hostPauseRate a * W_step) * Real.exp (-f.linkPauseRate a b_h * W_step)
            * Real.exp (-f.outageRate a b_h * W_step) * Real.exp (-f.stormRate a * W_step)
            * Real.exp (-f.channelStormRate * W_step)
            = Real.exp (-rateSum * W_step) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 1; simp only [rateSum]; ring
        have heq_p : p_succ = (1 / 2) * Real.exp (-f.hostPauseRate a * W_step)
            * Real.exp (-f.linkPauseRate a b_h * W_step) * Real.exp (-f.outageRate a b_h * W_step)
            * Real.exp (-f.stormRate a * W_step) * Real.exp (-f.channelStormRate * W_step)
            * (1 - q_loss) := by
          simp only [p_succ]; rw [← hm]; ring
        exact heq_p.le
      have hnm : NullMeasurableSet {ω | fail z (E k ω)} P :=
        (aemeasurable_const.prodMk (hE_m k)).nullMeasurable hfail_m
      have hP_fail : P {ω | fail z (E k ω)} ≤ ENNReal.ofReal (1 - p_succ) := by
        have hsum1 : P {ω | fail z (E k ω)} + P {ω | ¬ fail z (E k ω)} = 1 := by
          rw [show {ω | ¬ fail z (E k ω)} = {ω | fail z (E k ω)}ᶜ from rfl,
            measure_add_measure_compl₀ hnm, measure_univ]
        have h1 : ENNReal.ofReal (1 - p_succ) + ENNReal.ofReal p_succ = 1 := by
          rw [← ENNReal.ofReal_add (by linarith) hp_pos.le, sub_add_cancel, ENNReal.ofReal_one]
        exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp
          (by rw [h1, ← hsum1]; exact add_le_add le_rfl hP_succ)
      calc ∫⁻ ω, (1 + V (step z (E k ω))) * (if fail z (E k ω) then 1 else 0) ∂P
          ≤ ∫⁻ ω, (Set.indicator {ω | fail z (E k ω)} (fun _ => (1 : ℝ≥0∞)) ω
              + V (step z (E k ω))) ∂P := lintegral_mono fun ω => by
            by_cases hf : fail z (E k ω)
            · rw [ite_eq_left hf, mul_one, Set.indicator_of_mem hf]
            · rw [ite_eq_right hf, mul_zero]; exact zero_le
        _ = P {ω | fail z (E k ω)} + ∫⁻ ω, V (step z (E k ω)) ∂P := by
            rw [lintegral_add_left' (aemeasurable_const.indicator₀ hnm),
              lintegral_indicator₀ hnm, setLIntegral_one]
        _ ≤ ENNReal.ofReal (1 - p_succ) + ∫⁻ ω, V (step z (E k ω)) ∂P :=
            add_le_add hP_fail le_rfl
  -- Apply `fosterLyapunov_inter_fail_le`, bound initial integral `≤ 2`, and deduce event
  -- containment.
  have hFL := fosterLyapunov_inter_fail_le hZ₀_m hE_m hstep_m hind hV_m hfail_m hdrift M_ep
  dsimp only at hFL
  set Z : ℕ → Ω → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
    fun k ω => Nat.rec (Z₀ ω) (fun j acc => step acc (E j ω)) k
  have hinit : ∫⁻ ω, (1 + V (Z₀ ω)) ∂P ≤ 2 := by
    have hmz : ∀ (g : (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) → ℝ≥0∞), Measurable g →
        AEMeasurable (fun ω => g (Z₀ ω)) P := fun g hg => hg.comp_aemeasurable hZ₀_m
    have hm0 := hmz _ hmV_0
    have hm01 := hmz _ hmV_01
    have hm012 := hmz _ hmV_012
    have hm0123 := hmz _ hmV_0123
    have hm01234 := hmz _ hmV_01234
    have hm012345 := hmz _ hmV_012345
    have h10 : ENNReal.ofReal K_d + 2 + 2 + 2 + 2 + 2 = ENNReal.ofReal (K_d + 10) := by
      rw [ENNReal.ofReal_add hKd_pos.le (by norm_num)]
      have : (2 : ℝ≥0∞) + 2 + 2 + 2 + 2 = ENNReal.ofReal 10 := by
        rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, ENNReal.ofReal_natCast]; norm_num
      rw [← this]; ring
    have hVZ0 : ∫⁻ ω, V (Z₀ ω) ∂P ≤ 1 := by
      calc ∫⁻ ω, V (Z₀ ω) ∂P
          = ENNReal.ofReal ε * (∫⁻ ω, ENNReal.ofReal (Real.exp (θd * C₀_dom ω)) ∂P
              + ∫⁻ ω, ENNReal.ofReal (Real.exp ((θ / 2) * backlogM (X₁ ω) t₀)) ∂P
              + ∫⁻ ω, ENNReal.ofReal (Real.exp ((θ / 2) * backlogM (X₂ ω) t₀)) ∂P
              + ∫⁻ ω, ENNReal.ofReal (Real.exp ((θ / 2) * backlogM (X₃ ω) t₀)) ∂P
              + ∫⁻ ω, ENNReal.ofReal (Real.exp ((θ / 2) * backlogM (X₄ ω) t₀)) ∂P
              + ∫⁻ ω, ENNReal.ofReal (Real.exp ((θ / 2) * backlogM (X₅ ω) t₀)) ∂P) := by
            dsimp only [V, Z₀]
            rw [lintegral_const_mul'' _ hm012345, lintegral_add_left' hm01234,
              lintegral_add_left' hm0123, lintegral_add_left' hm012, lintegral_add_left' hm01,
              lintegral_add_left' hm0]
        _ ≤ ENNReal.ofReal ε * (ENNReal.ofReal K_d + 2 + 2 + 2 + 2 + 2) := mul_le_mul' le_rfl
            (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
              (lintegral_exp_fifoExcess_le hdev hδlo (hD.deviceJitter_law none)
                (fun ω b => hD.deviceJitter_nonneg ω none b) (Nat.zero_le b₀))
              (lintegral_exp_half_backlogM_le_two hX₁ (hsub.host a) (hst.host a) t₀))
              (lintegral_exp_half_backlogM_le_two hX₂ (hsub.link a b_h) (hst.link a b_h) t₀))
              (lintegral_exp_half_backlogM_le_two hX₃ (hsub.outage a b_h) (hst.outage a b_h) t₀))
              (lintegral_exp_half_backlogM_le_two hX₄ hsubSa hstSa t₀))
              (lintegral_exp_half_backlogM_le_two hX₅ hsubC hstC t₀))
        _ = ENNReal.ofReal (p_succ / 4) := by
            rw [h10, ← ENNReal.ofReal_mul hε_pos.le]; congr 1; simp only [ε, R_thr]
            field_simp [hR_pos.ne']
        _ ≤ 1 := by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (by linarith only [hp_le_half])
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    exact (add_le_add le_rfl hVZ0).trans_eq one_add_one_eq_two
  have hZ_dom : ∀ ω j,
      fifoMax (fun b' =>
        capEnd b' + (D ω).deviceJitter none b') (bPrev j) - capEnd (bPrev j) ≤ (Z j ω).1
      ∧ backlogM (X₁ ω) (τ_prev j) ≤ (Z j ω).2.1
      ∧ backlogM (X₂ ω) (τ_prev j) ≤ (Z j ω).2.2.1
      ∧ backlogM (X₃ ω) (τ_prev j) ≤ (Z j ω).2.2.2.1
      ∧ backlogM (X₄ ω) (τ_prev j) ≤ (Z j ω).2.2.2.2.1
      ∧ backlogM (X₅ ω) (τ_prev j) ≤ (Z j ω).2.2.2.2.2 := by
    intro ω j
    induction j with
    | zero =>
        have hτ0 : τ_prev 0 = t₀ := by simp [τ_prev]
        rw [hτ0]
        refine ⟨?_, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
        have hfm : fifoMax (fun b' => capEnd b' + (D ω).deviceJitter none b') b₀
            ≤ capEnd b₀ + C₀_dom ω := fifoMax_le_of_forall _ b₀ _ fun b' hb' => by
          have h1 := (hgood b' b₀ hb').1
          have h2 := le_finset_fold_max_zero (Finset.Icc 0 b₀)
            (fun b' => (D ω).deviceJitter none b' - ((b₀ - b' : ℕ) : ℝ) * capBlockSpanLo m)
            (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hb'⟩)
          linarith only [h1, h2]
        change fifoMax (fun b' => capEnd b' + (D ω).deviceJitter none b') b₀ - capEnd b₀ ≤ C₀_dom ω
        linarith only [hfm]
    | succ k ih =>
        have hsp := epBlock_spec hgood hWd1 hBd0 b₀ k
        have hτk : τ_prev (k + 1) = τ_prev k + W_step := by change τ k = _; exact hτ_eq k
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · have hfm : fifoMax (fun b' => capEnd b' + (D ω).deviceJitter none b') (bIdx k)
              ≤ capEnd (bIdx k) + max ((Z k ω).1 - W_drain) (J k ω) :=
            fifoMax_le_of_forall _ (bIdx k) _ fun b' hb' => by
              by_cases hp : b' ≤ bPrev k
              · have h3 := (le_fifoMax (fun b' => capEnd b' + (D ω).deviceJitter none b') b').trans
                  (fifoMax_mono _ hp)
                linarith only [h3, ih.1, hsp.2.2.2, le_max_left ((Z k ω).1 - W_drain) (J k ω)]
              · have h1 := (hgood b' (bIdx k) hb').1
                have h2 := le_finset_fold_max_zero (Finset.Icc (bPrev k + 1) (bIdx k))
                  (fun b' =>
                    (D ω).deviceJitter none b' - ((bIdx k - b' : ℕ) : ℝ) * capBlockSpanLo m)
                  (Finset.mem_Icc.mpr ⟨by omega, hb'⟩)
                linarith only [h1, h2, le_max_right ((Z k ω).1 - W_drain) (J k ω)]
          change fifoMax _ (bIdx k) - capEnd (bIdx k) ≤ max ((Z k ω).1 - W_drain) (J k ω)
          linarith only [hfm]
        · rw [hτk]
          refine (backlogM_add_le_max_backlogH (hX₁.monotone ω) (hX₁.rightContinuous ω)
            (τ_prev k) hWs_pos.le).trans (max_le_max ?_ ?_)
          · change _ ≤ (Z k ω).2.1 + (X₁ ω (τ k) - X₁ ω (τ_prev k)) - W_step
            rw [hτ_eq k]; linarith only [ih.2.1]
          · change _ ≤ backlogH (X₁ ω) W_step (τ k); rw [hτ_eq k]
        · rw [hτk]
          refine (backlogM_add_le_max_backlogH (hX₂.monotone ω) (hX₂.rightContinuous ω)
            (τ_prev k) hWs_pos.le).trans (max_le_max ?_ ?_)
          · change _ ≤ (Z k ω).2.2.1 + (X₂ ω (τ k) - X₂ ω (τ_prev k)) - W_step
            rw [hτ_eq k]; linarith only [ih.2.2.1]
          · change _ ≤ backlogH (X₂ ω) W_step (τ k); rw [hτ_eq k]
        · rw [hτk]
          refine (backlogM_add_le_max_backlogH (hX₃.monotone ω) (hX₃.rightContinuous ω)
            (τ_prev k) hWs_pos.le).trans (max_le_max ?_ ?_)
          · change _ ≤ (Z k ω).2.2.2.1 + (X₃ ω (τ k) - X₃ ω (τ_prev k)) - W_step
            rw [hτ_eq k]; linarith only [ih.2.2.2.1]
          · change _ ≤ backlogH (X₃ ω) W_step (τ k); rw [hτ_eq k]
        · rw [hτk]
          refine (backlogM_add_le_max_backlogH (hX₄.monotone ω) (hX₄.rightContinuous ω)
            (τ_prev k) hWs_pos.le).trans (max_le_max ?_ ?_)
          · change _ ≤ (Z k ω).2.2.2.2.1 + (X₄ ω (τ k) - X₄ ω (τ_prev k)) - W_step
            rw [hτ_eq k]; linarith only [ih.2.2.2.2.1]
          · change _ ≤ backlogH (X₄ ω) W_step (τ k); rw [hτ_eq k]
        · rw [hτk]
          refine (backlogM_add_le_max_backlogH (hX₅.monotone ω) (hX₅.rightContinuous ω)
            (τ_prev k) hWs_pos.le).trans (max_le_max ?_ ?_)
          · change _ ≤ (Z k ω).2.2.2.2.2 + (X₅ ω (τ k) - X₅ ω (τ_prev k)) - W_step
            rw [hτ_eq k]; linarith only [ih.2.2.2.2.2]
          · change _ ≤ backlogH (X₅ ω) W_step (τ k); rw [hτ_eq k]
  have hsub_ev : {ω | ∀ j < M_ep,
      let b := bIdx j
      let q := fifoMax (fun b' => capEnd b' + (D ω).deviceJitter none b') b
      ¬ (q ≤ τ j ∧ backlogM (X₁ ω) q = 0 ∧ backlogM (X₂ ω) q = 0
          ∧ backlogM (X₃ ω) q = 0 ∧ backlogM (X₄ ω) q = 0
          ∧ backlogM (D ω).channelStorm (q + c_ch) = 0 ∧ Y₁ ω b = false)}
      ⊆ {ω | ∀ j < M_ep, fail (Z j ω) (E j ω)} := by
    intro ω hω j hj
    by_contra hnf
    apply hω j hj
    dsimp only [E] at hnf
    obtain ⟨hz1, hz2, hz3, hz4, hz5, hz6, hJ_le, hΔ1, hΔ2, hΔ3, hΔ4, hΔ5, hY_f⟩ := hnf
    have hsp := epBlock_spec hgood hWd1 hBd0 b₀ j
    have hdom := hZ_dom ω j
    set q := fifoMax (fun b' => capEnd b' + (D ω).deviceJitter none b') (bIdx j)
    have hq_ge : τ_prev j + W_drain ≤ q := by
      have h1 : capEnd (bIdx j) ≤ q :=
        (le_add_of_nonneg_right (hD.deviceJitter_nonneg ω none (bIdx j))).trans
          (le_fifoMax (fun b' => capEnd b' + (D ω).deviceJitter none b') (bIdx j))
      linarith only [h1, hsp.2.1]
    have hq_le : q ≤ τ j := by
      have h1 : q - capEnd (bIdx j) ≤ max ((Z j ω).1 - W_drain) (J j ω) := (hZ_dom ω (j + 1)).1
      have h2 := h1.trans (max_le (by linarith only [hz1, hBd0]) hJ_le)
      linarith only [h2, hsp.2.2.1]
    have hWd0 : 0 ≤ W_drain := by linarith only [hWd1]
    have hch0 : backlogM (D ω).channelStorm (q + c_ch) = 0 := by
      rw [← backlogM_shiftChPath (hD.channelStorm_law.rightContinuous ω) c_ch q]
      exact backlogM_eq_zero_of_no_arrivals (hX₅.monotone ω) (hX₅.rightContinuous ω)
        (hdom.2.2.2.2.2.trans hz6) hΔ5 hq_ge hq_le hWd0
    exact ⟨hq_le,
      backlogM_eq_zero_of_no_arrivals (hX₁.monotone ω) (hX₁.rightContinuous ω)
        (hdom.2.1.trans hz2) hΔ1 hq_ge hq_le hWd0,
      backlogM_eq_zero_of_no_arrivals (hX₂.monotone ω) (hX₂.rightContinuous ω)
        (hdom.2.2.1.trans hz3) hΔ2 hq_ge hq_le hWd0,
      backlogM_eq_zero_of_no_arrivals (hX₃.monotone ω) (hX₃.rightContinuous ω)
        (hdom.2.2.2.1.trans hz4) hΔ3 hq_ge hq_le hWd0,
      backlogM_eq_zero_of_no_arrivals (hX₄.monotone ω) (hX₄.rightContinuous ω)
        (hdom.2.2.2.2.1.trans hz5) hΔ4 hq_ge hq_le hWd0, hch0, hY_f⟩
  have hpow : (ENNReal.ofReal (1 - η)) ^ M_ep ≤ ENNReal.ofReal (Real.exp (-η * (M_ep : ℝ))) := by
    have hη_lt1 : η < 1 := by show p_succ / 4 < 1; linarith only [hp_le_half]
    rw [← ENNReal.ofReal_pow (by linarith only [hη_lt1])]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (1 - η) ^ M_ep ≤ (Real.exp (-η)) ^ M_ep :=
          pow_le_pow_left₀ (by linarith only [hη_lt1])
            (by linarith only [Real.add_one_le_exp (-η)]) M_ep
      _ = Real.exp (-η * (M_ep : ℝ)) := by rw [← Real.exp_natCast_mul]; congr 1; ring
  calc P _ ≤ P {ω | ∀ j < M_ep, fail (Z j ω) (E j ω)} := measure_mono hsub_ev
    _ ≤ ENNReal.ofReal (1 - η) ^ M_ep * ∫⁻ ω, (1 + V (Z₀ ω)) ∂P := hFL
    _ ≤ ENNReal.ofReal (Real.exp (-η * (M_ep : ℝ))) * 2 := mul_le_mul' hpow hinit
    _ = ENNReal.ofReal (2 * Real.exp (-η * (M_ep : ℝ))) := by
        rw [mul_comm, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]

/-- Splitting an i.i.d. pair sequence `ℕ → α × β` into its two coordinate sequences yields
two i.i.d. sequences that are mutually independent. -/
private theorem indepFun_pi_fst_snd_infinitePi {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ₁ : Measure α} {μ₂ : Measure β} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {Y : Ω → ℕ → α × β} (hY : HasLaw Y (Measure.infinitePi fun _ : ℕ => μ₁.prod μ₂) P) :
    HasLaw (fun ω k => (Y ω k).1) (Measure.infinitePi fun _ : ℕ => μ₁) P
      ∧ HasLaw (fun ω k => (Y ω k).2) (Measure.infinitePi fun _ : ℕ => μ₂) P
      ∧ IndepFun (fun ω k => (Y ω k).1) (fun ω k => (Y ω k).2) P := by
  set η : Measure (ℕ → α × β) := Measure.infinitePi fun _ : ℕ => μ₁.prod μ₂
  let p₁ : (ℕ → α × β) → (ℕ → α) := fun v k => (v k).1
  let p₂ : (ℕ → α × β) → (ℕ → β) := fun v k => (v k).2
  have hp₁ : Measurable p₁ :=
    measurable_pi_iff.mpr fun k => measurable_fst.comp (measurable_pi_apply k)
  have hp₂ : Measurable p₂ :=
    measurable_pi_iff.mpr fun k => measurable_snd.comp (measurable_pi_apply k)
  have hlaw₁ : HasLaw p₁ (Measure.infinitePi fun _ : ℕ => μ₁) η := by
    refine ⟨hp₁.aemeasurable, Measure.eq_infinitePi _ fun s t ht => ?_⟩
    rw [Measure.map_apply hp₁ (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
    have hpre : p₁ ⁻¹' Set.pi (s : Set ℕ) t = Set.pi (s : Set ℕ) fun i => t i ×ˢ Set.univ := by
      ext v; simp [p₁]
    rw [hpre, Measure.infinitePi_pi (fun _ : ℕ => μ₁.prod μ₂)
      (fun i _ => (ht i).prod MeasurableSet.univ)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Measure.prod_prod, measure_univ, mul_one]
  have hlaw₂ : HasLaw p₂ (Measure.infinitePi fun _ : ℕ => μ₂) η := by
    refine ⟨hp₂.aemeasurable, Measure.eq_infinitePi _ fun s t ht => ?_⟩
    rw [Measure.map_apply hp₂ (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
    have hpre : p₂ ⁻¹' Set.pi (s : Set ℕ) t = Set.pi (s : Set ℕ) fun i => Set.univ ×ˢ t i := by
      ext v; simp [p₂]
    rw [hpre, Measure.infinitePi_pi (fun _ : ℕ => μ₁.prod μ₂)
      (fun i _ => MeasurableSet.univ.prod (ht i))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Measure.prod_prod, measure_univ, one_mul]
  have hiind : iIndepFun (fun (k : ℕ) (v : ℕ → α × β) => v k) η := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀' fun k => (measurable_pi_apply k).aemeasurable]
    have hev : ∀ k, η.map (fun v : ℕ → α × β => v k) = μ₁.prod μ₂ := fun k =>
      (measurePreserving_eval_infinitePi (fun _ : ℕ => μ₁.prod μ₂) k).map_eq
    simp only [hev]; exact Measure.map_id
  have hfin : ∀ K : Finset ℕ,
      IndepFun (fun v (i : K) => (v i.1).1) (fun v (i : K) => (v i.1).2) η := by
    intro K
    induction K using Finset.induction_on with
    | empty =>
        rw [indepFun_iff_measure_inter_preimage_eq_mul]
        intro A B _ _
        let c : (∅ : Finset ℕ) → α := fun i => absurd i.2 (Finset.notMem_empty _)
        have hconst : (fun (v : ℕ → α × β) (i : (∅ : Finset ℕ)) => (v i.1).1) = fun _ => c := by
          funext v i; exact absurd i.2 (Finset.notMem_empty _)
        rw [hconst]
        by_cases hc : c ∈ A
        · have hpre : (fun _ : ℕ → α × β => c) ⁻¹' A = Set.univ :=
            Set.eq_univ_iff_forall.mpr fun _ => hc
          rw [hpre, Set.univ_inter, measure_univ, one_mul]
        · have hpre : (fun _ : ℕ → α × β => c) ⁻¹' A = ∅ :=
            Set.eq_empty_iff_forall_notMem.mpr fun _ => hc
          rw [hpre, Set.empty_inter, measure_empty, zero_mul]
    | insert a s ha ih =>
        have hdisj : Disjoint ({a} : Finset ℕ) s := Finset.disjoint_singleton_left.mpr ha
        have hind_as :=
          hiind.indepFun_finset₀ {a} s hdisj fun k => (measurable_pi_apply k).aemeasurable
        have hind_a_s : IndepFun (fun v : ℕ → α × β => v a) (fun v (i : s) => v i.1) η :=
          hind_as.comp (measurable_pi_apply (⟨a, Finset.mem_singleton_self a⟩ : ({a} : Finset ℕ)))
            measurable_id
        have hind_pair : IndepFun (fun v : ℕ → α × β => (v a).1) (fun v => (v a).2) η := by
          have hl := (measurePreserving_eval_infinitePi (fun _ : ℕ => μ₁.prod μ₂) a).hasLaw
          have h1 : HasLaw (fun v : ℕ → α × β => (v a).1) μ₁ η :=
            ⟨(measurable_fst.comp (measurable_pi_apply a)).aemeasurable, by
              rw [show (fun v : ℕ → α × β => (v a).1) = Prod.fst ∘ Function.eval a from rfl,
                ← Measure.map_map measurable_fst (measurable_pi_apply a), hl.map_eq,
                Measure.map_fst_prod, measure_univ, one_smul]⟩
          have h2 : HasLaw (fun v : ℕ → α × β => (v a).2) μ₂ η :=
            ⟨(measurable_snd.comp (measurable_pi_apply a)).aemeasurable, by
              rw [show (fun v : ℕ → α × β => (v a).2) = Prod.snd ∘ Function.eval a from rfl,
                ← Measure.map_map measurable_snd (measurable_pi_apply a), hl.map_eq,
                Measure.map_snd_prod, measure_univ, one_smul]⟩
          rw [indepFun_iff_map_prod_eq_prod_map_map h1.aemeasurable h2.aemeasurable,
            h1.map_eq, h2.map_eq]
          exact hl.map_eq
        have hind_comb := indepFun_prod_pair
          (measurable_fst.comp (measurable_pi_apply a)).aemeasurable
          (measurable_snd.comp (measurable_pi_apply a)).aemeasurable
          (measurable_pi_iff.mpr fun i : s =>
            measurable_fst.comp (measurable_pi_apply i.1)).aemeasurable
          (measurable_pi_iff.mpr fun i : s =>
            measurable_snd.comp (measurable_pi_apply i.1)).aemeasurable
          (hind_a_s.comp measurable_id
            (show Measurable fun g : s → α × β => (fun i : s => (g i).1, fun i : s => (g i).2) from
              (measurable_pi_iff.mpr fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk
                (measurable_pi_iff.mpr fun i => measurable_snd.comp (measurable_pi_apply i))))
          hind_pair ih
        let mergeα : α × (s → α) → (↑(insert a s) → α) := fun q i =>
          if h : i.1 = a then q.1 else q.2 ⟨i.1, Finset.mem_of_mem_insert_of_ne i.2 h⟩
        let mergeβ : β × (s → β) → (↑(insert a s) → β) := fun q i =>
          if h : i.1 = a then q.1 else q.2 ⟨i.1, Finset.mem_of_mem_insert_of_ne i.2 h⟩
        have hmα : Measurable mergeα := measurable_pi_iff.mpr fun i => by
          dsimp only [mergeα]; split_ifs
          · exact measurable_fst
          · exact (measurable_pi_apply _).comp measurable_snd
        have hmβ : Measurable mergeβ := measurable_pi_iff.mpr fun i => by
          dsimp only [mergeβ]; split_ifs
          · exact measurable_fst
          · exact (measurable_pi_apply _).comp measurable_snd
        exact (hind_comb.comp hmα hmβ).congr
          (Eventually.of_forall fun v => funext fun i => by
            dsimp only [Function.comp_apply, mergeα]; split_ifs with h
            · rw [h]
            · rfl)
          (Eventually.of_forall fun v => funext fun i => by
            dsimp only [Function.comp_apply, mergeβ]; split_ifs with h
            · rw [h]
            · rfl)
  have hind_η : IndepFun p₁ p₂ η := by
    refine IndepSets.indep hp₁.comap_le hp₂.comap_le
      ((isPiSystem_measurableCylinders (α := fun _ : ℕ => α)).comap p₁)
      ((isPiSystem_measurableCylinders (α := fun _ : ℕ => β)).comap p₂)
      (by rw [← generateFrom_measurableCylinders, MeasurableSpace.comap_generateFrom]; rfl)
      (by rw [← generateFrom_measurableCylinders, MeasurableSpace.comap_generateFrom]; rfl) ?_
    rintro _ _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, rfl⟩
    rw [mem_measurableCylinders] at hs₁ hs₂
    obtain ⟨I, A, hA, rfl⟩ := hs₁
    obtain ⟨J, B, hB, rfl⟩ := hs₂
    classical
    set K : Finset ℕ := I ∪ J
    let rI : (K → α) → (I → α) := fun g i => g ⟨i.1, Finset.mem_union_left J i.2⟩
    let rJ : (K → β) → (J → β) := fun g j => g ⟨j.1, Finset.mem_union_right I j.2⟩
    have hrI : Measurable rI := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
    have hrJ : Measurable rJ := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
    have hKI := (hfin K).comp hrI hrJ
    have h1 : p₁ ⁻¹' (I.restrict ⁻¹' A) = (rI ∘ fun v (i : K) => (v i.1).1) ⁻¹' A := rfl
    have h2 : p₂ ⁻¹' (J.restrict ⁻¹' B) = (rJ ∘ fun v (i : K) => (v i.1).2) ⁻¹' B := rfl
    refine Eventually.of_forall fun _ => ?_
    simp only [ProbabilityTheory.Kernel.const_apply, MeasureTheory.cylinder]
    rw [h1, h2]
    exact hKI.measure_inter_preimage_eq_mul A B hA hB
  refine ⟨hlaw₁.fun_comp hY, hlaw₂.fun_comp hY, ?_⟩
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have h1 : (fun ω k => (Y ω k).1) ⁻¹' s = Y ⁻¹' (p₁ ⁻¹' s) := rfl
  have h2 : (fun ω k => (Y ω k).2) ⁻¹' t = Y ⁻¹' (p₂ ⁻¹' t) := rfl
  rw [h1, h2, ← Set.preimage_inter,
    ← Measure.map_apply_of_aemeasurable hY.aemeasurable ((hp₁ hs).inter (hp₂ ht)),
    ← Measure.map_apply_of_aemeasurable hY.aemeasurable (hp₁ hs),
    ← Measure.map_apply_of_aemeasurable hY.aemeasurable (hp₂ ht), hY.map_eq]
  exact hind_η.measure_inter_preimage_eq_mul s t hs ht

/-- Helper picking the largest index `j < M` satisfying `P j` (or `0` if none). -/
private def lastQuietIdx (P : ℕ → Prop) [DecidablePred P] : ℕ → ℕ
  | 0 => 0
  | k + 1 => if P k then k else lastQuietIdx P k

private theorem lastQuietIdx_spec (P : ℕ → Prop) [DecidablePred P] :
    ∀ M, (∃ j < M, P j) → lastQuietIdx P M < M ∧ P (lastQuietIdx P M)
  | 0, ⟨_, hj, _⟩ => absurd hj (Nat.not_lt_zero _)
  | k + 1, ⟨j, hj, hPj⟩ => by
      unfold lastQuietIdx
      by_cases hPk : P k
      · rw [ite_eq_left hPk]; exact ⟨Nat.lt_succ_self k, hPk⟩
      · rw [ite_eq_right hPk]
        have hlt : j < k := by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
          · exact h
          · exact absurd hPj hPk
        have ih := lastQuietIdx_spec P k ⟨j, hlt, hPj⟩
        exact ⟨Nat.lt_succ_of_lt ih.1, ih.2⟩

private theorem lastQuietIdx_congr {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ j, P j ↔ Q j) : ∀ M, lastQuietIdx P M = lastQuietIdx Q M
  | 0 => rfl
  | k + 1 => by
      unfold lastQuietIdx
      by_cases hP : P k
      · rw [ite_eq_left hP, ite_eq_left ((h k).mp hP)]
      · rw [ite_eq_right hP, ite_eq_right (fun hQ => hP ((h k).mpr hQ))]
        exact lastQuietIdx_congr h k

private theorem measurable_lastQuietIdx {α : Type*} [MeasurableSpace α]
    (P : ℕ → α → Prop) [∀ j, DecidablePred (P j)]
    (hP : ∀ j, MeasurableSet {x | P j x}) (M : ℕ) :
    Measurable fun x => lastQuietIdx (fun j => P j x) M := by
  induction M with
  | zero => exact measurable_const
  | succ k ih =>
      unfold lastQuietIdx
      exact Measurable.ite (hP k) measurable_const ih

/-- Draw-level measurable delivery time of capture block `b` to speaker `r`'s host
`m.host r`: for a local speaker (`m.host r = m.sender`) this is `some (d.handedAtM f b)`;
for a remote speaker it is `d.deliveryAtM f m.sender (m.host r) (d.handedAtM f b) (Q b)`. -/
def capBlockDelivAtM [DecidableEq H] (m : Told H R) (f : Member m) (r : Fin R)
    (Q : ℕ → ℕ) (b : ℕ) (d : Draw H R) : Option Time :=
  if m.host r = m.sender then some (d.handedAtM f b)
  else d.deliveryAtM f m.sender (m.host r) (d.handedAtM f b) (Q b)

/-- Minimum forward delivery lag (above `capEnd b₀ := d.captureAtM f ((b₀ + 1) * bs - 1)`)
across all capture blocks `b ≥ b₀` delivered to `m.host r` under message indices `Q`. -/
def forwardDeliveryLag [DecidableEq H] (m : Told H R) (f : Member m) (r : Fin R)
    (Q : ℕ → ℕ) (b₀ : ℕ) (d : Draw H R) : ℝ≥0∞ :=
  ⨅ b : {b : ℕ // b₀ ≤ b},
    match capBlockDelivAtM m f r Q b.1 d with
    | some t => ENNReal.ofReal (t - d.captureAtM f ((b₀ + 1) * m.devBlockSize none - 1))
    | none => ⊤

section ForwardDeliveryMeasurable

attribute [local instance] RunMeasurable.instMeasurableSpaceOption

/-- Measurability of `capBlockDelivAtM` on `Draw H R`. -/
theorem measurable_capBlockDelivAtM [DecidableEq H] {m : Told H R} (f : Member m)
    (r : Fin R) (Q : ℕ → ℕ) (b : ℕ) :
    Measurable (capBlockDelivAtM m f r Q b) := by
  unfold capBlockDelivAtM
  split_ifs
  · exact RunMeasurable.measurable_some.comp (measurable_handedAtM f b)
  · exact measurable_deliveryAtM_comp f m.sender (m.host r) measurable_id
      (measurable_handedAtM f b) measurable_const

/-- Measurability of `forwardDeliveryLag` on `Draw H R`. -/
theorem measurable_forwardDeliveryLag [DecidableEq H] {m : Told H R} (f : Member m)
    (r : Fin R) (Q : ℕ → ℕ) (b₀ : ℕ) :
    Measurable (forwardDeliveryLag m f r Q b₀) := by
  unfold forwardDeliveryLag
  refine Measurable.iInf fun b => ?_
  have heq : (fun d : Draw H R =>
      match capBlockDelivAtM m f r Q b.1 d with
      | some t => ENNReal.ofReal (t - d.captureAtM f ((b₀ + 1) * m.devBlockSize none - 1))
      | none => (⊤ : ℝ≥0∞))
      = fun d => (capBlockDelivAtM m f r Q b.1 d).elim ⊤ fun t =>
          ENNReal.ofReal (t - d.captureAtM f ((b₀ + 1) * m.devBlockSize none - 1)) := by
    funext d; cases capBlockDelivAtM m f r Q b.1 d <;> rfl
  rw [heq]
  exact RunMeasurable.measurable_option_elim measurable_const
    (ENNReal.measurable_ofReal.comp
      (measurable_snd.sub ((measurable_captureAtM f _).comp measurable_fst)))
    (measurable_capBlockDelivAtM f r Q b.1)

end ForwardDeliveryMeasurable

private theorem aemeasurable_subsetParts [Countable H] {Ω : Type} [MeasurableSpace Ω]
    {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) (S : Set (Part H R)) :
    AEMeasurable (fun ω (p : S) => (D ω).part (GenerativeWorld.refOrientation H) p.1) P :=
  (measurable_pi_iff.mpr fun (p : S) =>
    measurable_part (GenerativeWorld.refOrientation H) p.1).comp_aemeasurable hD.aemeasurable

private theorem measurable_eval_nat_val {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → ℕ → β} {n : α → ℕ} (hf : Measurable f) (hn : Measurable n) :
    Measurable fun x => f x (n x) :=
  (measurable_from_prod_countable_left (f := fun p : (ℕ → β) × ℕ => p.1 p.2)
    fun k => measurable_pi_apply k).comp (hf.prodMk hn)

private theorem measurable_eval_int_val {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → ℤ → β} {n : α → ℤ} (hf : Measurable f) (hn : Measurable n) :
    Measurable fun x => f x (n x) :=
  (measurable_from_prod_countable_left (f := fun p : (ℤ → β) × ℤ => p.1 p.2)
    fun k => measurable_pi_apply k).comp (hf.prodMk hn)

private theorem measurable_eval_fam_nat {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : ℕ → α → β} {n : α → ℕ} (hf : ∀ k, Measurable (f k)) (hn : Measurable n) :
    Measurable fun x => f (n x) x :=
  (measurable_from_prod_countable_right (f := fun p : ℕ × α => f p.1 p.2) hf).comp
    (hn.prodMk measurable_id)

private theorem subExpLaw_M_ge_one {μ : Measure ℝ} {θ M : ℝ} (h : SubExpLaw μ θ M) : 1 ≤ M := by
  have _ := h.prob
  have hnn : ∀ᵐ x ∂μ, 0 ≤ x := by rw [ae_iff]; simpa [Set.Iio] using h.nonneg
  calc (1 : ℝ) = ∫ _, (1 : ℝ) ∂μ := by simp
    _ ≤ ∫ x, Real.exp (θ * x) ∂μ :=
        integral_mono_ae (integrable_const 1) h.integrable
          (hnn.mono fun x hx => Real.one_le_exp (mul_nonneg h.θ_pos.le hx))
    _ ≤ M := h.mgf_le

private theorem indepFun_subset_prod_Y_part [DecidableEq H] [Countable H]
    {Ω : Type} {γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ]
    {m : Told H R} {f : Member m} {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) {a b_h : H} {Y : Ω → γ}
    (hY_m : AEMeasurable Y P)
    (hY_ind : IndepFun (fun ω => nonDropPktVal a b_h (D ω)) Y P)
    {S : Set (Part H R)} {p₀ : Part H R}
    (hS : S ⊆ nonDropPktParts a b_h) (hp₀ : p₀ ∈ nonDropPktParts a b_h) (hnot : p₀ ∉ S) :
    IndepFun
      (fun ω => (fun p : S => (D ω).part (GenerativeWorld.refOrientation H) p.1, Y ω))
      (fun ω => (D ω).part (GenerativeWorld.refOrientation H) p₀) P := by
  have _ := hD.prob
  have hS_aem := aemeasurable_subsetParts hD S
  have hp₀_aem : AEMeasurable
      (fun ω => (D ω).part (GenerativeWorld.refOrientation H) p₀) P :=
    (measurable_part (GenerativeWorld.refOrientation H) p₀).comp_aemeasurable hD.aemeasurable
  have hSp : IndepFun
      (fun ω (p : S) => (D ω).part (GenerativeWorld.refOrientation H) p.1)
      (fun ω => (D ω).part (GenerativeWorld.refOrientation H) p₀) P := by
    have hdisj : Disjoint S ({p₀} : Set (Part H R)) := Set.disjoint_singleton_right.mpr hnot
    exact streaming_indepFun_parts hD hdisj measurable_id
      (measurable_pi_apply (⟨p₀, Set.mem_singleton p₀⟩ : ({p₀} : Set (Part H R))))
  have hproj : Measurable fun (v : (p : nonDropPktParts (R := R) a b_h) → p.1.Val) =>
      (fun p : S => v ⟨p.1, hS p.2⟩, v ⟨p₀, hp₀⟩) :=
    (measurable_pi_iff.mpr fun (p : S) =>
      measurable_pi_apply (⟨p.1, hS p.2⟩ : nonDropPktParts (R := R) a b_h)).prodMk
      (measurable_pi_apply (⟨p₀, hp₀⟩ : nonDropPktParts (R := R) a b_h))
  exact indepFun_pair_right_of_indep hS_aem hp₀_aem hY_m hSp
    (hY_ind.comp hproj measurable_id)

private theorem measurable_fifoMax_at :
    Measurable fun q : ((ℕ → ℝ) × (ℕ → ℝ)) × ℕ =>
      fifoMax (fun b' => q.1.1 b' + q.1.2 b') q.2 := by
  refine measurable_from_prod_countable_left fun b => ?_
  induction b with
  | zero =>
      have heq : (fun p : (ℕ → ℝ) × (ℕ → ℝ) => fifoMax (fun b' => p.1 b' + p.2 b') 0)
          = fun p => p.1 0 + p.2 0 := by
        funext p; simp [fifoMax]
      rw [heq]
      exact ((measurable_pi_apply 0).comp measurable_fst).add
        ((measurable_pi_apply 0).comp measurable_snd)
  | succ k ih =>
      have heq : (fun p : (ℕ → ℝ) × (ℕ → ℝ) => fifoMax (fun b' => p.1 b' + p.2 b') (k + 1))
          = fun p => max (fifoMax (fun b' => p.1 b' + p.2 b') k) (p.1 (k + 1) + p.2 (k + 1)) := by
        funext p
        unfold fifoMax
        have hne1 : (Finset.range (k + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
        have h1 : (insert (k + 1) (Finset.range (k + 1))).sup'
            (Finset.insert_nonempty _ _) (fun b' => p.1 b' + p.2 b')
            = max (p.1 (k + 1) + p.2 (k + 1))
                ((Finset.range (k + 1)).sup' hne1 (fun b' => p.1 b' + p.2 b')) :=
          Finset.sup'_insert hne1 (f := fun b' => p.1 b' + p.2 b') (b := k + 1)
        have h2 : (Finset.range (k + 1 + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
            (fun b' => p.1 b' + p.2 b')
            = (insert (k + 1) (Finset.range (k + 1))).sup'
                (Finset.insert_nonempty _ _) (fun b' => p.1 b' + p.2 b') := by
          congr 1; exact Finset.range_add_one
        rw [h2, h1, max_comm]
      rw [heq]
      exact ih.max (((measurable_pi_apply (k + 1)).comp measurable_fst).add
        ((measurable_pi_apply (k + 1)).comp measurable_snd))

private theorem backlogM_eq_gw_backlogM {X : Time → ℝ}
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) (t : ℝ) :
    GenerativeWorld.backlogM X t = backlogM X t := by
  rw [GenerativeWorld.backlogM_eq_iSup hright, backlogM_eq_iSup hright]

/-- Local case (`m.host r = m.sender`) of `streaming_forward_delivery_exp_tail`:
at any `oscParts`-measurable starting block `b₀`, block `b₀` itself is handed locally
with lag `fifoExcess + hostPaused backlog`, yielding a uniform exponential tail. -/
private theorem streaming_forward_delivery_exp_tail_local [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) {θ M θd Md : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M)
    (hdev : SubExpLaw (f.deviceJitterLaw none) θd Md)
    (r : Fin R) (hloc : m.host r = m.sender) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
      ∀ (φ : ((p : oscParts H R) → p.1.Val) → ℕ), Measurable φ →
      ∀ (Q : ℕ → Ω → ℕ) (u : ℝ),
        P {ω | ENNReal.ofReal u <
            forwardDeliveryLag m f r (fun b => Q b ω)
              (φ fun p => (D ω).part (GenerativeWorld.refOrientation H) p.1) (D ω)}
          ≤ ENNReal.ofReal (C * Real.exp (-α * u)) := by
  classical
  have _ := hD.prob
  set bs : ℕ := m.devBlockSize none
  have hθd : 0 < θd := hdev.θ_pos
  have hθ : 0 < θ := (hsub.host m.sender).θ_pos
  have hδlo : 0 < capBlockSpanLo m := capBlockSpanLo_pos m
  have h1r_pos : 0 < 1 - Real.exp (-θd * capBlockSpanLo m) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hMd_pos : 0 < Md := lt_of_lt_of_le zero_lt_one (subExpLaw_M_ge_one hdev)
  set K_d : ℝ := Md / (1 - Real.exp (-θd * capBlockSpanLo m))
  have hKd_pos : 0 < K_d := div_pos hMd_pos h1r_pos
  set α : ℝ := min θd θ / 2
  have hα_pos : 0 < α := half_pos (lt_min hθd hθ)
  set C : ℝ := K_d + 1
  have hC_pos : 0 < C := by linarith
  refine ⟨C, α, hC_pos, hα_pos, fun φ hφ Q u => ?_⟩
  by_cases hu : u ≤ 0
  · have h1 : (1 : ℝ) ≤ C * Real.exp (-α * u) := by
      have hexp : 1 ≤ Real.exp (-α * u) := Real.one_le_exp (by nlinarith)
      nlinarith
    calc P _ ≤ 1 := prob_le_one
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (C * Real.exp (-α * u)) := ENNReal.ofReal_le_ofReal h1
  push Not at hu
  let oscVal : Ω → (p : oscParts H R) → p.1.Val :=
    fun ω p => (D ω).part (GenerativeWorld.refOrientation H) p.1
  have hosc_aem : AEMeasurable oscVal P := aemeasurable_subsetParts hD (oscParts H R)
  let capEndOf : ((p : oscParts H R) → p.1.Val) → ℕ → ℝ := fun v b =>
    (drawOfSubsetParts (oscParts H R) v).captureAtM f ((b + 1) * bs - 1)
  have hcapEndOf_m : Measurable capEndOf :=
    measurable_pi_iff.mpr fun b =>
      (measurable_captureAtM f ((b + 1) * bs - 1)).comp (measurable_drawOfSubsetParts _)
  let T_osc : Ω → ℕ × (ℕ → ℝ) := fun ω => (φ (oscVal ω), capEndOf (oscVal ω))
  have hT_aem : AEMeasurable T_osc P := (hφ.prodMk hcapEndOf_m).comp_aemeasurable hosc_aem
  let S_loc : Set (Part H R) := {.deviceJitter none, .hostPaused m.sender}
  have hdisj : Disjoint (oscParts H R) S_loc := by
    rw [Set.disjoint_left]
    intro p hp hlocp
    rcases hlocp with rfl | rfl <;> simp [oscParts] at hp
  have hind_osc_loc : IndepFun T_osc
      (fun ω => ((D ω).deviceJitter none, (D ω).hostPaused m.sender)) P := by
    let proj : ((p : S_loc) → p.1.Val) → (ℕ → ℝ) × (Time → ℝ) := fun v =>
      (v ⟨.deviceJitter none, by simp [S_loc]⟩, v ⟨.hostPaused m.sender, by simp [S_loc]⟩)
    have hproj : Measurable proj := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    exact streaming_indepFun_parts hD hdisj (hφ.prodMk hcapEndOf_m) hproj
  let A_loc : Set ((ℕ × (ℕ → ℝ)) × ((ℕ → ℝ) × (Time → ℝ))) :=
    {p | GoodCap m p.1.2 ∧
      let b₀ := p.1.1
      let capEnd := p.1.2
      let q := fifoMax (fun b' => capEnd b' + p.2.1 b') b₀
      u < (q - capEnd b₀) + backlogM p.2.2 q}
  have hA_m : MeasurableSet A_loc := by
    have hq_m : Measurable fun p : (ℕ × (ℕ → ℝ)) × ((ℕ → ℝ) × (Time → ℝ)) =>
        fifoMax (fun b' => p.1.2 b' + p.2.1 b') p.1.1 :=
      measurable_fifoMax_at.comp
        (((measurable_snd.comp measurable_fst).prodMk
          (measurable_fst.comp measurable_snd)).prodMk (measurable_fst.comp measurable_fst))
    have hc_m : Measurable fun p : (ℕ × (ℕ → ℝ)) × ((ℕ → ℝ) × (Time → ℝ)) => p.1.2 p.1.1 :=
      measurable_eval_nat_val (measurable_snd.comp measurable_fst) (measurable_fst.comp
        measurable_fst)
    have hbm_m : Measurable fun p : (ℕ × (ℕ → ℝ)) × ((ℕ → ℝ) × (Time → ℝ)) =>
        backlogM p.2.2 (fifoMax (fun b' => p.1.2 b' + p.2.1 b') p.1.1) :=
      measurable_backlogM_apply (measurable_snd.comp measurable_snd) hq_m
    exact ((measurableSet_goodCap m).preimage (measurable_snd.comp measurable_fst)).inter
      (measurableSet_lt measurable_const ((hq_m.sub hc_m).add hbm_m))
  have hfix : ∀ t : ℕ × (ℕ → ℝ),
      P {ω | (t, ((D ω).deviceJitter none, (D ω).hostPaused m.sender)) ∈ A_loc}
        ≤ ENNReal.ofReal (C * Real.exp (-α * u)) := by
    rintro ⟨b₀, capEnd⟩
    by_cases hgood : GoodCap m capEnd
    · let C₀ : Ω → ℝ := fun ω =>
        (Finset.Icc 0 b₀).fold max 0 fun b' =>
          (D ω).deviceJitter none b' - ((b₀ - b' : ℕ) : ℝ) * capBlockSpanLo m
      let q_dev : Ω → ℝ := fun ω => fifoMax (fun b' => capEnd b' + (D ω).deviceJitter none b') b₀
      have hsub_ev
        : {ω | ((b₀, capEnd), ((D ω).deviceJitter none, (D ω).hostPaused m.sender)) ∈ A_loc}
          ⊆ {ω | u / 2 < C₀ ω} ∪ {ω | u / 2 < backlogM ((D ω).hostPaused m.sender) (q_dev ω)} := by
        intro ω hω
        have hlt : u < (q_dev ω - capEnd b₀) + backlogM ((D ω).hostPaused m.sender) (q_dev ω) :=
          hω.2
        have hqC : q_dev ω - capEnd b₀ ≤ C₀ ω := by
          have hfm : q_dev ω ≤ capEnd b₀ + C₀ ω := fifoMax_le_of_forall _ b₀ _ fun b' hb' => by
            have h1 := (hgood b' b₀ hb').1
            have h2 := le_finset_fold_max_zero (Finset.Icc 0 b₀)
              (fun b' => (D ω).deviceJitter none b' - ((b₀ - b' : ℕ) : ℝ) * capBlockSpanLo m)
              (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hb'⟩)
            linarith
          linarith
        by_contra hnot
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
        linarith
      have hP1 : P {ω | u / 2 < C₀ ω} ≤ ENNReal.ofReal (K_d * Real.exp (-θd * (u / 2))) := by
        have hC0_m : AEMeasurable C₀ P :=
          (measurable_finset_fold_max_zero _ fun b' _ =>
            (measurable_pi_apply b').sub measurable_const).comp_aemeasurable
            (hD.deviceJitter_law none).aemeasurable
        have hmark := mul_meas_ge_le_lintegral₀ (μ := P)
          (f := fun ω => ENNReal.ofReal (Real.exp (θd * C₀ ω)))
          ((ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
            (measurable_const.mul measurable_id))).comp_aemeasurable hC0_m)
          (ENNReal.ofReal (Real.exp (θd * (u / 2))))
        have hsub1 : {ω | u / 2 < C₀ ω}
            ⊆ {ω | ENNReal.ofReal (Real.exp (θd * (u / 2)))
              ≤ ENNReal.ofReal (Real.exp (θd * C₀ ω))} :=
          fun ω hω => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (le_of_lt hω) hθd.le))
        have hint1 := lintegral_exp_fifoExcess_le hdev hδlo (hD.deviceJitter_law none)
          (fun ω b => hD.deviceJitter_nonneg ω none b) (Nat.zero_le b₀)
        have hpos_e : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (θd * (u / 2))) :=
          ENNReal.ofReal_pos.mpr (Real.exp_pos _)
        have hmul_le : ENNReal.ofReal (Real.exp (θd * (u / 2))) * P {ω | u / 2 < C₀ ω}
            ≤ ENNReal.ofReal K_d :=
          (mul_le_mul' le_rfl (measure_mono hsub1)).trans (hmark.trans hint1)
        calc P {ω | u / 2 < C₀ ω}
            ≤ ENNReal.ofReal K_d / ENNReal.ofReal (Real.exp (θd * (u / 2))) :=
              (ENNReal.le_div_iff_mul_le (Or.inl hpos_e.ne') (Or.inl ENNReal.ofReal_ne_top)).mpr
                (by rwa [mul_comm])
          _ = ENNReal.ofReal (K_d * Real.exp (-θd * (u / 2))) := by
              rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), div_eq_mul_inv,
                ← Real.exp_neg, neg_mul]
      have hP2 : P {ω | u / 2 < backlogM ((D ω).hostPaused m.sender) (q_dev ω)}
          ≤ ENNReal.ofReal (Real.exp (-θ * (u / 2))) := by
        have hq_m : Measurable fun v : ℕ → ℝ => fifoMax (fun b' => capEnd b' + v b') b₀ :=
          measurable_fifoMax_at.comp ((measurable_const.prodMk measurable_id).prodMk
            measurable_const)
        have hind_qh : IndepFun q_dev (fun ω => (D ω).hostPaused m.sender) P := by
          have hdisj2 : Disjoint ({Part.deviceJitter (H := H) (R := R) none} : Set (Part H R))
              {Part.hostPaused m.sender} := by simp
          exact streaming_indepFun_parts hD hdisj2
            (hq_m.comp (measurable_pi_apply
              (⟨.deviceJitter none, Set.mem_singleton _⟩ : ({Part.deviceJitter none}
                : Set (Part H R)))))
            (measurable_pi_apply
              (⟨.hostPaused m.sender, Set.mem_singleton _⟩ : ({Part.hostPaused m.sender}
                : Set (Part H R))))
        exact measure_indep_random_time_le
          (hq_m.comp_aemeasurable (hD.deviceJitter_law none).aemeasurable)
          (hD.hostPaused_law m.sender).aemeasurable_path hind_qh
          (measurableSet_lt measurable_const
            (measurable_backlogM_apply measurable_snd measurable_fst))
          (Eventually.of_forall fun t => measure_backlogM_gt_le_of_subExp
            (streaming_hostPaused_episode hD m.sender)
            (hsub.host m.sender) (hst.host m.sender) t (by linarith))
      calc P {ω | ((b₀, capEnd), ((D ω).deviceJitter none, (D ω).hostPaused m.sender)) ∈ A_loc}
          ≤ P {ω | u / 2 < C₀ ω}
              + P {ω | u / 2 < backlogM ((D ω).hostPaused m.sender) (q_dev ω)} :=
            (measure_mono hsub_ev).trans (measure_union_le _ _)
        _ ≤ ENNReal.ofReal (K_d * Real.exp (-θd * (u / 2)))
              + ENNReal.ofReal (Real.exp (-θ * (u / 2))) := add_le_add hP1 hP2
        _ = ENNReal.ofReal (K_d * Real.exp (-θd * (u / 2)) + Real.exp (-θ * (u / 2))) :=
            (ENNReal.ofReal_add (by positivity) (by positivity)).symm
        _ ≤ ENNReal.ofReal (C * Real.exp (-α * u)) := ENNReal.ofReal_le_ofReal <| by
            have hα1 : α ≤ θd / 2 := div_le_div_of_nonneg_right (min_le_left θd θ) zero_le_two
            have hα2 : α ≤ θ / 2 := div_le_div_of_nonneg_right (min_le_right θd θ) zero_le_two
            have h1 : Real.exp (-θd * (u / 2)) ≤ Real.exp (-α * u) :=
              Real.exp_le_exp.mpr (by nlinarith)
            have h2 : Real.exp (-θ * (u / 2)) ≤ Real.exp (-α * u) :=
              Real.exp_le_exp.mpr (by nlinarith)
            have h3 : K_d * Real.exp (-θd * (u / 2)) ≤ K_d * Real.exp (-α * u) :=
              mul_le_mul_of_nonneg_left h1 hKd_pos.le
            change _ ≤ (K_d + 1) * Real.exp (-α * u); linarith
    · have hempty
        : {ω | ((b₀, capEnd), ((D ω).deviceJitter none, (D ω).hostPaused m.sender)) ∈ A_loc}
          = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ h => hgood h.1
      rw [hempty, measure_empty]; exact zero_le
  have hmain := measure_indep_random_time_le hT_aem
    ((hD.deviceJitter_law none).aemeasurable.prodMk (hD.hostPaused_law m.sender).aemeasurable_path)
    hind_osc_loc hA_m (Eventually.of_forall hfix)
  refine le_trans (measure_mono_ae ?_) hmain
  filter_upwards [hD.ae_regular] with ω hreg
  intro hlt
  have hsh := hD.shaped ω
  have hcap_eq : ∀ b, capEndOf (oscVal ω) b = (D ω).captureAtM f ((b + 1) * bs - 1) := fun b =>
    drawOfSubsetParts_captureAtM f Set.Subset.rfl (D ω) ((b + 1) * bs - 1)
  have hgood : GoodCap m (capEndOf (oscVal ω)) := fun b₁ b₂ hb => by
    rw [hcap_eq b₁, hcap_eq b₂]; exact (captureAtM_block_bounds hreg hsh hb).2.2
  refine ⟨hgood, ?_⟩
  set b₀ := φ (oscVal ω)
  have hle_b₀ : forwardDeliveryLag m f r (fun b => Q b ω) b₀ (D ω)
      ≤ ENNReal.ofReal ((D ω).handedAtM f b₀ - (D ω).captureAtM f ((b₀ + 1) * bs - 1)) := by
    have hi := iInf_le (fun b : {b : ℕ // b₀ ≤ b} =>
      match capBlockDelivAtM m f r (fun b => Q b ω) b.1 (D ω) with
      | some t => ENNReal.ofReal (t - (D ω).captureAtM f ((b₀ + 1) * bs - 1))
      | none => (⊤ : ℝ≥0∞)) ⟨b₀, le_rfl⟩
    simpa [forwardDeliveryLag, capBlockDelivAtM, hloc, bs] using hi
  have hu_lt : u < (D ω).handedAtM f b₀ - (D ω).captureAtM f ((b₀ + 1) * bs - 1) := by
    have hlt2 := lt_of_lt_of_le hlt hle_b₀
    by_contra hnot; push Not at hnot
    exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hnot) hlt2
  have hhand_eq : (D ω).handedAtM f b₀
      = fifoMax (fun b' => capEndOf (oscVal ω) b' + (D ω).deviceJitter none b') b₀
        + backlogM ((D ω).hostPaused m.sender)
            (fifoMax (fun b' => capEndOf (oscVal ω) b' + (D ω).deviceJitter none b') b₀) := by
    rw [Draw.handedAtM_eq hreg hsh, GenerativeWorld.handledAt,
      ← backlogM_eq_backlog (hsh.hostPaused_monotone m.sender) (hsh.hostPaused_right m.sender)]
    congr 1
    · congr 1; funext b'; rw [hcap_eq b', Draw.captureAtM_eq hreg]
    · congr 2; funext b'; rw [hcap_eq b', Draw.captureAtM_eq hreg]
  have hc_eq := hcap_eq b₀
  dsimp only [A_loc, T_osc]
  change u < (fifoMax (fun b' => capEndOf (oscVal ω) b' + (D ω).deviceJitter none b') b₀
      - capEndOf (oscVal ω) b₀)
    + backlogM ((D ω).hostPaused m.sender)
        (fifoMax (fun b' => capEndOf (oscVal ω) b' + (D ω).deviceJitter none b') b₀)
  linarith

/-- Helper 1 for remote forward delivery tail: optional-skipping invariance splits the
predictably reindexed `(dropped, pktJitter)` sequence into two independent i.i.d. sequences
jointly independent of `nonDropPktVal`. -/
private theorem predictable_drop_pkt_split [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) (a b_h : H) {Q : ℕ → Ω → ℕ}
    (hQ_pred : ∀ b, IsPredictable (fun ω => nonDropPktVal a b_h (D ω))
      (fun ω q => ((D ω).dropped a b_h q, (D ω).pktJitter a b_h q)) (Q b))
    (hQ_mono : ∀ b ω, Q b ω < Q (b + 1) ω) :
    let Y : Ω → ℕ → Bool × ℝ :=
      fun ω b => ((D ω).dropped a b_h (Q b ω), (D ω).pktJitter a b_h (Q b ω))
    IndepFun (fun ω => nonDropPktVal a b_h (D ω)) Y P
      ∧ HasLaw Y (Measure.infinitePi fun _ : ℕ =>
          (StreamingWorld.dropLaw (f.lossProbability a b_h)).prod (f.pktJitterLaw a b_h)) P
      ∧ HasLaw (fun ω b => (Y ω b).1)
          (Measure.infinitePi fun _ : ℕ => StreamingWorld.dropLaw (f.lossProbability a b_h)) P
      ∧ HasLaw (fun ω b => (Y ω b).2) (Measure.infinitePi fun _ : ℕ => f.pktJitterLaw a b_h) P
      ∧ IndepFun (fun ω b => (Y ω b).1) (fun ω b => (Y ω b).2) P := by
  have _ := hD.prob
  have hG_aem : AEMeasurable (fun ω => nonDropPktVal a b_h (D ω)) P :=
    aemeasurable_subsetParts hD (nonDropPktParts a b_h)
  have hX_law : ∀ j : ℕ, HasLaw (fun ω => ((D ω).dropped a b_h j, (D ω).pktJitter a b_h j))
      ((StreamingWorld.dropLaw (f.lossProbability a b_h)).prod (f.pktJitterLaw a b_h)) P := by
    intro j
    have hd_j := hD.dropped_law a b_h j
    have hp_j : HasLaw (fun ω => (D ω).pktJitter a b_h j) (f.pktJitterLaw a b_h) P :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ => f.pktJitterLaw a b_h) j).hasLaw.fun_comp
        (hD.pktJitter_law a b_h)
    have hind_dp : IndepFun (fun ω => (D ω).dropped a b_h j)
        (fun ω => (D ω).pktJitter a b_h j) P := by
      have hdisj : Disjoint ({Part.dropped (R := R) a b_h j} : Set (Part H R))
          {Part.pktJitter a b_h} := by simp
      exact streaming_indepFun_parts hD hdisj
        (measurable_pi_apply (⟨.dropped a b_h j, Set.mem_singleton _⟩ :
          ({Part.dropped a b_h j} : Set (Part H R))))
        ((measurable_pi_apply j).comp (measurable_pi_apply
          (⟨.pktJitter a b_h, Set.mem_singleton _⟩ : ({Part.pktJitter a b_h} : Set (Part H R)))))
    refine ⟨hd_j.aemeasurable.prodMk hp_j.aemeasurable, ?_⟩
    rw [(indepFun_iff_map_prod_eq_prod_map_map hd_j.aemeasurable hp_j.aemeasurable).mp hind_dp,
      hd_j.map_eq, hp_j.map_eq]
  have hX_past : ∀ j : ℕ, IndepFun (fun ω => ((D ω).dropped a b_h j, (D ω).pktJitter a b_h j))
      (pastOf (fun ω => nonDropPktVal a b_h (D ω))
        (fun ω q => ((D ω).dropped a b_h q, (D ω).pktJitter a b_h q)) j) P := by
    intro j
    let S_left : Set (Part H R) := nonDropPktParts a b_h ∪ {p | ∃ i : Fin j, p = .dropped a b_h i.1}
    have hdisj_dj : Disjoint ({Part.dropped (R := R) a b_h j} : Set (Part H R)) S_left := by
      rw [Set.disjoint_singleton_left]
      rintro (h | ⟨i, hi⟩)
      · exact h.1 j rfl
      · exact absurd (Part.dropped.inj hi).2.2 i.isLt.ne'
    have hind_drop : IndepFun (fun ω => (D ω).dropped a b_h j)
        (fun ω => (nonDropPktVal a b_h (D ω), fun i : Fin j => (D ω).dropped a b_h i.1)) P := by
      let ψ : ((p : S_left) → p.1.Val) →
          ((p : nonDropPktParts (R := R) a b_h) → p.1.Val) × (Fin j → Bool) := fun vv =>
        (fun p => vv ⟨p.1, Or.inl p.2⟩, fun i => vv ⟨.dropped a b_h i.1, Or.inr ⟨i, rfl⟩⟩)
      have hψ : Measurable ψ := (measurable_pi_iff.mpr fun _ => measurable_pi_apply _).prodMk
        (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)
      exact streaming_indepFun_parts hD hdisj_dj
        (measurable_pi_apply (⟨.dropped a b_h j, Set.mem_singleton _⟩ :
          ({Part.dropped a b_h j} : Set (Part H R)))) hψ
    have hind_pkt : IndepFun (fun ω => (D ω).pktJitter a b_h j)
        (fun ω (i : Fin j) => (D ω).pktJitter a b_h i.1) P := by
      have hiind : iIndepFun (fun q ω => (D ω).pktJitter a b_h q) P :=
        (iIndepFun_iff_map_fun_eq_infinitePi_map₀'
          (X := fun q ω => (D ω).pktJitter a b_h q) fun q =>
          (measurable_pi_apply q).comp_aemeasurable (hD.pktJitter_law a b_h).aemeasurable).mpr <| by
        have hev : ∀ q, P.map (fun ω => (D ω).pktJitter a b_h q) = f.pktJitterLaw a b_h := fun q =>
          ((measurePreserving_eval_infinitePi (fun _ : ℕ => f.pktJitterLaw a b_h) q).hasLaw.fun_comp
            (hD.pktJitter_law a b_h)).map_eq
        simp only [hev]; exact (hD.pktJitter_law a b_h).map_eq
      have hdisj_f : Disjoint ({j} : Finset ℕ) (Finset.range j) :=
        Finset.disjoint_singleton_left.mpr (by simp)
      have hraw := hiind.indepFun_finset₀ {j} (Finset.range j) hdisj_f fun q =>
        (measurable_pi_apply q).comp_aemeasurable (hD.pktJitter_law a b_h).aemeasurable
      exact hraw.comp
        (measurable_pi_apply (⟨j, Finset.mem_singleton_self j⟩ : ({j} : Finset ℕ)))
        (measurable_pi_iff.mpr fun i : Fin j =>
          measurable_pi_apply (⟨i.1, Finset.mem_range.mpr i.isLt⟩ : Finset.range j))
    have hind_cross : IndepFun
        (fun ω => ((D ω).dropped a b_h j,
          (nonDropPktVal a b_h (D ω), fun i : Fin j => (D ω).dropped a b_h i.1)))
        (fun ω => ((D ω).pktJitter a b_h j,
          fun i : Fin j => (D ω).pktJitter a b_h i.1)) P := by
      let S_all : Set (Part H R) := {p | p ≠ .pktJitter a b_h}
      have hdisj_p : Disjoint S_all {Part.pktJitter (R := R) a b_h} :=
        Set.disjoint_singleton_right.mpr fun h => h rfl
      let φ : ((p : S_all) → p.1.Val) →
          Bool × (((p : nonDropPktParts (R := R) a b_h) → p.1.Val) × (Fin j → Bool)) := fun vv =>
        (vv ⟨.dropped a b_h j, by simp [S_all]⟩,
         (fun p => vv ⟨p.1, p.2.2⟩, fun i => vv ⟨.dropped a b_h i.1, by simp [S_all]⟩))
      have hφ : Measurable φ := (measurable_pi_apply _).prodMk
        ((measurable_pi_iff.mpr fun _ => measurable_pi_apply _).prodMk
          (measurable_pi_iff.mpr fun _ => measurable_pi_apply _))
      let ψ : ((p : ({Part.pktJitter (R := R) a b_h} : Set (Part H R))) → p.1.Val) →
          ℝ × (Fin j → ℝ) := fun vv =>
        (vv ⟨.pktJitter a b_h, Set.mem_singleton _⟩ j,
         fun i => vv ⟨.pktJitter a b_h, Set.mem_singleton _⟩ i.1)
      have hψ : Measurable ψ := ((measurable_pi_apply j).comp (measurable_pi_apply _)).prodMk
        (measurable_pi_iff.mpr fun i => (measurable_pi_apply i.1).comp (measurable_pi_apply _))
      exact streaming_indepFun_parts hD hdisj_p hφ hψ
    have hcomb := indepFun_prod_pair
      (hD.dropped_law a b_h j).aemeasurable
      (hG_aem.prodMk (aemeasurable_pi_iff.mpr fun i : Fin j =>
        (hD.dropped_law a b_h i.1).aemeasurable))
      ((measurable_pi_apply j).comp_aemeasurable (hD.pktJitter_law a b_h).aemeasurable)
      (aemeasurable_pi_iff.mpr fun i : Fin j =>
        (measurable_pi_apply i.1).comp_aemeasurable (hD.pktJitter_law a b_h).aemeasurable)
      hind_cross hind_drop hind_pkt
    let reR : (((p : nonDropPktParts (R := R) a b_h) → p.1.Val) × (Fin j → Bool)) × (Fin j → ℝ) →
        ((p : nonDropPktParts (R := R) a b_h) → p.1.Val) × (Fin j → Bool × ℝ) := fun q =>
      (q.1.1, fun i => (q.1.2 i, q.2 i))
    have hreR : Measurable reR := (measurable_fst.comp measurable_fst).prodMk
      (measurable_pi_iff.mpr fun i =>
        ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).prodMk
          ((measurable_pi_apply i).comp measurable_snd))
    exact hcomb.comp measurable_id hreR
  obtain ⟨hGY_ind, hY_law⟩ := indepFun_hasLaw_eval_predictable hG_aem hX_law hX_past hQ_pred hQ_mono
  obtain ⟨hY₁, hY₂, hY₁₂⟩ := indepFun_pi_fst_snd_infinitePi hY_law
  exact ⟨hGY_ind, hY_law, hY₁, hY₂, hY₁₂⟩

/-- Part subsets used in the remote forward delivery tail decomposition. -/
private def remoteS1Parts (a b_h : H) : Set (Part H R) :=
  {p | p ∈ oscParts H R ∨ p = .deviceJitter none ∨ p = .hostPaused a
    ∨ p = .linkPaused a b_h ∨ p = .outage a b_h ∨ p = .mediumStorm a ∨ p = .channelStorm}

private def remotePreRxParts (a b_h : H) : Set (Part H R) :=
  {p | p ≠ .rxJitterLevel b_h ∧ p ≠ .hostPaused b_h ∧ (∀ q, p ≠ .dropped a b_h q)
    ∧ p ≠ .pktJitter a b_h}

private def remotePreHostParts (a b_h : H) : Set (Part H R) :=
  {p | p ≠ .hostPaused b_h ∧ (∀ q, p ≠ .dropped a b_h q) ∧ p ≠ .pktJitter a b_h}

private theorem remoteS1Parts_sub_nd (a b_h : H) :
    remoteS1Parts (R := R) a b_h ⊆ nonDropPktParts a b_h := by
  rintro p (h | rfl | rfl | rfl | rfl | rfl | rfl)
  · rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
      exact ⟨fun _ => by simp, by simp⟩
  all_goals exact ⟨fun _ => by simp, by simp⟩

private theorem remoteS1Parts_sub_preRx {a b_h : H} (hab : a ≠ b_h) :
    remoteS1Parts (R := R) a b_h ⊆ remotePreRxParts a b_h := by
  rintro p (h | rfl | rfl | rfl | rfl | rfl | rfl)
  · rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
      exact ⟨by simp, by simp, fun _ => by simp, by simp⟩
  · exact ⟨by simp, by simp, fun _ => by simp, by simp⟩
  · exact ⟨by simp, fun heq => hab (Part.hostPaused.inj heq), fun _ => by simp, by simp⟩
  · exact ⟨by simp, by simp, fun _ => by simp, by simp⟩
  · exact ⟨by simp, by simp, fun _ => by simp, by simp⟩
  · exact ⟨by simp, by simp, fun _ => by simp, by simp⟩
  · exact ⟨by simp, by simp, fun _ => by simp, by simp⟩

/-- Helper 2 for remote forward delivery tail: Stage 1 failure probability `E₀` bound by
conditioning on `oscParts`. -/
private theorem remote_quiet_E0_bound [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) (a b_h : H) {Y : Ω → ℕ → Bool × ℝ}
    (hGY_ind : IndepFun (fun ω => nonDropPktVal a b_h (D ω)) Y P)
    (hY₁_law : HasLaw (fun ω b => (Y ω b).1)
      (Measure.infinitePi fun _ : ℕ => StreamingWorld.dropLaw (f.lossProbability a b_h)) P)
    (W_drain W_step η : ℝ) (M_ep : ℕ)
    (hquiet : ∀ (b₀ : ℕ) (capEnd : ℕ → ℝ), GoodCap m capEnd →
      P {ω | ∀ j < M_ep,
          let b := epBlock W_drain W_step b₀ capEnd j
          let q := fifoMax (fun b' => capEnd b' + (D ω).deviceJitter none b') b
          ¬ (q ≤ capEnd b₀ + ((j + 1 : ℕ) : ℝ) * W_step
              ∧ backlogM ((D ω).hostPaused a) q = 0
              ∧ backlogM ((D ω).linkPaused a b_h) q = 0
              ∧ backlogM ((D ω).outage a b_h) q = 0
              ∧ backlogM ((D ω).mediumStorm a) q = 0
              ∧ backlogM (D ω).channelStorm (q + (1 / 2) * f.roundTrip m.sender m.sender) = 0
              ∧ (Y ω b).1 = false)}
        ≤ ENNReal.ofReal (2 * Real.exp (-η * (M_ep : ℝ))))
    (φ : ((p : oscParts H R) → p.1.Val) → ℕ) (hφ : Measurable φ) :
    let oscVal : Ω → (p : oscParts H R) → p.1.Val :=
      fun ω p => (D ω).part (GenerativeWorld.refOrientation H) p.1
    let capEndOf : ((p : oscParts H R) → p.1.Val) → ℕ → ℝ := fun vv b =>
      (drawOfSubsetParts (oscParts H R) vv).captureAtM f ((b + 1) * m.devBlockSize none - 1)
    P {ω | GoodCap m (capEndOf (oscVal ω)) ∧ ∀ j < M_ep,
        let b := epBlock W_drain W_step (φ (oscVal ω)) (capEndOf (oscVal ω)) j
        let q := fifoMax (fun b' => capEndOf (oscVal ω) b' + (D ω).deviceJitter none b') b
        ¬ (q ≤ capEndOf (oscVal ω) (φ (oscVal ω)) + ((j + 1 : ℕ) : ℝ) * W_step
            ∧ backlogM ((D ω).hostPaused a) q = 0
            ∧ backlogM ((D ω).linkPaused a b_h) q = 0
            ∧ backlogM ((D ω).outage a b_h) q = 0
            ∧ backlogM ((D ω).mediumStorm a) q = 0
            ∧ backlogM (D ω).channelStorm (q + (1 / 2) * f.roundTrip m.sender m.sender) = 0
            ∧ (Y ω b).1 = false)}
      ≤ ENNReal.ofReal (2 * Real.exp (-η * (M_ep : ℝ))) := by
  have _ := hD.prob
  set bs : ℕ := m.devBlockSize none
  let oscVal : Ω → (p : oscParts H R) → p.1.Val :=
    fun ω p => (D ω).part (GenerativeWorld.refOrientation H) p.1
  let capEndOf : ((p : oscParts H R) → p.1.Val) → ℕ → ℝ := fun vv b =>
    (drawOfSubsetParts (oscParts H R) vv).captureAtM f ((b + 1) * bs - 1)
  have hcapEndOf_m : Measurable capEndOf :=
    measurable_pi_iff.mpr fun b =>
      (measurable_captureAtM f ((b + 1) * bs - 1)).comp (measurable_drawOfSubsetParts _)
  let T_osc : Ω → ℕ × (ℕ → ℝ) := fun ω => (φ (oscVal ω), capEndOf (oscVal ω))
  have hT_aem : AEMeasurable T_osc P :=
    (hφ.prodMk hcapEndOf_m).comp_aemeasurable (aemeasurable_subsetParts hD (oscParts H R))
  let S_five : Set (Part H R) :=
    {.deviceJitter none, .hostPaused a, .linkPaused a b_h, .outage a b_h, .mediumStorm a,
      .channelStorm}
  have hosc_nd : oscParts H R ⊆ nonDropPktParts a b_h :=
    fun p hp => remoteS1Parts_sub_nd a b_h (Or.inl hp)
  have hdisj_o5 : Disjoint (oscParts H R) S_five := by
    rw [Set.disjoint_left]; intro p hp h5
    rcases h5 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [oscParts] at hp
  have hind_o5 : IndepFun T_osc
      (fun ω => ((D ω).deviceJitter none, (D ω).hostPaused a,
        (D ω).linkPaused a b_h, (D ω).outage a b_h, (D ω).mediumStorm a, (D ω).channelStorm)) P :=
    by
    let proj : ((p : S_five) → p.1.Val)
        → (ℕ → ℝ) × (Time → ℝ) × (Time → ℝ) × (Time → ℝ) × (Time → ℝ) × (Time → ℝ) :=
      fun vv => (vv ⟨.deviceJitter none, by simp [S_five]⟩,
        vv ⟨.hostPaused a, by simp [S_five]⟩,
        vv ⟨.linkPaused a b_h, by simp [S_five]⟩,
        vv ⟨.outage a b_h, by simp [S_five]⟩,
        vv ⟨.mediumStorm a, by simp [S_five]⟩,
        vv ⟨.channelStorm, by simp [S_five]⟩)
    have hproj : Measurable proj := (measurable_pi_apply _).prodMk ((measurable_pi_apply _).prodMk
      ((measurable_pi_apply _).prodMk ((measurable_pi_apply _).prodMk
        ((measurable_pi_apply _).prodMk (measurable_pi_apply _)))))
    exact streaming_indepFun_parts hD hdisj_o5 (hφ.prodMk hcapEndOf_m) hproj
  have hY₁_ind_5o : IndepFun
      (fun ω => (((D ω).deviceJitter none, (D ω).hostPaused a,
        (D ω).linkPaused a b_h, (D ω).outage a b_h, (D ω).mediumStorm a, (D ω).channelStorm),
        T_osc ω))
      (fun ω b => (Y ω b).1) P := by
    have hp1 : Measurable fun vv : (p : nonDropPktParts (R := R) a b_h) → p.1.Val =>
        vv ⟨.deviceJitter none, ⟨fun _ => by simp, by simp⟩⟩ :=
      measurable_pi_apply _
    have hp2 : Measurable fun vv : (p : nonDropPktParts (R := R) a b_h) → p.1.Val =>
        vv ⟨.hostPaused a, ⟨fun _ => by simp, by simp⟩⟩ :=
      measurable_pi_apply _
    have hp3 : Measurable fun vv : (p : nonDropPktParts (R := R) a b_h) → p.1.Val =>
        vv ⟨.linkPaused a b_h, ⟨fun _ => by simp, by simp⟩⟩ :=
      measurable_pi_apply _
    have hp4 : Measurable fun vv : (p : nonDropPktParts (R := R) a b_h) → p.1.Val =>
        vv ⟨.outage a b_h, ⟨fun _ => by simp, by simp⟩⟩ :=
      measurable_pi_apply _
    have hp5 : Measurable fun vv : (p : nonDropPktParts (R := R) a b_h) → p.1.Val =>
        vv ⟨.mediumStorm a, ⟨fun _ => by simp, by simp⟩⟩ :=
      measurable_pi_apply _
    have hp6 : Measurable fun vv : (p : nonDropPktParts (R := R) a b_h) → p.1.Val =>
        vv ⟨.channelStorm, ⟨fun _ => by simp, by simp⟩⟩ :=
      measurable_pi_apply _
    have htoOsc : Measurable fun vv : (p : nonDropPktParts (R := R) a b_h) → p.1.Val =>
        (fun p : oscParts H R => vv ⟨p.1, hosc_nd p.2⟩) :=
      measurable_pi_iff.mpr fun (p : oscParts H R) =>
        measurable_pi_apply (⟨p.1, hosc_nd p.2⟩ : nonDropPktParts (R := R) a b_h)
    have hpr : Measurable fun vv : (p : nonDropPktParts (R := R) a b_h) → p.1.Val =>
        ((vv ⟨.deviceJitter none, ⟨fun _ => by simp, by simp⟩⟩,
          vv ⟨.hostPaused a, ⟨fun _ => by simp, by simp⟩⟩,
          vv ⟨.linkPaused a b_h, ⟨fun _ => by simp, by simp⟩⟩,
          vv ⟨.outage a b_h, ⟨fun _ => by simp, by simp⟩⟩,
          vv ⟨.mediumStorm a, ⟨fun _ => by simp, by simp⟩⟩,
          vv ⟨.channelStorm, ⟨fun _ => by simp, by simp⟩⟩),
         (φ fun p => vv ⟨p.1, hosc_nd p.2⟩, capEndOf fun p => vv ⟨p.1, hosc_nd p.2⟩)) :=
      (hp1.prodMk (hp2.prodMk (hp3.prodMk (hp4.prodMk (hp5.prodMk hp6))))).prodMk
        ((hφ.prodMk hcapEndOf_m).comp htoOsc)
    exact hGY_ind.comp hpr (measurable_pi_iff.mpr fun b =>
      measurable_fst.comp (measurable_pi_apply b))
  have hind_T : IndepFun T_osc
      (fun ω => (((D ω).deviceJitter none, (D ω).hostPaused a,
        (D ω).linkPaused a b_h, (D ω).outage a b_h, (D ω).mediumStorm a, (D ω).channelStorm),
        fun b => (Y ω b).1)) P :=
    (indepFun_pair_right_of_indep
      ((hD.deviceJitter_law none).aemeasurable.prodMk
        ((hD.hostPaused_law a).aemeasurable_path.prodMk
          ((hD.linkPaused_law a b_h).aemeasurable_path.prodMk
            ((hD.outage_law a b_h).aemeasurable_path.prodMk
              ((hD.mediumStorm_law a).aemeasurable_path.prodMk
                hD.channelStorm_law.aemeasurable_path)))))
      hT_aem hY₁_law.aemeasurable hind_o5.symm hY₁_ind_5o).symm
  let Q5 := (ℕ → ℝ) × (Time → ℝ) × (Time → ℝ) × (Time → ℝ) × (Time → ℝ) × (Time → ℝ)
  let A0 : Set ((ℕ × (ℕ → ℝ)) × (Q5 × (ℕ → Bool))) :=
    {p | GoodCap m p.1.2 ∧ ∀ j < M_ep,
      let b := epBlock W_drain W_step p.1.1 p.1.2 j
      let q := fifoMax (fun b' => p.1.2 b' + p.2.1.1 b') b
      ¬ (q ≤ p.1.2 p.1.1 + ((j + 1 : ℕ) : ℝ) * W_step
          ∧ backlogM p.2.1.2.1 q = 0
          ∧ backlogM p.2.1.2.2.1 q = 0
          ∧ backlogM p.2.1.2.2.2.1 q = 0
          ∧ backlogM p.2.1.2.2.2.2.1 q = 0
          ∧ backlogM p.2.1.2.2.2.2.2 (q + (1 / 2) * f.roundTrip m.sender m.sender) = 0
          ∧ p.2.2 b = false)}
  have hA0_m : MeasurableSet A0 := by
    have hbody : ∀ j : ℕ, MeasurableSet
        {p : (ℕ × (ℕ → ℝ)) × (Q5 × (ℕ → Bool)) |
          let b := epBlock W_drain W_step p.1.1 p.1.2 j
          let q := fifoMax (fun b' => p.1.2 b' + p.2.1.1 b') b
          q ≤ p.1.2 p.1.1 + ((j + 1 : ℕ) : ℝ) * W_step
            ∧ backlogM p.2.1.2.1 q = 0
            ∧ backlogM p.2.1.2.2.1 q = 0
            ∧ backlogM p.2.1.2.2.2.1 q = 0
            ∧ backlogM p.2.1.2.2.2.2.1 q = 0
            ∧ backlogM p.2.1.2.2.2.2.2 (q + (1 / 2) * f.roundTrip m.sender m.sender) = 0
            ∧ p.2.2 b = false} := fun j => by
      have hb : Measurable fun p : (ℕ × (ℕ → ℝ)) × (Q5 × (ℕ → Bool)) =>
          epBlock W_drain W_step p.1.1 p.1.2 j :=
        (measurable_epBlock W_drain W_step j).comp measurable_fst
      have hq : Measurable fun p : (ℕ × (ℕ → ℝ)) × (Q5 × (ℕ → Bool)) =>
          fifoMax (fun b' => p.1.2 b' + p.2.1.1 b') (epBlock W_drain W_step p.1.1 p.1.2 j) :=
        measurable_fifoMax_at.comp
          (((measurable_snd.comp measurable_fst).prodMk
            (measurable_fst.comp (measurable_fst.comp measurable_snd))).prodMk hb)
      have hc0 : Measurable fun p : (ℕ × (ℕ → ℝ)) × (Q5 × (ℕ → Bool)) => p.1.2 p.1.1 :=
        measurable_eval_nat_val (measurable_snd.comp measurable_fst)
          (measurable_fst.comp measurable_fst)
      have h1 := measurableSet_le hq (hc0.add (measurable_const (a := ((j + 1 : ℕ) : ℝ) * W_step)))
      have hx1 : Measurable fun p : (ℕ × (ℕ → ℝ)) × (Q5 × (ℕ → Bool)) => p.2.1.2.1 :=
        measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))
      have hx2 : Measurable fun p : (ℕ × (ℕ → ℝ)) × (Q5 × (ℕ → Bool)) => p.2.1.2.2.1 :=
        measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
          (measurable_fst.comp measurable_snd)))
      have hx3 : Measurable fun p : (ℕ × (ℕ → ℝ)) × (Q5 × (ℕ → Bool)) => p.2.1.2.2.2.1 :=
        measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
          (measurable_fst.comp measurable_snd))))
      have hx4 : Measurable fun p : (ℕ × (ℕ → ℝ)) × (Q5 × (ℕ → Bool)) => p.2.1.2.2.2.2.1 :=
        measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
          (measurable_snd.comp (measurable_fst.comp measurable_snd)))))
      have hx5 : Measurable fun p : (ℕ × (ℕ → ℝ)) × (Q5 × (ℕ → Bool)) => p.2.1.2.2.2.2.2 :=
        measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
          (measurable_snd.comp (measurable_fst.comp measurable_snd)))))
      have h2 := (measurableSet_singleton (0 : ℝ)).preimage (measurable_backlogM_apply hx1 hq)
      have h3 := (measurableSet_singleton (0 : ℝ)).preimage (measurable_backlogM_apply hx2 hq)
      have h4 := (measurableSet_singleton (0 : ℝ)).preimage (measurable_backlogM_apply hx3 hq)
      have h4s := (measurableSet_singleton (0 : ℝ)).preimage (measurable_backlogM_apply hx4 hq)
      have h4c := (measurableSet_singleton (0 : ℝ)).preimage
        (measurable_backlogM_apply hx5
          (hq.add (measurable_const (a := (1 / 2) * f.roundTrip m.sender m.sender))))
      have h5 := (measurableSet_singleton false).preimage
        (measurable_eval_nat_val (measurable_snd.comp measurable_snd) hb)
      exact h1.inter (h2.inter (h3.inter (h4.inter (h4s.inter (h4c.inter h5)))))
    have heq : A0 = ((Prod.snd ∘ Prod.fst) ⁻¹' {c | GoodCap m c})
        ∩ ⋂ j ∈ Finset.range M_ep,
          {p | let b := epBlock W_drain W_step p.1.1 p.1.2 j
               let q := fifoMax (fun b' => p.1.2 b' + p.2.1.1 b') b
               q ≤ p.1.2 p.1.1 + ((j + 1 : ℕ) : ℝ) * W_step
                 ∧ backlogM p.2.1.2.1 q = 0
                 ∧ backlogM p.2.1.2.2.1 q = 0
                 ∧ backlogM p.2.1.2.2.2.1 q = 0
                 ∧ backlogM p.2.1.2.2.2.2.1 q = 0
                 ∧ backlogM p.2.1.2.2.2.2.2 (q + (1 / 2) * f.roundTrip m.sender m.sender) = 0
                 ∧ p.2.2 b = false}ᶜ := by
      ext p; simp [A0, Finset.mem_range]
    rw [heq]
    exact ((measurableSet_goodCap m).preimage (measurable_snd.comp measurable_fst)).inter
      (Finset.measurableSet_biInter _ fun j _ => (hbody j).compl)
  exact measure_indep_random_time_le hT_aem
    (((hD.deviceJitter_law none).aemeasurable.prodMk
        ((hD.hostPaused_law a).aemeasurable_path.prodMk
          ((hD.linkPaused_law a b_h).aemeasurable_path.prodMk
            ((hD.outage_law a b_h).aemeasurable_path.prodMk
              ((hD.mediumStorm_law a).aemeasurable_path.prodMk
                hD.channelStorm_law.aemeasurable_path))))).prodMk hY₁_law.aemeasurable)
    hind_T hA0_m (Eventually.of_forall fun ⟨b₀, capEnd⟩ => by
      by_cases hg : GoodCap m capEnd
      · simpa only [A0, Q5, Set.mem_ofPred_eq, hg, true_and] using hquiet b₀ capEnd hg
      · have he : {ω | ((b₀, capEnd), (((D ω).deviceJitter none, (D ω).hostPaused a,
            (D ω).linkPaused a b_h, (D ω).outage a b_h, (D ω).mediumStorm a, (D ω).channelStorm),
            fun b => (Y ω b).1)) ∈ A0} = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun _ h => hg h.1
        rw [he, measure_empty]; exact zero_le)

/-- Helper 3 for remote forward delivery tail: given measurable `(bStarOf, qStarOf)` on
`(remoteS1Parts a b_h) × (ℕ → Bool)`, bounds all 5 post-release delay tails (`txJitter`,
`jitter`, `pktJitter`, `rxJitter`, `hostPaused b_h`). -/
private theorem remote_post5_bounds [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) {θ M θj Mj : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M) (hjit : JitterSubExp f θj Mj)
    {a b_h : H} (hab : a ≠ b_h) {Y : Ω → ℕ → Bool × ℝ}
    (hGY_ind : IndepFun (fun ω => nonDropPktVal a b_h (D ω)) Y P)
    (hY_law : HasLaw Y (Measure.infinitePi fun _ : ℕ =>
      (StreamingWorld.dropLaw (f.lossProbability a b_h)).prod (f.pktJitterLaw a b_h)) P)
    (hY₁_law : HasLaw (fun ω b => (Y ω b).1)
      (Measure.infinitePi fun _ : ℕ => StreamingWorld.dropLaw (f.lossProbability a b_h)) P)
    (hY₂_law : HasLaw (fun ω b => (Y ω b).2) (Measure.infinitePi fun _ : ℕ =>
      f.pktJitterLaw a b_h) P)
    (hY₁₂_ind : IndepFun (fun ω b => (Y ω b).1) (fun ω b => (Y ω b).2) P)
    (bStarOf : (((p : remoteS1Parts (R := R) a b_h) → p.1.Val) × (ℕ → Bool)) → ℕ)
    (qStarOf : (((p : remoteS1Parts (R := R) a b_h) → p.1.Val) × (ℕ → Bool)) → ℝ)
    (hbStarOf_m : Measurable bStarOf) (hqStarOf_m : Measurable qStarOf)
    {v : ℝ} (hv_pos : 0 < v) :
    let valS1 : Ω → (p : remoteS1Parts (R := R) a b_h) → p.1.Val :=
      fun ω p => (D ω).part (GenerativeWorld.refOrientation H) p.1
    let valRx : Ω → (p : remotePreRxParts (R := R) a b_h) → p.1.Val :=
      fun ω p => (D ω).part (GenerativeWorld.refOrientation H) p.1
    let bStar : Ω → ℕ := fun ω => bStarOf (valS1 ω, fun b => (Y ω b).1)
    let qStar : Ω → ℝ := fun ω => qStarOf (valS1 ω, fun b => (Y ω b).1)
    let arrStar : Ω → ℝ := fun ω =>
      (drawOfSubsetParts (remotePreRxParts a b_h) (valRx ω)).arrivesAtRxAtM f a b_h (qStar ω) 0
        + (Y ω (bStar ω)).2
    let rchStar : Ω → ℝ := fun ω =>
      arrStar ω
        + (D ω).rxJitterLevel b_h ⌊GenerativeWorld.valueAfter ((D ω).rxJitterCount b_h) (arrStar ω)⌋
    P {ω | v < (D ω).txJitter a (qStar ω)} ≤ ENNReal.ofReal (Mj * Real.exp (-θj * v))
      ∧ P {ω | v < (D ω).jitter a b_h (qStar ω)} ≤ ENNReal.ofReal (Mj * Real.exp (-θj * v))
      ∧ P {ω | v < (Y ω (bStar ω)).2} ≤ ENNReal.ofReal (Mj * Real.exp (-θj * v))
      ∧ P {ω | v < (D ω).rxJitter b_h (arrStar ω)} ≤ ENNReal.ofReal (Mj * Real.exp (-θj * v))
      ∧ P {ω | v < backlogM ((D ω).hostPaused b_h) (rchStar ω)}
          ≤ ENNReal.ofReal (Real.exp (-θ * v)) := by
  have _ := hD.prob
  have hS1_nd := remoteS1Parts_sub_nd (R := R) a b_h
  have hS1_rx := remoteS1Parts_sub_preRx (R := R) hab
  have hSrx_h : remotePreRxParts (R := R) a b_h ⊆ remotePreHostParts a b_h :=
    fun _ h => ⟨h.2.1, h.2.2⟩
  have hSh_nd : remotePreHostParts (R := R) a b_h ⊆ nonDropPktParts a b_h := fun _ h => h.2
  have hG_aem : AEMeasurable (fun ω => nonDropPktVal a b_h (D ω)) P :=
    aemeasurable_subsetParts hD (nonDropPktParts a b_h)
  have hvalS1_m := aemeasurable_subsetParts hD (remoteS1Parts a b_h)
  have hvalRx_m := aemeasurable_subsetParts hD (remotePreRxParts a b_h)
  have hvalH_m := aemeasurable_subsetParts hD (remotePreHostParts a b_h)
  let bStar : Ω → ℕ := fun ω =>
    bStarOf (fun p => (D ω).part (GenerativeWorld.refOrientation H) p.1, fun b => (Y ω b).1)
  let qStar : Ω → ℝ := fun ω =>
    qStarOf (fun p => (D ω).part (GenerativeWorld.refOrientation H) p.1, fun b => (Y ω b).1)
  have hbStar_aem : AEMeasurable bStar P :=
    hbStarOf_m.comp_aemeasurable (hvalS1_m.prodMk hY₁_law.aemeasurable)
  have hqStar_aem : AEMeasurable qStar P :=
    hqStarOf_m.comp_aemeasurable (hvalS1_m.prodMk hY₁_law.aemeasurable)
  let toS1_rx : ((p : remotePreRxParts (R := R) a b_h) → p.1.Val)
      → ((p : remoteS1Parts (R := R) a b_h) → p.1.Val) := fun vv p => vv ⟨p.1, hS1_rx p.2⟩
  have htoS1_rx : Measurable toS1_rx := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  let arrStarOf : (((p : remotePreRxParts (R := R) a b_h) → p.1.Val) × (ℕ → Bool × ℝ)) → ℝ :=
    fun z =>
      (drawOfSubsetParts (remotePreRxParts a b_h) z.1).arrivesAtRxAtM f a b_h
        (qStarOf (toS1_rx z.1, fun b => (z.2 b).1)) 0
        + (z.2 (bStarOf (toS1_rx z.1, fun b => (z.2 b).1))).2
  have harrStarOf_m : Measurable arrStarOf := by
    have hy1 : Measurable fun z : ((p : remotePreRxParts (R :=
      R) a b_h) → p.1.Val) × (ℕ → Bool × ℝ) =>
        fun b => (z.2 b).1 :=
      measurable_pi_iff.mpr fun b =>
        measurable_fst.comp ((measurable_pi_apply b).comp measurable_snd)
    have hy2 : Measurable fun z : ((p : remotePreRxParts (R :=
      R) a b_h) → p.1.Val) × (ℕ → Bool × ℝ) =>
        fun b => (z.2 b).2 :=
      measurable_pi_iff.mpr fun b =>
        measurable_snd.comp ((measurable_pi_apply b).comp measurable_snd)
    have hq_m := hqStarOf_m.comp ((htoS1_rx.comp measurable_fst).prodMk hy1)
    have hb_m := hbStarOf_m.comp ((htoS1_rx.comp measurable_fst).prodMk hy1)
    have harr_base := measurable_arrivesAtRxAtM_comp f a b_h (q := fun _ => 0)
      ((measurable_drawOfSubsetParts (remotePreRxParts a b_h)).comp measurable_fst) hq_m
        measurable_const
    exact harr_base.add (measurable_eval_nat_val hy2 hb_m)
  have harrStar_aem : AEMeasurable
      (fun ω => arrStarOf (fun p => (D ω).part (GenerativeWorld.refOrientation H) p.1, Y ω)) P :=
    harrStarOf_m.comp_aemeasurable (hvalRx_m.prodMk hY_law.aemeasurable)
  let toRx_h : ((p : remotePreHostParts (R := R) a b_h) → p.1.Val)
      → ((p : remotePreRxParts (R := R) a b_h) → p.1.Val) := fun vv p => vv ⟨p.1, hSrx_h p.2⟩
  have htoRx_h : Measurable toRx_h := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  let rchStarOf : (((p : remotePreHostParts (R := R) a b_h) → p.1.Val) × (ℕ → Bool × ℝ)) → ℝ :=
    fun z =>
      let arr := arrStarOf (toRx_h z.1, z.2)
      arr + z.1 ⟨.rxJitterLevel b_h, ⟨by simp, fun _ => by simp, by simp⟩⟩
        ⌊GenerativeWorld.valueAfter
          (z.1 ⟨.rxJitterCount b_h, ⟨by simp, fun _ => by simp, by simp⟩⟩) arr⌋
  have hrchStarOf_m : Measurable rchStarOf := by
    have harr := harrStarOf_m.comp ((htoRx_h.comp measurable_fst).prodMk measurable_snd)
    have hcnt : Measurable fun z : ((p : remotePreHostParts (R :=
      R) a b_h) → p.1.Val) × (ℕ → Bool × ℝ) =>
        (z.1 ⟨.rxJitterCount b_h, ⟨by simp, fun _ => by simp, by simp⟩⟩ : Time → ℝ) :=
      (measurable_pi_apply
        (⟨.rxJitterCount b_h, ⟨by simp, fun _ => by simp, by simp⟩⟩ : remotePreHostParts (R :=
          R) a b_h)).comp
        measurable_fst
    have hlvl : Measurable fun z : ((p : remotePreHostParts (R :=
      R) a b_h) → p.1.Val) × (ℕ → Bool × ℝ) =>
        (z.1 ⟨.rxJitterLevel b_h, ⟨by simp, fun _ => by simp, by simp⟩⟩ : ℤ → ℝ) :=
      (measurable_pi_apply
        (⟨.rxJitterLevel b_h, ⟨by simp, fun _ => by simp, by simp⟩⟩ : remotePreHostParts (R :=
          R) a b_h)).comp
        measurable_fst
    have hidx :=
      Int.measurable_floor.comp (GenerativeWorld.measurable_valueAfter.comp (hcnt.prodMk harr))
    exact harr.add (measurable_eval_int_val hlvl hidx)
  have hrchStar_aem := hrchStarOf_m.comp_aemeasurable (hvalH_m.prodMk hY_law.aemeasurable)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · let S_tx : Set (Part H R) := remoteS1Parts a b_h ∪ {.txJitterCount a}
    have hStx_nd : S_tx ⊆ nonDropPktParts a b_h := by
      rintro p (h | rfl); exact hS1_nd h; exact ⟨fun _ => by simp, by simp⟩
    have hnot : Part.txJitterLevel (R := R) a ∉ S_tx := by
      rintro (h | h)
      · rcases h with h | h | h | h | h | h | h
        · rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
        all_goals cases h
      · cases h
    have hind := indepFun_subset_prod_Y_part hD hY_law.aemeasurable hGY_ind
      hStx_nd ⟨fun _ => by simp, by simp⟩ hnot
    let proj : (((p : S_tx) → p.1.Val) × (ℕ → Bool × ℝ)) → (Time → ℝ) × ℝ := fun z =>
      (z.1 ⟨.txJitterCount a, Or.inr rfl⟩,
       qStarOf (fun p => z.1 ⟨p.1, Or.inl p.2⟩, fun b => (z.2 b).1))
    have hproj : Measurable proj :=
      ((measurable_pi_apply _).comp measurable_fst).prodMk
        (hqStarOf_m.comp ((measurable_pi_iff.mpr fun _ =>
          (measurable_pi_apply _).comp measurable_fst).prodMk
          (measurable_pi_iff.mpr fun b =>
            measurable_fst.comp ((measurable_pi_apply b).comp measurable_snd))))
    have hlaw := streaming_txJitter_law_at hD a hqStar_aem (hind.comp hproj measurable_id)
    rw [show {ω | v < (D ω).txJitter a (qStar ω)} = (fun ω =>
      (D ω).txJitter a (qStar ω)) ⁻¹' Set.Ioi v from rfl,
      ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Ioi, hlaw.map_eq]
    exact (hjit.tx a).measure_Ioi_le v
  · let S_lk : Set (Part H R) := remoteS1Parts a b_h ∪ {.jitterCount a b_h}
    have hSlk_nd : S_lk ⊆ nonDropPktParts a b_h := by
      rintro p (h | rfl); exact hS1_nd h; exact ⟨fun _ => by simp, by simp⟩
    have hnot : Part.jitterLevel (R := R) a b_h ∉ S_lk := by
      rintro (h | h)
      · rcases h with h | h | h | h | h | h | h
        · rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
        all_goals cases h
      · cases h
    have hind := indepFun_subset_prod_Y_part hD hY_law.aemeasurable hGY_ind
      hSlk_nd ⟨fun _ => by simp, by simp⟩ hnot
    let proj : (((p : S_lk) → p.1.Val) × (ℕ → Bool × ℝ)) → (Time → ℝ) × ℝ := fun z =>
      (z.1 ⟨.jitterCount a b_h, Or.inr rfl⟩,
       qStarOf (fun p => z.1 ⟨p.1, Or.inl p.2⟩, fun b => (z.2 b).1))
    have hproj : Measurable proj :=
      ((measurable_pi_apply _).comp measurable_fst).prodMk
        (hqStarOf_m.comp ((measurable_pi_iff.mpr fun _ =>
          (measurable_pi_apply _).comp measurable_fst).prodMk
          (measurable_pi_iff.mpr fun b =>
            measurable_fst.comp ((measurable_pi_apply b).comp measurable_snd))))
    have hlaw := streaming_linkJitter_law_at hD a b_h hqStar_aem (hind.comp hproj measurable_id)
    rw [show {ω | v < (D ω).jitter a b_h (qStar ω)} = (fun ω =>
      (D ω).jitter a b_h (qStar ω)) ⁻¹' Set.Ioi v from rfl,
      ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Ioi, hlaw.map_eq]
    exact (hjit.link a b_h).measure_Ioi_le v
  · have hind_GY1_Y2 : IndepFun (fun ω => (nonDropPktVal a b_h (D ω), fun b => (Y ω b).1))
        (fun ω b => (Y ω b).2) P := by
      have h1 : IndepFun (fun ω => nonDropPktVal a b_h (D ω))
          (fun ω => (fun b => (Y ω b).1, fun b => (Y ω b).2)) P :=
        hGY_ind.comp measurable_id
          ((measurable_pi_iff.mpr fun b => measurable_fst.comp (measurable_pi_apply b)).prodMk
            (measurable_pi_iff.mpr fun b => measurable_snd.comp (measurable_pi_apply b)))
      exact (indepFun_pair_right_of_indep hY₁_law.aemeasurable hY₂_law.aemeasurable hG_aem
        hY₁₂_ind h1.symm).comp (measurable_snd.prodMk measurable_fst) measurable_id
    let toB : (((p : nonDropPktParts (R := R) a b_h) → p.1.Val) × (ℕ → Bool)) → ℕ :=
      fun q => bStarOf (fun p : remoteS1Parts (R := R) a b_h => q.1 ⟨p.1, hS1_nd p.2⟩, q.2)
    have htoB : Measurable toB :=
      hbStarOf_m.comp ((measurable_pi_iff.mpr fun (p : remoteS1Parts (R := R) a b_h) =>
        (measurable_pi_apply (⟨p.1, hS1_nd p.2⟩ : nonDropPktParts (R := R) a b_h)).comp
          measurable_fst).prodMk measurable_snd)
    have hind_bY2 : IndepFun bStar (fun ω b => (Y ω b).2) P := hind_GY1_Y2.comp htoB measurable_id
    exact measure_indep_random_time_le hbStar_aem hY₂_law.aemeasurable hind_bY2
      (measurableSet_lt measurable_const (measurable_eval_nat_val measurable_snd measurable_fst))
      (Eventually.of_forall fun b => by
        have hl : HasLaw (fun ω => (Y ω b).2) (f.pktJitterLaw a b_h) P :=
          (measurePreserving_eval_infinitePi (fun _ : ℕ =>
            f.pktJitterLaw a b_h) b).hasLaw.fun_comp hY₂_law
        change P {ω | v < (Y ω b).2} ≤ ENNReal.ofReal (Mj * Real.exp (-θj * v))
        rw [show {ω | v < (Y ω b).2} = (fun ω => (Y ω b).2) ⁻¹' Set.Ioi v from rfl,
          ← Measure.map_apply_of_aemeasurable hl.aemeasurable measurableSet_Ioi, hl.map_eq]
        exact (hjit.pkt a b_h).measure_Ioi_le v)
  · have hSrx_nd : remotePreRxParts (R := R) a b_h ⊆ nonDropPktParts a b_h := fun _ h => h.2.2
    have hind := indepFun_subset_prod_Y_part hD hY_law.aemeasurable hGY_ind
      (S := remotePreRxParts a b_h) (p₀ := .rxJitterLevel b_h)
      hSrx_nd ⟨fun _ => by simp, by simp⟩ (fun h => h.1 rfl)
    let proj : (((p : remotePreRxParts (R := R) a b_h) → p.1.Val) × (ℕ → Bool × ℝ)) →
        (Time → ℝ) × ℝ := fun z =>
      (z.1 ⟨.rxJitterCount b_h, ⟨by simp, by simp, fun _ => by simp, by simp⟩⟩, arrStarOf z)
    have hproj : Measurable proj :=
      ((measurable_pi_apply _).comp measurable_fst).prodMk harrStarOf_m
    have hlaw := streaming_rxJitter_law_at hD b_h harrStar_aem (hind.comp hproj measurable_id)
    rw [show {ω | v < (D ω).rxJitter b_h (arrStarOf _)} =
        (fun ω => (D ω).rxJitter b_h (arrStarOf (fun p =>
          (D ω).part (GenerativeWorld.refOrientation H) p.1, Y ω)))
          ⁻¹' Set.Ioi v from rfl,
      ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Ioi, hlaw.map_eq]
    exact (hjit.rx b_h).measure_Ioi_le v
  · have hind := indepFun_subset_prod_Y_part hD hY_law.aemeasurable hGY_ind
      (S := remotePreHostParts a b_h) (p₀ := .hostPaused b_h)
      hSh_nd ⟨fun _ => by simp, by simp⟩ (fun h => h.1 rfl)
    exact measure_indep_random_time_le hrchStar_aem (hD.hostPaused_law b_h).aemeasurable_path
      (hind.comp hrchStarOf_m measurable_id)
      (measurableSet_lt measurable_const
        (measurable_backlogM_apply measurable_snd measurable_fst))
      (Eventually.of_forall fun t => measure_backlogM_gt_le_of_subExp
        (streaming_hostPaused_episode hD b_h)
        (hsub.host b_h) (hst.host b_h) t hv_pos.le)

private theorem remotePreRx_arrivesAtRxAtM_eq [DecidableEq H]
    {m : Told H R} (f : Member m) {d : Draw H R} (hsh : d.Shaped f)
    (hswap : ∀ i j, d.split i j + d.split j i = 1) {a b_h : H} (hab : a ≠ b_h)
    (q : ℝ) (k : ℕ) :
    (drawOfSubsetParts (remotePreRxParts a b_h)
        (fun p => d.part (GenerativeWorld.refOrientation H) p.1)).arrivesAtRxAtM f a b_h q 0
      + d.pktJitter a b_h k
    = d.arrivesAtRx f a b_h q k := by
  let valRx : (p : remotePreRxParts (R := R) a b_h) → p.1.Val :=
    fun p => d.part (GenerativeWorld.refOrientation H) p.1
  have hsp_eq : (drawOfSubsetParts (remotePreRxParts a b_h) valRx).split a b_h = d.split a b_h := by
    have h1 : (drawOfSubsetParts (remotePreRxParts a b_h) valRx).split a b_h
        = (Draw.ofParts (d.part (GenerativeWorld.refOrientation H))).split a b_h := by
      simp only [drawOfSubsetParts, Draw.ofParts, valRx, remotePreRxParts]
      split_ifs <;> simp_all
    rw [h1, Draw.ofParts_eq d hswap]
  have hsp_aa_eq : (drawOfSubsetParts (remotePreRxParts a b_h) valRx).split a m.sender
      = d.split a m.sender := by
    have h1 : (drawOfSubsetParts (remotePreRxParts a b_h) valRx).split a m.sender
        = (Draw.ofParts (d.part (GenerativeWorld.refOrientation H))).split a m.sender := by
      simp only [drawOfSubsetParts, Draw.ofParts, valRx, remotePreRxParts]
      split_ifs <;> simp_all
    rw [h1, Draw.ofParts_eq d hswap]
  have hha : (drawOfSubsetParts (remotePreRxParts a b_h) valRx).hostPaused a = d.hostPaused a := by
    have hm : Part.hostPaused (R := R) a ∈ remotePreRxParts a b_h :=
      ⟨by simp, fun heq => hab (Part.hostPaused.inj heq), fun _ => by simp, by simp⟩
    simp only [drawOfSubsetParts, Draw.ofParts, valRx, hm, ↓reduceDIte, Draw.part]
  have hlpa : (drawOfSubsetParts (remotePreRxParts a b_h) valRx).linkPaused a b_h
      = d.linkPaused a b_h := by
    have hm : Part.linkPaused (R := R) a b_h ∈ remotePreRxParts a b_h :=
      ⟨by simp, by simp, fun _ => by simp, by simp⟩
    simp only [drawOfSubsetParts, Draw.ofParts, valRx, hm, ↓reduceDIte, Draw.part]
  have hmsa : (drawOfSubsetParts (remotePreRxParts a b_h) valRx).mediumStorm a
      = d.mediumStorm a := by
    have hm : Part.mediumStorm (R := R) a ∈ remotePreRxParts a b_h :=
      ⟨by simp, by simp, fun _ => by simp, by simp⟩
    simp only [drawOfSubsetParts, Draw.ofParts, valRx, hm, ↓reduceDIte, Draw.part]
  have hcha : (drawOfSubsetParts (remotePreRxParts a b_h) valRx).channelStorm = d.channelStorm := by
    have hm : Part.channelStorm (H := H) (R := R) ∈ remotePreRxParts a b_h :=
      ⟨by simp, by simp, fun _ => by simp, by simp⟩
    simp only [drawOfSubsetParts, Draw.ofParts, valRx, hm, ↓reduceDIte, Draw.part]
  have htxc : (drawOfSubsetParts (remotePreRxParts a b_h) valRx).txJitterCount a
      = d.txJitterCount a := by
    have hm : Part.txJitterCount (R := R) a ∈ remotePreRxParts a b_h :=
      ⟨by simp, by simp, fun _ => by simp, by simp⟩
    simp only [drawOfSubsetParts, Draw.ofParts, valRx, hm, ↓reduceDIte, Draw.part]
  have htxl : (drawOfSubsetParts (remotePreRxParts a b_h) valRx).txJitterLevel a
      = d.txJitterLevel a := by
    have hm : Part.txJitterLevel (R := R) a ∈ remotePreRxParts a b_h :=
      ⟨by simp, by simp, fun _ => by simp, by simp⟩
    simp only [drawOfSubsetParts, Draw.ofParts, valRx, hm, ↓reduceDIte, Draw.part]
  have hjc : (drawOfSubsetParts (remotePreRxParts a b_h) valRx).jitterCount a b_h
      = d.jitterCount a b_h := by
    have hm : Part.jitterCount (R := R) a b_h ∈ remotePreRxParts a b_h :=
      ⟨by simp, by simp, fun _ => by simp, by simp⟩
    simp only [drawOfSubsetParts, Draw.ofParts, valRx, hm, ↓reduceDIte, Draw.part]
  have hjl : (drawOfSubsetParts (remotePreRxParts a b_h) valRx).jitterLevel a b_h
      = d.jitterLevel a b_h := by
    have hm : Part.jitterLevel (R := R) a b_h ∈ remotePreRxParts a b_h :=
      ⟨by simp, by simp, fun _ => by simp, by simp⟩
    simp only [drawOfSubsetParts, Draw.ofParts, valRx, hm, ↓reduceDIte, Draw.part]
  have hpkt0 : (drawOfSubsetParts (remotePreRxParts a b_h) valRx).pktJitter a b_h 0 = 0 := by
    have hnm : Part.pktJitter (R := R) a b_h ∉ remotePreRxParts a b_h := fun h => h.2.2.2 rfl
    simp only [drawOfSubsetParts, Draw.ofParts, hnm, ↓reduceDIte, defaultPartVal]
  have hlvM : (drawOfSubsetParts (remotePreRxParts a b_h) valRx).leavesAtM a q = d.leaves a q := by
    unfold Draw.leavesAtM Draw.leaves
    rw [hha, backlogM_eq_gw_backlogM (hsh.hostPaused_right a),
      backlogM_eq_backlog (hsh.hostPaused_monotone a) (hsh.hostPaused_right a)]
  have hrelM : (drawOfSubsetParts (remotePreRxParts a b_h) valRx).releasedAtM a b_h q
      = d.released a b_h q := by
    unfold Draw.releasedAtM Draw.released
    rw [hlvM, hlpa, backlogM_eq_gw_backlogM (hsh.linkPaused_right a b_h),
      backlogM_eq_backlog (hsh.linkPaused_monotone a b_h) (hsh.linkPaused_right a b_h)]
  have hctM : (drawOfSubsetParts (remotePreRxParts a b_h) valRx).channelTimeAtM f a q
      = d.channelTime f a q := by
    unfold Draw.channelTimeAtM Draw.channelTime
    rw [hlvM, hsp_aa_eq]
  unfold Draw.arrivesAtRxAtM Draw.arrivesAtRx Draw.txJitter Draw.jitter redrawn
  dsimp only
  rw [hrelM, hlvM, hmsa, hcha, hctM,
    backlogM_eq_gw_backlogM (hsh.mediumStorm_right a),
    backlogM_eq_backlog (hsh.mediumStorm_monotone a) (hsh.mediumStorm_right a),
    backlogM_eq_gw_backlogM hsh.channelStorm_right,
    backlogM_eq_backlog hsh.channelStorm_monotone hsh.channelStorm_right,
    htxc, htxl, hsp_eq, hjc, hjl, hpkt0, add_zero,
    GenerativeWorld.valueAfter_eq (hsh.txJitterCount_right a _),
    GenerativeWorld.valueAfter_eq (hsh.jitterCount_right a b_h _)]

/-- Helper 4 for remote forward delivery tail: deterministic pathwise inclusion of
`ofReal u < forwardDeliveryLag` into Stage 1 failure `E₀` or one of the 5 post-release
delays exceeding `v = (u - c_rtt) / 6`. -/
private theorem remote_cover_six_events [DecidableEq H]
    {m : Told H R} {f : Member m} {d : Draw H R}
    (hreg : d.Regular f) (hsh : d.Shaped f) (hswap : ∀ i j, d.split i j + d.split j i = 1)
    {r : Fin R} (hrem : m.host r ≠ m.sender) (Q : ℕ → ℕ)
    {W_drain B_dev : ℝ} (hWd1 : 1 ≤ W_drain) (hBd0 : 0 ≤ B_dev)
    (b₀ M_ep : ℕ) {u v : ℝ} (hv_eq : u = f.totalRoundTrip m.sender (m.host r) + 6 * v)
    (hM_ub : (M_ep : ℝ) * (W_drain + capBlockSpanHi m + B_dev) ≤ v)
    (hlt : ENNReal.ofReal u < forwardDeliveryLag m f r Q b₀ d) :
    let a := m.sender
    let b_h := m.host r
    let W_step := W_drain + capBlockSpanHi m + B_dev
    let capEnd : ℕ → ℝ := fun b => d.captureAtM f ((b + 1) * m.devBlockSize none - 1)
    let quiet : ℕ → Prop := fun j =>
      let b := epBlock W_drain W_step b₀ capEnd j
      let q := fifoMax (fun b' => capEnd b' + d.deviceJitter none b') b
      q ≤ capEnd b₀ + ((j + 1 : ℕ) : ℝ) * W_step
        ∧ backlogM (d.hostPaused a) q = 0
        ∧ backlogM (d.linkPaused a b_h) q = 0
        ∧ backlogM (d.outage a b_h) q = 0
        ∧ backlogM (d.mediumStorm a) q = 0
        ∧ backlogM d.channelStorm (q + (1 / 2) * f.roundTrip m.sender m.sender) = 0
        ∧ d.dropped a b_h (Q b) = false
    let jStar := lastQuietIdx quiet M_ep
    let bStar := epBlock W_drain W_step b₀ capEnd jStar
    let qStar := fifoMax (fun b' => capEnd b' + d.deviceJitter none b') bStar
    let valRx : (p : remotePreRxParts (R := R) a b_h) → p.1.Val :=
      fun p => d.part (GenerativeWorld.refOrientation H) p.1
    let arrStar := (drawOfSubsetParts (remotePreRxParts a b_h) valRx).arrivesAtRxAtM f a b_h qStar 0
      + d.pktJitter a b_h (Q bStar)
    let rchStar := arrStar + d.rxJitterLevel b_h
      ⌊GenerativeWorld.valueAfter (d.rxJitterCount b_h) arrStar⌋
    (GoodCap m capEnd ∧ ∀ j < M_ep, ¬ quiet j)
      ∨ v < d.txJitter a qStar
      ∨ v < d.jitter a b_h qStar
      ∨ v < d.pktJitter a b_h (Q bStar)
      ∨ v < d.rxJitter b_h arrStar
      ∨ v < backlogM (d.hostPaused b_h) rchStar := by
  classical
  dsimp only
  set a : H := m.sender
  set b_h : H := m.host r
  have hab : a ≠ b_h := hrem.symm
  set bs : ℕ := m.devBlockSize none
  set W_step : ℝ := W_drain + capBlockSpanHi m + B_dev
  have hWs_pos : 0 < W_step := by linarith [capBlockSpanHi_pos m]
  set capEnd : ℕ → ℝ := fun b => d.captureAtM f ((b + 1) * bs - 1)
  have hgood : GoodCap m capEnd := fun b₁ b₂ hb => (captureAtM_block_bounds hreg hsh hb).2.2
  let quiet : ℕ → Prop := fun j =>
    let b := epBlock W_drain W_step b₀ capEnd j
    let q := fifoMax (fun b' => capEnd b' + d.deviceJitter none b') b
    q ≤ capEnd b₀ + ((j + 1 : ℕ) : ℝ) * W_step
      ∧ backlogM (d.hostPaused a) q = 0
      ∧ backlogM (d.linkPaused a b_h) q = 0
      ∧ backlogM (d.outage a b_h) q = 0
      ∧ backlogM (d.mediumStorm a) q = 0
      ∧ backlogM d.channelStorm (q + (1 / 2) * f.roundTrip m.sender m.sender) = 0
      ∧ d.dropped a b_h (Q b) = false
  by_cases hE0 : ∀ j < M_ep, ¬ quiet j
  · exact Or.inl ⟨hgood, hE0⟩
  push Not at hE0
  obtain ⟨hj_lt, hq_le_τ, hbm1, hbm2, hbm3, hbm4, hbm5, hd_f⟩ := lastQuietIdx_spec quiet M_ep hE0
  set jStar : ℕ := lastQuietIdx quiet M_ep
  set bStar : ℕ := epBlock W_drain W_step b₀ capEnd jStar
  set qStar : ℝ := fifoMax (fun b' => capEnd b' + d.deviceJitter none b') bStar
  let valRx : (p : remotePreRxParts (R := R) a b_h) → p.1.Val :=
    fun p => d.part (GenerativeWorld.refOrientation H) p.1
  set arrStar : ℝ :=
    (drawOfSubsetParts (remotePreRxParts a b_h) valRx).arrivesAtRxAtM f a b_h qStar 0
    + d.pktJitter a b_h (Q bStar)
  set rchStar : ℝ := arrStar + d.rxJitterLevel b_h
    ⌊GenerativeWorld.valueAfter (d.rxJitterCount b_h) arrStar⌋
  have hbStar_ge : b₀ ≤ bStar := by
    have hsp := epBlock_spec hgood hWd1 hBd0 b₀ jStar
    have hmono_b : b₀ ≤ epPrevBlock W_drain W_step b₀ capEnd jStar := by
      induction jStar with
      | zero => exact le_rfl
      | succ k ih => exact le_trans ih (epBlock_spec hgood hWd1 hBd0 b₀ k).1.le
    exact le_trans hmono_b hsp.1.le
  have hq_eq_fifo : qStar = fifoMax (fun b' => d.captureAt f ((b' + 1) * bs - 1)
      + d.deviceJitter none b') bStar := by
    change fifoMax (fun b' => capEnd b' + d.deviceJitter none b') bStar = _
    congr 1; funext b'; dsimp only [capEnd]; rw [Draw.captureAtM_eq hreg]
  have hhand_eq : d.handedAtM f bStar = qStar := by
    rw [Draw.handedAtM_eq hreg hsh, GenerativeWorld.handledAt, ← hq_eq_fifo,
      ← backlogM_eq_backlog (hsh.hostPaused_monotone a) (hsh.hostPaused_right a)]
    change qStar + backlogM (d.hostPaused a) qStar = qStar
    rw [hbm1, add_zero]
  have hlv_eq : d.leaves a qStar = qStar := by
    unfold Draw.leaves
    rw [← backlogM_eq_backlog (hsh.hostPaused_monotone a) (hsh.hostPaused_right a)]
    change qStar + backlogM (d.hostPaused a) qStar = qStar
    rw [hbm1, add_zero]
  have hrel_eq : d.released a b_h qStar = qStar := by
    unfold Draw.released
    rw [hlv_eq, ← backlogM_eq_backlog (hsh.linkPaused_monotone a b_h) (hsh.linkPaused_right a b_h)]
    change qStar + backlogM (d.linkPaused a b_h) qStar = qStar
    rw [hbm2, add_zero]
  have hms_zero : GenerativeWorld.backlog (d.mediumStorm a) (d.leaves a qStar) = 0 := by
    rw [hlv_eq, ← backlogM_eq_backlog (hsh.mediumStorm_monotone a) (hsh.mediumStorm_right a)]
    exact hbm4
  have hsp_aa : d.split a a = 1 / 2 := by have := hswap a a; linarith
  have hch_time : d.channelTime f a qStar = qStar + (1 / 2) * f.roundTrip m.sender m.sender := by
    unfold Draw.channelTime; rw [hlv_eq]; dsimp only [a]; rw [hsp_aa]
  have hch_zero : GenerativeWorld.backlog d.channelStorm (d.channelTime f a qStar) = 0 := by
    rw [hch_time, ← backlogM_eq_backlog hsh.channelStorm_monotone hsh.channelStorm_right]
    exact hbm5
  have hdeliv_eq : d.deliveryAtM f a b_h (d.handedAtM f bStar) (Q bStar)
      = some (d.observed f a b_h qStar (Q bStar)) := by
    rw [hhand_eq, deliveryAtM_eq_of_regular_shaped hreg hsh, Draw.delivery, Draw.lost, hrel_eq,
      hms_zero, hch_zero,
      ← backlogM_eq_backlog (hsh.outage_monotone a b_h) (hsh.outage_right a b_h)]
    have ho0 : backlogM (d.outage a b_h) qStar = 0 := hbm3
    have hd0 : d.dropped a b_h (Q bStar) = false := hd_f
    simp [ho0, hd0]
  have harr_eq : arrStar = d.arrivesAtRx f a b_h qStar (Q bStar) :=
    remotePreRx_arrivesAtRxAtM_eq f hsh hswap hab qStar (Q bStar)
  have hrch_eq : rchStar = d.reaches f a b_h qStar (Q bStar) := by
    unfold rchStar Draw.reaches Draw.rxJitter redrawn
    rw [harr_eq, GenerativeWorld.valueAfter_eq (hsh.rxJitterCount_right b_h _)]
  have hlag_le : forwardDeliveryLag m f r Q b₀ d
      ≤ ENNReal.ofReal (d.observed f a b_h qStar (Q bStar) - capEnd b₀) := by
    have hi := iInf_le (fun b : {b : ℕ // b₀ ≤ b} =>
      match capBlockDelivAtM m f r Q b.1 d with
      | some t => ENNReal.ofReal (t - d.captureAtM f ((b₀ + 1) * m.devBlockSize none - 1))
      | none => (⊤ : ℝ≥0∞)) ⟨bStar, hbStar_ge⟩
    simpa only [forwardDeliveryLag, capBlockDelivAtM, hrem, ite_false, a, b_h, hdeliv_eq, capEnd,
      bs] using hi
  have hu_lt : u < d.observed f a b_h qStar (Q bStar) - capEnd b₀ := by
    have hlt2 := lt_of_lt_of_le hlt hlag_le
    by_contra hnot; push Not at hnot
    exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hnot) hlt2
  have hq_gap : qStar - capEnd b₀ ≤ v := by
    have hj1 : ((jStar + 1 : ℕ) : ℝ) ≤ (M_ep : ℝ) := by exact_mod_cast hj_lt
    have := mul_le_mul_of_nonneg_right hj1 hWs_pos.le
    linarith only [hq_le_τ, hM_ub, this]
  have hobs_decomp := observed_sub_released_eq f d a b_h qStar (Q bStar)
  dsimp only at hobs_decomp
  rw [hms_zero, hch_zero, mul_zero, mul_zero, add_zero, add_zero,
    ite_eq_right (lt_irrefl (0 : ℝ)), ite_eq_right (lt_irrefl (0 : ℝ)),
    add_zero, add_zero, one_mul, hrel_eq, hlv_eq, ← harr_eq, ← hrch_eq,
    ← backlogM_eq_backlog (hsh.hostPaused_monotone b_h) (hsh.hostPaused_right b_h)] at hobs_decomp
  have hld := leastDelay_le_totalRoundTrip hsh a b_h
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨_, h1, h2, h3, h4, h5⟩
  linarith only [hv_eq, hu_lt, hq_gap, hobs_decomp, hld, h1, h2, h3, h4, h5]

/-- Remote case (`m.host r ≠ m.sender`) of `streaming_forward_delivery_exp_tail`:
combines `predictable_drop_pkt_split`, `fixedCap_fiveQueue_quiet_slot_exp_tail`,
`remote_quiet_E0_bound`, `remote_post5_bounds`, and `remote_cover_six_events`. -/
private theorem streaming_forward_delivery_exp_tail_remote [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) {θ M θj Mj θd Md : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M)
    (hsubS : SubExpLaw (f.stormLaw m.sender) θ M) (hstS : f.stormRate m.sender * (M - 1) ≤ θ)
    (hsubC : SubExpLaw f.channelStormLaw θ M) (hstC : f.channelStormRate * (M - 1) ≤ θ)
    (hjit : JitterSubExp f θj Mj)
    (hdev : SubExpLaw (f.deviceJitterLaw none) θd Md)
    (r : Fin R) (hrem : m.host r ≠ m.sender)
    {Q : ℕ → Ω → ℕ}
    (hQ_pred : ∀ b, IsPredictable (fun ω => nonDropPktVal m.sender (m.host r) (D ω))
      (fun ω q => ((D ω).dropped m.sender (m.host r) q,
        (D ω).pktJitter m.sender (m.host r) q)) (Q b))
    (hQ_mono : ∀ b ω, Q b ω < Q (b + 1) ω) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
      ∀ (φ : ((p : oscParts H R) → p.1.Val) → ℕ), Measurable φ →
      ∀ (u : ℝ),
        P {ω | ENNReal.ofReal u <
            forwardDeliveryLag m f r (fun b => Q b ω)
              (φ fun p => (D ω).part (GenerativeWorld.refOrientation H) p.1) (D ω)}
          ≤ ENNReal.ofReal (C * Real.exp (-α * u)) := by
  classical
  have _ := hD.prob
  set a : H := m.sender
  set b_h : H := m.host r
  have hab : a ≠ b_h := hrem.symm
  set bs : ℕ := m.devBlockSize none
  obtain ⟨hGY_ind, hY_law, hY₁_law, hY₂_law, hY₁₂_ind⟩ :=
    predictable_drop_pkt_split hD a b_h hQ_pred hQ_mono
  set Y : Ω → ℕ → Bool × ℝ :=
    fun ω b => ((D ω).dropped a b_h (Q b ω), (D ω).pktJitter a b_h (Q b ω))
  have hY₁_ind_5 : IndepFun
      (fun ω => ((D ω).deviceJitter none, (D ω).hostPaused a,
        (D ω).linkPaused a b_h, (D ω).outage a b_h, (D ω).mediumStorm a, (D ω).channelStorm))
      (fun ω b => (Y ω b).1) P := by
    have hp5 : Measurable fun (v : (p : nonDropPktParts (R := R) a b_h) → p.1.Val) =>
        (v ⟨.deviceJitter none, ⟨fun _ => by simp, by simp⟩⟩,
         v ⟨.hostPaused a, ⟨fun _ => by simp, by simp⟩⟩,
         v ⟨.linkPaused a b_h, ⟨fun _ => by simp, by simp⟩⟩,
         v ⟨.outage a b_h, ⟨fun _ => by simp, by simp⟩⟩,
         v ⟨.mediumStorm a, ⟨fun _ => by simp, by simp⟩⟩,
         v ⟨.channelStorm, ⟨fun _ => by simp, by simp⟩⟩) :=
      (measurable_pi_apply _).prodMk ((measurable_pi_apply _).prodMk
        ((measurable_pi_apply _).prodMk ((measurable_pi_apply _).prodMk
          ((measurable_pi_apply _).prodMk (measurable_pi_apply _)))))
    exact hGY_ind.comp hp5 (measurable_pi_iff.mpr fun b =>
      measurable_fst.comp (measurable_pi_apply b))
  obtain ⟨W_drain, B_dev, η, hWd1, hBd0, hη_pos, hquiet⟩ :=
    fixedCap_fiveQueue_quiet_slot_exp_tail hD hsub hst hsubS hstS hsubC hstC hdev a b_h rfl
      hY₁_law hY₁_ind_5
  set W_step : ℝ := W_drain + capBlockSpanHi m + B_dev
  have hWs_pos : 0 < W_step := by linarith [capBlockSpanHi_pos m]
  set c_rtt : ℝ := f.totalRoundTrip a b_h
  have hneΩ : Nonempty Ω := by
    by_contra hne; rw [not_nonempty_iff] at hne
    have h0 : P Set.univ = 0 := by simp [Set.eq_empty_of_isEmpty (Set.univ : Set Ω)]
    exact one_ne_zero (measure_univ.symm.trans h0)
  have hcrtt0 : 0 ≤ c_rtt :=
    (Draw.leastDelay_nonneg (hD.shaped (Classical.choice hneΩ)) a b_h).trans
      (leastDelay_le_totalRoundTrip (hD.shaped (Classical.choice hneΩ)) a b_h)
  have hθj_pos : 0 < θj := (hjit.tx a).θ_pos
  have hθ_pos : 0 < θ := (hsub.host b_h).θ_pos
  have hMj_pos : 0 < Mj := lt_of_lt_of_le zero_lt_one (subExpLaw_M_ge_one (hjit.tx a))
  set α_raw : ℝ := min (η / W_step) (min θj θ)
  have hαr_pos : 0 < α_raw := lt_min (div_pos hη_pos hWs_pos) (lt_min hθj_pos hθ_pos)
  set α : ℝ := α_raw / 6
  have hα_pos : 0 < α := div_pos hαr_pos (by norm_num)
  set C_base : ℝ := 2 * Real.exp η + 4 * Mj + 1
  have hCb_pos : 0 < C_base := by positivity
  set C : ℝ := C_base * Real.exp (α * (c_rtt + 6 * W_step))
  have hC_pos : 0 < C := mul_pos hCb_pos (Real.exp_pos _)
  refine ⟨C, α, hC_pos, hα_pos, fun φ hφ u => ?_⟩
  by_cases hu : u ≤ c_rtt + 6 * W_step
  · have h1 : (1 : ℝ) ≤ C * Real.exp (-α * u) := by
      have hge1 : 1 ≤ C_base := by
        have hnn : 0 ≤ 2 * Real.exp η + 4 * Mj := by positivity
        show 1 ≤ 2 * Real.exp η + 4 * Mj + 1
        linarith
      have hexp : 1 ≤ Real.exp (α * (c_rtt + 6 * W_step)) * Real.exp (-α * u) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
      show 1 ≤ C_base * Real.exp (α * (c_rtt + 6 * W_step)) * Real.exp (-α * u)
      rw [mul_assoc]; nlinarith
    calc P _ ≤ 1 := prob_le_one
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (C * Real.exp (-α * u)) := ENNReal.ofReal_le_ofReal h1
  push Not at hu
  set v : ℝ := (u - c_rtt) / 6
  have hv_ge : W_step < v := by simp only [v]; linarith
  have hv_pos : 0 < v := lt_trans hWs_pos hv_ge
  set M_ep : ℕ := Nat.floor (v / W_step)
  have hM_ub : (M_ep : ℝ) * W_step ≤ v :=
    (mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hv_pos.le hWs_pos.le)) hWs_pos.le).trans
      (le_of_eq (div_mul_cancel₀ v hWs_pos.ne'))
  have hM_lb : v / W_step - 1 ≤ (M_ep : ℝ) := by linarith [Nat.lt_floor_add_one (v / W_step)]
  let oscVal : Ω → (p : oscParts H R) → p.1.Val :=
    fun ω p => (D ω).part (GenerativeWorld.refOrientation H) p.1
  let capEndOf : ((p : oscParts H R) → p.1.Val) → ℕ → ℝ := fun vv b =>
    (drawOfSubsetParts (oscParts H R) vv).captureAtM f ((b + 1) * bs - 1)
  have hcapEndOf_m : Measurable capEndOf :=
    measurable_pi_iff.mpr fun b =>
      (measurable_captureAtM f ((b + 1) * bs - 1)).comp (measurable_drawOfSubsetParts _)
  let b0Of : ((p : remoteS1Parts (R := R) a b_h) → p.1.Val) → ℕ :=
    fun vv => φ (fun p => vv ⟨p.1, Or.inl p.2⟩)
  let cEndOf : ((p : remoteS1Parts (R := R) a b_h) → p.1.Val) → ℕ → ℝ :=
    fun vv => capEndOf (fun p => vv ⟨p.1, Or.inl p.2⟩)
  have hb0Of_m : Measurable b0Of := hφ.comp (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)
  have hcEndOf_m : Measurable cEndOf :=
    hcapEndOf_m.comp (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)
  let bAt : ℕ → ((p : remoteS1Parts (R := R) a b_h) → p.1.Val) → ℕ :=
    fun j vv => epBlock W_drain W_step (b0Of vv) (cEndOf vv) j
  have hbAt_m : ∀ j, Measurable (bAt j) := fun j =>
    (measurable_epBlock W_drain W_step j).comp (hb0Of_m.prodMk hcEndOf_m)
  let qAt : ℕ → ((p : remoteS1Parts (R := R) a b_h) → p.1.Val) → ℝ := fun j vv =>
    fifoMax (fun b' => cEndOf vv b' + vv ⟨.deviceJitter none, Or.inr (Or.inl rfl)⟩ b') (bAt j vv)
  have hqAt_m : ∀ j, Measurable (qAt j) := fun j =>
    measurable_fifoMax_at.comp ((hcEndOf_m.prodMk
      (measurable_pi_apply (⟨.deviceJitter none, Or.inr (Or.inl rfl)⟩ : remoteS1Parts (R :=
        R) a b_h))).prodMk
      (hbAt_m j))
  let QuietAt : ℕ → (((p : remoteS1Parts (R := R) a b_h) → p.1.Val) × (ℕ → Bool)) → Prop :=
    fun j z =>
    qAt j z.1 ≤ cEndOf z.1 (b0Of z.1) + ((j + 1 : ℕ) : ℝ) * W_step
      ∧ backlogM (z.1 ⟨.hostPaused a, Or.inr (Or.inr (Or.inl rfl))⟩) (qAt j z.1) = 0
      ∧ backlogM (z.1 ⟨.linkPaused a b_h, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩) (qAt j z.1) = 0
      ∧ backlogM (z.1 ⟨.outage a b_h, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩)
          (qAt j z.1) = 0
      ∧ backlogM (z.1 ⟨.mediumStorm a, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩)
          (qAt j z.1) = 0
      ∧ backlogM (z.1 ⟨.channelStorm, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩)
          (qAt j z.1 + (1 / 2) * f.roundTrip m.sender m.sender) = 0
      ∧ z.2 (bAt j z.1) = false
  have hQuietAt_m : ∀ j, MeasurableSet {z | QuietAt j z} := fun j => by
    have hfst : Measurable (Prod.fst : ((p : remoteS1Parts (R :=
      R) a b_h) → p.1.Val) × (ℕ → Bool) → _) :=
      measurable_fst
    have hsnd : Measurable (Prod.snd : ((p : remoteS1Parts (R :=
      R) a b_h) → p.1.Val) × (ℕ → Bool) → _) :=
      measurable_snd
    have hc0 := measurable_eval_nat_val (hcEndOf_m.comp hfst) (hb0Of_m.comp hfst)
    have hq := (hqAt_m j).comp hfst
    have hha : Measurable fun z : ((p : remoteS1Parts (R := R) a b_h) → p.1.Val) × (ℕ → Bool) =>
        (z.1 ⟨.hostPaused a, Or.inr (Or.inr (Or.inl rfl))⟩ : Time → ℝ) :=
      (measurable_pi_apply
        (⟨.hostPaused a, Or.inr (Or.inr (Or.inl rfl))⟩ : remoteS1Parts (R := R) a b_h)).comp hfst
    have hlpa : Measurable fun z : ((p : remoteS1Parts (R := R) a b_h) → p.1.Val) × (ℕ → Bool) =>
        (z.1 ⟨.linkPaused a b_h, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩ : Time → ℝ) :=
      (measurable_pi_apply
        (⟨.linkPaused a b_h, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩ : remoteS1Parts (R :=
          R) a b_h)).comp hfst
    have hoa : Measurable fun z : ((p : remoteS1Parts (R := R) a b_h) → p.1.Val) × (ℕ → Bool) =>
        (z.1 ⟨.outage a b_h, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩ : Time → ℝ) :=
      (measurable_pi_apply
        (⟨.outage a b_h, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩ : remoteS1Parts (R :=
          R) a b_h)).comp hfst
    have hmsa : Measurable fun z : ((p : remoteS1Parts (R := R) a b_h) → p.1.Val) × (ℕ → Bool) =>
        (z.1 ⟨.mediumStorm a,
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩ : Time → ℝ) :=
      (measurable_pi_apply
        (⟨.mediumStorm a, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩ :
          remoteS1Parts (R := R) a b_h)).comp hfst
    have hcha : Measurable fun z : ((p : remoteS1Parts (R := R) a b_h) → p.1.Val) × (ℕ → Bool) =>
        (z.1 ⟨.channelStorm, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩ : Time → ℝ) :=
      (measurable_pi_apply
        (⟨.channelStorm, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩ :
          remoteS1Parts (R := R) a b_h)).comp hfst
    have hm1 := measurableSet_le hq (hc0.add (measurable_const (a := ((j + 1 : ℕ) : ℝ) * W_step)))
    have hm2 := (measurableSet_singleton (0 : ℝ)).preimage (measurable_backlogM_apply hha hq)
    have hm3 := (measurableSet_singleton (0 : ℝ)).preimage (measurable_backlogM_apply hlpa hq)
    have hm4 := (measurableSet_singleton (0 : ℝ)).preimage (measurable_backlogM_apply hoa hq)
    have hm4s := (measurableSet_singleton (0 : ℝ)).preimage (measurable_backlogM_apply hmsa hq)
    have hm4c := (measurableSet_singleton (0 : ℝ)).preimage
      (measurable_backlogM_apply hcha
        (hq.add (measurable_const (a := (1 / 2) * f.roundTrip m.sender m.sender))))
    have hm5 := (measurableSet_singleton false).preimage
      (measurable_eval_nat_val hsnd ((hbAt_m j).comp hfst))
    exact hm1.inter (hm2.inter (hm3.inter (hm4.inter (hm4s.inter (hm4c.inter hm5)))))
  let jStarOf : (((p : remoteS1Parts (R := R) a b_h) → p.1.Val) × (ℕ → Bool)) → ℕ :=
    fun z => lastQuietIdx (fun j => QuietAt j z) M_ep
  have hjStarOf_m : Measurable jStarOf := measurable_lastQuietIdx QuietAt hQuietAt_m M_ep
  let bStarOf : (((p : remoteS1Parts (R := R) a b_h) → p.1.Val) × (ℕ → Bool)) → ℕ :=
    fun z => bAt (jStarOf z) z.1
  let qStarOf : (((p : remoteS1Parts (R := R) a b_h) → p.1.Val) × (ℕ → Bool)) → ℝ :=
    fun z => qAt (jStarOf z) z.1
  have hbStarOf_m : Measurable bStarOf :=
    measurable_eval_fam_nat (fun j => (hbAt_m j).comp measurable_fst) hjStarOf_m
  have hqStarOf_m : Measurable qStarOf :=
    measurable_eval_fam_nat (fun j => (hqAt_m j).comp measurable_fst) hjStarOf_m
  have hP_E0 := remote_quiet_E0_bound hD a b_h hGY_ind hY₁_law W_drain W_step η M_ep
    (fun b₀ c hg => by simpa [W_step] using hquiet b₀ c hg M_ep) φ hφ
  obtain ⟨hP_tx, hP_lnk, hP_pkt, hP_rx, hP_hb⟩ := remote_post5_bounds hD hsub hst hjit hab
    hGY_ind hY_law hY₁_law hY₂_law hY₁₂_ind bStarOf qStarOf hbStarOf_m hqStarOf_m hv_pos
  have hcover : ∀ᵐ ω ∂P,
      ENNReal.ofReal u < forwardDeliveryLag m f r (fun b => Q b ω) (φ (oscVal ω)) (D ω) →
      ω ∈ {ω | GoodCap m (capEndOf (oscVal ω)) ∧ ∀ j < M_ep,
            let b := epBlock W_drain W_step (φ (oscVal ω)) (capEndOf (oscVal ω)) j
            let q := fifoMax (fun b' => capEndOf (oscVal ω) b' + (D ω).deviceJitter none b') b
            ¬ (q ≤ capEndOf (oscVal ω) (φ (oscVal ω)) + ((j + 1 : ℕ) : ℝ) * W_step
                ∧ backlogM ((D ω).hostPaused a) q = 0
                ∧ backlogM ((D ω).linkPaused a b_h) q = 0
                ∧ backlogM ((D ω).outage a b_h) q = 0
                ∧ backlogM ((D ω).mediumStorm a) q = 0
                ∧ backlogM (D ω).channelStorm (q + (1 / 2) * f.roundTrip m.sender m.sender) = 0
                ∧ (Y ω b).1 = false)}
        ∪ {ω | v < (D ω).txJitter a (qStarOf (fun p =>
          (D ω).part (GenerativeWorld.refOrientation H) p.1, fun b => (Y ω b).1))}
        ∪ {ω | v < (D ω).jitter a b_h (qStarOf (fun p =>
          (D ω).part (GenerativeWorld.refOrientation H) p.1, fun b => (Y ω b).1))}
        ∪ {ω | v < (Y ω (bStarOf (fun p =>
          (D ω).part (GenerativeWorld.refOrientation H) p.1, fun b => (Y ω b).1))).2}
        ∪ {ω | v < (D ω).rxJitter b_h
            ((drawOfSubsetParts (remotePreRxParts a b_h) (fun p =>
              (D ω).part (GenerativeWorld.refOrientation H) p.1)).arrivesAtRxAtM f a b_h
              (qStarOf (fun p => (D ω).part (GenerativeWorld.refOrientation H) p.1, fun b =>
                (Y ω b).1)) 0
              + (Y ω (bStarOf (fun p => (D ω).part (GenerativeWorld.refOrientation H) p.1, fun b =>
                (Y ω b).1))).2)}
        ∪ {ω | v < backlogM ((D ω).hostPaused b_h)
            (((drawOfSubsetParts (remotePreRxParts a b_h) (fun p =>
              (D ω).part (GenerativeWorld.refOrientation H) p.1)).arrivesAtRxAtM f a b_h
              (qStarOf (fun p => (D ω).part (GenerativeWorld.refOrientation H) p.1, fun b =>
                (Y ω b).1)) 0
              + (Y ω (bStarOf (fun p => (D ω).part (GenerativeWorld.refOrientation H) p.1, fun b =>
                (Y ω b).1))).2)
            + (D ω).rxJitterLevel b_h ⌊GenerativeWorld.valueAfter ((D ω).rxJitterCount b_h)
              ((drawOfSubsetParts (remotePreRxParts a b_h) (fun p =>
                (D ω).part (GenerativeWorld.refOrientation H) p.1)).arrivesAtRxAtM f a b_h
                (qStarOf (fun p => (D ω).part (GenerativeWorld.refOrientation H) p.1, fun b =>
                  (Y ω b).1)) 0
                + (Y ω (bStarOf (fun p =>
                  (D ω).part (GenerativeWorld.refOrientation H) p.1, fun b => (Y ω b).1))).2)⌋)} :=
                  by
    filter_upwards [hD.ae_regular] with ω hreg hlt
    have hcap_eq : capEndOf (oscVal ω) = fun b => (D ω).captureAtM f ((b + 1) * bs - 1) :=
      funext fun b => drawOfSubsetParts_captureAtM f Set.Subset.rfl (D ω) ((b + 1) * bs - 1)
    have hres := remote_cover_six_events hreg (hD.shaped ω) (hD.split_swap ω) hrem (fun b => Q b ω)
      hWd1 hBd0 (φ (oscVal ω)) M_ep (by simp only [v, c_rtt]; ring) hM_ub hlt
    let zS1 : ((p : remoteS1Parts (R := R) a b_h) → p.1.Val) × (ℕ → Bool) :=
      (fun p => (D ω).part (GenerativeWorld.refOrientation H) p.1, fun b => (Y ω b).1)
    let cD : ℕ → ℝ := fun b => (D ω).captureAtM f ((b + 1) * bs - 1)
    let qPred : ℕ → Prop := fun j =>
      let b := epBlock W_drain W_step (φ (oscVal ω)) cD j
      let q := fifoMax (fun b' => cD b' + (D ω).deviceJitter none b') b
      q ≤ cD (φ (oscVal ω)) + ((j + 1 : ℕ) : ℝ) * W_step
        ∧ backlogM ((D ω).hostPaused a) q = 0
        ∧ backlogM ((D ω).linkPaused a b_h) q = 0
        ∧ backlogM ((D ω).outage a b_h) q = 0
        ∧ backlogM ((D ω).mediumStorm a) q = 0
        ∧ backlogM (D ω).channelStorm (q + (1 / 2) * f.roundTrip m.sender m.sender) = 0
        ∧ (D ω).dropped a b_h (Q b ω) = false
    have hq_congr : ∀ j, QuietAt j zS1 ↔ qPred j := fun j => by
      have hc1 : cEndOf zS1.1 = cD := hcap_eq
      change (qAt j zS1.1 ≤ cEndOf zS1.1 (b0Of zS1.1) + ((j + 1 : ℕ) : ℝ) * W_step
        ∧ backlogM ((D ω).hostPaused a) (qAt j zS1.1) = 0
        ∧ backlogM ((D ω).linkPaused a b_h) (qAt j zS1.1) = 0
        ∧ backlogM ((D ω).outage a b_h) (qAt j zS1.1) = 0
        ∧ backlogM ((D ω).mediumStorm a) (qAt j zS1.1) = 0
        ∧ backlogM (D ω).channelStorm (qAt j zS1.1 + (1 / 2) * f.roundTrip m.sender m.sender) = 0
        ∧ (D ω).dropped a b_h (Q (bAt j zS1.1) ω) = false) ↔ qPred j
      have hbq : bAt j zS1.1 = epBlock W_drain W_step (φ (oscVal ω)) cD j := by
        change epBlock W_drain W_step (φ (oscVal ω)) (cEndOf zS1.1) j = _
        rw [hc1]
      have hqq : qAt j zS1.1 = fifoMax (fun b' => cD b' + (D ω).deviceJitter none b')
          (epBlock W_drain W_step (φ (oscVal ω)) cD j) := by
        change fifoMax (fun b' => cEndOf zS1.1 b' + (D ω).deviceJitter none b') (bAt j zS1.1) = _
        rw [hc1, hbq]
      rw [hc1, hbq, hqq]
    have hj_eq : jStarOf zS1 = lastQuietIdx qPred M_ep := by
      show lastQuietIdx (fun j => QuietAt j zS1) M_ep = lastQuietIdx qPred M_ep
      exact lastQuietIdx_congr hq_congr M_ep
    have hb_eq : bStarOf zS1 = epBlock W_drain W_step (φ (oscVal ω)) cD (lastQuietIdx qPred M_ep) :=
      by
      change epBlock W_drain W_step (φ (oscVal ω)) (cEndOf zS1.1) (jStarOf zS1) = _
      rw [show cEndOf zS1.1 = cD from hcap_eq, hj_eq]
    have hq_eq : qStarOf zS1 = fifoMax (fun b' => cD b' + (D ω).deviceJitter none b')
        (epBlock W_drain W_step (φ (oscVal ω)) cD (lastQuietIdx qPred M_ep)) := by
      change fifoMax (fun b' => cEndOf zS1.1 b' + (D ω).deviceJitter none b') (bStarOf zS1) = _
      rw [show cEndOf zS1.1 = cD from hcap_eq, hb_eq]
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    have hdisj : (GoodCap m (capEndOf (oscVal ω)) ∧ ∀ j < M_ep,
            let b := epBlock W_drain W_step (φ (oscVal ω)) (capEndOf (oscVal ω)) j
            let q := fifoMax (fun b' => capEndOf (oscVal ω) b' + (D ω).deviceJitter none b') b
            ¬ (q ≤ capEndOf (oscVal ω) (φ (oscVal ω)) + ((j + 1 : ℕ) : ℝ) * W_step
                ∧ backlogM ((D ω).hostPaused a) q = 0
                ∧ backlogM ((D ω).linkPaused a b_h) q = 0
                ∧ backlogM ((D ω).outage a b_h) q = 0
                ∧ backlogM ((D ω).mediumStorm a) q = 0
                ∧ backlogM (D ω).channelStorm (q + (1 / 2) * f.roundTrip m.sender m.sender) = 0
                ∧ (Y ω b).1 = false))
      ∨ v < (D ω).txJitter a (qStarOf zS1)
      ∨ v < (D ω).jitter a b_h (qStarOf zS1)
      ∨ v < (Y ω (bStarOf zS1)).2
      ∨ v < (D ω).rxJitter b_h
          ((drawOfSubsetParts (remotePreRxParts a b_h)
            (fun p => (D ω).part (GenerativeWorld.refOrientation H) p.1)).arrivesAtRxAtM f a b_h
            (qStarOf zS1) 0 + (Y ω (bStarOf zS1)).2)
      ∨ v < backlogM ((D ω).hostPaused b_h)
          (((drawOfSubsetParts (remotePreRxParts a b_h)
            (fun p => (D ω).part (GenerativeWorld.refOrientation H) p.1)).arrivesAtRxAtM f a b_h
            (qStarOf zS1) 0 + (Y ω (bStarOf zS1)).2)
          + (D ω).rxJitterLevel b_h ⌊GenerativeWorld.valueAfter ((D ω).rxJitterCount b_h)
            ((drawOfSubsetParts (remotePreRxParts a b_h)
              (fun p => (D ω).part (GenerativeWorld.refOrientation H) p.1)).arrivesAtRxAtM f a b_h
              (qStarOf zS1) 0 + (Y ω (bStarOf zS1)).2)⌋) := by
      rw [hb_eq, hq_eq, hcap_eq]
      exact hres
    rcases hdisj with h0 | h1 | h2 | h3 | h4 | h5
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h0))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h1))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
    · exact Or.inl (Or.inl (Or.inr h3))
    · exact Or.inl (Or.inr h4)
    · exact Or.inr h5
  have hE0_exp : 2 * Real.exp (-η * (M_ep : ℝ)) ≤ 2 * Real.exp η * Real.exp (-α * (u - c_rtt)) := by
    have h1 : -η * (M_ep : ℝ) ≤ η - (η / W_step) * v := by
      have h2 : (v / W_step - 1) * η ≤ (M_ep : ℝ) * η :=
        mul_le_mul_of_nonneg_right hM_lb hη_pos.le
      have h3 : (v / W_step - 1) * η = (η / W_step) * v - η := by ring
      linarith
    have h4 : α * (u - c_rtt) ≤ (η / W_step) * v := by
      have hα_le : α_raw ≤ η / W_step := min_le_left _ _
      have : α * (u - c_rtt) = α_raw * v := by simp only [α, v]; ring
      rw [this]; exact mul_le_mul_of_nonneg_right hα_le hv_pos.le
    calc 2 * Real.exp (-η * (M_ep : ℝ))
        ≤ 2 * Real.exp (η + (-α * (u - c_rtt))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) zero_le_two
      _ = 2 * Real.exp η * Real.exp (-α * (u - c_rtt)) := by rw [Real.exp_add, mul_assoc]
  have hv_exp_j : Real.exp (-θj * v) ≤ Real.exp (-α * (u - c_rtt)) := by
    refine Real.exp_le_exp.mpr ?_
    have hα_le : α_raw ≤ θj := (min_le_right _ _).trans (min_le_left _ _)
    have : α * (u - c_rtt) = α_raw * v := by simp only [α, v]; ring
    nlinarith [mul_le_mul_of_nonneg_right hα_le hv_pos.le]
  have hv_exp_h : Real.exp (-θ * v) ≤ Real.exp (-α * (u - c_rtt)) := by
    refine Real.exp_le_exp.mpr ?_
    have hα_le : α_raw ≤ θ := (min_le_right _ _).trans (min_le_right _ _)
    have : α * (u - c_rtt) = α_raw * v := by simp only [α, v]; ring
    nlinarith [mul_le_mul_of_nonneg_right hα_le hv_pos.le]
  have hcover_le : ({ω | ENNReal.ofReal u <
        forwardDeliveryLag m f r (fun b => Q b ω) (φ (oscVal ω)) (D ω)} : Set Ω)
      ≤ᵐ[P] ({ω | GoodCap m (capEndOf (oscVal ω)) ∧ ∀ j < M_ep,
            let b := epBlock W_drain W_step (φ (oscVal ω)) (capEndOf (oscVal ω)) j
            let q := fifoMax (fun b' => capEndOf (oscVal ω) b' + (D ω).deviceJitter none b') b
            ¬ (q ≤ capEndOf (oscVal ω) (φ (oscVal ω)) + ((j + 1 : ℕ) : ℝ) * W_step
                ∧ backlogM ((D ω).hostPaused a) q = 0
                ∧ backlogM ((D ω).linkPaused a b_h) q = 0
                ∧ backlogM ((D ω).outage a b_h) q = 0
                ∧ backlogM ((D ω).mediumStorm a) q = 0
                ∧ backlogM (D ω).channelStorm (q + (1 / 2) * f.roundTrip m.sender m.sender) = 0
                ∧ (Y ω b).1 = false)}
        ∪ {ω | v < (D ω).txJitter a (qStarOf (fun p =>
          (D ω).part (GenerativeWorld.refOrientation H) p.1, fun b => (Y ω b).1))}
        ∪ {ω | v < (D ω).jitter a b_h (qStarOf (fun p =>
          (D ω).part (GenerativeWorld.refOrientation H) p.1, fun b => (Y ω b).1))}
        ∪ {ω | v < (Y ω (bStarOf (fun p =>
          (D ω).part (GenerativeWorld.refOrientation H) p.1, fun b => (Y ω b).1))).2}
        ∪ {ω | v < (D ω).rxJitter b_h
            ((drawOfSubsetParts (remotePreRxParts a b_h) (fun p =>
              (D ω).part (GenerativeWorld.refOrientation H) p.1)).arrivesAtRxAtM f a b_h
              (qStarOf (fun p => (D ω).part (GenerativeWorld.refOrientation H) p.1, fun b =>
                (Y ω b).1)) 0
              + (Y ω (bStarOf (fun p => (D ω).part (GenerativeWorld.refOrientation H) p.1, fun b =>
                (Y ω b).1))).2)}
        ∪ {ω | v < backlogM ((D ω).hostPaused b_h)
            (((drawOfSubsetParts (remotePreRxParts a b_h) (fun p =>
              (D ω).part (GenerativeWorld.refOrientation H) p.1)).arrivesAtRxAtM f a b_h
              (qStarOf (fun p => (D ω).part (GenerativeWorld.refOrientation H) p.1, fun b =>
                (Y ω b).1)) 0
              + (Y ω (bStarOf (fun p => (D ω).part (GenerativeWorld.refOrientation H) p.1, fun b =>
                (Y ω b).1))).2)
            + (D ω).rxJitterLevel b_h ⌊GenerativeWorld.valueAfter ((D ω).rxJitterCount b_h)
              ((drawOfSubsetParts (remotePreRxParts a b_h) (fun p =>
                (D ω).part (GenerativeWorld.refOrientation H) p.1)).arrivesAtRxAtM f a b_h
                (qStarOf (fun p => (D ω).part (GenerativeWorld.refOrientation H) p.1, fun b =>
                  (Y ω b).1)) 0
                + (Y ω (bStarOf (fun p =>
                  (D ω).part (GenerativeWorld.refOrientation H) p.1, fun b => (Y ω b).1))).2)⌋)}) :=
    hcover
  have h6 : P _ ≤ ENNReal.ofReal (2 * Real.exp (-η * (M_ep : ℝ)))
      + ENNReal.ofReal (Mj * Real.exp (-θj * v))
      + ENNReal.ofReal (Mj * Real.exp (-θj * v))
      + ENNReal.ofReal (Mj * Real.exp (-θj * v))
      + ENNReal.ofReal (Mj * Real.exp (-θj * v))
      + ENNReal.ofReal (Real.exp (-θ * v)) :=
    (measure_mono_ae hcover_le).trans <|
      (measure_union_le _ _).trans <| add_le_add
        ((measure_union_le _ _).trans <| add_le_add
          ((measure_union_le _ _).trans <| add_le_add
            ((measure_union_le _ _).trans <| add_le_add
              ((measure_union_le _ _).trans <| add_le_add hP_E0 hP_tx) hP_lnk) hP_pkt) hP_rx) hP_hb
  refine h6.trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsum : 2 * Real.exp (-η * (M_ep : ℝ))
      + Mj * Real.exp (-θj * v) + Mj * Real.exp (-θj * v)
      + Mj * Real.exp (-θj * v) + Mj * Real.exp (-θj * v)
      + Real.exp (-θ * v) ≤ C_base * Real.exp (-α * (u - c_rtt)) := by
    have hm1 := mul_le_mul_of_nonneg_left hv_exp_j hMj_pos.le
    simp only [C_base]; linarith
  have hshift : Real.exp (-α * (u - c_rtt))
      ≤ Real.exp (α * (c_rtt + 6 * W_step)) * Real.exp (-α * u) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  calc _ ≤ C_base * Real.exp (-α * (u - c_rtt)) := hsum
    _ ≤ C_base * (Real.exp (α * (c_rtt + 6 * W_step)) * Real.exp (-α * u)) :=
        mul_le_mul_of_nonneg_left hshift hCb_pos.le
    _ = C * Real.exp (-α * u) := by simp only [C]; ring

/-- **Uniform exponential tail of `forwardDeliveryLag` (predictable reactive message indices):**
under `Prior m f P D`, `MemberSubExp`, `MemberStable`, sender-storm `SubExpLaw`/stability,
`JitterSubExp`, and capture-device jitter `SubExpLaw`, for ANY speaker `r` (local OR remote)
and ANY strictly increasing predictable message-index sequence `Q : ℕ → Ω → ℕ`, there exist
`C, α > 0` such that for EVERY `oscParts`-measurable starting block `φ` and EVERY `u : ℝ`,
`P {ω | ENNReal.ofReal u < forwardDeliveryLag m f r (Q · ω) (φ (osc ω)) (D ω)} ≤ ofReal (C * exp (-α
* u))`. -/
theorem streaming_forward_delivery_exp_tail [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) {θ M θj Mj θd Md : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M)
    (hsubS : SubExpLaw (f.stormLaw m.sender) θ M) (hstS : f.stormRate m.sender * (M - 1) ≤ θ)
    (hsubC : SubExpLaw f.channelStormLaw θ M) (hstC : f.channelStormRate * (M - 1) ≤ θ)
    (hjit : JitterSubExp f θj Mj)
    (hdev : SubExpLaw (f.deviceJitterLaw none) θd Md)
    (r : Fin R) {Q : ℕ → Ω → ℕ}
    (hQ_pred : ∀ b, IsPredictable (fun ω => nonDropPktVal m.sender (m.host r) (D ω))
      (fun ω q => ((D ω).dropped m.sender (m.host r) q,
        (D ω).pktJitter m.sender (m.host r) q)) (Q b))
    (hQ_mono : ∀ b ω, Q b ω < Q (b + 1) ω) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
      ∀ (φ : ((p : oscParts H R) → p.1.Val) → ℕ), Measurable φ →
      ∀ (u : ℝ),
        P {ω | ENNReal.ofReal u <
            forwardDeliveryLag m f r (fun b => Q b ω)
              (φ fun p => (D ω).part (GenerativeWorld.refOrientation H) p.1) (D ω)}
          ≤ ENNReal.ofReal (C * Real.exp (-α * u)) := by
  by_cases hloc : m.host r = m.sender
  · obtain ⟨C, α, hC, hα, hbound⟩ :=
      streaming_forward_delivery_exp_tail_local hD hsub hst hdev r hloc
    exact ⟨C, α, hC, hα, fun φ hφ u => hbound φ hφ Q u⟩
  · exact streaming_forward_delivery_exp_tail_remote hD hsub hst hsubS hstS hsubC hstC hjit hdev
      r hloc hQ_pred hQ_mono

/-- Deterministic-index specialization of `streaming_forward_delivery_exp_tail` for any
strictly increasing deterministic `Q : ℕ → ℕ`. -/
theorem streaming_forward_delivery_exp_tail_det [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) {θ M θj Mj θd Md : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M)
    (hsubS : SubExpLaw (f.stormLaw m.sender) θ M) (hstS : f.stormRate m.sender * (M - 1) ≤ θ)
    (hsubC : SubExpLaw f.channelStormLaw θ M) (hstC : f.channelStormRate * (M - 1) ≤ θ)
    (hjit : JitterSubExp f θj Mj)
    (hdev : SubExpLaw (f.deviceJitterLaw none) θd Md)
    (r : Fin R) {Q : ℕ → ℕ} (hQ_mono : ∀ b, Q b < Q (b + 1)) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
      ∀ (φ : ((p : oscParts H R) → p.1.Val) → ℕ), Measurable φ →
      ∀ (u : ℝ),
        P {ω | ENNReal.ofReal u <
            forwardDeliveryLag m f r Q
              (φ fun p => (D ω).part (GenerativeWorld.refOrientation H) p.1) (D ω)}
          ≤ ENNReal.ofReal (C * Real.exp (-α * u)) :=
  streaming_forward_delivery_exp_tail hD hsub hst hsubS hstS hsubC hstC hjit hdev r
    (Q := fun b _ => Q b) (fun b => isPredictable_const _ _ (Q b)) (fun b _ => hQ_mono b)

/-! ### 3.4 Sample-Level and Frame-Level Capture-Reference Staleness Dominators & Tails -/

/-- First capture block `b` whose first frame's measurable capture time reaches `target`
(or `0` if none exists). Depends solely on the oscillator parts `oscParts H R`. -/
def firstCapBlockGe (m : Told H R) (f : Member m) (target : Time) (d : Draw H R) : ℕ := by
  classical
  let bs := m.devBlockSize none
  exact if h : ∃ b : ℕ, target ≤ d.captureAtM f (b * bs) then Nat.find h else 0

/-- Joint measurability of `firstCapBlockGe` in `(target, d)`. -/
theorem measurable_firstCapBlockGe {α : Type*} [MeasurableSpace α]
    (m : Told H R) (f : Member m) {target : α → Time} {d : α → Draw H R}
    (ht : Measurable target) (hd : Measurable d) :
    Measurable fun a => firstCapBlockGe m f (target a) (d a) := by
  set bs := m.devBlockSize none
  have hcap : ∀ b : ℕ, Measurable fun a => (d a).captureAtM f (b * bs) := fun b =>
    (measurable_captureAtM f (b * bs)).comp hd
  refine measurable_to_countable' fun n => ?_
  have hex_m : MeasurableSet {a | ∃ b : ℕ, target a ≤ (d a).captureAtM f (b * bs)} := by
    have heq : {a | ∃ b : ℕ, target a ≤ (d a).captureAtM f (b * bs)}
        = ⋃ b : ℕ, {a | target a ≤ (d a).captureAtM f (b * bs)} := by
      ext a; simp
    rw [heq]
    exact MeasurableSet.iUnion fun b => measurableSet_le ht (hcap b)
  have hpre : (fun a => firstCapBlockGe m f (target a) (d a)) ⁻¹' {n}
      = ({a | ∃ b : ℕ, target a ≤ (d a).captureAtM f (b * bs)}
          ∩ {a | target a ≤ (d a).captureAtM f (n * bs)}
          ∩ ⋂ k ∈ Finset.range n, {a | ¬ (target a ≤ (d a).captureAtM f (k * bs))})
        ∪ ({a | ∃ b : ℕ, target a ≤ (d a).captureAtM f (b * bs)}ᶜ ∩ {a | 0 = n}) := by
    ext a
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_compl_iff, Set.mem_iInter, Finset.mem_range, Set.mem_ofPred_eq, firstCapBlockGe]
    by_cases hex : ∃ b : ℕ, target a ≤ (d a).captureAtM f (b * bs)
    · rw [dite_eq_left hex]
      simp only [hex, not_true_eq_false, false_and, or_false, true_and]
      rw [Nat.find_eq_iff]
    · rw [dite_eq_right hex]
      simp [hex]
  rw [hpre]
  refine ((hex_m.inter (measurableSet_le ht (hcap n))).inter
    (Finset.measurableSet_biInter _ fun k _ => (measurableSet_le ht (hcap k)).compl)).union
    (hex_m.compl.inter ?_)
  by_cases hn : 0 = n
  · have : {a : α | 0 = n} = Set.univ := by ext a; simp [hn]
    rw [this]; exact MeasurableSet.univ
  · have : {a : α | 0 = n} = ∅ := by ext a; simp [hn]
    rw [this]; exact MeasurableSet.empty

private theorem drawOfSubsetParts_firstCapBlockGe [DecidableEq H]
    (m : Told H R) (f : Member m) (target : Time) (d : Draw H R) :
    firstCapBlockGe m f target
      (drawOfSubsetParts (oscParts H R)
        fun p => d.part (GenerativeWorld.refOrientation H) p.1)
      = firstCapBlockGe m f target d := by
  have hcap : ∀ b : ℕ,
      (drawOfSubsetParts (oscParts H R)
        fun p => d.part (GenerativeWorld.refOrientation H) p.1).captureAtM f
          (b * m.devBlockSize none)
      = d.captureAtM f (b * m.devBlockSize none) := fun b =>
    drawOfSubsetParts_captureAtM f Set.Subset.rfl d _
  unfold firstCapBlockGe
  dsimp only
  by_cases hex : ∃ b : ℕ, target ≤ d.captureAtM f (b * m.devBlockSize none)
  · have hex' : ∃ b : ℕ, target ≤
        (drawOfSubsetParts (oscParts H R)
          fun p => d.part (GenerativeWorld.refOrientation H) p.1).captureAtM f
            (b * m.devBlockSize none) := by
      obtain ⟨b, hb⟩ := hex; exact ⟨b, by rw [hcap b]; exact hb⟩
    rw [dite_eq_left hex', dite_eq_left hex]
    refine le_antisymm ?_ ?_
    · exact Nat.find_min' hex' (by rw [hcap]; exact Nat.find_spec hex)
    · exact Nat.find_min' hex (by rw [← hcap]; exact Nat.find_spec hex')
  · have hex' : ¬ ∃ b : ℕ, target ≤
        (drawOfSubsetParts (oscParts H R)
          fun p => d.part (GenerativeWorld.refOrientation H) p.1).captureAtM f
            (b * m.devBlockSize none) := by
      rintro ⟨b, hb⟩; rw [hcap b] at hb; exact hex ⟨b, hb⟩
    rw [dite_eq_right hex', dite_eq_right hex]

/-- Deterministic specification of `firstCapBlockGe` on every regular shaped draw. -/
theorem firstCapBlockGe_spec {m : Told H R} {f : Member m} {d : Draw H R}
    (hreg : d.Regular f) (hsh : d.Shaped f) (target : Time) :
    let bs := m.devBlockSize none
    let b₀ := firstCapBlockGe m f target d
    target ≤ d.captureAtM f (b₀ * bs)
      ∧ (1 ≤ b₀ → d.captureAtM f ((b₀ - 1) * bs) < target
          ∧ d.captureAtM f ((b₀ + 1) * bs - 1) < target + 2 * capBlockSpanHi m) := by
  classical
  set bs := m.devBlockSize none
  have hlo_pos : 0 < capBlockSpanLo m := capBlockSpanLo_pos m
  have hex : ∃ b : ℕ, target ≤ d.captureAtM f (b * bs) := by
    obtain ⟨b, hb⟩ := exists_nat_gt ((target - d.captureAtM f 0) / capBlockSpanLo m)
    refine ⟨b, ?_⟩
    have hbb := (captureAtM_block_bounds hreg hsh (Nat.zero_le b)).1
    simp only [Nat.sub_zero, zero_mul] at hbb
    have hmul : target - d.captureAtM f 0 < (b : ℝ) * capBlockSpanLo m :=
      (div_lt_iff₀ hlo_pos).mp hb
    linarith
  have hb₀_eq : firstCapBlockGe m f target d = Nat.find hex := by
    unfold firstCapBlockGe; exact dite_eq_left hex
  dsimp only
  rw [hb₀_eq]
  refine ⟨Nat.find_spec hex, fun hge1 => ?_⟩
  have hprev : d.captureAtM f ((Nat.find hex - 1) * bs) < target :=
    not_le.mp (Nat.find_min hex (by omega))
  refine ⟨hprev, ?_⟩
  have hbs : 1 ≤ bs := m.devBlockSize_pos none
  have hle_idx : (Nat.find hex - 1) * bs ≤ (Nat.find hex + 1) * bs - 1 := by
    have h1 : (Nat.find hex - 1) * bs + 2 * bs = (Nat.find hex + 1) * bs := by
      have : Nat.find hex - 1 + 2 = Nat.find hex + 1 := by omega
      rw [← Nat.add_mul, this]
    omega
  have hdiff_idx : (Nat.find hex + 1) * bs - 1 - (Nat.find hex - 1) * bs ≤ 2 * bs := by
    have h1 : (Nat.find hex - 1) * bs + 2 * bs = (Nat.find hex + 1) * bs := by
      have : Nat.find hex - 1 + 2 = Nat.find hex + 1 := by omega
      rw [← Nat.add_mul, this]
    omega
  have hsub := (captureAt_sub_bounds hreg hsh hle_idx).2
  rw [Draw.captureAtM_eq hreg]
  have hcast : (((Nat.find hex + 1) * bs - 1 - (Nat.find hex - 1) * bs : ℕ) : ℝ)
      ≤ ((2 * bs : ℕ) : ℝ) := by exact_mod_cast hdiff_idx
  have hspan : ((2 * bs : ℕ) : ℝ) / m.rate * Real.exp m.clockTolerance
      = 2 * capBlockSpanHi m := by
    unfold capBlockSpanHi; push_cast; ring
  have hle_hi : d.captureAt f ((Nat.find hex + 1) * bs - 1)
      - d.captureAt f ((Nat.find hex - 1) * bs) ≤ 2 * capBlockSpanHi m := by
    refine hsub.trans ?_
    rw [← hspan]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hcast m.rate_pos.le) (Real.exp_pos _).le
  rw [Draw.captureAtM_eq hreg] at hprev
  linarith

/-- Per-block sample-level candidate staleness bound at speaker `r`, output sample `k`,
and capture block `b`. -/
def refAgeCand [DecidableEq H] (m : Told H R) (f : Member m) (r : Fin R)
    (Q : ℕ → ℕ) (k : ℕ) (d : Draw H R) (b : ℕ) : ℝ :=
  match capBlockDelivAtM m f r Q b d with
  | some t_deliv =>
      if t_deliv < d.outAtM f r k - spkAskGap m r then
        max 0 (d.outAtM f r k - d.captureAtM f (b * m.devBlockSize none))
      else
        max 0 (d.outAtM f r k - d.captureAtM f 0)
  | none => max 0 (d.outAtM f r k - d.captureAtM f 0)

/-- **Draw-level measurable nonneg dominating random variable (`refAgeDom : ℝ`)**
for the sample-level capture-reference staleness `(w.speaker r).out k - w.source.capture rf`. -/
def refAgeDom [DecidableEq H] (m : Told H R) (f : Member m) (r : Fin R)
    (Q : ℕ → ℕ) (k : ℕ) (d : Draw H R) : ℝ :=
  ⨅ b : ℕ, refAgeCand m f r Q k d b

/-- Nonnegativity of `refAgeCand`. -/
theorem refAgeCand_nonneg [DecidableEq H] (m : Told H R) (f : Member m) (r : Fin R)
    (Q : ℕ → ℕ) (k : ℕ) (d : Draw H R) (b : ℕ) :
    0 ≤ refAgeCand m f r Q k d b := by
  unfold refAgeCand
  cases capBlockDelivAtM m f r Q b d with
  | none => exact le_max_left 0 _
  | some t_deliv => dsimp only; split_ifs <;> exact le_max_left 0 _

/-- Nonnegativity of `refAgeDom`. -/
theorem refAgeDom_nonneg [DecidableEq H] (m : Told H R) (f : Member m) (r : Fin R)
    (Q : ℕ → ℕ) (k : ℕ) (d : Draw H R) :
    0 ≤ refAgeDom m f r Q k d :=
  le_ciInf fun b => refAgeCand_nonneg m f r Q k d b

/-- Measurability of `refAgeDom` on `Draw H R` for deterministic `Q : ℕ → ℕ`. -/
theorem measurable_refAgeDom [DecidableEq H] (m : Told H R) (f : Member m) (r : Fin R)
    (Q : ℕ → ℕ) (k : ℕ) :
    Measurable fun d : Draw H R => refAgeDom m f r Q k d := by
  let _ : MeasurableSpace (Option Time) := RunMeasurable.instMeasurableSpaceOption
  have hout : Measurable fun d : Draw H R => d.outAtM f r k := measurable_outAtM f r k
  have hbase : Measurable fun d : Draw H R => max 0 (d.outAtM f r k - d.captureAtM f 0) :=
    measurable_const.max (hout.sub (measurable_captureAtM f 0))
  refine Measurable.iInf fun b => ?_
  have hcand : Measurable fun d : Draw H R =>
      max 0 (d.outAtM f r k - d.captureAtM f (b * m.devBlockSize none)) :=
    measurable_const.max (hout.sub (measurable_captureAtM f (b * m.devBlockSize none)))
  have heq : (fun d : Draw H R => refAgeCand m f r Q k d b)
      = fun d => (capBlockDelivAtM m f r Q b d).elim
          (max 0 (d.outAtM f r k - d.captureAtM f 0))
          (fun t => if t < d.outAtM f r k - spkAskGap m r then
              max 0 (d.outAtM f r k - d.captureAtM f (b * m.devBlockSize none))
            else max 0 (d.outAtM f r k - d.captureAtM f 0)) := by
    funext d; unfold refAgeCand; cases capBlockDelivAtM m f r Q b d <;> rfl
  rw [heq]
  have hsome : Measurable fun p : Draw H R × Time =>
      if p.2 < p.1.outAtM f r k - spkAskGap m r then
        max 0 (p.1.outAtM f r k - p.1.captureAtM f (b * m.devBlockSize none))
      else max 0 (p.1.outAtM f r k - p.1.captureAtM f 0) :=
    Measurable.ite
      (measurableSet_lt measurable_snd ((hout.comp measurable_fst).sub measurable_const))
      (hcand.comp measurable_fst) (hbase.comp measurable_fst)
  exact RunMeasurable.measurable_option_elim hbase hsome (measurable_capBlockDelivAtM f r Q b)

/-- Deterministic upper capture-block index `b_n` strictly exceeding every reference frame
that can appear when a playback with grid latency bound `maxGridLat` covers frame `n`. -/
def frameUpperBlock (m : Told H R) (maxGridLat : ℝ) (n : ℕ) : ℕ :=
  (n + Nat.ceil (max 0 ((maxGridLat + 1) * m.rate))) / m.devBlockSize none + 1

/-- Deterministic slack added to `forwardDeliveryLag` at `frameUpperBlock m maxGridLat n` to
dominate the capture-reference staleness of every output sample covering frame `n`. -/
def frameAgeSlack (m : Told H R) (maxGridLat : ℝ) (lookahead : ℕ+) (r : Fin R) : ℝ :=
  spkAskGap m r
    + ((Nat.ceil (max 0 ((maxGridLat + 1) * m.rate))
        + 3 * m.devBlockSize none + lookahead.val + 2 : ℕ) : ℝ)
      * (Real.exp m.clockTolerance / m.rate)

/-- Nonnegativity of `frameAgeSlack`. -/
theorem frameAgeSlack_nonneg (m : Told H R) (maxGridLat : ℝ) (lookahead : ℕ+) (r : Fin R) :
    0 ≤ frameAgeSlack m maxGridLat lookahead r := by
  unfold frameAgeSlack
  exact add_nonneg (spkAskGap_nonneg m r)
    (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Real.exp_pos _).le m.rate_pos.le))

/-- **Frame-level measurable `ℝ≥0∞` dominating random variable (`refAgeFrameDom`)**
depending ONLY on `(m, f, maxGridLat, lookahead, r, Q, n, d)` — completely independent of the
covering output sample index `k` and of the playout trajectory `plays`. -/
def refAgeFrameDom [DecidableEq H] (m : Told H R) (f : Member m) (maxGridLat : ℝ) (lookahead : ℕ+)
    (r : Fin R) (Q : ℕ → ℕ) (n : ℕ) (d : Draw H R) : ℝ≥0∞ :=
  forwardDeliveryLag m f r Q (frameUpperBlock m maxGridLat n) d
    + ENNReal.ofReal (frameAgeSlack m maxGridLat lookahead r)

/-- Real-valued version of `refAgeFrameDom` (`refAgeFrameDomReal : ℝ`), nonneg and matching
`refAgeFrameDom` whenever `forwardDeliveryLag ≠ ⊤` (which holds almost surely for all `n`). -/
def refAgeFrameDomReal [DecidableEq H] (m : Told H R) (f : Member m) (maxGridLat : ℝ)
    (lookahead : ℕ+) (r : Fin R) (Q : ℕ → ℕ) (n : ℕ) (d : Draw H R) : ℝ :=
  (forwardDeliveryLag m f r Q (frameUpperBlock m maxGridLat n) d).toReal
    + frameAgeSlack m maxGridLat lookahead r

/-- Nonnegativity of `refAgeFrameDomReal`. -/
theorem refAgeFrameDomReal_nonneg [DecidableEq H] (m : Told H R) (f : Member m)
    (maxGridLat : ℝ) (lookahead : ℕ+) (r : Fin R) (Q : ℕ → ℕ) (n : ℕ) (d : Draw H R) :
    0 ≤ refAgeFrameDomReal m f maxGridLat lookahead r Q n d :=
  add_nonneg ENNReal.toReal_nonneg (frameAgeSlack_nonneg m maxGridLat lookahead r)

/-- Measurability of `refAgeFrameDom` on `Draw H R`. -/
theorem measurable_refAgeFrameDom [DecidableEq H] (m : Told H R) (f : Member m)
    (maxGridLat : ℝ) (lookahead : ℕ+) (r : Fin R) (Q : ℕ → ℕ) (n : ℕ) :
    Measurable fun d : Draw H R => refAgeFrameDom m f maxGridLat lookahead r Q n d :=
  (measurable_forwardDeliveryLag f r Q (frameUpperBlock m maxGridLat n)).add measurable_const

/-- Measurability of `refAgeFrameDomReal` on `Draw H R`. -/
theorem measurable_refAgeFrameDomReal [DecidableEq H] (m : Told H R) (f : Member m)
    (maxGridLat : ℝ) (lookahead : ℕ+) (r : Fin R) (Q : ℕ → ℕ) (n : ℕ) :
    Measurable fun d : Draw H R => refAgeFrameDomReal m f maxGridLat lookahead r Q n d :=
  (ENNReal.measurable_toReal.comp
    (measurable_forwardDeliveryLag f r Q (frameUpperBlock m maxGridLat n))).add measurable_const

/-- **Uniform exponential tail of sample-level `refAgeDom`
(`streaming_refAgeDom_expTail`):**
under `Prior m f P D`, `MemberSubExp`, `MemberStable`, `JitterSubExp`, and capture-device
jitter `SubExpLaw`, for any speaker `r` (colocated or remote) and any predictable strictly
increasing message-index sequence `Q`, there exist `C, α > 0` such that uniformly for ALL
`k : ℕ` and ALL `t : ℝ`,
`P {ω | t < refAgeDom m f r (Q · ω) k (D ω)} ≤ ENNReal.ofReal (C * Real.exp (-α * t))`. -/
theorem streaming_refAgeDom_expTail [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) {θ M θj Mj θd Md : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M)
    (hsubS : SubExpLaw (f.stormLaw m.sender) θ M) (hstS : f.stormRate m.sender * (M - 1) ≤ θ)
    (hsubC : SubExpLaw f.channelStormLaw θ M) (hstC : f.channelStormRate * (M - 1) ≤ θ)
    (hjit : JitterSubExp f θj Mj)
    (hdev : SubExpLaw (f.deviceJitterLaw none) θd Md)
    (r : Fin R) {Q : ℕ → Ω → ℕ}
    (hQ_pred : ∀ b, IsPredictable (fun ω => nonDropPktVal m.sender (m.host r) (D ω))
      (fun ω q => ((D ω).dropped m.sender (m.host r) q,
        (D ω).pktJitter m.sender (m.host r) q)) (Q b))
    (hQ_mono : ∀ b ω, Q b ω < Q (b + 1) ω) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
      ∀ (k : ℕ) (t : ℝ),
        P {ω | t < refAgeDom m f r (fun b => Q b ω) k (D ω)}
          ≤ ENNReal.ofReal (C * Real.exp (-α * t)) := by
  have _ := hD.prob
  obtain ⟨C₀, α, hC₀, hα, hfwd⟩ :=
    streaming_forward_delivery_exp_tail hD hsub hst hsubS hstS hsubC hstC hjit hdev r
      hQ_pred hQ_mono
  set c_shift : ℝ := 2 * capBlockSpanHi m + spkAskGap m r + 1
  have hcs_pos : 0 < c_shift := by
    have h1 := capBlockSpanHi_pos m
    have h2 := spkAskGap_nonneg m r
    linarith
  set C : ℝ := max C₀ 1 * Real.exp (α * c_shift)
  have hC_pos : 0 < C := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1)) (Real.exp_pos _)
  refine ⟨C, α, hC_pos, hα, fun k t => ?_⟩
  by_cases ht : t ≤ c_shift
  · have h1 : (1 : ℝ) ≤ C * Real.exp (-α * t) := by
      have hge1 : 1 ≤ max C₀ 1 := le_max_right C₀ 1
      have hexp : 1 ≤ Real.exp (α * c_shift) * Real.exp (-α * t) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
      show 1 ≤ max C₀ 1 * Real.exp (α * c_shift) * Real.exp (-α * t)
      rw [mul_assoc]; nlinarith
    calc P _ ≤ 1 := prob_le_one
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (C * Real.exp (-α * t)) := ENNReal.ofReal_le_ofReal h1
  push Not at ht
  let φ : ((p : oscParts H R) → p.1.Val) → ℕ := fun vv =>
    firstCapBlockGe m f ((drawOfSubsetParts (oscParts H R) vv).outAtM f r k - t)
      (drawOfSubsetParts (oscParts H R) vv)
  have hφ : Measurable φ :=
    measurable_firstCapBlockGe m f
      (((measurable_outAtM f r k).comp (measurable_drawOfSubsetParts _)).sub measurable_const)
      (measurable_drawOfSubsetParts _)
  have hcov : ({ω | t < refAgeDom m f r (fun b => Q b ω) k (D ω)} : Set Ω)
      ≤ᵐ[P] {ω | ENNReal.ofReal (t - c_shift) <
        forwardDeliveryLag m f r (fun b => Q b ω)
          (φ fun p => (D ω).part (GenerativeWorld.refOrientation H) p.1) (D ω)} := by
    filter_upwards [hD.ae_regular] with ω hreg hlt
    have hsh := hD.shaped ω
    set d := D ω
    set bs := m.devBlockSize none
    set target := d.outAtM f r k - t
    have hφ_eq : φ (fun p => d.part (GenerativeWorld.refOrientation H) p.1)
        = firstCapBlockGe m f target d := by
      dsimp only [φ]
      rw [drawOfSubsetParts_outAtM f Set.Subset.rfl d r k]
      exact drawOfSubsetParts_firstCapBlockGe m f target d
    rw [hφ_eq]
    set b₀ := firstCapBlockGe m f target d
    have hspec := firstCapBlockGe_spec hreg hsh target
    have hb₀_pos : 1 ≤ b₀ := by
      by_contra h0
      have hb0 : b₀ = 0 := by omega
      have hcap0 : target ≤ d.captureAtM f 0 := by
        have h1 : target ≤ d.captureAtM f (b₀ * bs) := hspec.1
        rwa [hb0, zero_mul] at h1
      have hdom0 : refAgeDom m f r (fun b => Q b ω) k d
          ≤ refAgeCand m f r (fun b => Q b ω) k d 0 :=
        ciInf_le ⟨0, fun _ ⟨b, hb⟩ => hb ▸ refAgeCand_nonneg m f r (fun b => Q b ω) k d b⟩ 0
      have hcand0 : refAgeCand m f r (fun b => Q b ω) k d 0 ≤ t := by
        unfold refAgeCand
        cases capBlockDelivAtM m f r (fun b => Q b ω) 0 d with
        | none => exact max_le (by linarith) (by linarith)
        | some td =>
            dsimp only
            split_ifs
            · simp only [zero_mul]; exact max_le (by linarith) (by linarith)
            · exact max_le (by linarith) (by linarith)
      linarith
    have hend_lt : d.captureAtM f ((b₀ + 1) * bs - 1) < target + 2 * capBlockSpanHi m :=
      (hspec.2 hb₀_pos).2
    have hlag_ge : ENNReal.ofReal (t - c_shift + 1)
        ≤ forwardDeliveryLag m f r (fun b => Q b ω) b₀ d := by
      unfold forwardDeliveryLag
      refine le_iInf fun ⟨b, hb_ge⟩ => ?_
      cases hcd : capBlockDelivAtM m f r (fun b => Q b ω) b d with
      | none => exact le_top
      | some t_deliv =>
          dsimp only
          have ht_ge : d.outAtM f r k - spkAskGap m r ≤ t_deliv := by
            by_contra hlt_d
            push Not at hlt_d
            have hdom_b : refAgeDom m f r (fun b => Q b ω) k d
                ≤ refAgeCand m f r (fun b => Q b ω) k d b :=
              ciInf_le ⟨0, fun _ ⟨b', hb'⟩ =>
                hb' ▸ refAgeCand_nonneg m f r (fun b => Q b ω) k d b'⟩ b
            have hcap_b : target ≤ d.captureAtM f (b * bs) := by
              have hmono := (captureAtM_block_bounds hreg hsh hb_ge).1
              have hnn : 0 ≤ ((b - b₀ : ℕ) : ℝ) * capBlockSpanLo m :=
                mul_nonneg (Nat.cast_nonneg _) (capBlockSpanLo_pos m).le
              linarith [hspec.1]
            have hcand_b : refAgeCand m f r (fun b => Q b ω) k d b ≤ t := by
              unfold refAgeCand; rw [hcd]; dsimp only
              rw [ite_eq_left hlt_d]
              exact max_le (by linarith) (by linarith)
            linarith
          exact ENNReal.ofReal_le_ofReal (by dsimp only [c_shift, target] at *; linarith)
    have hstrict : ENNReal.ofReal (t - c_shift) < ENNReal.ofReal (t - c_shift + 1) :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    exact lt_of_lt_of_le hstrict hlag_ge
  refine (measure_mono_ae hcov).trans ((hfwd φ hφ (t - c_shift)).trans ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  have hleC : C₀ ≤ max C₀ 1 := le_max_left C₀ 1
  have hexp : Real.exp (-α * (t - c_shift)) = Real.exp (α * c_shift) * Real.exp (-α * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]
  show C₀ * (Real.exp (α * c_shift) * Real.exp (-α * t))
    ≤ max C₀ 1 * Real.exp (α * c_shift) * Real.exp (-α * t)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right hleC (by positivity)

/-- Deterministic-index specialization of `streaming_refAgeDom_expTail`. -/
theorem streaming_refAgeDom_expTail_det [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) {θ M θj Mj θd Md : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M)
    (hsubS : SubExpLaw (f.stormLaw m.sender) θ M) (hstS : f.stormRate m.sender * (M - 1) ≤ θ)
    (hsubC : SubExpLaw f.channelStormLaw θ M) (hstC : f.channelStormRate * (M - 1) ≤ θ)
    (hjit : JitterSubExp f θj Mj)
    (hdev : SubExpLaw (f.deviceJitterLaw none) θd Md)
    (r : Fin R) {Q : ℕ → ℕ} (hQ_mono : ∀ b, Q b < Q (b + 1)) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
      ∀ (k : ℕ) (t : ℝ),
        P {ω | t < refAgeDom m f r Q k (D ω)}
          ≤ ENNReal.ofReal (C * Real.exp (-α * t)) :=
  streaming_refAgeDom_expTail hD hsub hst hsubS hstS hsubC hstC hjit hdev r
    (Q := fun b _ => Q b) (fun b => isPredictable_const _ _ (Q b)) (fun b _ => hQ_mono b)

/-- **Uniform exponential tail of frame-level `refAgeFrameDom`
(`streaming_refAgeFrameDom_expTail`):**
uniform in BOTH frame index `n : ℕ` and threshold `t : ℝ`. -/
theorem streaming_refAgeFrameDom_expTail [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) {θ M θj Mj θd Md : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M)
    (hsubS : SubExpLaw (f.stormLaw m.sender) θ M) (hstS : f.stormRate m.sender * (M - 1) ≤ θ)
    (hsubC : SubExpLaw f.channelStormLaw θ M) (hstC : f.channelStormRate * (M - 1) ≤ θ)
    (hjit : JitterSubExp f θj Mj)
    (hdev : SubExpLaw (f.deviceJitterLaw none) θd Md)
    (maxGridLat : ℝ) (lookahead : ℕ+) (r : Fin R) {Q : ℕ → Ω → ℕ}
    (hQ_pred : ∀ b, IsPredictable (fun ω => nonDropPktVal m.sender (m.host r) (D ω))
      (fun ω q => ((D ω).dropped m.sender (m.host r) q,
        (D ω).pktJitter m.sender (m.host r) q)) (Q b))
    (hQ_mono : ∀ b ω, Q b ω < Q (b + 1) ω) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
      ∀ (n : ℕ) (t : ℝ),
        P {ω | ENNReal.ofReal t
            < refAgeFrameDom m f maxGridLat lookahead r (fun b => Q b ω) n (D ω)}
          ≤ ENNReal.ofReal (C * Real.exp (-α * t)) := by
  have _ := hD.prob
  obtain ⟨C₀, α, hC₀, hα, hfwd⟩ :=
    streaming_forward_delivery_exp_tail hD hsub hst hsubS hstS hsubC hstC hjit hdev r
      hQ_pred hQ_mono
  set s₀ : ℝ := frameAgeSlack m maxGridLat lookahead r
  have hs₀ : 0 ≤ s₀ := frameAgeSlack_nonneg m maxGridLat lookahead r
  set C : ℝ := max C₀ 1 * Real.exp (α * s₀)
  have hC_pos : 0 < C := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1)) (Real.exp_pos _)
  refine ⟨C, α, hC_pos, hα, fun n t => ?_⟩
  by_cases ht : t ≤ s₀
  · have h1 : (1 : ℝ) ≤ C * Real.exp (-α * t) := by
      have hge1 : 1 ≤ max C₀ 1 := le_max_right C₀ 1
      have hexp : 1 ≤ Real.exp (α * s₀) * Real.exp (-α * t) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
      show 1 ≤ max C₀ 1 * Real.exp (α * s₀) * Real.exp (-α * t)
      rw [mul_assoc]; nlinarith
    calc P _ ≤ 1 := prob_le_one
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (C * Real.exp (-α * t)) := ENNReal.ofReal_le_ofReal h1
  push Not at ht
  have hsub_ev : {ω | ENNReal.ofReal t
        < refAgeFrameDom m f maxGridLat lookahead r (fun b => Q b ω) n (D ω)}
      ⊆ {ω | ENNReal.ofReal (t - s₀) <
          forwardDeliveryLag m f r (fun b => Q b ω) (frameUpperBlock m maxGridLat n) (D ω)} := by
    intro ω hω
    change ENNReal.ofReal t < refAgeFrameDom m f maxGridLat lookahead r
      (fun b => Q b ω) n (D ω) at hω
    change ENNReal.ofReal (t - s₀) <
      forwardDeliveryLag m f r (fun b => Q b ω) (frameUpperBlock m maxGridLat n) (D ω)
    unfold refAgeFrameDom at hω
    have heq : ENNReal.ofReal t = ENNReal.ofReal (t - s₀) + ENNReal.ofReal s₀ := by
      rw [← ENNReal.ofReal_add (by linarith) hs₀]; ring_nf
    rw [heq] at hω
    exact lt_of_add_lt_add_right hω
  refine (measure_mono hsub_ev).trans
    ((hfwd (fun _ => frameUpperBlock m maxGridLat n) measurable_const (t - s₀)).trans ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  have hleC : C₀ ≤ max C₀ 1 := le_max_left C₀ 1
  have hexp : Real.exp (-α * (t - s₀)) = Real.exp (α * s₀) * Real.exp (-α * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]
  show C₀ * (Real.exp (α * s₀) * Real.exp (-α * t))
    ≤ max C₀ 1 * Real.exp (α * s₀) * Real.exp (-α * t)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right hleC (by positivity)

/-- Almost sure finiteness of `forwardDeliveryLag` (and hence `refAgeFrameDom`) simultaneously
for ALL frames `n : ℕ`. -/
theorem streaming_refAgeFrameDom_ae_finite [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) {θ M θj Mj θd Md : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M)
    (hsubS : SubExpLaw (f.stormLaw m.sender) θ M) (hstS : f.stormRate m.sender * (M - 1) ≤ θ)
    (hsubC : SubExpLaw f.channelStormLaw θ M) (hstC : f.channelStormRate * (M - 1) ≤ θ)
    (hjit : JitterSubExp f θj Mj)
    (hdev : SubExpLaw (f.deviceJitterLaw none) θd Md)
    (maxGridLat : ℝ) (r : Fin R) {Q : ℕ → Ω → ℕ}
    (hQ_pred : ∀ b, IsPredictable (fun ω => nonDropPktVal m.sender (m.host r) (D ω))
      (fun ω q => ((D ω).dropped m.sender (m.host r) q,
        (D ω).pktJitter m.sender (m.host r) q)) (Q b))
    (hQ_mono : ∀ b ω, Q b ω < Q (b + 1) ω) :
    ∀ᵐ ω ∂P, ∀ n : ℕ,
      forwardDeliveryLag m f r (fun b => Q b ω) (frameUpperBlock m maxGridLat n) (D ω) ≠ ⊤ := by
  obtain ⟨C, α, hC, hα, hfwd⟩ :=
    streaming_forward_delivery_exp_tail hD hsub hst hsubS hstS hsubC hstC hjit hdev r
      hQ_pred hQ_mono
  rw [ae_all_iff]
  intro n
  rw [ae_iff]
  have hsub_t : ∀ M : ℕ,
      {ω | ¬ forwardDeliveryLag m f r (fun b => Q b ω) (frameUpperBlock m maxGridLat n) (D ω) ≠ ⊤}
        ⊆ {ω | ENNReal.ofReal (M : ℝ) <
            forwardDeliveryLag m f r (fun b => Q b ω) (frameUpperBlock m maxGridLat n) (D ω)} := by
    intro M ω hω
    change ¬ forwardDeliveryLag m f r (fun b => Q b ω)
      (frameUpperBlock m maxGridLat n) (D ω) ≠ ⊤ at hω
    change ENNReal.ofReal (M : ℝ) <
      forwardDeliveryLag m f r (fun b => Q b ω) (frameUpperBlock m maxGridLat n) (D ω)
    push Not at hω
    rw [hω]; exact ENNReal.ofReal_lt_top
  have hle : ∀ M : ℕ,
      P {ω | ¬ forwardDeliveryLag m f r (fun b => Q b ω) (frameUpperBlock m maxGridLat n) (D ω) ≠ ⊤}
        ≤ ENNReal.ofReal (C * Real.exp (-α * (M : ℝ))) := fun M =>
    (measure_mono (hsub_t M)).trans
      (hfwd (fun _ => frameUpperBlock m maxGridLat n) measurable_const (M : ℝ))
  have htend : Tendsto (fun M : ℕ => ENNReal.ofReal (C * Real.exp (-α * (M : ℝ)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℕ => -α * (M : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα) tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun M : ℕ => C * Real.exp (-α * (M : ℝ))) atTop (𝓝 (C * 0)) :=
      (Real.tendsto_exp_atBot.comp h1).const_mul C
    rw [mul_zero] at h2
    exact ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.tendsto 0).comp h2
  exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall hle)) zero_le

/-- Uniform exponential tail for the real-valued `refAgeFrameDomReal : ℝ` (uniform in `n` and `t`).
-/
theorem streaming_refAgeFrameDom_expTail_real [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) {θ M θj Mj θd Md : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M)
    (hsubS : SubExpLaw (f.stormLaw m.sender) θ M) (hstS : f.stormRate m.sender * (M - 1) ≤ θ)
    (hsubC : SubExpLaw f.channelStormLaw θ M) (hstC : f.channelStormRate * (M - 1) ≤ θ)
    (hjit : JitterSubExp f θj Mj)
    (hdev : SubExpLaw (f.deviceJitterLaw none) θd Md)
    (maxGridLat : ℝ) (lookahead : ℕ+) (r : Fin R) {Q : ℕ → Ω → ℕ}
    (hQ_pred : ∀ b, IsPredictable (fun ω => nonDropPktVal m.sender (m.host r) (D ω))
      (fun ω q => ((D ω).dropped m.sender (m.host r) q,
        (D ω).pktJitter m.sender (m.host r) q)) (Q b))
    (hQ_mono : ∀ b ω, Q b ω < Q (b + 1) ω) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
      ∀ (n : ℕ) (t : ℝ),
        P {ω | t < refAgeFrameDomReal m f maxGridLat lookahead r (fun b => Q b ω) n (D ω)}
          ≤ ENNReal.ofReal (C * Real.exp (-α * t)) := by
  have _ := hD.prob
  obtain ⟨C, α, hC, hα, htail⟩ :=
    streaming_refAgeFrameDom_expTail hD hsub hst hsubS hstS hsubC hstC hjit hdev maxGridLat
      lookahead r hQ_pred hQ_mono
  have hfin := streaming_refAgeFrameDom_ae_finite hD hsub hst hsubS hstS hsubC hstC hjit hdev
    maxGridLat r hQ_pred hQ_mono
  refine ⟨max C 1, α, lt_of_lt_of_le zero_lt_one (le_max_right C 1), hα, fun n t => ?_⟩
  by_cases ht : t ≤ 0
  · have h1 : (1 : ℝ) ≤ max C 1 * Real.exp (-α * t) := by
      have hge1 : 1 ≤ max C 1 := le_max_right C 1
      have hexp : 1 ≤ Real.exp (-α * t) := Real.one_le_exp (by nlinarith)
      nlinarith
    calc P _ ≤ 1 := prob_le_one
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (max C 1 * Real.exp (-α * t)) := ENNReal.ofReal_le_ofReal h1
  push Not at ht
  have hcov : ({ω | t < refAgeFrameDomReal m f maxGridLat lookahead r
        (fun b => Q b ω) n (D ω)} : Set Ω)
      ≤ᵐ[P] {ω | ENNReal.ofReal t
        < refAgeFrameDom m f maxGridLat lookahead r (fun b => Q b ω) n (D ω)} := by
    filter_upwards [hfin] with ω hω hlt
    have heq : refAgeFrameDom m f maxGridLat lookahead r (fun b => Q b ω) n (D ω)
        = ENNReal.ofReal
            (refAgeFrameDomReal m f maxGridLat lookahead r (fun b => Q b ω) n (D ω)) := by
      unfold refAgeFrameDom refAgeFrameDomReal
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (frameAgeSlack_nonneg m maxGridLat lookahead r),
        ENNReal.ofReal_toReal (hω n)]
    rw [heq]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans ht hlt)).mpr hlt
  exact (measure_mono_ae hcov).trans ((htail n t).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.exp_pos _).le)))

/-- Deterministic-index specialization of `streaming_refAgeFrameDom_expTail`. -/
theorem streaming_refAgeFrameDom_expTail_det [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) {θ M θj Mj θd Md : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M)
    (hsubS : SubExpLaw (f.stormLaw m.sender) θ M) (hstS : f.stormRate m.sender * (M - 1) ≤ θ)
    (hsubC : SubExpLaw f.channelStormLaw θ M) (hstC : f.channelStormRate * (M - 1) ≤ θ)
    (hjit : JitterSubExp f θj Mj)
    (hdev : SubExpLaw (f.deviceJitterLaw none) θd Md)
    (maxGridLat : ℝ) (lookahead : ℕ+) (r : Fin R) {Q : ℕ → ℕ} (hQ_mono : ∀ b, Q b < Q (b + 1)) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
      ∀ (n : ℕ) (t : ℝ),
        P {ω | ENNReal.ofReal t < refAgeFrameDom m f maxGridLat lookahead r Q n (D ω)}
          ≤ ENNReal.ofReal (C * Real.exp (-α * t)) :=
  streaming_refAgeFrameDom_expTail hD hsub hst hsubS hstS hsubC hstC hjit hdev maxGridLat
    lookahead r (Q := fun b _ => Q b) (fun b => isPredictable_const _ _ (Q b))
    (fun b _ => hQ_mono b)

/-- **`ClusteredBurstLaw` specialization of `streaming_refAgeDom_expTail`:**
replaces `f`'s link-pause law by geometric cluster bursts via `Member.withClusteredLinkPause`
and `memberSubExp_withClusteredLinkPause`. -/
theorem streaming_refAgeDom_expTail_clusteredLinkPause [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    (rate : H → H → ℝ) (hrate : ∀ i j, 0 ≤ rate i j)
    (b : H → H → ClusteredBurstLaw)
    (hload : ∀ i j, rate i j * ((∫ x, x ∂(b i j).subLaw) / (b i j).stopProb) < 1)
    {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m (f.withClusteredLinkPause rate hrate b hload) P D)
    {θ M θj Mj θd Md : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M)
    (hsubS : SubExpLaw (f.stormLaw m.sender) θ M) (hstS : f.stormRate m.sender * (M - 1) ≤ θ)
    (hsubC : SubExpLaw f.channelStormLaw θ M) (hstC : f.channelStormRate * (M - 1) ≤ θ)
    (hb_sub : ∀ i j, SubExpLaw (b i j).measure θ M)
    (hb_stab : ∀ i j, rate i j * (M - 1) ≤ θ)
    (hjit : JitterSubExp f θj Mj)
    (hdev : SubExpLaw (f.deviceJitterLaw none) θd Md)
    (r : Fin R) {Q : ℕ → Ω → ℕ}
    (hQ_pred : ∀ blk, IsPredictable (fun ω => nonDropPktVal m.sender (m.host r) (D ω))
      (fun ω q => ((D ω).dropped m.sender (m.host r) q,
        (D ω).pktJitter m.sender (m.host r) q)) (Q blk))
    (hQ_mono : ∀ blk ω, Q blk ω < Q (blk + 1) ω) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
      ∀ (k : ℕ) (t : ℝ),
        P {ω | t < refAgeDom m (f.withClusteredLinkPause rate hrate b hload) r
            (fun blk => Q blk ω) k (D ω)}
          ≤ ENNReal.ofReal (C * Real.exp (-α * t)) :=
  streaming_refAgeDom_expTail hD
    (memberSubExp_withClusteredLinkPause hsub rate hrate b hload hb_sub)
    ⟨hst.host, hb_stab, hst.outage⟩ hsubS hstS hsubC hstC ⟨hjit.tx, hjit.rx, hjit.link, hjit.pkt⟩
    hdev r hQ_pred hQ_mono

/-- **`ClusteredBurstLaw` specialization of `streaming_refAgeFrameDom_expTail`.** -/
theorem streaming_refAgeFrameDom_expTail_clusteredLinkPause [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    (rate : H → H → ℝ) (hrate : ∀ i j, 0 ≤ rate i j)
    (b : H → H → ClusteredBurstLaw)
    (hload : ∀ i j, rate i j * ((∫ x, x ∂(b i j).subLaw) / (b i j).stopProb) < 1)
    {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m (f.withClusteredLinkPause rate hrate b hload) P D)
    {θ M θj Mj θd Md : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M)
    (hsubS : SubExpLaw (f.stormLaw m.sender) θ M) (hstS : f.stormRate m.sender * (M - 1) ≤ θ)
    (hsubC : SubExpLaw f.channelStormLaw θ M) (hstC : f.channelStormRate * (M - 1) ≤ θ)
    (hb_sub : ∀ i j, SubExpLaw (b i j).measure θ M)
    (hb_stab : ∀ i j, rate i j * (M - 1) ≤ θ)
    (hjit : JitterSubExp f θj Mj)
    (hdev : SubExpLaw (f.deviceJitterLaw none) θd Md)
    (maxGridLat : ℝ) (lookahead : ℕ+) (r : Fin R) {Q : ℕ → Ω → ℕ}
    (hQ_pred : ∀ blk, IsPredictable (fun ω => nonDropPktVal m.sender (m.host r) (D ω))
      (fun ω q => ((D ω).dropped m.sender (m.host r) q,
        (D ω).pktJitter m.sender (m.host r) q)) (Q blk))
    (hQ_mono : ∀ blk ω, Q blk ω < Q (blk + 1) ω) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
      ∀ (n : ℕ) (t : ℝ),
        P {ω | ENNReal.ofReal t < refAgeFrameDom m (f.withClusteredLinkPause rate hrate b hload)
            maxGridLat lookahead r (fun blk => Q blk ω) n (D ω)}
          ≤ ENNReal.ofReal (C * Real.exp (-α * t)) :=
  streaming_refAgeFrameDom_expTail hD
    (memberSubExp_withClusteredLinkPause hsub rate hrate b hload hb_sub)
    ⟨hst.host, hb_stab, hst.outage⟩ hsubS hstS hsubC hstC ⟨hjit.tx, hjit.rx, hjit.link, hjit.pkt⟩
    hdev maxGridLat lookahead r hQ_pred hQ_mono

end DeliveryAgeTailSection

/-! ## Section 4 — Shift-Ergodic & `L²`-Ergodic `HasHybridRate` Combinators -/

section ErgodicHasHybridRate

variable {H : Type} {R : ℕ}

/-- Upper bound on `limsup` scaled by a finite constant `c ≠ ⊤`. -/
private theorem limsup_const_mul_le {u : ℕ → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    limsup (fun n : ℕ => c * u n) atTop ≤ c * limsup u atTop := by
  by_cases hc0 : c = 0
  · simp [hc0]
  by_contra hlt
  push Not at hlt
  obtain ⟨b, hb1, hb2⟩ := exists_between hlt
  have htop : limsup u atTop ≠ ⊤ := fun h => by
    rw [h, ENNReal.mul_top hc0] at hb1; exact not_top_lt hb1
  have hlt_div : limsup u atTop < b / c := by
    rwa [ENNReal.lt_div_iff_mul_lt (Or.inl hc0) (Or.inl hc), mul_comm]
  obtain ⟨a, ha1, ha2⟩ := exists_between hlt_div
  have hca : c * a < b := by
    rwa [ENNReal.lt_div_iff_mul_lt (Or.inl hc0) (Or.inl hc), mul_comm] at ha2
  have hev : ∀ᶠ n in atTop, c * u n ≤ c * a :=
    (eventually_lt_of_limsup_lt ha1).mono fun _ h => mul_le_mul_right h.le c
  have hle : limsup (fun n : ℕ => c * u n) atTop ≤ c * a :=
    limsup_le_of_le (by isBoundedDefault) hev
  exact not_lt_of_ge (hle.trans hca.le) hb2

/-- **Discrete-horizon rate transfer (`limsup_comp_div_nat_le`):**
if `S : ℕ → ℝ≥0∞` is monotone and `K N ≤ C * N + C₀` (with `C ≠ 0, ⊤` and `C₀ ≠ ⊤`),
then `limsup (S (K N) / N) ≤ C * limsup (S n / n)`. -/
theorem limsup_comp_div_nat_le {S : ℕ → ℝ≥0∞} (hS : Monotone S) {K : ℕ → ℕ}
    {C C₀ : ℝ≥0∞} (hC0 : C ≠ 0) (hC : C ≠ ⊤) (hC₀ : C₀ ≠ ⊤)
    (hK : ∀ N : ℕ, (K N : ℝ≥0∞) ≤ C * (N : ℝ≥0∞) + C₀) :
    limsup (fun N : ℕ => S (K N) / (N : ℝ≥0∞)) atTop
      ≤ C * limsup (fun n : ℕ => S n / (n : ℝ≥0∞)) atTop := by
  let K_real : ℝ → ℕ := fun T => K ⌊T⌋₊
  have hK_real : ∀ T : ℝ, (K_real T : ℝ≥0∞) ≤ C * ENNReal.ofReal T + C₀ := fun T => by
    refine (hK ⌊T⌋₊).trans (add_le_add (mul_le_mul_right ?_ C) le_rfl)
    by_cases hT : 0 ≤ T
    · rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (Nat.floor_le hT)
    · rw [Nat.floor_of_nonpos (le_of_not_ge hT), Nat.cast_zero]
      exact zero_le
  have hreal := limsup_comp_div_ofReal_le hS hC0 hC hC₀ hK_real
  have hcomp : (fun N : ℕ => S (K N) / (N : ℝ≥0∞))
      = (fun T : ℝ => S (K_real T) / ENNReal.ofReal T) ∘ ((↑) : ℕ → ℝ) := by
    funext N
    simp [K_real, Nat.floor_natCast, ENNReal.ofReal_natCast]
  rw [hcomp]
  exact ((tendsto_natCast_atTop_atTop (R := ℝ)).limsup_comp_le_limsup).trans hreal

/-- **Frame-cost `HasHybridRate` from expected `limsup` frame average
(`hasHybridRate_frames_of_limsup_avg`):**
lifts any per-frame `AEMeasurable` nonnegative cost whose expected `limsup` index
average is at most `q` to `HasHybridRate` on `accruedFrames` with rate
`ENNReal.ofReal (Real.exp (2 * m.clockTolerance)) * q`. -/
theorem hasHybridRate_frames_of_limsup_avg [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} {world : Ω → World H R}
    (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    {cost : Ω → ℕ → ℝ≥0∞} (hcost : ∀ n, AEMeasurable (fun ω => cost ω n) P)
    {q : ℝ≥0∞}
    (hrate : ∫⁻ ω, limsup (fun N : ℕ =>
        (∑ n ∈ Finset.range N, cost ω n) / (N : ℝ≥0∞)) atTop ∂P ≤ q) :
    HasHybridRate m P D
      (fun ω N => (world ω).accruedFrames (cost ω) (N : Time))
      (ENNReal.ofReal (Real.exp (2 * m.clockTolerance)) * q) := by
  let step : ℝ≥0∞ := ENNReal.ofReal (Real.exp m.clockTolerance / m.rate)
  let K : ℕ → ℕ := fun N => captureIndexCap m f (N : Time)
  let Ad : Unit → Ω → ℕ → ℝ≥0∞ := fun _ ω N =>
    step * ∑ n ∈ Finset.range (K N), cost ω n
  have hAd_m : ∀ j ∈ ({()} : Finset Unit), ∀ N : ℕ, AEMeasurable (fun ω => Ad j ω N) P := by
    intro _ _ N
    exact (Finset.aemeasurable_fun_sum _ fun n _ => hcost n).const_mul step
  have hdom : ∀ᵐ ω ∂P, ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ N : ℕ,
      (world ω).accruedFrames (cost ω) (N : Time)
        ≤ (∑ j ∈ ({()} : Finset Unit), Ad j ω N) + B := by
    filter_upwards [streaming_ae_capture_lt_imp_lt hD hB] with ω hcap
    refine ⟨0, ENNReal.zero_ne_top, fun N => ?_⟩
    rw [Finset.sum_singleton, add_zero]
    unfold World.accruedFrames
    have hpt : ∀ n : ℕ, (if (world ω).source.capture n < (N : Time) then
        cost ω n * ENNReal.ofReal ((world ω).source.capture (n + 1)
          - (world ω).source.capture n) else 0)
        ≤ if n < K N then cost ω n * step else 0 := fun n => by
      by_cases hlt : (world ω).source.capture n < (N : Time)
      · rw [ite_eq_left hlt, ite_eq_left (hcap (N : Time) n hlt)]
        exact mul_le_mul_right
          (ENNReal.ofReal_le_ofReal (streaming_capture_step_le (hB ω) (hD.shaped ω) n)) _
      · rw [ite_eq_right hlt]; exact zero_le
    calc ∑' n, (if (world ω).source.capture n < (N : Time) then
          cost ω n * ENNReal.ofReal ((world ω).source.capture (n + 1)
            - (world ω).source.capture n) else 0)
        ≤ ∑' n, (if n < K N then cost ω n * step else 0) :=
          tsum_le_tsum hpt
      _ = ∑ n ∈ Finset.range (K N), cost ω n * step := by
          rw [tsum_eq_sum (s := Finset.range (K N))]
          · exact Finset.sum_congr rfl fun n hn => ite_eq_left (Finset.mem_range.mp hn)
          · intro n hn; exact ite_eq_right (by simpa [Finset.mem_range] using hn)
      _ = Ad () ω N := by
          dsimp only [Ad]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hK_le : ∀ N : ℕ, (K N : ℝ≥0∞)
      ≤ ENNReal.ofReal (m.rate * Real.exp m.clockTolerance) * (N : ℝ≥0∞)
        + ENNReal.ofReal (captureZeroBound m f * m.rate * Real.exp m.clockTolerance + 1) := by
    intro N
    have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have h1 := captureIndexCap_mul_step_le m f hN
    have hstep_pos : 0 < Real.exp m.clockTolerance / m.rate :=
      div_pos (Real.exp_pos _) m.rate_pos
    have hreal : (K N : ℝ) ≤ m.rate * Real.exp m.clockTolerance * (N : ℝ)
        + (captureZeroBound m f * m.rate * Real.exp m.clockTolerance + 1) := by
      have hmul := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hstep_pos.le)
      have hinv : (Real.exp m.clockTolerance / m.rate)⁻¹
          = m.rate * Real.exp (-m.clockTolerance) := by
        rw [inv_div, div_eq_mul_inv, Real.exp_neg]
      have hlhs : (K N : ℝ) * (Real.exp m.clockTolerance / m.rate)
          * (Real.exp m.clockTolerance / m.rate)⁻¹ = (K N : ℝ) :=
        mul_inv_cancel_right₀ hstep_pos.ne' _
      have hrhs : (Real.exp (2 * m.clockTolerance) * (N : ℝ)
          + (Real.exp (2 * m.clockTolerance) * captureZeroBound m f
            + Real.exp m.clockTolerance / m.rate))
          * (Real.exp m.clockTolerance / m.rate)⁻¹
          = m.rate * Real.exp m.clockTolerance * (N : ℝ)
            + (captureZeroBound m f * m.rate * Real.exp m.clockTolerance + 1) := by
        have hexp2 : Real.exp (2 * m.clockTolerance) * Real.exp (-m.clockTolerance)
            = Real.exp m.clockTolerance := by
          rw [← Real.exp_add]; congr 1; ring
        have hexp0 : Real.exp m.clockTolerance * Real.exp (-m.clockTolerance) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        rw [hinv]
        have hrne : m.rate ≠ 0 := m.rate_pos.ne'
        field_simp [hrne]
        linear_combination (N : ℝ) * m.rate * hexp2 + captureZeroBound m f * m.rate * hexp2 + hexp0
      linarith
    have hnn1 : 0 ≤ m.rate * Real.exp m.clockTolerance * (N : ℝ) := by
      exact mul_nonneg (mul_nonneg m.rate_pos.le (Real.exp_pos _).le) hN
    have hnn2 : 0 ≤ captureZeroBound m f * m.rate * Real.exp m.clockTolerance + 1 := by
      have := captureZeroBound_nonneg m f
      have := m.rate_pos.le
      have := (Real.exp_pos m.clockTolerance).le
      positivity
    rw [← ENNReal.ofReal_natCast (K N), ← ENNReal.ofReal_natCast N,
      ← ENNReal.ofReal_mul (mul_nonneg m.rate_pos.le (Real.exp_pos _).le),
      ← ENNReal.ofReal_add hnn1 hnn2]
    exact ENNReal.ofReal_le_ofReal hreal
  have hC0 : ENNReal.ofReal (m.rate * Real.exp m.clockTolerance) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact mul_pos m.rate_pos (Real.exp_pos _)
  have hpt_lim : ∀ ω, limsup (fun N : ℕ => Ad () ω N / (N : ℝ≥0∞)) atTop
      ≤ ENNReal.ofReal (Real.exp (2 * m.clockTolerance))
        * limsup (fun n : ℕ => (∑ j ∈ Finset.range n, cost ω j) / (n : ℝ≥0∞)) atTop := by
    intro ω
    have hS : Monotone (fun n : ℕ => ∑ j ∈ Finset.range n, cost ω j) :=
      fun _ _ h => Finset.sum_le_sum_of_subset (Finset.range_mono h)
    have heq_div : (fun N : ℕ => Ad () ω N / (N : ℝ≥0∞))
        = fun N => step * ((∑ j ∈ Finset.range (K N), cost ω j) / (N : ℝ≥0∞)) := by
      funext N; dsimp only [Ad]; simp only [div_eq_mul_inv, mul_assoc]
    rw [heq_div]
    have hstep_mul : step * ENNReal.ofReal (m.rate * Real.exp m.clockTolerance)
        = ENNReal.ofReal (Real.exp (2 * m.clockTolerance)) := by
      dsimp only [step]
      rw [← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le m.rate_pos.le)]
      congr 1
      have hexp2 : Real.exp m.clockTolerance * Real.exp m.clockTolerance
          = Real.exp (2 * m.clockTolerance) := by rw [← Real.exp_add, two_mul]
      field_simp [m.rate_pos.ne']; rw [sq]; exact hexp2
    calc limsup (fun N : ℕ => step * ((∑ j ∈ Finset.range (K N), cost ω j) / (N : ℝ≥0∞))) atTop
        ≤ step * limsup (fun N : ℕ => (∑ j ∈ Finset.range (K N), cost ω j) / (N : ℝ≥0∞)) atTop :=
          limsup_const_mul_le ENNReal.ofReal_ne_top
      _ ≤ step * (ENNReal.ofReal (m.rate * Real.exp m.clockTolerance)
            * limsup (fun n : ℕ => (∑ j ∈ Finset.range n, cost ω j) / (n : ℝ≥0∞)) atTop) :=
          mul_le_mul_right (limsup_comp_div_nat_le hS hC0 ENNReal.ofReal_ne_top
            ENNReal.ofReal_ne_top hK_le) step
      _ = ENNReal.ofReal (Real.exp (2 * m.clockTolerance))
            * limsup (fun n : ℕ => (∑ j ∈ Finset.range n, cost ω j) / (n : ℝ≥0∞)) atTop := by
          rw [← mul_assoc, hstep_mul]
  refine HasHybridRate.of_discrete ({()} : Finset Unit) Ad hAd_m hdom ?_
  rw [Finset.sum_singleton]
  calc ∫⁻ ω, limsup (fun N : ℕ => Ad () ω N / (N : ℝ≥0∞)) atTop ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * m.clockTolerance))
          * limsup (fun n : ℕ => (∑ j ∈ Finset.range n, cost ω j) / (n : ℝ≥0∞)) atTop ∂P :=
        lintegral_mono hpt_lim
    _ = ENNReal.ofReal (Real.exp (2 * m.clockTolerance))
          * ∫⁻ ω, limsup (fun n : ℕ => (∑ j ∈ Finset.range n, cost ω j) / (n : ℝ≥0∞)) atTop ∂P :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp (2 * m.clockTolerance)) * q :=
        mul_le_mul_right hrate _

/-- **Output-cost `HasHybridRate` from expected `limsup` sample average
(`hasHybridRate_outputs_of_limsup_avg`):**
lifts per-speaker `AEMeasurable` nonnegative sample costs whose expected `limsup`
index averages are at most `q r` to `HasHybridRate` on `accruedOutputs`. -/
theorem hasHybridRate_outputs_of_limsup_avg [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} {world : Ω → World H R}
    (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    {cost : Ω → Fin R → ℕ → ℝ≥0∞} (hcost : ∀ r k, AEMeasurable (fun ω => cost ω r k) P)
    {q : Fin R → ℝ≥0∞}
    (hrate : ∀ r : Fin R, ∫⁻ ω, limsup (fun N : ℕ =>
        (∑ k ∈ Finset.range N, cost ω r k) / (N : ℝ≥0∞)) atTop ∂P ≤ q r) :
    HasHybridRate m P D
      (fun ω N => (world ω).accruedOutputs (cost ω) (N : Time))
      ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal (m.rate * Real.exp m.clockTolerance) * q r) := by
  let K : Fin R → ℕ → ℕ := fun r N => outIndexCap m f r (N : Time)
  let Ad : Fin R → Ω → ℕ → ℝ≥0∞ := fun r ω N =>
    (R : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range (K r N), cost ω r k
  have hAd_m : ∀ r ∈ (Finset.univ : Finset (Fin R)), ∀ N : ℕ,
      AEMeasurable (fun ω => Ad r ω N) P := fun r _ N =>
    (Finset.aemeasurable_fun_sum _ fun k _ => hcost r k).const_mul _
  have hdom : ∀ᵐ ω ∂P, ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ N : ℕ,
      (world ω).accruedOutputs (cost ω) (N : Time)
        ≤ (∑ r ∈ (Finset.univ : Finset (Fin R)), Ad r ω N) + B := by
    filter_upwards [streaming_ae_out_lt_imp_lt hD hB] with ω hout
    refine ⟨0, ENNReal.zero_ne_top, fun N => ?_⟩
    rw [add_zero]
    unfold World.accruedOutputs
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => mul_le_mul_right ?_ _
    have hpt : ∀ k : ℕ, (if ((world ω).speaker r).out k < (N : Time) then cost ω r k else 0)
        ≤ if k < K r N then cost ω r k else 0 := fun k => by
      by_cases hlt : ((world ω).speaker r).out k < (N : Time)
      · rw [ite_eq_left hlt, ite_eq_left (hout r (N : Time) k hlt)]
      · rw [ite_eq_right hlt]; exact zero_le
    calc ∑' k, (if ((world ω).speaker r).out k < (N : Time) then cost ω r k else 0)
        ≤ ∑' k, (if k < K r N then cost ω r k else 0) := tsum_le_tsum hpt
      _ = ∑ k ∈ Finset.range (K r N), cost ω r k := by
          rw [tsum_eq_sum (s := Finset.range (K r N))]
          · exact Finset.sum_congr rfl fun k hk => ite_eq_left (Finset.mem_range.mp hk)
          · intro k hk; exact ite_eq_right (by simpa [Finset.mem_range] using hk)
  have hC0 : ENNReal.ofReal (m.rate * Real.exp m.clockTolerance) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact mul_pos m.rate_pos (Real.exp_pos _)
  refine HasHybridRate.of_discrete (Finset.univ : Finset (Fin R)) Ad hAd_m hdom ?_
  rcases Nat.eq_zero_or_pos R with rfl | hRpos
  · simp
  have hRinv_nt : (R : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by exact_mod_cast hRpos.ne')
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  have hK_le : ∀ N : ℕ, (K r N : ℝ≥0∞)
      ≤ ENNReal.ofReal (m.rate * Real.exp m.clockTolerance) * (N : ℝ≥0∞)
        + ENNReal.ofReal (outZeroBound m f r * m.rate * Real.exp m.clockTolerance + 1) := by
    intro N
    have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hreal := outIndexCap_le m f r hN
    have hnn1 : 0 ≤ m.rate * Real.exp m.clockTolerance * (N : ℝ) :=
      mul_nonneg (mul_nonneg m.rate_pos.le (Real.exp_pos _).le) hN
    have hnn2 : 0 ≤ outZeroBound m f r * m.rate * Real.exp m.clockTolerance + 1 := by
      have := outZeroBound_nonneg m f r
      have := m.rate_pos.le
      have := (Real.exp_pos m.clockTolerance).le
      positivity
    rw [← ENNReal.ofReal_natCast (K r N), ← ENNReal.ofReal_natCast N,
      ← ENNReal.ofReal_mul (mul_nonneg m.rate_pos.le (Real.exp_pos _).le),
      ← ENNReal.ofReal_add hnn1 hnn2]
    exact ENNReal.ofReal_le_ofReal hreal
  have hpt_lim : ∀ ω, limsup (fun N : ℕ => Ad r ω N / (N : ℝ≥0∞)) atTop
      ≤ (R : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (m.rate * Real.exp m.clockTolerance)
        * limsup (fun n : ℕ => (∑ k ∈ Finset.range n, cost ω r k) / (n : ℝ≥0∞)) atTop) := by
    intro ω
    have hS : Monotone (fun n : ℕ => ∑ k ∈ Finset.range n, cost ω r k) :=
      fun _ _ h => Finset.sum_le_sum_of_subset (Finset.range_mono h)
    have heq_div : (fun N : ℕ => Ad r ω N / (N : ℝ≥0∞))
        = fun N => (R : ℝ≥0∞)⁻¹ * ((∑ k ∈ Finset.range (K r N), cost ω r k) / (N : ℝ≥0∞)) := by
      funext N; dsimp only [Ad]; simp only [div_eq_mul_inv, mul_assoc]
    rw [heq_div]
    exact (limsup_const_mul_le hRinv_nt).trans
      (mul_le_mul_right (limsup_comp_div_nat_le hS hC0 ENNReal.ofReal_ne_top
        ENNReal.ofReal_ne_top hK_le) _)
  calc ∫⁻ ω, limsup (fun N : ℕ => Ad r ω N / (N : ℝ≥0∞)) atTop ∂P
      ≤ ∫⁻ ω, ((R : ℝ≥0∞)⁻¹ * ENNReal.ofReal (m.rate * Real.exp m.clockTolerance))
          * limsup (fun n : ℕ => (∑ k ∈ Finset.range n, cost ω r k) / (n : ℝ≥0∞)) atTop ∂P :=
        lintegral_mono fun ω => by rw [mul_assoc]; exact hpt_lim ω
    _ = ((R : ℝ≥0∞)⁻¹ * ENNReal.ofReal (m.rate * Real.exp m.clockTolerance))
          * ∫⁻ ω, limsup (fun n : ℕ => (∑ k ∈ Finset.range n, cost ω r k) / (n : ℝ≥0∞)) atTop ∂P :=
        lintegral_const_mul' _ _ (ENNReal.mul_ne_top hRinv_nt ENNReal.ofReal_ne_top)
    _ ≤ (R : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (m.rate * Real.exp m.clockTolerance) * q r) := by
        rw [mul_assoc]; exact mul_le_mul_right (mul_le_mul_right (hrate r) _) _

/-- Uniform-across-speakers specialization of `hasHybridRate_outputs_of_limsup_avg`. -/
theorem hasHybridRate_outputs_of_limsup_avg_uniform [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} {world : Ω → World H R}
    (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    {cost : Ω → Fin R → ℕ → ℝ≥0∞} (hcost : ∀ r k, AEMeasurable (fun ω => cost ω r k) P)
    {q : ℝ≥0∞}
    (hrate : ∀ r : Fin R, ∫⁻ ω, limsup (fun N : ℕ =>
        (∑ k ∈ Finset.range N, cost ω r k) / (N : ℝ≥0∞)) atTop ∂P ≤ q) :
    HasHybridRate m P D
      (fun ω N => (world ω).accruedOutputs (cost ω) (N : Time))
      (ENNReal.ofReal (m.rate * Real.exp m.clockTolerance) * q) := by
  refine (hasHybridRate_outputs_of_limsup_avg hD hB hcost hrate).mono ?_
  rcases Nat.eq_zero_or_pos R with rfl | hRpos
  · simp
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc,
      ENNReal.inv_mul_cancel (by exact_mod_cast hRpos.ne') (ENNReal.natCast_ne_top R),
      one_mul]

/-- **`L`-spaced nonpositive-covariance strong law with ZERO `(L + 1)`-factor loss
(`ae_limsup_avg_le_of_spaced_cov_nonpos`):**
splits `ℕ` into `d = L + 1` residue classes, applies `ae_limsup_avg_le_of_cov_nonpos`
to each residue class, and recombines via `limsup_comp_div_nat_le` with slope `d⁻¹`. -/
theorem ae_limsup_avg_le_of_spaced_cov_nonpos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ : ℝ} (L : ℕ)
    (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (hXm : ∀ b, AEMeasurable (X b) P)
    (h01 : ∀ b ω, X b ω ∈ Set.Icc (0 : ℝ) 1)
    (hcov : ∀ a b, a + L < b → ∫ ω, (X a ω - μ) * (X b ω - μ) ∂P ≤ 0) :
    ∀ᵐ ω ∂P, limsup (fun N : ℕ =>
        (∑ n ∈ Finset.range N, ENNReal.ofReal (X n ω)) / (N : ℝ≥0∞)) atTop
      ≤ ENNReal.ofReal μ := by
  set d : ℕ := L + 1
  have hd_pos : 0 < d := Nat.succ_pos L
  have hd_ne : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast hd_pos.ne'
  have hd_nt : (d : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top d
  have hres : ∀ j : Fin d, ∀ᵐ ω ∂P,
      limsup (fun M : ℕ =>
        (∑ k ∈ Finset.range M, ENNReal.ofReal (X (k * d + j.1) ω)) / (M : ℝ≥0∞)) atTop
        ≤ ENNReal.ofReal μ := fun j => by
    have hcov_j : ∀ a b, a < b →
        ∫ ω, (X (a * d + j.1) ω - μ) * (X (b * d + j.1) ω - μ) ∂P ≤ 0 := fun a b hab => by
      refine hcov (a * d + j.1) (b * d + j.1) ?_
      have h1 : a + 1 ≤ b := Nat.add_one_le_iff.mpr hab
      have h2 : (a + 1) * d ≤ b * d := Nat.mul_le_mul_right d h1
      rw [Nat.add_mul, one_mul] at h2
      omega
    have hae := ae_limsup_avg_le_of_cov_nonpos hμ (fun k => hXm (k * d + j.1))
      (fun k ω => h01 (k * d + j.1) ω) hcov_j
    filter_upwards [hae] with ω hω
    have heq : (fun M : ℕ =>
        (∑ k ∈ Finset.range M, ENNReal.ofReal (X (k * d + j.1) ω)) / (M : ℝ≥0∞))
        = fun M => ENNReal.ofReal ((∑ k ∈ Finset.range M, X (k * d + j.1) ω) / (M : ℝ)) := by
      funext M
      rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => (h01 (k * d + j.1) ω).1]
      rcases Nat.eq_zero_or_pos M with rfl | hM
      · simp
      · rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hM), ENNReal.ofReal_natCast]
    rwa [heq]
  filter_upwards [ae_all_iff.mpr hres] with ω hω
  let K : ℕ → ℕ := fun N => N / d + 1
  have hK_le : ∀ N : ℕ, (K N : ℝ≥0∞) ≤ (d : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞) + 1 := fun N => by
    have hdiv : (N / d) * d ≤ N := Nat.div_mul_le_self N d
    have hdiv_e : ((N / d : ℕ) : ℝ≥0∞) * (d : ℝ≥0∞) ≤ (N : ℝ≥0∞) := by exact_mod_cast hdiv
    have hq : ((N / d : ℕ) : ℝ≥0∞) ≤ (d : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞) := by
      calc ((N / d : ℕ) : ℝ≥0∞)
          = (d : ℝ≥0∞)⁻¹ * (((N / d : ℕ) : ℝ≥0∞) * (d : ℝ≥0∞)) := by
            rw [mul_comm ((N / d : ℕ) : ℝ≥0∞), ← mul_assoc, ENNReal.inv_mul_cancel hd_ne hd_nt,
              one_mul]
        _ ≤ (d : ℝ≥0∞)⁻¹ * (N : ℝ≥0∞) := mul_le_mul_right hdiv_e _
    change ((N / d + 1 : ℕ) : ℝ≥0∞) ≤ _
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add hq le_rfl
  have hpart : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, ENNReal.ofReal (X n ω)) / (N : ℝ≥0∞)
        ≤ ∑ j : Fin d, (∑ k ∈ Finset.range (K N),
            ENNReal.ofReal (X (k * d + j.1) ω)) / (N : ℝ≥0∞) := fun N => by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    refine mul_le_mul_left ?_ _
    have hinj : ∀ n ∈ Finset.range N,
        (⟨n % d, Nat.mod_lt n hd_pos⟩, n / d)
          ∈ (Finset.univ : Finset (Fin d)) ×ˢ Finset.range (K N) := fun n hn => by
      refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr ?_⟩
      have hlt : n < N := Finset.mem_range.mp hn
      have hdiv : n / d ≤ N / d := Nat.div_le_div_right hlt.le
      dsimp only [K]; omega
    have hsum_eq : ∑ j : Fin d, ∑ k ∈ Finset.range (K N), ENNReal.ofReal (X (k * d + j.1) ω)
        = ∑ p ∈ (Finset.univ : Finset (Fin d)) ×ˢ Finset.range (K N),
            ENNReal.ofReal (X (p.2 * d + p.1.1) ω) :=
      (Finset.sum_product _ _ fun p : Fin d × ℕ => ENNReal.ofReal (X (p.2 * d + p.1.1) ω)).symm
    rw [hsum_eq]
    have hle_img : ∑ n ∈ Finset.range N, ENNReal.ofReal (X n ω)
        = ∑ p ∈ (Finset.range N).image (fun n => ((⟨n % d, Nat.mod_lt n hd_pos⟩ : Fin d), n / d)),
            ENNReal.ofReal (X (p.2 * d + p.1.1) ω) := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun n _ => ?_
        have hdm := Nat.div_add_mod n d
        rw [Nat.mul_comm] at hdm; rw [hdm]
      · intro a _ b _ heq
        have h1 : a % d = b % d := congrArg (fun p : Fin d × ℕ => p.1.1) heq
        have h2 : a / d = b / d := congrArg Prod.snd heq
        have ha := Nat.div_add_mod a d
        have hb := Nat.div_add_mod b d
        rw [h1, h2] at ha
        exact ha.symm.trans hb
    rw [hle_img]
    exact Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hinj)
  have hsub_j : ∀ j : Fin d,
      limsup (fun N : ℕ =>
        (∑ k ∈ Finset.range (K N), ENNReal.ofReal (X (k * d + j.1) ω)) / (N : ℝ≥0∞)) atTop
        ≤ (d : ℝ≥0∞)⁻¹ * ENNReal.ofReal μ := fun j => by
    have hS : Monotone (fun M : ℕ => ∑ k ∈ Finset.range M, ENNReal.ofReal (X (k * d + j.1) ω)) :=
      fun _ _ h => Finset.sum_le_sum_of_subset (Finset.range_mono h)
    exact (limsup_comp_div_nat_le hS (ENNReal.inv_ne_zero.mpr hd_nt)
      (ENNReal.inv_ne_top.mpr hd_ne) ENNReal.one_ne_top hK_le).trans
      (mul_le_mul_right (hω j) _)
  calc limsup (fun N : ℕ => (∑ n ∈ Finset.range N, ENNReal.ofReal (X n ω)) / (N : ℝ≥0∞)) atTop
      ≤ limsup (fun N : ℕ => ∑ j : Fin d,
          (∑ k ∈ Finset.range (K N), ENNReal.ofReal (X (k * d + j.1) ω)) / (N : ℝ≥0∞)) atTop :=
        limsup_le_limsup (Eventually.of_forall hpart)
    _ ≤ ∑ j : Fin d, limsup (fun N : ℕ =>
          (∑ k ∈ Finset.range (K N), ENNReal.ofReal (X (k * d + j.1) ω)) / (N : ℝ≥0∞)) atTop :=
        limsup_finset_sum_le Finset.univ _
    _ ≤ ∑ _j : Fin d, (d : ℝ≥0∞)⁻¹ * ENNReal.ofReal μ :=
        Finset.sum_le_sum fun j _ => hsub_j j
    _ = ENNReal.ofReal μ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← mul_assoc, ENNReal.mul_inv_cancel hd_ne hd_nt, one_mul]

/-- Expected `limsup` average bound for `L`-spaced nonpositively correlated `[0, 1]` sequences
with ZERO `(L + 1)`-factor loss. -/
theorem lintegral_limsup_avg_le_of_spaced_cov_nonpos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ : ℝ} (L : ℕ)
    (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (hXm : ∀ b, AEMeasurable (X b) P)
    (h01 : ∀ b ω, X b ω ∈ Set.Icc (0 : ℝ) 1)
    (hcov : ∀ a b, a + L < b → ∫ ω, (X a ω - μ) * (X b ω - μ) ∂P ≤ 0) :
    ∫⁻ ω, limsup (fun N : ℕ =>
        (∑ n ∈ Finset.range N, ENNReal.ofReal (X n ω)) / (N : ℝ≥0∞)) atTop ∂P
      ≤ ENNReal.ofReal μ :=
  (lintegral_mono_ae (ae_limsup_avg_le_of_spaced_cov_nonpos L hμ hXm h01 hcov)).trans
    (by simp [lintegral_const])

/-- **`L`-spaced pairwise-independent `[0, 1]` strong law with potentially unequal means
`E[X n] ≤ μ` and ZERO `(L + 1)`-factor loss (`ae_limsup_avg_le_of_spaced_indep`):**
reduces to `ae_limsup_avg_le_of_spaced_cov_nonpos` via the affine mean-equalizing shift
`Z n ω := (X n ω + (μ - E[X n])) / 2 ∈ [0, 1]`. -/
theorem ae_limsup_avg_le_of_spaced_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ : ℝ} (L : ℕ)
    (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (hXm : ∀ b, AEMeasurable (X b) P)
    (h01 : ∀ b ω, X b ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ b, ∫ ω, X b ω ∂P ≤ μ)
    (hind : ∀ a b, a + L < b → IndepFun (X a) (X b) P) :
    ∀ᵐ ω ∂P, limsup (fun N : ℕ =>
        (∑ n ∈ Finset.range N, ENNReal.ofReal (X n ω)) / (N : ℝ≥0∞)) atTop
      ≤ ENNReal.ofReal μ := by
  have hint : ∀ b, Integrable (X b) P := fun b =>
    (integrable_const (1 : ℝ)).mono' (hXm b).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (h01 b ω).1]; exact (h01 b ω).2)
  have hmean_nn : ∀ b, 0 ≤ ∫ ω, X b ω ∂P := fun b =>
    integral_nonneg fun ω => (h01 b ω).1
  let Z : ℕ → Ω → ℝ := fun b ω => (X b ω + (μ - ∫ ω', X b ω' ∂P)) / 2
  have hZm : ∀ b, AEMeasurable (Z b) P := fun b =>
    ((hXm b).add aemeasurable_const).div_const 2
  have hZ01 : ∀ b ω, Z b ω ∈ Set.Icc (0 : ℝ) 1 := fun b ω => by
    have h1 := h01 b ω; have h2 := hmean b; have h3 := hmean_nn b
    dsimp only [Z]; constructor <;> linarith [h1.1, h1.2, hμ.1, hμ.2]
  have hZint : ∀ b, Integrable (fun ω => Z b ω - μ / 2) P := fun b =>
    ((hint b).add (integrable_const _)).div_const 2 |>.sub (integrable_const _)
  have hZmean : ∀ b, ∫ ω, (Z b ω - μ / 2) ∂P = 0 := fun b => by
    have heq : (fun ω => Z b ω - μ / 2) = fun ω => (X b ω - ∫ ω', X b ω' ∂P) / 2 := by
      funext ω; dsimp only [Z]; ring
    rw [heq, integral_div, integral_sub (hint b) (integrable_const _),
      integral_const, probReal_univ, one_smul, sub_self, zero_div]
  have hZcov : ∀ a b, a + L < b → ∫ ω, (Z a ω - μ / 2) * (Z b ω - μ / 2) ∂P ≤ 0 := fun a b hab => by
    have hindZ : IndepFun (fun ω => Z a ω - μ / 2) (fun ω => Z b ω - μ / 2) P :=
      (hind a b hab).comp
        (((measurable_id.add measurable_const).div_const 2).sub measurable_const)
        (((measurable_id.add measurable_const).div_const 2).sub measurable_const)
    have hmul := hindZ.integral_mul_eq_mul_integral (hZint a).aestronglyMeasurable
      (hZint b).aestronglyMeasurable
    change ∫ ω, ((fun ω => Z a ω - μ / 2) * fun ω => Z b ω - μ / 2) ω ∂P ≤ 0
    rw [hmul, hZmean a, hZmean b, mul_zero]
  have haeZ := ae_limsup_avg_le_of_spaced_cov_nonpos L
    ⟨by linarith [hμ.1], by linarith [hμ.2]⟩ hZm hZ01 hZcov
  filter_upwards [haeZ] with ω hω
  have hpt : ∀ N : ℕ, (∑ n ∈ Finset.range N, ENNReal.ofReal (X n ω)) / (N : ℝ≥0∞)
      ≤ 2 * ((∑ n ∈ Finset.range N, ENNReal.ofReal (Z n ω)) / (N : ℝ≥0∞)) := fun N => by
    simp only [div_eq_mul_inv, ← mul_assoc]
    refine mul_le_mul_left ?_ _
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    have hXZ : X n ω ≤ 2 * Z n ω := by
      dsimp only [Z]; linarith [hmean n]
    calc ENNReal.ofReal (X n ω)
        ≤ ENNReal.ofReal (2 * Z n ω) := ENNReal.ofReal_le_ofReal hXZ
      _ = 2 * ENNReal.ofReal (Z n ω) := by
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  calc limsup (fun N : ℕ => (∑ n ∈ Finset.range N, ENNReal.ofReal (X n ω)) / (N : ℝ≥0∞)) atTop
      ≤ limsup (fun N : ℕ => 2 * ((∑ n ∈ Finset.range N, ENNReal.ofReal (Z n ω)) / (N : ℝ≥0∞)))
          atTop := limsup_le_limsup (Eventually.of_forall hpt)
    _ ≤ 2 * limsup (fun N : ℕ =>
          (∑ n ∈ Finset.range N, ENNReal.ofReal (Z n ω)) / (N : ℝ≥0∞)) atTop :=
        limsup_const_mul_le (by simp)
    _ ≤ 2 * ENNReal.ofReal (μ / 2) := mul_le_mul_right hω 2
    _ = ENNReal.ofReal μ := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]; ring_nf

/-- Expected `limsup` average bound for `L`-spaced pairwise-independent `[0, 1]` sequences. -/
theorem lintegral_limsup_avg_le_of_spaced_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ : ℝ} (L : ℕ)
    (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (hXm : ∀ b, AEMeasurable (X b) P)
    (h01 : ∀ b ω, X b ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ b, ∫ ω, X b ω ∂P ≤ μ)
    (hind : ∀ a b, a + L < b → IndepFun (X a) (X b) P) :
    ∫⁻ ω, limsup (fun N : ℕ =>
        (∑ n ∈ Finset.range N, ENNReal.ofReal (X n ω)) / (N : ℝ≥0∞)) atTop ∂P
      ≤ ENNReal.ofReal μ :=
  (lintegral_mono_ae (ae_limsup_avg_le_of_spaced_indep L hμ hXm h01 hmean hind)).trans
    (by simp [lintegral_const])

/-- Frame-cost `HasHybridRate` combinator from an `L`-spaced nonpositively correlated `[0, 1]`
sequence (zero `(L + 1)`-factor loss). -/
theorem hasHybridRate_frames_of_spaced_cov_nonpos [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} {world : Ω → World H R}
    (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    {X : ℕ → Ω → ℝ} {μ : ℝ} (L : ℕ)
    (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (hXm : ∀ n, AEMeasurable (X n) P)
    (h01 : ∀ n ω, X n ω ∈ Set.Icc (0 : ℝ) 1)
    (hcov : ∀ a b, a + L < b → ∫ ω, (X a ω - μ) * (X b ω - μ) ∂P ≤ 0) :
    HasHybridRate m P D
      (fun ω N => (world ω).accruedFrames (fun n => ENNReal.ofReal (X n ω)) (N : Time))
      (ENNReal.ofReal (Real.exp (2 * m.clockTolerance)) * ENNReal.ofReal μ) := by
  have _ := hD.prob
  exact hasHybridRate_frames_of_limsup_avg hD hB
    (fun n => ENNReal.measurable_ofReal.comp_aemeasurable (hXm n))
    (lintegral_limsup_avg_le_of_spaced_cov_nonpos L hμ hXm h01 hcov)

/-- Output-cost `HasHybridRate` combinator from `L`-spaced nonpositively correlated `[0, 1]`
per-speaker sequences (zero `(L + 1)`-factor loss). -/
theorem hasHybridRate_outputs_of_spaced_cov_nonpos [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} {world : Ω → World H R}
    (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    {X : Fin R → ℕ → Ω → ℝ} {μ : Fin R → ℝ} (L : ℕ)
    (hμ : ∀ r, μ r ∈ Set.Icc (0 : ℝ) 1) (hXm : ∀ r k, AEMeasurable (X r k) P)
    (h01 : ∀ r k ω, X r k ω ∈ Set.Icc (0 : ℝ) 1)
    (hcov : ∀ r a b, a + L < b → ∫ ω, (X r a ω - μ r) * (X r b ω - μ r) ∂P ≤ 0) :
    HasHybridRate m P D
      (fun ω N => (world ω).accruedOutputs (fun r k => ENNReal.ofReal (X r k ω)) (N : Time))
      ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        ENNReal.ofReal (m.rate * Real.exp m.clockTolerance) * ENNReal.ofReal (μ r)) := by
  have _ := hD.prob
  exact hasHybridRate_outputs_of_limsup_avg hD hB
    (fun r k => ENNReal.measurable_ofReal.comp_aemeasurable (hXm r k))
    (fun r => lintegral_limsup_avg_le_of_spaced_cov_nonpos L (hμ r) (hXm r) (h01 r) (hcov r))

/-- Frame-cost `HasHybridRate` combinator from an `L`-spaced pairwise-independent `[0, 1]`
sequence with `E[X n] ≤ μ` (zero `(L + 1)`-factor loss). -/
theorem hasHybridRate_frames_of_spaced_indep [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} {world : Ω → World H R}
    (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    {X : ℕ → Ω → ℝ} {μ : ℝ} (L : ℕ)
    (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (hXm : ∀ n, AEMeasurable (X n) P)
    (h01 : ∀ n ω, X n ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ n, ∫ ω, X n ω ∂P ≤ μ)
    (hind : ∀ a b, a + L < b → IndepFun (X a) (X b) P) :
    HasHybridRate m P D
      (fun ω N => (world ω).accruedFrames (fun n => ENNReal.ofReal (X n ω)) (N : Time))
      (ENNReal.ofReal (Real.exp (2 * m.clockTolerance)) * ENNReal.ofReal μ) := by
  have _ := hD.prob
  exact hasHybridRate_frames_of_limsup_avg hD hB
    (fun n => ENNReal.measurable_ofReal.comp_aemeasurable (hXm n))
    (lintegral_limsup_avg_le_of_spaced_indep L hμ hXm h01 hmean hind)

/-- Output-cost `HasHybridRate` combinator from `L`-spaced pairwise-independent `[0, 1]`
per-speaker sequences with `E[X r k] ≤ μ r` (zero `(L + 1)`-factor loss). -/
theorem hasHybridRate_outputs_of_spaced_indep [DecidableEq H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} {world : Ω → World H R}
    (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    {X : Fin R → ℕ → Ω → ℝ} {μ : Fin R → ℝ} (L : ℕ)
    (hμ : ∀ r, μ r ∈ Set.Icc (0 : ℝ) 1) (hXm : ∀ r k, AEMeasurable (X r k) P)
    (h01 : ∀ r k ω, X r k ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ r k, ∫ ω, X r k ω ∂P ≤ μ r)
    (hind : ∀ r a b, a + L < b → IndepFun (X r a) (X r b) P) :
    HasHybridRate m P D
      (fun ω N => (world ω).accruedOutputs (fun r k => ENNReal.ofReal (X r k ω)) (N : Time))
      ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        ENNReal.ofReal (m.rate * Real.exp m.clockTolerance) * ENNReal.ofReal (μ r)) := by
  have _ := hD.prob
  exact hasHybridRate_outputs_of_limsup_avg hD hB
    (fun r k => ENNReal.measurable_ofReal.comp_aemeasurable (hXm r k))
    (fun r => lintegral_limsup_avg_le_of_spaced_indep L (hμ r) (hXm r) (h01 r) (hmean r) (hind r))

/-- Frame-cost `HasHybridRate` combinator from a `shiftNat`-covariant i.i.d. sequence
(via `lintegral_limsup_shiftNat_le`). -/
theorem hasHybridRate_frames_of_shiftNat [DecidableEq H]
    {α Ω : Type} [MeasurableSpace α] [MeasurableSpace Ω]
    {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} {world : Ω → World H R}
    (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    {μ_α : Measure α} [IsProbabilityMeasure μ_α]
    {Z : Ω → ℕ → α} (hZ : HasLaw Z (Measure.infinitePi fun _ : ℕ => μ_α) P)
    {g : (ℕ → α) → ℝ≥0∞} (hg : Measurable g) :
    HasHybridRate m P D
      (fun ω N => (world ω).accruedFrames (fun n => g (shiftNat^[n] (Z ω))) (N : Time))
      (ENNReal.ofReal (Real.exp (2 * m.clockTolerance)) * ∫⁻ ω, g (Z ω) ∂P) :=
  hasHybridRate_frames_of_limsup_avg hD hB
    (fun n => (hg.comp (measurable_shiftNat.iterate n)).comp_aemeasurable hZ.aemeasurable)
    (lintegral_limsup_shiftNat_le hZ hg)

/-- Output-cost `HasHybridRate` combinator from per-speaker `shiftNat`-covariant i.i.d.
sequences (via `lintegral_limsup_shiftNat_le`). -/
theorem hasHybridRate_outputs_of_shiftNat [DecidableEq H]
    {α Ω : Type} [MeasurableSpace α] [MeasurableSpace Ω]
    {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} {world : Ω → World H R}
    (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    {μ_α : Fin R → Measure α} [∀ r, IsProbabilityMeasure (μ_α r)]
    {Z : Fin R → Ω → ℕ → α}
    (hZ : ∀ r, HasLaw (Z r) (Measure.infinitePi fun _ : ℕ => μ_α r) P)
    {g : Fin R → (ℕ → α) → ℝ≥0∞} (hg : ∀ r, Measurable (g r)) :
    HasHybridRate m P D
      (fun ω N => (world ω).accruedOutputs (fun r k => g r (shiftNat^[k] (Z r ω))) (N : Time))
      ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        ENNReal.ofReal (m.rate * Real.exp m.clockTolerance) * ∫⁻ ω, g r (Z r ω) ∂P) :=
  hasHybridRate_outputs_of_limsup_avg hD hB
    (fun r k => ((hg r).comp (measurable_shiftNat.iterate k)).comp_aemeasurable (hZ r).aemeasurable)
    (fun r => lintegral_limsup_shiftNat_le (hZ r) (hg r))

end ErgodicHasHybridRate

/-! ## Section 5 — Generic Step-Bounded Missed-Sample & Discontinuity Bounds -/

section GenericMissedDiscontinuity

variable {H : Type} {R : ℕ}

/-- **Consecutive step continuity and zero missed/discontinuity counts:**
whenever `0 ≤ u < 1`, consecutive non-muted output samples `plays k = some x` and
`plays (k + 1) = some y` satisfying `|y - x - 1| ≤ u` are continuous (`PlaysContinuously`),
incur `missedAt plays (k + 1) = 0`, and incur `discontinuityAt plays k = 0`. -/
theorem missedAt_eq_zero_of_step_le {plays : ℕ → Option ℝ} {u : ℝ} (hu1 : u < 1)
    {k : ℕ} {x y : ℝ} (hx : plays k = some x) (hy : plays (k + 1) = some y)
    (hstep : |y - x - 1| ≤ u) :
    PlaysContinuously plays k ∧ missedAt plays (k + 1) = 0 ∧ discontinuityAt plays k = 0 := by
  classical
  have habs := abs_le.mp hstep
  have hcont : PlaysContinuously plays k := ⟨x, y, hx, hy, by linarith, by linarith⟩
  have hdisc : discontinuityAt plays k = 0 := by
    unfold discontinuityAt; rw [ite_eq_right fun h => h.2 hcont]
  have hmiss : missedAt plays (k + 1) = 0 := by
    unfold missedAt; rw [hy]; dsimp only
    have hex : ∃ j < k + 1, (plays j).isSome := ⟨k, Nat.lt_succ_self k, by simp [hx]⟩
    rw [ite_eq_left hex]
    have hfg : Nat.findGreatest (fun j => (plays j).isSome) (k + 1 - 1) = k := by
      rw [Nat.add_sub_cancel]
      exact le_antisymm (Nat.findGreatest_le k)
        (Nat.le_findGreatest (P := fun j => (plays j).isSome) le_rfl (by simp [hx]))
    rw [hfg, hx]; dsimp only
    rw [Nat.add_sub_cancel, Nat.sub_self, Nat.cast_zero, sub_zero]
    have h1 : ⌊y - x - 1⌋ ≤ 0 := by
      have : ⌊y - x - 1⌋ < 1 := Int.floor_lt.mpr (by push_cast; linarith)
      omega
    have h2 : ⌊1 - (y - x)⌋ ≤ 0 := by
      have : ⌊1 - (y - x)⌋ < 1 := Int.floor_lt.mpr (by push_cast; linarith)
      omega
    omega
  exact ⟨hcont, hmiss, hdisc⟩

/-- **Exact characterization of discontinuities under `u < 1` step-bounded playback:**
every discontinuity occurs if and only if sample `k` plays the source and sample `k + 1`
is muted (`plays (k + 1) = none`). -/
theorem discontinuityAt_eq_one_iff_of_step_le {plays : ℕ → Option ℝ} {u : ℝ} (hu1 : u < 1)
    (hstep : ∀ k x y, plays k = some x → plays (k + 1) = some y → |y - x - 1| ≤ u) (k : ℕ) :
    (discontinuityAt plays k = 1 ↔ (plays k).isSome ∧ plays (k + 1) = none)
      ∧ discontinuityAt plays k ≤ if plays (k + 1) = none then 1 else 0 := by
  classical
  cases hx : plays k with
  | none =>
      have h0 : discontinuityAt plays k = 0 := by
        unfold discontinuityAt; simp [hx]
      rw [h0]
      exact ⟨by simp, Nat.zero_le _⟩
  | some x =>
      cases hy : plays (k + 1) with
      | none =>
          have hnc : ¬ PlaysContinuously plays k := by
            rintro ⟨_, _, _, hy', _, _⟩; rw [hy] at hy'; cases hy'
          have h1 : discontinuityAt plays k = 1 := by
            unfold discontinuityAt; rw [ite_eq_left ⟨by simp [hx], hnc⟩]
          rw [h1]
          exact ⟨by simp, le_rfl⟩
      | some y =>
          have h0 := (missedAt_eq_zero_of_step_le hu1 hx hy (hstep k x y hx hy)).2.2
          rw [h0]
          exact ⟨by simp, Nat.zero_le _⟩


/-- **Per-sample deterministic bound on `missedAt` in terms of mute and resume events:**
for any monotone playback `plays` with consecutive step bound `u < 1`, if every resume
from previous played sample `(kPrev, x)` to `(k, y)` across a mute gap satisfies
`y - x ≤ (k - kPrev : ℝ) + resumeBound k`, then `missedAt plays k` is bounded by `1` on
muted samples plus `⌊resumeBound k⌋₊ + 1` on resume samples (`k ≥ 1`, `plays (k - 1) = none`). -/
theorem missedAt_le_of_muted_and_resume {plays : ℕ → Option ℝ} {u : ℝ} (hu1 : u < 1)
    (hstep : ∀ k x y, plays k = some x → plays (k + 1) = some y → |y - x - 1| ≤ u)
    (hmono : ∀ j k x y, j ≤ k → plays j = some x → plays k = some y → x ≤ y)
    {resumeBound : ℕ → ℝ}
    (hres : ∀ k kPrev x y, kPrev + 1 < k → plays kPrev = some x → plays k = some y →
      plays (k - 1) = none → y - x ≤ ((k - kPrev : ℕ) : ℝ) + resumeBound k) (k : ℕ) :
    missedAt plays k
      ≤ (if plays k = none then 1 else 0)
        + (if 1 ≤ k ∧ (plays k).isSome ∧ plays (k - 1) = none then
            Nat.floor (resumeBound k) + 1 else 0) := by
  classical
  cases hk : plays k with
  | none =>
      unfold missedAt; rw [hk]; simp
  | some y =>
      by_cases hex : ∃ j < k, (plays j).isSome
      · have hk1 : 1 ≤ k := by obtain ⟨j, hj, _⟩ := hex; omega
        set kPrev := Nat.findGreatest (fun j => (plays j).isSome) (k - 1)
        have hkPrev_le : kPrev ≤ k - 1 := Nat.findGreatest_le (k - 1)
        have hkPrev_some : (plays kPrev).isSome := by
          obtain ⟨j, hj, hjs⟩ := hex
          exact Nat.findGreatest_spec (P := fun j => (plays j).isSome) (by omega) hjs
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hkPrev_some
        cases hprev : plays (k - 1) with
        | some x' =>
            have hk_eq : k = (k - 1) + 1 := by omega
            have h0 := (missedAt_eq_zero_of_step_le hu1 hprev (hk_eq ▸ hk)
              (hstep (k - 1) x' y hprev (hk_eq ▸ hk))).2.1
            rw [← hk_eq] at h0
            rw [h0]; exact Nat.zero_le _
        | none =>
            have hkPrev_lt : kPrev + 1 < k := by
              have hne : kPrev ≠ k - 1 := fun heq => by
                rw [heq, hprev] at hx; cases hx
              omega
            have hmiss_eq : missedAt plays k
                = (⌊y - x - 1⌋ - ((k - 1 - kPrev : ℕ) : ℤ)).toNat + ⌊1 - (y - x)⌋.toNat := by
              unfold missedAt; rw [hk]; dsimp only
              rw [ite_eq_left hex]
              change (match plays kPrev with
                | some x₀ => (⌊y - x₀ - 1⌋ - ((k - 1 - kPrev : ℕ) : ℤ)).toNat
                    + ⌊1 - (y - x₀)⌋.toNat
                | none => 0) = _
              rw [hx]
            have hxy : x ≤ y := hmono kPrev k x y (by omega) hx hk
            have hback : ⌊1 - (y - x)⌋.toNat ≤ 1 := by
              have hle : ⌊1 - (y - x)⌋ ≤ 1 := Int.floor_le_iff.mpr (by push_cast; linarith)
              omega
            have hjump := hres k kPrev x y hkPrev_lt hx hk hprev
            have hfwd : (⌊y - x - 1⌋ - ((k - 1 - kPrev : ℕ) : ℤ)).toNat
                ≤ Nat.floor (resumeBound k) := by
              have hfl : ⌊y - x - 1⌋
                  ≤ ((k - 1 - kPrev : ℕ) : ℤ) + (Nat.floor (resumeBound k) : ℤ) := by
                refine Int.floor_le_iff.mpr ?_
                have hlt1 : resumeBound k < (Nat.floor (resumeBound k) : ℝ) + 1 :=
                  Nat.lt_floor_add_one (resumeBound k)
                have hcast : ((k - kPrev : ℕ) : ℝ) = ((k - 1 - kPrev : ℕ) : ℝ) + 1 := by
                  have : k - kPrev = (k - 1 - kPrev) + 1 := by omega
                  rw [this]; push_cast; ring
                push_cast; linarith
              omega
            rw [hmiss_eq, ite_eq_right (by simp), zero_add,
              ite_eq_left ⟨hk1, by simp, rfl⟩]
            omega
      · have h0 : missedAt plays k = 0 := by
          unfold missedAt; rw [hk]; dsimp only; rw [ite_eq_right hex]
        rw [h0]; exact Nat.zero_le _

/-- **Prefix-sum bound on `missedAt` for constant resume slack `Δ_res`:**
every resume sample `k ∈ [1, N)` is immediately preceded by a muted sample `k - 1 ∈ [0, N)`,
giving `∑ k < N, missedAt plays k ≤ (⌊Δ_res⌋₊ + 2) * ∑ k < N, (if plays k = none then 1 else 0)`. -/
theorem sum_missedAt_le_of_muted_and_resume {plays : ℕ → Option ℝ} {u Δ_res : ℝ}
    (hu1 : u < 1)
    (hstep : ∀ k x y, plays k = some x → plays (k + 1) = some y → |y - x - 1| ≤ u)
    (hmono : ∀ j k x y, j ≤ k → plays j = some x → plays k = some y → x ≤ y)
    (hres : ∀ k kPrev x y, kPrev + 1 < k → plays kPrev = some x → plays k = some y →
      plays (k - 1) = none → y - x ≤ ((k - kPrev : ℕ) : ℝ) + Δ_res) (N : ℕ) :
    ∑ k ∈ Finset.range N, missedAt plays k
      ≤ (Nat.floor Δ_res + 2) * ∑ k ∈ Finset.range N, (if plays k = none then 1 else 0) := by
  classical
  have hpt : ∀ k ∈ Finset.range N, missedAt plays k
      ≤ (if plays k = none then 1 else 0)
        + (if 1 ≤ k ∧ (plays k).isSome ∧ plays (k - 1) = none then
            Nat.floor Δ_res + 1 else 0) := fun k _ =>
    missedAt_le_of_muted_and_resume hu1 hstep hmono hres k
  have hsum1 : ∑ k ∈ Finset.range N,
      (if 1 ≤ k ∧ (plays k).isSome ∧ plays (k - 1) = none then Nat.floor Δ_res + 1 else 0)
      ≤ (Nat.floor Δ_res + 1) * ∑ k ∈ Finset.range N, (if plays k = none then 1 else 0) := by
    set S := (Finset.range N).filter fun k => 1 ≤ k ∧ (plays k).isSome ∧ plays (k - 1) = none
    set M := (Finset.range N).filter fun k => plays k = none
    have hS_sum : ∑ k ∈ Finset.range N,
        (if 1 ≤ k ∧ (plays k).isSome ∧ plays (k - 1) = none then Nat.floor Δ_res + 1 else 0)
        = (Nat.floor Δ_res + 1) * S.card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    have hM_sum : ∑ k ∈ Finset.range N, (if plays k = none then 1 else 0) = M.card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hS_sum, hM_sum]
    refine Nat.mul_le_mul_left _ ?_
    refine Finset.card_le_card_of_injOn (fun k => k - 1) ?_ ?_
    · intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkN, hk1, _, hprev⟩
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      dsimp only
      exact ⟨by have := Finset.mem_range.mp hkN; omega, hprev⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1 := (Finset.mem_filter.mp hk₁).2.1
      have h2 := (Finset.mem_filter.mp hk₂).2.1
      dsimp only at heq; omega
  calc ∑ k ∈ Finset.range N, missedAt plays k
      ≤ ∑ k ∈ Finset.range N, ((if plays k = none then 1 else 0)
          + (if 1 ≤ k ∧ (plays k).isSome ∧ plays (k - 1) = none then
              Nat.floor Δ_res + 1 else 0)) := Finset.sum_le_sum hpt
    _ = (∑ k ∈ Finset.range N, (if plays k = none then 1 else 0))
          + (∑ k ∈ Finset.range N,
              (if 1 ≤ k ∧ (plays k).isSome ∧ plays (k - 1) = none then
                Nat.floor Δ_res + 1 else 0)) := Finset.sum_add_distrib
    _ ≤ (∑ k ∈ Finset.range N, (if plays k = none then 1 else 0))
          + (Nat.floor Δ_res + 1) * ∑ k ∈ Finset.range N, (if plays k = none then 1 else 0) :=
        Nat.add_le_add_left hsum1 _
    _ = (Nat.floor Δ_res + 2) * ∑ k ∈ Finset.range N, (if plays k = none then 1 else 0) := by
        ring


end GenericMissedDiscontinuity

end Unisono.Solutions.Adaptive
