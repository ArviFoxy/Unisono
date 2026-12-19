/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunArqClosure
public import Unisono.Solutions.Adaptive.RunDeliveryBound

/-!
# Unconditional ARQ + `Q_past` Lindley Drain Bound on `adaptiveCodedSolutionOfTold`

Completes Link 1 (unconditional delivery upper bounds across Wi-Fi, hybrid, and clustered-storm
deployments where 1-shot FEC alone is insufficient) directly on `adaptiveCodedSolutionOfTold`:

* **Section 1 — Discrete active-tick telescoping, padded compound-Poisson MGF, and martingale
  maximal Chernoff bound:**
  - `activeTicks_le_potential_add_jumps`: exact potential-function telescoping
    (`Φ k = b k + Δ · 1_{b k > 0}`) bounding active-tick duration
    `Δ · #{k < M : ActiveIn x (t₀ + k Δ) Δ}` by initial potential plus i.i.d. padded increments
    `Δx_k + 2 Δ · 1_{Δx_k > 0}`.
  - `pauseLaw_padded_lintegral_exp_le`: exact exponential moment
    `∫⁻ exp(θ (x + pad · 1_{x > 0})) d(pauseLaw c μ) ≤ exp(c · (exp(θ · pad) M - 1))`.
  - `measure_exists_partialSum_gt_le`: 1-prefactor maximal Chernoff bound
    `P {ω | ∃ m ≥ 1, x < ∑_{k < m} (Y k ω - drift)} ≤ ofReal (exp (-t x))` for independent `Y`. -/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-! ## Section 1 — Discrete Active-Tick Telescoping & Martingale Maximal Chernoff -/

section DrainEngines

/-- **Active-tick indicator on `[u, u + Δ]`:** `Δ` if `backlogM x u > 0` or `x (u + Δ) > x u`,
else `0`. -/
def activeTickDur (x : ℝ → ℝ) (Δ u : ℝ) : ℝ :=
  if 0 < backlogM x u ∨ 0 < x (u + Δ) - x u then Δ else 0

/-- **Padded increment on `[u, u + Δ]`:** `Δx + 2 Δ · 1_{Δx > 0}`. -/
def paddedInc (x : ℝ → ℝ) (Δ u : ℝ) : ℝ :=
  (x (u + Δ) - x u) + if 0 < x (u + Δ) - x u then 2 * Δ else 0

/-- **Discrete active-tick telescoping bound (`activeTicks_le_potential_add_jumps`):**
for any monotone right-continuous path `x` and `Δ > 0`, the total active-tick duration over `M`
ticks `t₀ + k * Δ` is bounded by the initial backlog potential `backlogM x t₀ + Δ · 1_{>0}` plus
the sum of padded increments `paddedInc x Δ (t₀ + k * Δ)`. -/
theorem activeTicks_le_potential_add_jumps {x : ℝ → ℝ} (hmono : Monotone x)
    (hright : ∀ t, ContinuousWithinAt x (Set.Ici t) t) (t₀ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (M : ℕ) :
    ∑ k ∈ Finset.range M, activeTickDur x Δ (t₀ + (k : ℝ) * Δ)
      ≤ (backlogM x t₀ + if 0 < backlogM x t₀ then Δ else 0)
        + ∑ k ∈ Finset.range M, paddedInc x Δ (t₀ + (k : ℝ) * Δ) := by
  let t : ℕ → ℝ := fun k => t₀ + (k : ℝ) * Δ
  let Φ : ℕ → ℝ := fun k => backlogM x (t k) + if 0 < backlogM x (t k) then Δ else 0
  have hΦ_nn : ∀ k, 0 ≤ Φ k := fun k => by
    dsimp only [Φ]
    have hb := backlogM_nonneg hright (t k)
    split_ifs <;> linarith
  have hstep : ∀ k, activeTickDur x Δ (t k) + Φ (k + 1) ≤ Φ k + paddedInc x Δ (t k) := by
    intro k
    have ht1 : t k + Δ = t (k + 1) := by dsimp only [t]; push_cast; ring
    have hbk := backlogM_nonneg hright (t k)
    have hbk1 := backlogM_nonneg hright (t (k + 1))
    have hdx_nn : 0 ≤ x (t k + Δ) - x (t k) := sub_nonneg.2 (hmono (by linarith))
    have hrec := backlogM_add_le hmono hright (t k) hΔ.le
    rw [ht1] at hrec
    dsimp only [activeTickDur, paddedInc, Φ]
    by_cases hdx : 0 < x (t k + Δ) - x (t k)
    · have hact : (if 0 < backlogM x (t k) ∨ 0 < x (t k + Δ) - x (t k) then Δ else 0) = Δ :=
        ite_eq_left (Or.inr hdx)
      have hinc : (if 0 < x (t k + Δ) - x (t k) then 2 * Δ else 0) = 2 * Δ := ite_eq_left hdx
      have hmax : max 0 (backlogM x (t k) - Δ) ≤ backlogM x (t k) := max_le hbk (by linarith)
      have h1 : (if 0 < backlogM x (t (k + 1)) then Δ else 0) ≤ Δ := by split_ifs <;> linarith
      have h2 : (0 : ℝ) ≤ if 0 < backlogM x (t k) then Δ else 0 := by split_ifs <;> linarith
      rw [hact, hinc, ht1]
      linarith
    · have hdx0 : x (t k + Δ) - x (t k) = 0 := le_antisymm (not_lt.1 hdx) hdx_nn
      have hdx0' : x (t (k + 1)) - x (t k) = 0 := by rw [← ht1]; exact hdx0
      rw [hdx0'] at hrec
      rw [hdx0]
      simp only [lt_irrefl, or_false, ↓reduceIte, add_zero, zero_add] at hrec ⊢
      by_cases hb0 : 0 < backlogM x (t k)
      · rw [ite_eq_left hb0]
        by_cases hbig : Δ < backlogM x (t k)
        · have h1 : backlogM x (t (k + 1)) ≤ backlogM x (t k) - Δ := by
            rwa [max_eq_right (by linarith)] at hrec
          have h2 : (if 0 < backlogM x (t (k + 1)) then Δ else 0) ≤ Δ := by split_ifs <;> linarith
          linarith
        · have h1 : backlogM x (t (k + 1)) = 0 :=
            le_antisymm (hrec.trans (max_le le_rfl (by linarith))) hbk1
          rw [h1, ite_eq_right (lt_irrefl 0)]; linarith
      · have hbk0 : backlogM x (t k) = 0 := le_antisymm (not_lt.1 hb0) hbk
        have h1 : backlogM x (t (k + 1)) = 0 :=
          le_antisymm (hrec.trans (by rw [hbk0]; exact max_le le_rfl (by linarith))) hbk1
        rw [hbk0, h1, ite_eq_right (lt_irrefl 0)]; linarith
  have hsum : ∑ k ∈ Finset.range M, (activeTickDur x Δ (t k) + Φ (k + 1))
      ≤ ∑ k ∈ Finset.range M, (Φ k + paddedInc x Δ (t k)) :=
    Finset.sum_le_sum fun k _ => hstep k
  have hl : ∑ k ∈ Finset.range M, (activeTickDur x Δ (t k) + Φ (k + 1))
      = (∑ k ∈ Finset.range M, activeTickDur x Δ (t k)) + ∑ k ∈ Finset.range M, Φ (k + 1) :=
    Finset.sum_add_distrib
  have hr : ∑ k ∈ Finset.range M, (Φ k + paddedInc x Δ (t k))
      = (∑ k ∈ Finset.range M, Φ k) + ∑ k ∈ Finset.range M, paddedInc x Δ (t k) :=
    Finset.sum_add_distrib
  have htel : ∑ k ∈ Finset.range M, Φ (k + 1) - ∑ k ∈ Finset.range M, Φ k = Φ M - Φ 0 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_range_sub Φ M]
  have hΦ0 : Φ 0 = backlogM x t₀ + if 0 < backlogM x t₀ then Δ else 0 := by simp [Φ, t]
  linarith [hΦ_nn M]

/-- Elementary real exponential inequality: for `c ≥ 0`, `a ≥ 1`, `M ≥ 1`,
`exp (-c) + a * (exp (c * (M - 1)) - exp (-c)) ≤ exp (c * (a * M - 1))`. -/
private theorem exp_padded_bound {c a M : ℝ} (hc : 0 ≤ c) (ha : 1 ≤ a) (hM : 1 ≤ M) :
    Real.exp (-c) + a * (Real.exp (c * (M - 1)) - Real.exp (-c))
      ≤ Real.exp (c * (a * M - 1)) := by
  let g : ℝ → ℝ := fun u =>
    Real.exp (u * (a * M - 1)) - (Real.exp (-u) + a * (Real.exp (u * (M - 1)) - Real.exp (-u)))
  have hdiff : ∀ u, HasDerivAt g
      ((a * M - 1) * Real.exp (u * (a * M - 1))
        - (-Real.exp (-u) + a * ((M - 1) * Real.exp (u * (M - 1)) + Real.exp (-u)))) u := by
    intro u
    have h1 : HasDerivAt (fun t => Real.exp (t * (a * M - 1)))
        ((a * M - 1) * Real.exp (u * (a * M - 1))) u := by
      simpa [mul_comm] using ((hasDerivAt_id u).mul_const (a * M - 1)).exp
    have h2 : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-u)) u := by
      simpa using (hasDerivAt_id u).neg.exp
    have h3 : HasDerivAt (fun t => Real.exp (t * (M - 1)))
        ((M - 1) * Real.exp (u * (M - 1))) u := by
      simpa [mul_comm] using ((hasDerivAt_id u).mul_const (M - 1)).exp
    convert h1.sub (h2.add ((h3.sub h2).const_mul a)) using 1
    ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun u _ => (hdiff u).continuousAt.continuousWithinAt
    · exact fun u _ => (hdiff u).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu0 : 0 ≤ u := (Set.mem_Ioi.1 (by simpa [interior_Ici] using hu)).le
      rw [(hdiff u).deriv]
      have ha1 : 0 ≤ a - 1 := by linarith
      have hM1 : 0 ≤ M - 1 := by linarith
      have haM1 : 0 ≤ a * M - 1 := by nlinarith
      have he1 : Real.exp (-u) ≤ Real.exp (u * (a * M - 1)) :=
        Real.exp_le_exp.2 (by nlinarith)
      have he2 : Real.exp (u * (M - 1)) ≤ Real.exp (u * (a * M - 1)) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by nlinarith) hu0)
      have hpos : 0 ≤ a * (M - 1) := mul_nonneg (by linarith) hM1
      nlinarith
  have hg0 : g 0 = 0 := by dsimp only [g]; simp
  have hge : 0 ≤ g c := hg0 ▸ hmono (Set.mem_Ici.2 le_rfl) hc hc
  dsimp only [g] at hge
  linarith

/-- **Padded compound-Poisson MGF (`pauseLaw_padded_lintegral_exp_le`):**
for `x ~ pauseLaw count μ` with `SubExpLaw μ θ M` and `0 ≤ pad`,
`∫⁻ x, ofReal (exp (θ * (x + if 0 < x then pad else 0))) ∂(pauseLaw count μ)
  ≤ ofReal (exp (count * (exp (θ * pad) * M - 1)))`. -/
theorem pauseLaw_padded_lintegral_exp_le (count : ℝ≥0) {μ : Measure ℝ} {θ M pad : ℝ}
    (hμ : SubExpLaw μ θ M) (hpad : 0 ≤ pad) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (θ * (x + if 0 < x then pad else 0)))
        ∂(GenerativeWorld.pauseLaw count μ)
      ≤ ENNReal.ofReal (Real.exp ((count : ℝ) * (Real.exp (θ * pad) * M - 1))) := by
  have _ := hμ.prob
  have hθ : 0 < θ := hμ.θ_pos
  have ha : 1 ≤ Real.exp (θ * pad) := Real.one_le_exp (mul_nonneg hθ.le hpad)
  have hm_pad : Measurable fun x : ℝ =>
      ENNReal.ofReal (Real.exp (θ * (x + if 0 < x then pad else 0))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_id.add
        (Measurable.ite measurableSet_Ioi measurable_const measurable_const))))
  have hm_exp : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (θ * x)) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_id))
  have hsum0 : GenerativeWorld.sumLaw μ 0 = Measure.dirac 0 := by
    simp [GenerativeWorld.sumLaw]
  rw [GenerativeWorld.pauseLaw, lintegral_sum_measure, tsum_eq_zero_add' CompleteLattice.summable]
  have h0 : ∫⁻ x, ENNReal.ofReal (Real.exp (θ * (x + if 0 < x then pad else 0)))
      ∂(poissonMeasure count {0} • GenerativeWorld.sumLaw μ 0)
      = ENNReal.ofReal (Real.exp (-(count : ℝ))) := by
    rw [lintegral_smul_measure, hsum0, lintegral_dirac' _ hm_pad]
    simp [poissonMeasure_singleton_eq]
  have hpos : ∑' n : ℕ, ∫⁻ x, ENNReal.ofReal (Real.exp (θ * (x + if 0 < x then pad else 0)))
      ∂(poissonMeasure count {n + 1} • GenerativeWorld.sumLaw μ (n + 1))
      ≤ ENNReal.ofReal (Real.exp (θ * pad))
          * (∫⁻ x, ENNReal.ofReal (Real.exp (θ * x)) ∂(GenerativeWorld.pauseLaw count μ)
              - ENNReal.ofReal (Real.exp (-(count : ℝ)))) := by
    have hsplit_tot : ∫⁻ x, ENNReal.ofReal (Real.exp (θ * x)) ∂(GenerativeWorld.pauseLaw count μ)
        = ENNReal.ofReal (Real.exp (-(count : ℝ)))
          + ∑' n : ℕ, poissonMeasure count {n + 1}
              * ∫⁻ x, ENNReal.ofReal (Real.exp (θ * x)) ∂(GenerativeWorld.sumLaw μ (n + 1)) := by
      rw [GenerativeWorld.pauseLaw, lintegral_sum_measure,
        tsum_eq_zero_add' CompleteLattice.summable]
      simp only [lintegral_smul_measure, smul_eq_mul, hsum0, lintegral_dirac' _ hm_exp,
        poissonMeasure_singleton_eq, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        mul_one, mul_zero, Real.exp_zero, ENNReal.ofReal_one]
    rw [hsplit_tot, ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun n => ?_
    rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc, mul_comm (ENNReal.ofReal (Real.exp _)),
      mul_assoc, ← lintegral_const_mul _ hm_exp]
    refine mul_le_mul_right (lintegral_mono fun x => ?_) _
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    split_ifs <;> nlinarith
  rw [h0]
  have htot := pauseLaw_lintegral_exp_le count hμ
  have hsub_le : ∫⁻ x, ENNReal.ofReal (Real.exp (θ * x)) ∂(GenerativeWorld.pauseLaw count μ)
        - ENNReal.ofReal (Real.exp (-(count : ℝ)))
      ≤ ENNReal.ofReal (Real.exp ((count : ℝ) * (M - 1)) - Real.exp (-(count : ℝ))) := by
    rw [ENNReal.ofReal_sub _ (Real.exp_pos _).le]
    exact tsub_le_tsub_right htot _
  have hstep1 : ENNReal.ofReal (Real.exp (-(count : ℝ)))
        + ∑' n : ℕ, ∫⁻ x, ENNReal.ofReal (Real.exp (θ * (x + if 0 < x then pad else 0)))
            ∂(poissonMeasure count {n + 1} • GenerativeWorld.sumLaw μ (n + 1))
      ≤ ENNReal.ofReal (Real.exp (-(count : ℝ)))
        + ENNReal.ofReal (Real.exp (θ * pad))
            * ENNReal.ofReal (Real.exp ((count : ℝ) * (M - 1)) - Real.exp (-(count : ℝ))) :=
    add_le_add le_rfl (hpos.trans (mul_le_mul_right hsub_le _))
  refine hstep1.trans ?_
  have hnn : 0 ≤ Real.exp ((count : ℝ) * (M - 1)) - Real.exp (-(count : ℝ)) := by
    have : -(count : ℝ) ≤ (count : ℝ) * (M - 1) := by nlinarith [count.coe_nonneg, hμ.one_le_M]
    linarith [Real.exp_le_exp.2 this]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_add (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le hnn)]
  exact ENNReal.ofReal_le_ofReal (exp_padded_bound count.coe_nonneg ha hμ.one_le_M)

/-- **Martingale maximal Chernoff bound (`measure_exists_partialSum_gt_le`):**
for independent measurable random variables `Y : ℕ → Ω → ℝ` satisfying
`∫⁻ ω, ofReal (exp (t * Y k ω)) ∂P ≤ ofReal (exp (t * drift))` (`t > 0`),
`P {ω | ∃ m ≥ 1, x < ∑ k ∈ Finset.range m, (Y k ω - drift)} ≤ ofReal (exp (-t * x))`
for EVERY `x : ℝ`, with exact prefactor `1`. -/
theorem measure_exists_partialSum_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hind : iIndepFun Y P)
    (hmY : ∀ k, Measurable (Y k)) {t drift : ℝ} (ht : 0 < t)
    (hmgf : ∀ k, ∫⁻ ω, ENNReal.ofReal (Real.exp (t * Y k ω)) ∂P
        ≤ ENNReal.ofReal (Real.exp (t * drift))) (x : ℝ) :
    P {ω | ∃ m ≥ 1, x < ∑ k ∈ Finset.range m, (Y k ω - drift)}
      ≤ ENNReal.ofReal (Real.exp (-t * x)) := by
  by_cases hx : x ≤ 0
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by nlinarith))
  push Not at hx
  let S : ℕ → Ω → ℝ := fun m ω => ∑ k ∈ Finset.range m, (Y k ω - drift)
  let E : ℕ → Set Ω := fun N => {ω | ∃ m, 1 ≤ m ∧ m ≤ N ∧ x < S m ω}
  have hE_union : {ω | ∃ m ≥ 1, x < S m ω} = ⋃ N : ℕ, E N := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E]
    exact ⟨fun ⟨m, hm, hgt⟩ => ⟨m, m, hm, le_rfl, hgt⟩, fun ⟨_, m, hm, _, hgt⟩ => ⟨m, hm, hgt⟩⟩
  have hE_mono : Monotone E := fun N₁ N₂ hN ω ⟨m, hm1, hm2, hgt⟩ =>
    ⟨m, hm1, hm2.trans hN, hgt⟩
  rw [hE_union, hE_mono.measure_iUnion]
  refine iSup_le fun N => ?_
  let c : ℕ → ℝ≥0∞ := fun k => ∫⁻ ω, ENNReal.ofReal (Real.exp (t * Y k ω)) ∂P
  have hc_le : ∀ k, c k ≤ ENNReal.ofReal (Real.exp (t * drift)) := hmgf
  have hc_ne_top : ∀ k, c k ≠ ⊤ := fun k => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hc_le k)
  have hc_ne_zero : ∀ k, c k ≠ 0 := by
    intro k h0
    have hae := (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_const.mul (hmY k))))).1 h0
    obtain ⟨ω, hω⟩ := hae.exists
    have hpos : 0 < ENNReal.ofReal (Real.exp (t * Y k ω)) :=
      ENNReal.ofReal_pos.2 (Real.exp_pos _)
    exact hpos.ne' hω
  let W : ℕ → Ω → ℝ≥0∞ := fun k ω => ENNReal.ofReal (Real.exp (t * Y k ω)) / c k
  have hmW : ∀ k, Measurable (W k) := fun k =>
    (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul (hmY k)))).div_const (c k)
  have hW_int : ∀ k, ∫⁻ ω, W k ω ∂P = 1 := fun k => by
    dsimp only [W]
    simp_rw [div_eq_mul_inv]
    have hm1 : Measurable fun ω => ENNReal.ofReal (Real.exp (t * Y k ω)) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul (hmY k)))
    rw [lintegral_mul_const _ hm1, ← div_eq_mul_inv, ENNReal.div_self (hc_ne_zero k) (hc_ne_top k)]
  have hindW : iIndepFun W P :=
    hind.comp (fun k y => ENNReal.ofReal (Real.exp (t * y)) / c k)
      (fun k => (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_id))).div_const (c k))
  let A : ℕ → Set Ω := fun m => {ω | x < S m ω ∧ ∀ j ∈ Finset.Ico 1 m, S j ω ≤ x}
  have hmS : ∀ m, Measurable (S m) := fun m =>
    Finset.measurable_sum _ fun k _ => (hmY k).sub measurable_const
  have hmA : ∀ m, MeasurableSet (A m) := fun m => by
    have heq : A m = {ω | x < S m ω} ∩ ⋂ j ∈ Finset.Ico 1 m, {ω | S j ω ≤ x} := by
      ext ω; simp [A]
    rw [heq]
    exact (measurableSet_lt measurable_const (hmS m)).inter
      (Finset.measurableSet_biInter _ fun j _ => measurableSet_le (hmS j) measurable_const)
  have hA_disj : Set.PairwiseDisjoint (Finset.Icc 1 N : Set ℕ) A := by
    intro m₁ hm₁ m₂ hm₂ hne
    rw [Finset.mem_coe, Finset.mem_Icc] at hm₁ hm₂
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact not_lt.2 (h2.2 m₁ (Finset.mem_Ico.2 ⟨hm₁.1, hlt⟩)) h1.1
    · exact not_lt.2 (h1.2 m₂ (Finset.mem_Ico.2 ⟨hm₂.1, hgt⟩)) h2.1
  have hE_eq : E N = ⋃ m ∈ Finset.Icc 1 N, A m := by
    ext ω; simp only [E, A, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨m, hm1, hmN, hgt⟩
      have hex : ∃ k, 1 ≤ k ∧ x < S k ω := ⟨m, hm1, hgt⟩
      let m₀ := Nat.find hex
      have hm₀ := Nat.find_spec hex
      refine ⟨m₀, ⟨hm₀.1, (Nat.find_min' hex ⟨hm1, hgt⟩).trans hmN⟩, hm₀.2, fun j hj => ?_⟩
      rw [Finset.mem_Ico] at hj
      exact not_lt.1 fun hlt => Nat.find_min hex hj.2 ⟨hj.1, hlt⟩
    · rintro ⟨m, ⟨hm1, hmN⟩, hgt, _⟩
      exact ⟨m, hm1, hmN, hgt⟩
  have hprod_one : ∀ s : Finset ℕ, ∫⁻ ω, (∏ k ∈ s, W k ω) ∂P = 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      have hdisj : Disjoint ({a} : Finset ℕ) s := Finset.disjoint_singleton_left.2 ha
      have h1 := hindW.indepFun_finset {a} s hdisj hmW
      have hind_as : IndepFun (W a) (fun ω => ∏ k ∈ s, W k ω) P := by
        have hcomp := h1.comp
          (measurable_pi_apply (⟨a, Finset.mem_singleton_self a⟩ : ({a} : Finset ℕ)))
          (Finset.measurable_prod (Finset.univ : Finset s) fun k _ => measurable_pi_apply k)
        have hψ : ((fun g : s → ℝ≥0∞ => ∏ k : s, g k) ∘ fun ω (k : s) => W k.1 ω)
            = fun ω => ∏ k ∈ s, W k ω := by
          funext ω; exact Finset.prod_attach s (fun k => W k ω)
        rwa [hψ] at hcomp
      have hm_s : Measurable fun ω => ∏ k ∈ s, W k ω := Finset.measurable_prod _ fun k _ => hmW k
      have heq := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'
        (hmW a).aemeasurable hm_s.aemeasurable hind_as
      change ∫⁻ ω, (W a * fun ω => ∏ k ∈ s, W k ω) ω ∂P = 1
      rw [heq, hW_int a, ih, one_mul]
  have hterm : ∀ m ∈ Finset.Icc 1 N,
      ENNReal.ofReal (Real.exp (t * x)) * P (A m)
        ≤ ∫⁻ ω in A m, (∏ k ∈ Finset.range N, W k ω) ∂P := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hsplit_prod : ∀ ω, ∏ k ∈ Finset.range N, W k ω
        = (∏ k ∈ Finset.range m, W k ω) * (∏ k ∈ Finset.Ico m N, W k ω) := by
      intro ω
      rw [← Finset.prod_union (Finset.disjoint_left.2 fun k hk1 hk2 => by
        rw [Finset.mem_range] at hk1; rw [Finset.mem_Ico] at hk2; omega)]
      congr 1; ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    simp_rw [hsplit_prod]
    let f1 : Ω → ℝ≥0∞ := (A m).indicator fun ω => ∏ k ∈ Finset.range m, W k ω
    let f2 : Ω → ℝ≥0∞ := fun ω => ∏ k ∈ Finset.Ico m N, W k ω
    have hset_eq : ∫⁻ ω in A m, (∏ k ∈ Finset.range m, W k ω) * f2 ω ∂P
        = ∫⁻ ω, f1 ω * f2 ω ∂P := by
      rw [← lintegral_indicator (hmA m)]
      congr 1; funext ω; by_cases hω : ω ∈ A m <;> simp [f1, hω]
    rw [hset_eq]
    have hind_12 : IndepFun f1 f2 P := by
      have hdisj : Disjoint (Finset.range m) (Finset.Ico m N) :=
        Finset.disjoint_left.2 fun k hk1 hk2 => by
          rw [Finset.mem_range] at hk1; rw [Finset.mem_Ico] at hk2; omega
      have h1 := hind.indepFun_finset (Finset.range m) (Finset.Ico m N) hdisj hmY
      let sAt : ℕ → (Finset.range m → ℝ) → ℝ := fun j v =>
        ∑ k ∈ (Finset.range j).attach,
          (if hk : k.1 < m then v ⟨k.1, Finset.mem_range.2 hk⟩ else 0) - (j : ℝ) * drift
      let g1 : (Finset.range m → ℝ) → ℝ≥0∞ := fun v =>
        if x < sAt m v ∧ ∀ j ∈ Finset.Ico 1 m, sAt j v ≤ x then
          ∏ k : Finset.range m, ENNReal.ofReal (Real.exp (t * v k)) / c k.1
        else 0
      let g2 : (Finset.Ico m N → ℝ) → ℝ≥0∞ := fun v =>
        ∏ k : Finset.Ico m N, ENNReal.ofReal (Real.exp (t * v k)) / c k.1
      have hmg1 : Measurable g1 := by
        have hms : ∀ j, Measurable (sAt j) := by
          intro j
          refine (Finset.measurable_sum _ fun k _ => ?_).sub measurable_const
          by_cases hk : k.1 < m
          · simp only [hk, ↓reduceDIte]; exact measurable_pi_apply _
          · simp only [hk, ↓reduceDIte]; exact measurable_const
        have hset : MeasurableSet
            {v : Finset.range m → ℝ | x < sAt m v ∧ ∀ j ∈ Finset.Ico 1 m, sAt j v ≤ x} := by
          have heq : {v | x < sAt m v ∧ ∀ j ∈ Finset.Ico 1 m, sAt j v ≤ x}
              = {v | x < sAt m v} ∩ ⋂ j ∈ Finset.Ico 1 m, {v | sAt j v ≤ x} := by
            ext v; simp
          rw [heq]
          exact (measurableSet_lt measurable_const (hms m)).inter
            (Finset.measurableSet_biInter _ fun j _ => measurableSet_le (hms j) measurable_const)
        exact Measurable.ite hset
          (Finset.measurable_prod _ fun k _ =>
            (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
              (measurable_const.mul (measurable_pi_apply k)))).div_const _)
          measurable_const
      have hmg2 : Measurable g2 :=
        Finset.measurable_prod _ fun k _ =>
          (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
            (measurable_const.mul (measurable_pi_apply k)))).div_const _
      have hcomp := h1.comp hmg1 hmg2
      have hf1_eq : (g1 ∘ fun ω (k : Finset.range m) => Y k.1 ω) = f1 := by
        funext ω
        have hsAt_eq : ∀ j ≤ m, sAt j (fun k => Y k.1 ω) = S j ω := by
          intro j hj
          have hsum_eq : ∑ k ∈ (Finset.range j).attach,
              (if hk : k.1 < m then Y k.1 ω else 0) = ∑ k ∈ Finset.range j, Y k ω := by
            rw [← Finset.sum_attach (Finset.range j) (fun k => Y k ω)]
            refine Finset.sum_congr rfl fun k _ => ?_
            have hk : k.1 < m := (Finset.mem_range.1 k.2).trans_le hj
            simp [hk]
          dsimp only [sAt, S]
          rw [hsum_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hiff : (x < sAt m (fun k => Y k.1 ω)
            ∧ ∀ j ∈ Finset.Ico 1 m, sAt j (fun k => Y k.1 ω) ≤ x) ↔ ω ∈ A m := by
          simp only [A, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨by rwa [← hsAt_eq m le_rfl], fun j hj => ?_⟩
            rw [← hsAt_eq j (Finset.mem_Ico.1 hj).2.le]; exact h2 j hj
          · rintro ⟨h1, h2⟩
            refine ⟨by rwa [hsAt_eq m le_rfl], fun j hj => ?_⟩
            rw [hsAt_eq j (Finset.mem_Ico.1 hj).2.le]; exact h2 j hj
        dsimp only [Function.comp_apply, g1, f1, Set.indicator]
        by_cases hω : ω ∈ A m
        · rw [ite_eq_left (hiff.2 hω), ite_eq_left hω]
          exact Finset.prod_attach (Finset.range m) (fun k => W k ω)
        · rw [ite_eq_right (mt hiff.1 hω), ite_eq_right hω]
      have hf2_eq : (g2 ∘ fun ω (k : Finset.Ico m N) => Y k.1 ω) = f2 := by
        funext ω; exact Finset.prod_attach (Finset.Ico m N) (fun k => W k ω)
      rwa [hf1_eq, hf2_eq] at hcomp
    have hmf1 : Measurable f1 := (Finset.measurable_prod _ fun k _ => hmW k).indicator (hmA m)
    have hmf2 : Measurable f2 := Finset.measurable_prod _ fun k _ => hmW k
    have hmul_eq : ∫⁻ ω, f1 ω * f2 ω ∂P = (∫⁻ ω, f1 ω ∂P) * ∫⁻ ω, f2 ω ∂P :=
      lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun' hmf1.aemeasurable hmf2.aemeasurable
        hind_12
    rw [hmul_eq, hprod_one (Finset.Ico m N), mul_one]
    have hlow : ∀ ω ∈ A m, ENNReal.ofReal (Real.exp (t * x)) ≤ ∏ k ∈ Finset.range m, W k ω := by
      intro ω hω
      have hterm_ge : ∀ k ∈ Finset.range m,
          ENNReal.ofReal (Real.exp (t * (Y k ω - drift))) ≤ W k ω := by
        intro k _
        dsimp only [W]
        refine le_trans ?_ (ENNReal.div_le_div_left (hc_le k) _)
        rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by ring_nf; exact le_rfl))
      calc ENNReal.ofReal (Real.exp (t * x))
          ≤ ENNReal.ofReal (Real.exp (t * S m ω)) :=
            ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hω.1.le ht.le))
        _ = ENNReal.ofReal (Real.exp (∑ k ∈ Finset.range m, t * (Y k ω - drift))) := by
            dsimp only [S]; rw [Finset.mul_sum]
        _ = ENNReal.ofReal (∏ k ∈ Finset.range m, Real.exp (t * (Y k ω - drift))) := by
            rw [Real.exp_sum]
        _ = ∏ k ∈ Finset.range m, ENNReal.ofReal (Real.exp (t * (Y k ω - drift))) :=
            ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le
        _ ≤ ∏ k ∈ Finset.range m, W k ω := Finset.prod_le_prod hterm_ge
    calc ENNReal.ofReal (Real.exp (t * x)) * P (A m)
        = ∫⁻ _ in A m, ENNReal.ofReal (Real.exp (t * x)) ∂P := by rw [setLIntegral_const]
      _ ≤ ∫⁻ ω in A m, ∏ k ∈ Finset.range m, W k ω ∂P := setLIntegral_mono' (hmA m) hlow
      _ = ∫⁻ ω, f1 ω ∂P := (lintegral_indicator (hmA m) _).symm
  have hsum_bound : ENNReal.ofReal (Real.exp (t * x)) * P (E N) ≤ 1 := by
    calc ENNReal.ofReal (Real.exp (t * x)) * P (E N)
        = ENNReal.ofReal (Real.exp (t * x)) * ∑ m ∈ Finset.Icc 1 N, P (A m) := by
          rw [hE_eq, measure_biUnion_finset hA_disj fun m _ => hmA m]
      _ = ∑ m ∈ Finset.Icc 1 N, ENNReal.ofReal (Real.exp (t * x)) * P (A m) := Finset.mul_sum ..
      _ ≤ ∑ m ∈ Finset.Icc 1 N, ∫⁻ ω in A m, (∏ k ∈ Finset.range N, W k ω) ∂P :=
          Finset.sum_le_sum hterm
      _ = ∫⁻ ω in ⋃ m ∈ Finset.Icc 1 N, A m, (∏ k ∈ Finset.range N, W k ω) ∂P :=
          (lintegral_biUnion_finset hA_disj (fun m _ => hmA m) _).symm
      _ ≤ ∫⁻ ω, (∏ k ∈ Finset.range N, W k ω) ∂P := setLIntegral_le_lintegral _ _
      _ = 1 := hprod_one (Finset.range N)
  have hpos_e : ENNReal.ofReal (Real.exp (t * x)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hmul : P (E N) ≤ 1 / ENNReal.ofReal (Real.exp (t * x)) :=
    (ENNReal.le_div_iff_mul_le (Or.inl hpos_e) (Or.inl ENNReal.ofReal_ne_top)).2
      (by rwa [mul_comm])
  refine hmul.trans_eq ?_
  rw [one_div, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, neg_mul]

/-- **Convolution of a 1-prefactor exponential tail with an independent MGF-bounded term**
(`measure_lindley_add_after_gt_le`): if `Q` and `W` are independent measurable real random
variables, `∀ x, P {ω | x < Q ω} ≤ ofReal (exp (-t * x))` (`0 < t`), and
`∫⁻ ω, ofReal (exp (t * W ω)) ∂P ≤ ofReal C_W` (`0 ≤ C_W`), then
`P {ω | T < Q ω + W ω} ≤ ofReal (C_W * exp (-t * T))`. -/
theorem measure_lindley_add_after_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Q W : Ω → ℝ} (hind : IndepFun Q W P)
    (hmQ : Measurable Q) (hmW : Measurable W) {t C_W : ℝ} (hCW : 0 ≤ C_W)
    (hQ : ∀ x : ℝ, P {ω | x < Q ω} ≤ ENNReal.ofReal (Real.exp (-t * x)))
    (hW : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * W ω)) ∂P ≤ ENNReal.ofReal C_W) (T : ℝ) :
    P {ω | T < Q ω + W ω} ≤ ENNReal.ofReal (C_W * Real.exp (-t * T)) := by
  let S : Set (ℝ × ℝ) := {p | T < p.1 + p.2}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (measurable_fst.add measurable_snd)
  have hpre : {ω | T < Q ω + W ω} = (fun ω => (Q ω, W ω)) ⁻¹' S := rfl
  have hprobQ : IsProbabilityMeasure (P.map Q) :=
    ⟨by rw [Measure.map_apply hmQ MeasurableSet.univ]; exact measure_univ⟩
  have hprobW : IsProbabilityMeasure (P.map W) :=
    ⟨by rw [Measure.map_apply hmW MeasurableSet.univ]; exact measure_univ⟩
  have hmap : P.map (fun ω => (Q ω, W ω)) = (P.map Q).prod (P.map W) :=
    (indepFun_iff_map_prod_eq_prod_map_map hmQ.aemeasurable hmW.aemeasurable).1 hind
  rw [hpre, ← Measure.map_apply (hmQ.prodMk hmW) hS, hmap, Measure.prod_apply_symm hS]
  have hsec : ∀ y : ℝ, P.map Q ((fun x => (x, y)) ⁻¹' S)
      ≤ ENNReal.ofReal (Real.exp (-t * (T - y))) := by
    intro y
    have hset : (fun x => (x, y)) ⁻¹' S = Set.Ioi (T - y) := by
      ext x; simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, Set.mem_Ioi]; constructor <;>
        intro h <;> linarith
    rw [hset, Measure.map_apply hmQ measurableSet_Ioi]
    exact hQ (T - y)
  refine (lintegral_mono hsec).trans ?_
  have hrew : ∀ y : ℝ, ENNReal.ofReal (Real.exp (-t * (T - y)))
      = ENNReal.ofReal (Real.exp (-t * T)) * ENNReal.ofReal (Real.exp (t * y)) := fun y => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring
  have hm_e : Measurable fun y : ℝ => ENNReal.ofReal (Real.exp (t * y)) := by fun_prop
  simp_rw [hrew]
  rw [lintegral_const_mul _ hm_e, lintegral_map hm_e hmW]
  refine (mul_le_mul_right hW _).trans_eq ?_
  rw [mul_comm, ENNReal.ofReal_mul hCW]

/-- **Layer-cake MGF bound for a `MaskInvariant` nonnegative weight times a sub-product sum**
(`lintegral_maskInvariant_mul_exp_subproduct_le`): if `Z : Ω → ℝ` is nonnegative measurable and
its upper level sets `{ω | u < Z ω}` satisfy the sub-product bound
`P ({ω | u < Z ω} ∩ ⋂ k ∈ U, B k) ≤ P {ω | u < Z ω} * q ^ U.card` for every `U ⊆ I`, then
`∫⁻ ω, ofReal (Z ω) * ofReal (exp (θ * ∑ k ∈ I, (B k).indicator 1 ω)) ∂P
  ≤ (∫⁻ ω, ofReal (Z ω) ∂P) * (1 + q * ofReal (exp θ - 1)) ^ I.card` for `0 ≤ θ`. -/
theorem lintegral_maskInvariant_mul_exp_subproduct_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ} (hmZ : Measurable Z) (hZ0 : ∀ ω, 0 ≤ Z ω)
    {ι : Type*} [DecidableEq ι] (I : Finset ι) {B : ι → Set Ω} (hmB : ∀ k, MeasurableSet (B k))
    {q : ℝ≥0∞}
    (hsub : ∀ (u : ℝ) (U : Finset ι), U ⊆ I →
      P ({ω | u < Z ω} ∩ ⋂ k ∈ U, B k) ≤ P {ω | u < Z ω} * q ^ U.card)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫⁻ ω, ENNReal.ofReal (Z ω)
        * ENNReal.ofReal (Real.exp (θ * ∑ k ∈ I, (B k).indicator (fun _ => (1 : ℝ)) ω)) ∂P
      ≤ (∫⁻ ω, ENNReal.ofReal (Z ω) ∂P) * (1 + q * ENNReal.ofReal (Real.exp θ - 1)) ^ I.card := by
  let a : ℝ≥0∞ := ENNReal.ofReal (Real.exp θ - 1)
  have he1 : 0 ≤ Real.exp θ - 1 := sub_nonneg.2 (Real.one_le_exp hθ)
  have hexp_eq : ∀ ω,
      ENNReal.ofReal (Real.exp (θ * ∑ k ∈ I, (B k).indicator (fun _ => (1 : ℝ)) ω))
        = ∑ U ∈ I.powerset, a ^ U.card * (⋂ k ∈ U, B k).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    intro ω
    have hprod : ENNReal.ofReal (Real.exp (θ * ∑ k ∈ I, (B k).indicator (fun _ => (1 : ℝ)) ω))
        = ∏ k ∈ I, (1 + a * (B k).indicator (fun _ => (1 : ℝ≥0∞)) ω) := by
      rw [Finset.mul_sum, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
      refine Finset.prod_congr rfl fun k _ => ?_
      by_cases hω : ω ∈ B k
      · simp only [Set.indicator_of_mem hω, mul_one, a]
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one he1]
        congr 1; ring
      · simp only [Set.indicator_of_notMem hω, mul_zero, Real.exp_zero, ENNReal.ofReal_one,
          add_zero]
    rw [hprod, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const]
    congr 1
    by_cases hU : ω ∈ ⋂ k ∈ U, B k
    · rw [Set.indicator_of_mem hU]
      exact Finset.prod_eq_one fun k hk => by
        rw [Set.indicator_of_mem (Set.mem_iInter₂.1 hU k hk)]
    · rw [Set.indicator_of_notMem hU]
      have hex : ∃ k ∈ U, ω ∉ B k := by simpa [Set.mem_iInter₂] using hU
      obtain ⟨k, hk, hnk⟩ := hex
      exact Finset.prod_eq_zero hk (Set.indicator_of_notMem hnk _)
  have hlayer : ∀ U ∈ I.powerset,
      ∫⁻ ω in ⋂ k ∈ U, B k, ENNReal.ofReal (Z ω) ∂P
        ≤ (∫⁻ ω, ENNReal.ofReal (Z ω) ∂P) * q ^ U.card := by
    intro U hU
    have hUI : U ⊆ I := Finset.mem_powerset.1 hU
    have hmU : MeasurableSet (⋂ k ∈ U, B k) := Finset.measurableSet_biInter U fun k _ => hmB k
    have hanti : Antitone fun u : ℝ => P {ω | u < Z ω} :=
      fun _ _ hab => measure_mono fun _ h => lt_of_le_of_lt hab h
    rw [lintegral_eq_lintegral_meas_lt (P.restrict (⋂ k ∈ U, B k))
        (ae_of_all _ hZ0) hmZ.aemeasurable,
      lintegral_eq_lintegral_meas_lt P (ae_of_all _ hZ0) hmZ.aemeasurable,
      ← lintegral_mul_const _ hanti.measurable]
    refine setLIntegral_mono' measurableSet_Ioi fun u _ => ?_
    rw [Measure.restrict_apply (measurableSet_lt measurable_const hmZ)]
    exact hsub u U hUI
  have hmZo : Measurable fun ω => ENNReal.ofReal (Z ω) := ENNReal.measurable_ofReal.comp hmZ
  have hsum_int : ∀ (S : Finset (Finset ι)),
      ∫⁻ ω, ∑ U ∈ S, ENNReal.ofReal (Z ω)
          * (a ^ U.card * (⋂ k ∈ U, B k).indicator (fun _ => (1 : ℝ≥0∞)) ω) ∂P
        = ∑ U ∈ S, ∫⁻ ω, ENNReal.ofReal (Z ω)
            * (a ^ U.card * (⋂ k ∈ U, B k).indicator (fun _ => (1 : ℝ≥0∞)) ω) ∂P := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert U S hU ih =>
      simp_rw [Finset.sum_insert hU]
      have hmU : MeasurableSet (⋂ k ∈ U, B k) := Finset.measurableSet_biInter U fun k _ => hmB k
      have hmT : Measurable fun ω => ENNReal.ofReal (Z ω)
          * (a ^ U.card * (⋂ k ∈ U, B k).indicator (fun _ => (1 : ℝ≥0∞)) ω) :=
        hmZo.mul (measurable_const.mul (measurable_const.indicator hmU))
      rw [lintegral_add_left hmT, ih]
  simp_rw [hexp_eq, Finset.mul_sum]
  rw [hsum_int]
  have hterm : ∀ U ∈ I.powerset,
      ∫⁻ ω, ENNReal.ofReal (Z ω)
          * (a ^ U.card * (⋂ k ∈ U, B k).indicator (fun _ => (1 : ℝ≥0∞)) ω) ∂P
        ≤ (∫⁻ ω, ENNReal.ofReal (Z ω) ∂P) * (q * a) ^ U.card := by
    intro U hU
    have hmU : MeasurableSet (⋂ k ∈ U, B k) := Finset.measurableSet_biInter U fun k _ => hmB k
    have hrew : (fun ω => ENNReal.ofReal (Z ω)
            * (a ^ U.card * (⋂ k ∈ U, B k).indicator (fun _ => (1 : ℝ≥0∞)) ω))
        = fun ω => a ^ U.card * (⋂ k ∈ U, B k).indicator (fun ω' => ENNReal.ofReal (Z ω')) ω := by
      funext ω; by_cases hω : ω ∈ ⋂ k ∈ U, B k <;> simp [hω, mul_comm]
    rw [hrew, lintegral_const_mul _ (hmZo.indicator hmU), lintegral_indicator hmU]
    calc a ^ U.card * ∫⁻ ω in ⋂ k ∈ U, B k, ENNReal.ofReal (Z ω) ∂P
        ≤ a ^ U.card * ((∫⁻ ω, ENNReal.ofReal (Z ω) ∂P) * q ^ U.card) :=
          mul_le_mul_right (hlayer U hU) _
      _ = (∫⁻ ω, ENNReal.ofReal (Z ω) ∂P) * (q * a) ^ U.card := by rw [mul_pow]; ring
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [← Finset.mul_sum]
  congr 1
  have hbin : (1 + q * a) ^ I.card = ∏ _k ∈ I, (1 + q * a) := by rw [Finset.prod_const]
  rw [hbin, Finset.prod_one_add]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [Finset.prod_const]

/-- **Coarse-block geometric-series tail for a sub-product sequence**
(`measure_subproduct_excess_exists_le`): if `B : ℕ → Set Ω` is sub-product with parameter `q`
(`P (⋂ k ∈ U, B k) ≤ q ^ U.card`), `0 < θ`, `0 < β`, `H ≥ 1`, then
`P {ω | ∃ m : ℕ, 1 ≤ m ∧ c + β * m < ∑ k ∈ Finset.range m, (B k).indicator 1 ω}
  ≤ ofReal (exp (-θ * c)) * factor * ∑' j, r ^ j`. -/
theorem measure_subproduct_excess_exists_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℕ → Set Ω} (hmB : ∀ k, MeasurableSet (B k)) {q : ℝ≥0∞}
    (hsub : ∀ U : Finset ℕ, P (⋂ k ∈ U, B k) ≤ q ^ U.card)
    {θ β c : ℝ} (hθ : 0 < θ) (hβ : 0 < β) {H : ℕ} (hH : 1 ≤ H) :
    let factor : ℝ≥0∞ := (1 + q * ENNReal.ofReal (Real.exp θ - 1)) ^ H
    let r : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(θ * β * (H : ℝ)))) * factor
    P {ω | ∃ m : ℕ, 1 ≤ m
        ∧ c + β * (m : ℝ) < ∑ k ∈ Finset.range m, (B k).indicator (fun _ => (1 : ℝ)) ω}
      ≤ ENNReal.ofReal (Real.exp (-θ * c)) * factor * (∑' j : ℕ, r ^ j) := by
  intro factor r
  have hcov : {ω | ∃ m : ℕ, 1 ≤ m
        ∧ c + β * (m : ℝ) < ∑ k ∈ Finset.range m, (B k).indicator (fun _ => (1 : ℝ)) ω}
      ⊆ ⋃ j : ℕ, {ω | c + β * ((j * H : ℕ) : ℝ)
        < ∑ k ∈ Finset.range ((j + 1) * H), (B k).indicator (fun _ => (1 : ℝ)) ω} := by
    intro ω ⟨m, hm1, hgt⟩
    refine Set.mem_iUnion.2 ⟨m / H, ?_⟩
    have hm_ge : (m / H) * H ≤ m := Nat.div_mul_le_self m H
    have hm_lt : m ≤ (m / H + 1) * H := by
      have := Nat.lt_div_mul_add (a := m) (b := H) (by omega)
      linarith
    have hsum_le : ∑ k ∈ Finset.range m, (B k).indicator (fun _ => (1 : ℝ)) ω
        ≤ ∑ k ∈ Finset.range ((m / H + 1) * H), (B k).indicator (fun _ => (1 : ℝ)) ω :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm_lt) fun k _ _ =>
        Set.indicator_nonneg (fun _ _ => zero_le_one) ω
    have hcast : (((m / H) * H : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hm_ge
    change c + β * (((m / H) * H : ℕ) : ℝ)
      < ∑ k ∈ Finset.range ((m / H + 1) * H), (B k).indicator (fun _ => (1 : ℝ)) ω
    nlinarith
  refine (measure_mono hcov).trans ((measure_iUnion_le _).trans ?_)
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun j => ?_
  let I := Finset.range ((j + 1) * H)
  let S : Ω → ℝ := fun ω => ∑ k ∈ I, (B k).indicator (fun _ => (1 : ℝ)) ω
  have hmS : Measurable S :=
    Finset.measurable_sum _ fun k _ => measurable_const.indicator (hmB k)
  let th : ℝ := c + β * ((j * H : ℕ) : ℝ)
  have hmarkov : ENNReal.ofReal (Real.exp (θ * th)) * P {ω | th < S ω}
      ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * S ω)) ∂P := by
    calc ENNReal.ofReal (Real.exp (θ * th)) * P {ω | th < S ω}
        = ∫⁻ _ in {ω | th < S ω}, ENNReal.ofReal (Real.exp (θ * th)) ∂P := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ ω in {ω | th < S ω}, ENNReal.ofReal (Real.exp (θ * S ω)) ∂P :=
          setLIntegral_mono' (measurableSet_lt measurable_const hmS) fun ω hω =>
            ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hω.le hθ.le))
      _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * S ω)) ∂P := setLIntegral_le_lintegral _ _
  have hmgf : ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * S ω)) ∂P ≤ factor ^ (j + 1) := by
    have h1 := lintegral_maskInvariant_mul_exp_subproduct_le (P := P) (Z := fun _ => (1 : ℝ))
      measurable_const (fun _ => zero_le_one) I hmB (q := q) (fun u U _ => by
        by_cases hu : u < 1
        · have hset : {ω : Ω | u < (1 : ℝ)} = Set.univ := by ext; simp [hu]
          rw [hset, Set.univ_inter, measure_univ, one_mul]
          exact hsub U
        · have hset : {ω : Ω | u < (1 : ℝ)} = ∅ := by ext; simp [hu]
          rw [hset, Set.empty_inter, measure_empty, zero_mul]) hθ.le
    simp only [ENNReal.ofReal_one, one_mul, lintegral_const, measure_univ, mul_one, I,
      Finset.card_range] at h1
    refine h1.trans_eq ?_
    dsimp only [factor]; rw [← pow_mul, mul_comm H (j + 1)]
  have hpos : ENNReal.ofReal (Real.exp (θ * th)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hdiv : P {ω | th < S ω} ≤ ENNReal.ofReal (Real.exp (-(θ * th))) * factor ^ (j + 1) := by
    have hle : P {ω | th < S ω} ≤ factor ^ (j + 1) / ENNReal.ofReal (Real.exp (θ * th)) :=
      (ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl ENNReal.ofReal_ne_top)).2
        (by rw [mul_comm]; exact hmarkov.trans hmgf)
    refine hle.trans_eq ?_
    rw [div_eq_mul_inv, mul_comm, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg]
  refine hdiv.trans_eq ?_
  have hexp_split : Real.exp (-(θ * th))
      = Real.exp (-θ * c) * (Real.exp (-(θ * β * (H : ℝ)))) ^ j := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1; dsimp only [th]; push_cast; ring
  rw [hexp_split, ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_pow (Real.exp_pos _).le, pow_succ, mul_pow]
  change ENNReal.ofReal (Real.exp (-θ * c))
      * ENNReal.ofReal (Real.exp (-(θ * β * (H : ℝ)))) ^ j * (factor ^ j * factor)
    = ENNReal.ofReal (Real.exp (-θ * c)) * factor
      * (ENNReal.ofReal (Real.exp (-(θ * β * (H : ℝ)))) ^ j * factor ^ j)
  ring

end DrainEngines

end Unisono.Solutions.Adaptive
