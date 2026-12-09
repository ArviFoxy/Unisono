/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunArqDrainDet
public import Unisono.Solutions.Adaptive.EpochMixingBridge

/-!
# Multi-Process Lindley Drain & `S`-Stride Step-Jitter Probability Bounds

Provides the probability layer connecting `RunArqDrain`'s active-tick telescoping and martingale
Chernoff engines to multi-process `StreamingWorld.Prior` draws:

* **Section 1 — Backward-backlog absorption & multi-process Lindley drain:**
  - `backlogM_past_absorb`: for any monotone right-continuous `X_sum` and `0 ≤ β ≤ 1`,
    `backlogM X_sum (t₀ - m * Δ) + ∑_{k < m} (Y k - β * Δ) ≤ Δ + ⨆ r, ∑_{k < r} (Y k - β * Δ)`
    whenever each backward increment of `X_sum` is bounded by `Y k`.
  - `measure_multiEpisode_drain_le`: for `m` mutually independent `EpisodeProcess`es `X : Fin m → …`
    with `SubExpLaw (μ a) t (M a)` and `ψ = ∑ a, lam a * (exp (2 * t * Δ) * M a - 1) ≤ t * β`,
    bounds `P {∃ m_back, T < A_tot m_back - β * (m_back * Δ)}` by
    `ofReal (exp (ψ * (M_fwd * Δ) - t * (T - (m + 1) * Δ)))` with exact prefactor `1`.
  - `measure_multiEpisode_drain_truncated_le`: finite-window (`H_back`) version of the same bound,
    splitting `∃ m_back` into `m_back < H_back` (depends on `[t₀ - H_back * Δ, t₀ + M_fwd * Δ]`,
    enabling spaced independence in `RunErmClosure`) plus an exponential overflow tail in `H_back`.
* **Section 2 — `S`-stride Bernoulli step-jitter excursion bound:**
  - `measure_stepJitter_stride_excess_le`: decomposes a Poisson-redrawn step jitter process into `S`
    residue classes of i.i.d. Bernoulli indicators on disjoint intervals, yielding an explicit
    exponential tail on the number of ticks where the step jitter exceeds `D`. -/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-! ## Section 1 — Backward-Backlog Absorption & Multi-Process Lindley Drain -/

section MultiEpisodeDrain

/-- **Backward-backlog absorption (`backlogM_past_absorb`):**
for any monotone right-continuous `X` with `0 < Δ` and `0 ≤ β ≤ 1`, if each backward step increment
`X (t₀ - k * Δ) - X (t₀ - (k + 1) * Δ)` is bounded by `Y k`, then for every `m : ℕ` and every
threshold `x`, `x < backlogM X (t₀ - m * Δ) + ∑ k ∈ range m, (Y k - β * Δ)` implies there exists
`r ≥ 1` with `x - Δ < ∑ k ∈ range r, (Y k - β * Δ)`. -/
theorem backlogM_past_absorb {X : Time → ℝ} (hmono : Monotone X)
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) (t₀ : Time) {Δ β : ℝ} (hΔ : 0 < Δ)
    (hβ1 : β ≤ 1) {Y : ℕ → ℝ}
    (hY : ∀ k : ℕ, X (t₀ - (k : ℝ) * Δ) - X (t₀ - ((k + 1 : ℕ) : ℝ) * Δ) ≤ Y k)
    (m : ℕ) {x : ℝ}
    (hgt : x < backlogM X (t₀ - (m : ℝ) * Δ) + ∑ k ∈ Finset.range m, (Y k - β * Δ)) :
    ∃ r ≥ 1, x - Δ < ∑ k ∈ Finset.range r, (Y k - β * Δ) := by
  set S_m := ∑ k ∈ Finset.range m, (Y k - β * Δ) with hSm
  have hlt : x - S_m < backlogM X (t₀ - (m : ℝ) * Δ) := by linarith
  by_cases hneg : x - S_m < 0
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [Finset.range_zero, Finset.sum_empty] at hSm
      refine ⟨1, le_rfl, ?_⟩
      have hY0 : 0 ≤ Y 0 := (sub_nonneg.2 (hmono (by simp; linarith))).trans (hY 0)
      simp only [Finset.range_one, Finset.sum_singleton]
      nlinarith
    · exact ⟨m, hm, by linarith⟩
  · push Not at hneg
    rw [backlogM_eq_iSup hright] at hlt
    have hne : Nonempty {q : ℚ // 0 ≤ q} := ⟨⟨0, le_rfl⟩⟩
    obtain ⟨⟨q, hq0⟩, hq_gt⟩ := exists_lt_of_lt_ciSup hlt
    have hq_real : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq0
    let n : ℕ := Nat.floor ((q : ℝ) / Δ)
    have hn_le : (n : ℝ) * Δ ≤ (q : ℝ) :=
      (le_div_iff₀ hΔ).1 (Nat.floor_le (div_nonneg hq_real hΔ.le))
    have hq_lt : (q : ℝ) < ((n + 1 : ℕ) : ℝ) * Δ := by
      have := (div_lt_iff₀ hΔ).1 (Nat.lt_floor_add_one ((q : ℝ) / Δ))
      simpa [Nat.cast_add, Nat.cast_one] using this
    have hle_pt : t₀ - ((m + n + 1 : ℕ) : ℝ) * Δ ≤ t₀ - (m : ℝ) * Δ - (q : ℝ) := by
      push_cast at hq_lt ⊢; linarith
    have hX_diff : X (t₀ - (m : ℝ) * Δ) - X (t₀ - (m : ℝ) * Δ - (q : ℝ))
        ≤ ∑ k ∈ Finset.Ico m (m + n + 1), Y k := by
      have htel : X (t₀ - (m : ℝ) * Δ) - X (t₀ - ((m + n + 1 : ℕ) : ℝ) * Δ)
          = ∑ k ∈ Finset.Ico m (m + n + 1),
              (X (t₀ - (k : ℝ) * Δ) - X (t₀ - ((k + 1 : ℕ) : ℝ) * Δ)) := by
        have h1 := Finset.sum_Ico_sub (f := fun k : ℕ => -X (t₀ - (k : ℝ) * Δ))
          (by omega : m ≤ m + n + 1)
        have h2 : ∑ k ∈ Finset.Ico m (m + n + 1),
              (-X (t₀ - ((k + 1 : ℕ) : ℝ) * Δ) - -X (t₀ - (k : ℝ) * Δ))
            = ∑ k ∈ Finset.Ico m (m + n + 1),
              (X (t₀ - (k : ℝ) * Δ) - X (t₀ - ((k + 1 : ℕ) : ℝ) * Δ)) :=
          Finset.sum_congr rfl fun _ _ => by ring
        linarith
      calc X (t₀ - (m : ℝ) * Δ) - X (t₀ - (m : ℝ) * Δ - (q : ℝ))
          ≤ X (t₀ - (m : ℝ) * Δ) - X (t₀ - ((m + n + 1 : ℕ) : ℝ) * Δ) := by
            linarith [hmono hle_pt]
        _ = ∑ k ∈ Finset.Ico m (m + n + 1),
              (X (t₀ - (k : ℝ) * Δ) - X (t₀ - ((k + 1 : ℕ) : ℝ) * Δ)) := htel
        _ ≤ ∑ k ∈ Finset.Ico m (m + n + 1), Y k := Finset.sum_le_sum fun k _ => hY k
    have hdrift : β * ((n + 1 : ℕ) : ℝ) * Δ ≤ (q : ℝ) + Δ := by
      push_cast
      have hnΔ : (0 : ℝ) ≤ (n : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg n) hΔ.le
      have h1 : β * (n : ℝ) * Δ ≤ (n : ℝ) * Δ := by nlinarith
      have h2 : β * Δ ≤ Δ := by nlinarith
      linarith
    have hsum_ico : ∑ k ∈ Finset.Ico m (m + n + 1), (Y k - β * Δ)
        = (∑ k ∈ Finset.Ico m (m + n + 1), Y k) - β * ((n + 1 : ℕ) : ℝ) * Δ := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have hc : m + n + 1 - m = n + 1 := by omega
      rw [hc]; ring
    have hjoin : ∑ k ∈ Finset.range (m + n + 1), (Y k - β * Δ)
        = S_m + ∑ k ∈ Finset.Ico m (m + n + 1), (Y k - β * Δ) := by
      rw [hSm, Finset.sum_range_add_sum_Ico _ (by omega : m ≤ m + n + 1)]
    refine ⟨m + n + 1, by omega, ?_⟩
    rw [hjoin, hsum_ico]
    linarith

/-- Sum of `m` monotone right-continuous processes is monotone and right-continuous. -/
private theorem sum_mono_right {m : ℕ} {X : Fin m → Time → ℝ}
    (hmono : ∀ a, Monotone (X a)) (hright : ∀ a t, ContinuousWithinAt (X a) (Set.Ici t) t) :
    Monotone (fun t => ∑ a : Fin m, X a t)
      ∧ ∀ t, ContinuousWithinAt (fun u => ∑ a : Fin m, X a u) (Set.Ici t) t := by
  refine ⟨fun s t hst => Finset.sum_le_sum fun a _ => hmono a hst, fun t => ?_⟩
  have haux : ∀ S : Finset (Fin m),
      ContinuousWithinAt (fun u => ∑ a ∈ S, X a u) (Set.Ici t) t := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using continuousWithinAt_const
    | @insert a S ha ih =>
      have heq : (fun u => ∑ b ∈ insert a S, X b u) = fun u => X a u + ∑ b ∈ S, X b u := by
        funext u; exact Finset.sum_insert ha
      rw [heq]
      exact (hright a t).add ih
  exact haux Finset.univ

/-- `backlogM` is subadditive across a finite sum of monotone right-continuous processes. -/
theorem sum_backlogM_le {m : ℕ} {X : Fin m → Time → ℝ}
    (hmono : ∀ a, Monotone (X a)) (hright : ∀ a t, ContinuousWithinAt (X a) (Set.Ici t) t)
    (t : Time)
    (hbdd : BddAbove {x | ∃ s ≤ t, x = (∑ a, X a t) - (∑ a, X a s) - (t - s)}) :
    ∑ a : Fin m, backlogM (X a) t ≤ backlogM (fun u => ∑ a : Fin m, X a u) t := by
  have hsum_mr := sum_mono_right hmono hright
  have heq_sum : backlogM (fun u => ∑ a : Fin m, X a u) t
      = GenerativeWorld.backlog (fun u => ∑ a : Fin m, X a u) t :=
    (backlog_eq_backlogM hsum_mr.1 hsum_mr.2 t).symm
  rw [heq_sum]
  have hbdd_sub : ∀ (S : Finset (Fin m)),
      BddAbove {x | ∃ s ≤ t, x = (∑ a ∈ S, X a t) - (∑ a ∈ S, X a s) - (t - s)} := by
    intro S
    obtain ⟨B, hB⟩ := hbdd
    refine ⟨B, ?_⟩
    rintro x ⟨s, hst, rfl⟩
    have hdiff : (∑ a ∈ S, X a t) - (∑ a ∈ S, X a s) ≤ (∑ a, X a t) - (∑ a, X a s) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        fun a _ _ => sub_nonneg.2 (hmono a hst)
    have hle := hB ⟨s, hst, rfl⟩
    linarith
  have haux : ∀ (S : Finset (Fin m)),
      ∑ a ∈ S, backlogM (X a) t ≤ GenerativeWorld.backlog (fun u => ∑ a ∈ S, X a u) t := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact backlog_nonneg _ _
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha]
      have hXa : backlogM (X a) t = GenerativeWorld.backlog (X a) t :=
        (backlog_eq_backlogM (hmono a) (hright a) t).symm
      rw [hXa]
      have hSmono : Monotone fun u => ∑ b ∈ S, X b u :=
        fun u v huv => Finset.sum_le_sum fun b _ => hmono b huv
      have hfun : (fun u => ∑ b ∈ insert a S, X b u) = fun u => X a u + ∑ b ∈ S, X b u := by
        funext u; exact Finset.sum_insert ha
      rw [hfun]
      have hbdd' : BddAbove {x | ∃ s ≤ t,
          x = (X a t + ∑ b ∈ S, X b t) - (X a s + ∑ b ∈ S, X b s) - (t - s)} := by
        convert hbdd_sub (insert a S) using 2
        ext x; constructor <;> rintro ⟨s, hs, rfl⟩ <;> exact ⟨s, hs, by simp [Finset.sum_insert ha]⟩
      exact (add_le_add le_rfl ih).trans (backlog_add_le (hmono a) hSmono hbdd')
  exact haux Finset.univ

/-- **Multi-process active-tick Lindley drain bound (`measure_multiEpisode_drain_le`):**
for `m` mutually independent `EpisodeProcess`es `X : Fin m → Ω → Time → ℝ` with `SubExpLaw (μ a)
t (M a)`, `0 < Δ`, `0 ≤ β ≤ 1`, `M_fwd : ℕ`, and `ψ = ∑ a, lam a * (exp (2 * t * Δ) * M a - 1) ≤
t * β`, the probability that there exists a backward lookback `m_back : ℕ` for which the total
active-tick duration over `[t₀ - m_back * Δ, t₀ + M_fwd * Δ)` exceeds `T + β * (m_back * Δ)` is at
most `ofReal (exp (ψ * (M_fwd * Δ) - t * (T - (m + 1) * Δ)))`. -/
theorem measure_multiEpisode_drain_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {lam : Fin m → ℝ} {μ : Fin m → Measure ℝ}
    {X : Fin m → Ω → Time → ℝ}
    (hEp : ∀ a, EpisodeProcess (lam a) (μ a) (X a) P)
    (hind_proc : iIndepFun X P)
    (hmX : ∀ a, Measurable (X a))
    {t : ℝ} {M : Fin m → ℝ} (hsub : ∀ a, SubExpLaw (μ a) t (M a))
    (ht : 0 < t) (t₀ : Time) {Δ β : ℝ} (hΔ : 0 < Δ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hstab : ∑ a : Fin m, lam a * (Real.exp (t * (2 * Δ)) * M a - 1) ≤ t * β)
    (M_fwd : ℕ) (T : ℝ) :
    let ψ : ℝ := ∑ a : Fin m, lam a * (Real.exp (t * (2 * Δ)) * M a - 1)
    P {ω | ∃ m_back : ℕ,
        T + β * ((m_back : ℝ) * Δ)
          < ∑ a : Fin m, ∑ k ∈ Finset.range (m_back + M_fwd),
              activeTickDur (X a ω) Δ (t₀ - (m_back : ℝ) * Δ + (k : ℝ) * Δ)}
      ≤ ENNReal.ofReal (Real.exp (ψ * ((M_fwd : ℝ) * Δ) - t * (T - ((m + 1 : ℕ) : ℝ) * Δ))) := by
  intro ψ
  -- Step 1: define i.i.d. backward padded increments `Y_back k` (on `t ≤ t₀`) and forward `Y_fwd j`
  let Y_back : ℕ → Ω → ℝ := fun k ω =>
    ∑ a : Fin m, paddedInc (X a ω) Δ (t₀ - ((k + 1 : ℕ) : ℝ) * Δ)
  let Y_fwd : ℕ → Ω → ℝ := fun j ω =>
    ∑ a : Fin m, paddedInc (X a ω) Δ (t₀ + (j : ℝ) * Δ)
  -- Measurability of paddedInc on any fixed interval
  have hm_pad : ∀ (a : Fin m) (u : Time), Measurable fun ω => paddedInc (X a ω) Δ u := fun a u => by
    have hm1 : Measurable fun ω => X a ω (u + Δ) - X a ω u :=
      ((measurable_pi_apply (u + Δ)).comp (hmX a)).sub ((measurable_pi_apply u).comp (hmX a))
    exact hm1.add (Measurable.ite (measurableSet_lt measurable_const hm1) measurable_const
      measurable_const)
  have hmYb : ∀ k, Measurable (Y_back k) := fun k =>
    Finset.measurable_sum _ fun a _ => hm_pad a _
  have hmYf : ∀ j, Measurable (Y_fwd j) := fun j =>
    Finset.measurable_sum _ fun a _ => hm_pad a _
  -- Law & MGF of each single-process padded increment on width Δ
  have hmgf_proc : ∀ (a : Fin m) (u : Time),
      ∫⁻ ω, ENNReal.ofReal (Real.exp (t * paddedInc (X a ω) Δ u)) ∂P
        ≤ ENNReal.ofReal (Real.exp (lam a * Δ * (Real.exp (t * (2 * Δ)) * M a - 1))) := by
    intro a u
    have hlaw := (hEp a).law u (u + Δ) (by linarith)
    have hdiff : u + Δ - u = Δ := by ring
    have hcnt : (lam a * (u + Δ - u)).toNNReal
        = ⟨lam a * Δ, mul_nonneg (hEp a).rate_nonneg hΔ.le⟩ := by
      ext
      rw [hdiff, Real.coe_toNNReal _ (mul_nonneg (hEp a).rate_nonneg hΔ.le)]
      rfl
    rw [hcnt] at hlaw
    let g : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (t * (x + if 0 < x then 2 * Δ else 0)))
    have hmg : Measurable g := ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_id.add
        (Measurable.ite measurableSet_Ioi measurable_const measurable_const))))
    have heq : (fun ω => ENNReal.ofReal (Real.exp (t * paddedInc (X a ω) Δ u)))
        = fun ω => g (X a ω (u + Δ) - X a ω u) := rfl
    rw [heq, ← lintegral_map' hmg.aemeasurable hlaw.aemeasurable, hlaw.map_eq]
    exact pauseLaw_padded_lintegral_exp_le
      ⟨lam a * Δ, mul_nonneg (hEp a).rate_nonneg hΔ.le⟩ (hsub a) (by linarith)
  -- Independence across processes for each fixed interval `u` gives MGF of sum
  have hmgf_sum : ∀ u : Time,
      ∫⁻ ω, ENNReal.ofReal (Real.exp (t * ∑ a : Fin m, paddedInc (X a ω) Δ u)) ∂P
        ≤ ENNReal.ofReal (Real.exp (ψ * Δ)) := by
    intro u
    have hprod_eq : ∀ ω,
        ENNReal.ofReal (Real.exp (t * ∑ a : Fin m, paddedInc (X a ω) Δ u))
          = ∏ a : Fin m, ENNReal.ofReal (Real.exp (t * paddedInc (X a ω) Δ u)) := fun ω => by
      rw [Finset.mul_sum, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
    simp_rw [hprod_eq]
    have hind_u : iIndepFun (fun a ω => ENNReal.ofReal (Real.exp (t * paddedInc (X a ω) Δ u))) P :=
      hind_proc.comp
        (fun _ x => ENNReal.ofReal (Real.exp (t * paddedInc x Δ u)))
        (fun _ => ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (measurable_const.mul (((measurable_pi_apply (u + Δ)).sub (measurable_pi_apply u)).add
            (Measurable.ite (measurableSet_lt measurable_const
              ((measurable_pi_apply (u + Δ)).sub (measurable_pi_apply u)))
              measurable_const measurable_const)))))
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind_u
      (fun a => ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul (hm_pad a u))))]
    calc ∏ a : Fin m, ∫⁻ ω, ENNReal.ofReal (Real.exp (t * paddedInc (X a ω) Δ u)) ∂P
        ≤ ∏ a : Fin m,
            ENNReal.ofReal (Real.exp (lam a * Δ * (Real.exp (t * (2 * Δ)) * M a - 1))) :=
          Finset.prod_le_prod fun a _ => hmgf_proc a u
      _ = ENNReal.ofReal (∏ a : Fin m,
            Real.exp (lam a * Δ * (Real.exp (t * (2 * Δ)) * M a - 1))) :=
          (ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le).symm
      _ = ENNReal.ofReal (Real.exp (ψ * Δ)) := by
          rw [← Real.exp_sum]
          congr 2; dsimp only [ψ]; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by ring
  -- Step 2: Independence of increments across disjoint intervals (all backward & forward)
  -- Encode all intervals indexed by `ℤ` via `u_int z = t₀ + z * Δ`:
  --   backward k ↔ z = -(k + 1) < 0, forward j ↔ z = j ≥ 0.
  let incAt : Fin m → ℤ → Ω → ℝ := fun a z ω =>
    X a ω (t₀ + ((z + 1 : ℤ) : ℝ) * Δ) - X a ω (t₀ + (z : ℝ) * Δ)
  have hinc_indep_per_proc : ∀ a : Fin m, iIndepFun (incAt a) P := by
    intro a
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    -- Sort `S` in increasing order to apply `(hEp a).increments`
    let L := S.sort (· ≤ ·)
    have hL_len : L.length = S.card := Finset.length_sort _
    have hL_nd : L.Nodup := Finset.sort_nodup _ _
    have hL_pw : L.Pairwise (· < ·) :=
      ((Finset.pairwise_sort S (· ≤ ·)).and hL_nd).imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
    -- Build the strict-mono time sequence `ts : Fin (L.length + 1) → Time`? Even simpler:
    -- `S` maps into a finite `Fin (N + 1)` grid `[lo, hi]` where `(hEp a).increments` gives full
    -- independence of ALL consecutive unit-Δ increments!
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
        dsimp only
        have := Int.toNat_of_nonneg (show 0 ≤ z - lo by omega)
        omega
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
          = ⋂ z ∈ S, incAt a z ⁻¹' sets z := by
        ext ω; simp
      have h2 : ∏ z ∈ (Finset.univ : Finset S), P (incAt a z.1 ⁻¹' sets z.1)
          = ∏ z ∈ S, P (incAt a z ⁻¹' sets z) := by
        simpa using Finset.prod_attach S (fun z => P (incAt a z ⁻¹' sets z))
      rwa [h1, h2] at hres
    · rw [Finset.not_nonempty_iff_eq_empty.1 hSne]; simp
  -- Combine `iIndepFun` across processes `a : Fin m` by induction on `A : Finset (Fin m)`
  -- using `EpochMixingBridge.iIndepFun_prodMk`!
  let padVal : ℝ → ℝ := fun dx => dx + if 0 < dx then 2 * Δ else 0
  have hm_pv : Measurable padVal :=
    measurable_id.add (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
  have hm_inc : ∀ (a : Fin m) (z : ℤ), Measurable (incAt a z) := fun a z =>
    ((measurable_pi_apply _).comp (hmX a)).sub ((measurable_pi_apply _).comp (hmX a))
  let Z : ℤ → Ω → ℝ := fun z ω => ∑ a : Fin m, padVal (incAt a z ω)
  have hmZ : ∀ z, Measurable (Z z) := fun z =>
    Finset.measurable_sum _ fun a _ => hm_pv.comp (hm_inc a z)
  have hindZ_sub : ∀ A : Finset (Fin m),
      iIndepFun (fun z ω => ∑ a ∈ A, padVal (incAt a z ω)) P := by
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
      let U : ℤ → Ω → ℝ := fun z ω => padVal (incAt a z ω)
      let V : ℤ → Ω → ℝ := fun z ω => ∑ b ∈ A, padVal (incAt b z ω)
      have hmU : ∀ z, Measurable (U z) := fun z => hm_pv.comp (hm_inc a z)
      have hmV : ∀ z, Measurable (V z) := fun z =>
        Finset.measurable_sum _ fun b _ => hm_pv.comp (hm_inc b z)
      have hUi : iIndepFun U P := (hinc_indep_per_proc a).comp (fun _ => padVal) (fun _ => hm_pv)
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
              exact hm_pv.comp (((measurable_pi_apply _).comp hmXa).sub
                ((measurable_pi_apply _).comp hmXa))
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
                exact hm_pv.comp (((measurable_pi_apply _).comp hmXb).sub
                  ((measurable_pi_apply _).comp hmXb))
          exact measurable_iff_comap_le.1 hmV'
        exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hsup hUle) hVle
      have hprod := iIndepFun_prodMk (fun z => (hmU z).aemeasurable)
        (fun z => (hmV z).aemeasurable) hUi ih hUV
      have hadd := hprod.comp (fun _ (p : ℝ × ℝ) => p.1 + p.2)
        (fun _ => measurable_fst.add measurable_snd)
      convert hadd using 1; funext z ω; exact Finset.sum_insert ha
  have hindZ : iIndepFun Z P := hindZ_sub Finset.univ
  -- Connect `Y_back k = Z (-(k + 1))` and `Y_fwd j = Z j`
  have hYb_eq : ∀ k : ℕ, Y_back k = Z (-((k + 1 : ℕ) : ℤ)) := fun k => by
    funext ω; dsimp only [Y_back, Z, padVal, incAt, paddedInc]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : t₀ - ((k + 1 : ℕ) : ℝ) * Δ + Δ = t₀ + (((-((k + 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ)) * Δ := by
      push_cast; ring
    have h2 : t₀ - ((k + 1 : ℕ) : ℝ) * Δ = t₀ + (((-((k + 1 : ℕ) : ℤ) : ℤ) : ℝ)) * Δ := by
      push_cast; ring
    rw [h1, h2]
  have hYf_eq : ∀ j : ℕ, Y_fwd j = Z (j : ℤ) := fun j => by
    funext ω; dsimp only [Y_fwd, Z, padVal, incAt, paddedInc]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : t₀ + (j : ℝ) * Δ + Δ = t₀ + (((j : ℤ) + 1 : ℤ) : ℝ) * Δ := by push_cast; ring
    have h2 : ((j : ℤ) : ℝ) = (j : ℝ) := Int.cast_natCast j
    rw [h1, h2]
  have hind_Yb : iIndepFun Y_back P := by
    have hinj : Function.Injective (fun k : ℕ => -((k + 1 : ℕ) : ℤ)) :=
      fun a b h => by dsimp only at h; omega
    have h1 := hindZ.precomp hinj
    convert h1 using 1; funext k; exact hYb_eq k
  -- Step 3: Define `Q_past` and `W_fut`, prove independence, tail, and MGF
  let Q_past : Ω → ℝ := fun ω => ⨆ r : ℕ, ∑ k ∈ Finset.range r, (Y_back k ω - β * Δ)
  let W_fut : Ω → ℝ := fun ω => ∑ j ∈ Finset.range M_fwd, Y_fwd j ω
  have hm_Q : Measurable Q_past :=
    Measurable.iSup fun r => Finset.measurable_sum _ fun k _ => (hmYb k).sub measurable_const
  have hm_W : Measurable W_fut := Finset.measurable_sum _ fun j _ => hmYf j
  -- Independence of `Q_past` (uses `z < 0`) and `W_fut` (uses `z ≥ 0`)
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
  -- Tail of `Q_past`: 1-prefactor via `measure_exists_partialSum_gt_le`!
  have hQ_tail : ∀ x : ℝ, P {ω | x < Q_past ω} ≤ ENNReal.ofReal (Real.exp (-t * x)) := fun x => by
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
      refine (measure_mono hcov).trans (measure_exists_partialSum_gt_le hind_Yb hmYb ht ?_ x)
      intro k
      refine (hmgf_sum (t₀ - ((k + 1 : ℕ) : ℝ) * Δ)).trans (ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.2 ?_))
      have hψ : ψ * Δ ≤ t * (β * Δ) := by nlinarith
      exact hψ
  -- MGF of `W_fut`: product of `M_fwd` independent factors `exp (ψ * Δ)`
  have hW_mgf : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * W_fut ω)) ∂P
      ≤ ENNReal.ofReal (Real.exp (ψ * ((M_fwd : ℝ) * Δ))) := by
    have hind_Yf : iIndepFun (fun j ω => ENNReal.ofReal (Real.exp (t * Y_fwd j ω))) P := by
      have hinj : Function.Injective (fun j : ℕ => (j : ℤ)) :=
        fun a b h => by dsimp only at h; omega
      have h1 := (hindZ.precomp hinj).comp
        (fun _ y => ENNReal.ofReal (Real.exp (t * y)))
        (fun _ => ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (measurable_const.mul measurable_id)))
      convert h1 using 1; funext j ω; exact congrArg (fun f => ENNReal.ofReal (Real.exp (t * f ω)))
        (hYf_eq j)
    have hprod_W : ∀ ω, ENNReal.ofReal (Real.exp (t * W_fut ω))
        = ∏ j ∈ Finset.range M_fwd, ENNReal.ofReal (Real.exp (t * Y_fwd j ω)) := fun ω => by
      dsimp only [W_fut]
      rw [Finset.mul_sum, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
    simp_rw [hprod_W]
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range M_fwd) _ hind_Yf
      (fun j => ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul (hmYf j))))]
    calc ∏ j ∈ Finset.range M_fwd, ∫⁻ ω, ENNReal.ofReal (Real.exp (t * Y_fwd j ω)) ∂P
        ≤ ∏ _j ∈ Finset.range M_fwd, ENNReal.ofReal (Real.exp (ψ * Δ)) :=
          Finset.prod_le_prod fun j _ => hmgf_sum (t₀ + (j : ℝ) * Δ)
      _ = ENNReal.ofReal (Real.exp (ψ * Δ)) ^ M_fwd := by
          rw [Finset.prod_const, Finset.card_range]
      _ = ENNReal.ofReal (Real.exp (ψ * ((M_fwd : ℝ) * Δ))) := by
          rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul]
          congr 2; ring
  -- Step 4: Deterministic pathwise inclusion into `{T - (m + 1) * Δ < Q_past + W_fut}`
  have hcov : {ω | ∃ m_back : ℕ,
        T + β * ((m_back : ℝ) * Δ)
          < ∑ a : Fin m, ∑ k ∈ Finset.range (m_back + M_fwd),
              activeTickDur (X a ω) Δ (t₀ - (m_back : ℝ) * Δ + (k : ℝ) * Δ)}
      ≤ᵐ[P] {ω | T - ((m + 1 : ℕ) : ℝ) * Δ < Q_past ω + W_fut ω} := by
    -- Show directly `P {¬ BddAbove (Set.range ...)} = 0` via `measure_exists_partialSum_gt_le`.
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
          have hnot := mt (fun h => h) hω
          rw [bddAbove_def] at hnot; push Not at hnot
          obtain ⟨_, ⟨r, rfl⟩, hgt⟩ := hnot ((N + 1 : ℕ) : ℝ)
          rcases Nat.eq_zero_or_pos r with rfl | hr
          · simp only [Finset.range_zero, Finset.sum_empty] at hgt
            have : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
            linarith
          · exact ⟨r, hr, hgt⟩
        refine (measure_mono hsub2).trans ?_
        refine le_of_forall_pos_le_add fun ε hε => ?_
        rw [zero_add]
        have htend : Tendsto (fun N : ℕ => ENNReal.ofReal (Real.exp (-t * ((N + 1 : ℕ) : ℝ))))
            atTop (𝓝 0) := by
          have h1 : Tendsto (fun N : ℕ => Real.exp (-t * ((N + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
            have h2 : Tendsto (fun N : ℕ => -t * ((N + 1 : ℕ) : ℝ)) atTop atBot :=
              ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
                (tendsto_add_atTop_nat 1)).const_mul_atTop_of_neg (show -t < 0 by linarith)
            exact Real.tendsto_exp_atBot.comp h2
          simpa [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h1
        obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.1 htend ε hε
        refine (measure_mono (Set.iInter_subset _ N)).trans ?_
        refine (measure_exists_partialSum_gt_le hind_Yb hmYb ht (fun k => ?_) _).trans (hN N le_rfl)
        refine (hmgf_sum (t₀ - ((k + 1 : ℕ) : ℝ) * Δ)).trans (ENNReal.ofReal_le_ofReal
          (Real.exp_le_exp.2 (by nlinarith)))
      exact ae_iff.2 hnb
    filter_upwards [hQ_bdd] with ω hbddQ ⟨m_back, hgt⟩
    -- Apply `activeTicks_le_potential_add_jumps` to each `a : Fin m`
    have htel : ∀ a : Fin m,
        ∑ k ∈ Finset.range (m_back + M_fwd),
          activeTickDur (X a ω) Δ (t₀ - (m_back : ℝ) * Δ + (k : ℝ) * Δ)
        ≤ (backlogM (X a ω) (t₀ - (m_back : ℝ) * Δ) + Δ)
          + (∑ k ∈ Finset.range m_back, paddedInc (X a ω) Δ (t₀ - ((k + 1 : ℕ) : ℝ) * Δ))
          + (∑ j ∈ Finset.range M_fwd, paddedInc (X a ω) Δ (t₀ + (j : ℝ) * Δ)) := fun a => by
      have h1 := activeTicks_le_potential_add_jumps ((hEp a).monotone ω) ((hEp a).rightContinuous ω)
        (t₀ - (m_back : ℝ) * Δ) hΔ (m_back + M_fwd)
      have h2 : (if 0 < backlogM (X a ω) (t₀ - (m_back : ℝ) * Δ) then Δ else 0) ≤ Δ := by
        split_ifs <;> linarith
      have hback_eq : ∑ k ∈ Finset.range m_back,
            paddedInc (X a ω) Δ (t₀ - (m_back : ℝ) * Δ + (k : ℝ) * Δ)
          = ∑ k ∈ Finset.range m_back,
            paddedInc (X a ω) Δ (t₀ - ((k + 1 : ℕ) : ℝ) * Δ) := by
        rw [← Finset.sum_range_reflect (fun k => paddedInc (X a ω) Δ (t₀ - ((k + 1 : ℕ) : ℝ) * Δ))
          m_back]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := Finset.mem_range.1 hk
        congr 1
        have hsub : m_back - 1 - k + 1 = m_back - k := by omega
        rw [hsub, Nat.cast_sub hk'.le]; ring
      have hfwd_eq : ∑ j ∈ Finset.range M_fwd,
            paddedInc (X a ω) Δ (t₀ - (m_back : ℝ) * Δ + ((m_back + j : ℕ) : ℝ) * Δ)
          = ∑ j ∈ Finset.range M_fwd, paddedInc (X a ω) Δ (t₀ + (j : ℝ) * Δ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1; push_cast; ring
      have hpad_split : ∑ k ∈ Finset.range (m_back + M_fwd),
            paddedInc (X a ω) Δ (t₀ - (m_back : ℝ) * Δ + (k : ℝ) * Δ)
          = (∑ k ∈ Finset.range m_back, paddedInc (X a ω) Δ (t₀ - ((k + 1 : ℕ) : ℝ) * Δ))
            + (∑ j ∈ Finset.range M_fwd, paddedInc (X a ω) Δ (t₀ + (j : ℝ) * Δ)) := by
        rw [Finset.sum_range_add, hback_eq, hfwd_eq]
      linarith
    have hsum_le : ∑ a : Fin m, ∑ k ∈ Finset.range (m_back + M_fwd),
          activeTickDur (X a ω) Δ (t₀ - (m_back : ℝ) * Δ + (k : ℝ) * Δ)
        ≤ (∑ a : Fin m, backlogM (X a ω) (t₀ - (m_back : ℝ) * Δ)) + (m : ℝ) * Δ
          + (∑ k ∈ Finset.range m_back, Y_back k ω) + W_fut ω := by
      calc _ ≤ ∑ a : Fin m, ((backlogM (X a ω) (t₀ - (m_back : ℝ) * Δ) + Δ)
              + (∑ k ∈ Finset.range m_back, paddedInc (X a ω) Δ (t₀ - ((k + 1 : ℕ) : ℝ) * Δ))
              + (∑ j ∈ Finset.range M_fwd, paddedInc (X a ω) Δ (t₀ + (j : ℝ) * Δ))) :=
            Finset.sum_le_sum fun a _ => htel a
        _ = (∑ a : Fin m, backlogM (X a ω) (t₀ - (m_back : ℝ) * Δ)) + (m : ℝ) * Δ
            + (∑ k ∈ Finset.range m_back, Y_back k ω) + W_fut ω := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, Y_back, W_fut, Y_fwd]
            rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range m_back),
              Finset.sum_comm (s := Finset.univ) (t := Finset.range M_fwd)]
    -- Prove `BddAbove` for `X_sum` at `t₀ - m_back * Δ` directly from `hbddQ`!
    let X_sum : Time → ℝ := fun u => ∑ a : Fin m, X a ω u
    have hXsum_mr :=
      sum_mono_right (fun a => (hEp a).monotone ω) (fun a => (hEp a).rightContinuous ω)
    have hY_dom : ∀ k : ℕ, X_sum (t₀ - (k : ℝ) * Δ) - X_sum (t₀ - ((k + 1 : ℕ) : ℝ) * Δ)
        ≤ Y_back k ω := fun k => by
      dsimp only [X_sum, Y_back]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      have h1 : t₀ - ((k + 1 : ℕ) : ℝ) * Δ + Δ = t₀ - (k : ℝ) * Δ := by push_cast; ring
      dsimp only [paddedInc]; rw [h1]
      split_ifs <;> linarith
    have hbdd_sum : BddAbove {x | ∃ s ≤ t₀ - (m_back : ℝ) * Δ,
        x = X_sum (t₀ - (m_back : ℝ) * Δ) - X_sum s - (t₀ - (m_back : ℝ) * Δ - s)} := by
      obtain ⟨B, hB⟩ := hbddQ
      refine ⟨B + Δ - ∑ k ∈ Finset.range m_back, (Y_back k ω - β * Δ), ?_⟩
      rintro x ⟨s, hst, rfl⟩
      let q : ℝ := t₀ - (m_back : ℝ) * Δ - s
      have hq0 : 0 ≤ q := sub_nonneg.2 hst
      let n : ℕ := Nat.floor (q / Δ)
      have hn_le : (n : ℝ) * Δ ≤ q := (le_div_iff₀ hΔ).1 (Nat.floor_le (div_nonneg hq0 hΔ.le))
      have hq_lt : q < ((n + 1 : ℕ) : ℝ) * Δ := by
        have := (div_lt_iff₀ hΔ).1 (Nat.lt_floor_add_one (q / Δ))
        simpa [Nat.cast_add, Nat.cast_one] using this
      have hle_pt : t₀ - ((m_back + n + 1 : ℕ) : ℝ) * Δ ≤ s := by
        dsimp only [q] at hq_lt; push_cast at hq_lt ⊢; linarith
      have htel_s : X_sum (t₀ - (m_back : ℝ) * Δ) - X_sum s
          ≤ ∑ k ∈ Finset.Ico m_back (m_back + n + 1), Y_back k ω := by
        have h1 := Finset.sum_Ico_sub (f := fun k : ℕ => -X_sum (t₀ - (k : ℝ) * Δ))
          (by omega : m_back ≤ m_back + n + 1)
        have h2 : ∑ k ∈ Finset.Ico m_back (m_back + n + 1),
              (-X_sum (t₀ - ((k + 1 : ℕ) : ℝ) * Δ) - -X_sum (t₀ - (k : ℝ) * Δ))
            = ∑ k ∈ Finset.Ico m_back (m_back + n + 1),
              (X_sum (t₀ - (k : ℝ) * Δ) - X_sum (t₀ - ((k + 1 : ℕ) : ℝ) * Δ)) :=
          Finset.sum_congr rfl fun _ _ => by ring
        calc X_sum (t₀ - (m_back : ℝ) * Δ) - X_sum s
            ≤ X_sum (t₀ - (m_back : ℝ) * Δ) - X_sum (t₀ - ((m_back + n + 1 : ℕ) : ℝ) * Δ) := by
              linarith [hXsum_mr.1 hle_pt]
          _ = ∑ k ∈ Finset.Ico m_back (m_back + n + 1),
                (X_sum (t₀ - (k : ℝ) * Δ) - X_sum (t₀ - ((k + 1 : ℕ) : ℝ) * Δ)) := by linarith
          _ ≤ ∑ k ∈ Finset.Ico m_back (m_back + n + 1), Y_back k ω :=
              Finset.sum_le_sum fun k _ => hY_dom k
      have hB' : ∑ k ∈ Finset.range (m_back + n + 1), (Y_back k ω - β * Δ) ≤ B :=
        hB ⟨m_back + n + 1, rfl⟩
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : m_back ≤ m_back + n + 1)] at hB'
      have hico_eq : ∑ k ∈ Finset.Ico m_back (m_back + n + 1), (Y_back k ω - β * Δ)
          = (∑ k ∈ Finset.Ico m_back (m_back + n + 1), Y_back k ω)
            - β * ((n + 1 : ℕ) : ℝ) * Δ := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
          show m_back + n + 1 - m_back = n + 1 by omega]; ring
      rw [hico_eq] at hB'
      have hdrift : β * ((n + 1 : ℕ) : ℝ) * Δ ≤ q + Δ := by
        push_cast
        have hnΔ : (0 : ℝ) ≤ (n : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg n) hΔ.le
        nlinarith
      dsimp only [q] at hdrift
      linarith
    have hback_le := sum_backlogM_le (fun a => (hEp a).monotone ω)
      (fun a => (hEp a).rightContinuous ω) (t₀ - (m_back : ℝ) * Δ) hbdd_sum
    have hsum_sub : (∑ k ∈ Finset.range m_back, Y_back k ω) - β * ((m_back : ℝ) * Δ)
        = ∑ k ∈ Finset.range m_back, (Y_back k ω - β * Δ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hgt_x : T - (m : ℝ) * Δ - W_fut ω
        < backlogM X_sum (t₀ - (m_back : ℝ) * Δ)
          + ∑ k ∈ Finset.range m_back, (Y_back k ω - β * Δ) := by
      linarith
    obtain ⟨r, -, hr_gt⟩ := backlogM_past_absorb hXsum_mr.1 hXsum_mr.2 t₀ hΔ hβ1 hY_dom m_back
      hgt_x
    have hr_le : ∑ k ∈ Finset.range r, (Y_back k ω - β * Δ) ≤ Q_past ω :=
      le_ciSup hbddQ r
    push_cast
    linarith
  refine (measure_mono_ae hcov).trans ?_
  refine (measure_lindley_add_after_gt_le hind_QW hm_Q hm_W (Real.exp_pos _).le hQ_tail hW_mgf
    (T - ((m + 1 : ℕ) : ℝ) * Δ)).trans_eq ?_
  congr 1
  rw [← Real.exp_add]
  congr 1; ring

end MultiEpisodeDrain

/-! ## Section 2 — `S`-Stride Bernoulli Step-Jitter Excursion Bound -/

section StepJitterStride

/-- **Single-stride i.i.d. Bernoulli excess bound (`measure_stride_bernoulli_excess_le`):**
for any sequence `B : ℤ → Ω → Bool` whose `S` residue classes (`S ≥ 1`) are each `iIndepFun` with
`P {B k = true} ≤ q`, and any `θ > 0`, `β > 0`, `M_fwd : ℕ`,
`P {∃ m_back, T + β * (m_back * Δ) < Δ * ∑ k < m_back + M_fwd, 1_{B k}}` is bounded by the sum
over `S` residue classes via `measure_exists_partialSum_gt_le` and
`measure_lindley_add_after_gt_le`. -/
theorem measure_stride_bernoulli_excess_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : ℕ} (hS : 1 ≤ S) {B : ℤ → Ω → Bool}
    (hmB : ∀ z, Measurable (B z))
    (hind : ∀ r : Fin S, iIndepFun (fun k : ℤ => B (k * (S : ℤ) + (r.1 : ℤ))) P)
    {q : ℝ} (hq0 : 0 ≤ q) (hq : ∀ z, P {ω | B z ω = true} ≤ ENNReal.ofReal q)
    {θ β Δ : ℝ} (hθ : 0 < θ) (hΔ : 0 < Δ) (hβ : 0 < β)
    (hmgf : 1 + q * (Real.exp (θ * ((S : ℝ) * Δ)) - 1) ≤ Real.exp (θ * β * ((S : ℝ) * Δ)))
    (M_fwd : ℕ) (T : ℝ) :
    let K_fwd : ℕ := M_fwd / S + 1
    let ψ_B : ℝ := Real.log (1 + q * (Real.exp (θ * ((S : ℝ) * Δ)) - 1))
    P {ω | ∃ m_back : ℕ,
        T + β * ((m_back : ℝ) * Δ)
          < Δ * ∑ k ∈ Finset.range (m_back + M_fwd),
              if B (-((m_back : ℤ)) + (k : ℤ)) ω = true then (1 : ℝ) else 0}
      ≤ (S : ℝ≥0∞) * ENNReal.ofReal
          (Real.exp ((K_fwd : ℝ) * ψ_B - θ * (T - β * ((S : ℝ) * Δ)))) := by
  intro K_fwd ψ_B
  have hSpos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hSΔ : 0 < (S : ℝ) * Δ := mul_pos hSpos hΔ
  have he1 : 0 ≤ Real.exp (θ * ((S : ℝ) * Δ)) - 1 := sub_nonneg.2 (Real.one_le_exp (by positivity))
  have h1q : 0 < 1 + q * (Real.exp (θ * ((S : ℝ) * Δ)) - 1) := by nlinarith
  -- Single-step MGF of `(S * Δ) * 1_{B z}`: `≤ 1 + q * (exp (θ * S * Δ) - 1) = exp ψ_B`
  have hstep_mgf : ∀ z : ℤ,
      ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * (if B z ω = true then (S : ℝ) * Δ else 0))) ∂P
        ≤ ENNReal.ofReal (Real.exp ψ_B) := fun z => by
    have hpt : ∀ ω,
        ENNReal.ofReal (Real.exp (θ * (if B z ω = true then (S : ℝ) * Δ else 0)))
          = 1 + ENNReal.ofReal (Real.exp (θ * ((S : ℝ) * Δ)) - 1)
              * ({ω' | B z ω' = true}.indicator (1 : Ω → ℝ≥0∞) ω) := fun ω => by
      by_cases hb : B z ω = true
      · simp only [hb, ↓reduceIte, Set.indicator_of_mem (show ω ∈ {ω' | B z ω' = true} from hb),
          Pi.one_apply, mul_one]
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one he1]; congr 1; ring
      · have hbf : B z ω = false := Bool.eq_false_iff.2 hb
        simp [hbf]
    have hmSet : MeasurableSet {ω | B z ω = true} := hmB z (measurableSet_singleton true)
    simp_rw [hpt]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul _ (measurable_one.indicator hmSet), lintegral_indicator_one hmSet]
    calc 1 + ENNReal.ofReal (Real.exp (θ * ((S : ℝ) * Δ)) - 1) * P {ω | B z ω = true}
        ≤ 1 + ENNReal.ofReal (Real.exp (θ * ((S : ℝ) * Δ)) - 1) * ENNReal.ofReal q :=
          add_le_add le_rfl (mul_le_mul_right (hq z) _)
      _ = ENNReal.ofReal (1 + q * (Real.exp (θ * ((S : ℝ) * Δ)) - 1)) := by
          rw [← ENNReal.ofReal_mul he1, mul_comm _ q, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add zero_le_one (mul_nonneg hq0 he1)]
      _ = ENNReal.ofReal (Real.exp ψ_B) := by rw [Real.exp_log h1q]
  -- Cover the event by the union over `r : Fin S` of residue-class excesses!
  let E_r : Fin S → Set Ω := fun r =>
    {ω | ∃ m_r : ℕ,
        T - β * ((S : ℝ) * Δ) + β * ((m_r : ℝ) * ((S : ℝ) * Δ))
          < ∑ j ∈ Finset.range (m_r + K_fwd),
              if B ((-((m_r : ℤ)) + (j : ℤ)) * (S : ℤ) + (r.1 : ℤ)) ω = true
              then (S : ℝ) * Δ else 0}
  have hcov : {ω | ∃ m_back : ℕ,
        T + β * ((m_back : ℝ) * Δ)
          < Δ * ∑ k ∈ Finset.range (m_back + M_fwd),
              if B (-((m_back : ℤ)) + (k : ℤ)) ω = true then (1 : ℝ) else 0}
      ⊆ ⋃ r : Fin S, E_r r := by
    intro ω ⟨m_back, hgt⟩
    by_contra hnone
    simp only [Set.mem_iUnion, not_exists] at hnone
    let m_r : ℕ := m_back / S + 1
    have hm_le : (m_r : ℝ) * ((S : ℝ) * Δ) ≤ (m_back : ℝ) * Δ + (S : ℝ) * Δ := by
      have h1 : (m_back / S) * S ≤ m_back := Nat.div_mul_le_self m_back S
      have h2 : ((m_back / S : ℕ) : ℝ) * (S : ℝ) ≤ (m_back : ℝ) := by exact_mod_cast h1
      dsimp only [m_r]; push_cast; nlinarith
    have hsum_r : ∀ r : Fin S,
        ∑ j ∈ Finset.range (m_r + K_fwd),
          (if B ((-((m_r : ℤ)) + (j : ℤ)) * (S : ℤ) + (r.1 : ℤ)) ω = true then (S : ℝ) * Δ else 0)
        ≤ T - β * ((S : ℝ) * Δ) + β * ((m_r : ℝ) * ((S : ℝ) * Δ)) := fun r =>
      not_lt.1 fun hlt => hnone r ⟨m_r, hlt⟩
    -- Every `z = -m_back + k` (`k < m_back + M_fwd`) lies in `(-m_r + j) * S + r` for some
    -- `j < m_r + K_fwd` and `r : Fin S`!
    let I_all : Finset ℤ :=
      (Finset.range (m_back + M_fwd)).image fun k : ℕ => -((m_back : ℤ)) + (k : ℤ)
    let I_grid : Finset ℤ := Finset.univ.biUnion fun r : Fin S =>
      (Finset.range (m_r + K_fwd)).image fun j : ℕ =>
        (-((m_r : ℤ)) + (j : ℤ)) * (S : ℤ) + (r.1 : ℤ)
    have hI_sub : I_all ⊆ I_grid := by
      intro z hz
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hz
      have hk_lt := Finset.mem_range.1 hk
      let qz : ℤ := (-((m_back : ℤ)) + (k : ℤ)) / (S : ℤ)
      let rz : ℤ := (-((m_back : ℤ)) + (k : ℤ)) % (S : ℤ)
      have hS_int : (0 : ℤ) < (S : ℤ) := by exact_mod_cast hS
      have hrz0 : 0 ≤ rz := Int.emod_nonneg _ hS_int.ne'
      have hrz_lt : rz < (S : ℤ) := Int.emod_lt_of_pos _ hS_int
      have hdiv : qz * (S : ℤ) + rz = -((m_back : ℤ)) + (k : ℤ) := by
        have := Int.mul_ediv_add_emod (-((m_back : ℤ)) + (k : ℤ)) (S : ℤ)
        dsimp only [qz, rz]; linarith
      have hqz_ge : -((m_r : ℤ)) ≤ qz := by
        have : -((m_r : ℤ)) * (S : ℤ) ≤ -((m_back : ℤ)) + (k : ℤ) := by
          have hm1 : m_back < (m_back / S + 1) * S := by
            have := Nat.lt_div_mul_add (a := m_back) (b := S) (by omega); linarith
          have hm2 : (m_back : ℤ) < (m_r : ℤ) * (S : ℤ) := by
            change (m_back : ℤ) < ((m_back / S + 1 : ℕ) : ℤ) * (S : ℤ)
            exact_mod_cast hm1
          linarith [Nat.cast_nonneg (α := ℤ) k]
        have := Int.ediv_le_ediv hS_int this
        rwa [Int.mul_ediv_cancel _ hS_int.ne'] at this
      have hqz_lt : qz < (K_fwd : ℤ) := by
        have hk1 : -((m_back : ℤ)) + (k : ℤ) < (K_fwd : ℤ) * (S : ℤ) := by
          have hm1 : M_fwd < (M_fwd / S + 1) * S := by
            have := Nat.lt_div_mul_add (a := M_fwd) (b := S) (by omega); linarith
          have hm2 : (M_fwd : ℤ) < (K_fwd : ℤ) * (S : ℤ) := by exact_mod_cast hm1
          omega
        by_contra hge; push Not at hge
        have : (K_fwd : ℤ) * (S : ℤ) ≤ qz * (S : ℤ) := Int.mul_le_mul_of_nonneg_right hge hS_int.le
        omega
      let rFin : Fin S := ⟨rz.toNat, by omega⟩
      let jNat : ℕ := (qz + (m_r : ℤ)).toNat
      refine Finset.mem_biUnion.2 ⟨rFin, Finset.mem_univ _, Finset.mem_image.2 ⟨jNat, ?_, ?_⟩⟩
      · exact Finset.mem_range.2 (by omega)
      · have hj_eq : -((m_r : ℤ)) + (jNat : ℤ) = qz := by
          have := Int.toNat_of_nonneg (show 0 ≤ qz + (m_r : ℤ) by omega); omega
        have hr_eq : (rFin.1 : ℤ) = rz := Int.toNat_of_nonneg hrz0
        rw [hj_eq, hr_eq, hdiv]
    have hsum_all_eq : Δ * ∑ k ∈ Finset.range (m_back + M_fwd),
          (if B (-((m_back : ℤ)) + (k : ℤ)) ω = true then (1 : ℝ) else 0)
        = ∑ z ∈ I_all, (if B z ω = true then Δ else 0) := by
      rw [Finset.sum_image (fun _ _ _ _ h => by omega), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    have hsum_grid_le : ∑ z ∈ I_grid, (if B z ω = true then Δ else 0)
        ≤ (1 / (S : ℝ)) * ∑ r : Fin S, ∑ j ∈ Finset.range (m_r + K_fwd),
            (if B ((-((m_r : ℤ)) + (j : ℤ)) * (S : ℤ) + (r.1 : ℤ)) ω = true
             then (S : ℝ) * Δ else 0) := by
      have h1 : ∑ z ∈ I_grid, (if B z ω = true then Δ else 0)
          = ∑ r : Fin S, ∑ z ∈ (Finset.range (m_r + K_fwd)).image
              (fun j : ℕ => (-((m_r : ℤ)) + (j : ℤ)) * (S : ℤ) + (r.1 : ℤ)),
              (if B z ω = true then Δ else 0) := by
        refine Finset.sum_biUnion fun r₁ _ r₂ _ hne => Finset.disjoint_left.2 fun z hz₁ hz₂ => ?_
        obtain ⟨j₁, -, rfl⟩ := Finset.mem_image.1 hz₁
        obtain ⟨j₂, -, heq⟩ := Finset.mem_image.1 hz₂
        have hmod : (((-((m_r : ℤ)) + (j₁ : ℤ)) * (S : ℤ) + (r₁.1 : ℤ)) % (S : ℤ))
            = (((-((m_r : ℤ)) + (j₂ : ℤ)) * (S : ℤ) + (r₂.1 : ℤ)) % (S : ℤ)) :=
          congrArg (· % (S : ℤ)) heq.symm
        rw [Int.mul_add_emod_self_right, Int.mul_add_emod_self_right,
          Int.emod_eq_of_lt (by omega) (by exact_mod_cast r₁.2),
          Int.emod_eq_of_lt (by omega) (by exact_mod_cast r₂.2)] at hmod
        exact hne (Fin.ext (by omega))
      refine le_of_eq (h1.trans ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_image (fun j₁ _ j₂ _ h => by
        have hS0 : (S : ℤ) ≠ 0 := by exact_mod_cast (show S ≠ 0 by omega)
        have hmul : (-((m_r : ℤ)) + (j₁ : ℤ)) * (S : ℤ) = (-((m_r : ℤ)) + (j₂ : ℤ)) * (S : ℤ) := by
          omega
        have := mul_right_cancel₀ hS0 hmul; omega), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · field_simp [hSpos.ne']
      · simp
    have hle1 : ∑ z ∈ I_all, (if B z ω = true then Δ else 0)
        ≤ ∑ z ∈ I_grid, (if B z ω = true then Δ else 0) :=
      Finset.sum_le_sum_of_subset_of_nonneg hI_sub fun _ _ _ => by split_ifs <;> linarith
    have hsum_tot : ∑ r : Fin S, ∑ j ∈ Finset.range (m_r + K_fwd),
          (if B ((-((m_r : ℤ)) + (j : ℤ)) * (S : ℤ) + (r.1 : ℤ)) ω = true
           then (S : ℝ) * Δ else 0)
        ≤ (S : ℝ) * (T - β * ((S : ℝ) * Δ) + β * ((m_r : ℝ) * ((S : ℝ) * Δ))) := by
      calc _ ≤ ∑ _r : Fin S, (T - β * ((S : ℝ) * Δ) + β * ((m_r : ℝ) * ((S : ℝ) * Δ))) :=
            Finset.sum_le_sum fun r _ => hsum_r r
        _ = (S : ℝ) * (T - β * ((S : ℝ) * Δ) + β * ((m_r : ℝ) * ((S : ℝ) * Δ))) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcomb : Δ * ∑ k ∈ Finset.range (m_back + M_fwd),
          (if B (-((m_back : ℤ)) + (k : ℤ)) ω = true then (1 : ℝ) else 0)
        ≤ T - β * ((S : ℝ) * Δ) + β * ((m_r : ℝ) * ((S : ℝ) * Δ)) := by
      have hdiv : (1 / (S : ℝ)) * ((S : ℝ) * (T - β * ((S : ℝ) * Δ)
            + β * ((m_r : ℝ) * ((S : ℝ) * Δ))))
          = T - β * ((S : ℝ) * Δ) + β * ((m_r : ℝ) * ((S : ℝ) * Δ)) := by
        field_simp [hSpos.ne']
      calc _ = ∑ z ∈ I_all, (if B z ω = true then Δ else 0) := hsum_all_eq
        _ ≤ ∑ z ∈ I_grid, (if B z ω = true then Δ else 0) := hle1
        _ ≤ (1 / (S : ℝ)) * ∑ r : Fin S, _ := hsum_grid_le
        _ ≤ (1 / (S : ℝ)) * ((S : ℝ) * (T - β * ((S : ℝ) * Δ)
              + β * ((m_r : ℝ) * ((S : ℝ) * Δ)))) :=
            mul_le_mul_of_nonneg_left hsum_tot (by positivity)
        _ = T - β * ((S : ℝ) * Δ) + β * ((m_r : ℝ) * ((S : ℝ) * Δ)) := hdiv
    nlinarith
  -- Bound each residue class `E_r r` via martingale Chernoff + Tonelli convolution
  have hEr_le : ∀ r : Fin S,
      P (E_r r) ≤ ENNReal.ofReal (Real.exp ((K_fwd : ℝ) * ψ_B - θ * (T - β * ((S : ℝ) * Δ)))) := by
    intro r
    let Xr : ℤ → Ω → ℝ := fun k ω =>
      if B (k * (S : ℤ) + (r.1 : ℤ)) ω = true then (S : ℝ) * Δ else 0
    have hmXr : ∀ k, Measurable (Xr k) := fun k =>
      Measurable.ite (hmB _ (measurableSet_singleton true)) measurable_const measurable_const
    have hindXr : iIndepFun Xr P :=
      (hind r).comp (fun _ b => if b = true then (S : ℝ) * Δ else 0)
        (fun _ => Measurable.of_discrete)
    let Yb : ℕ → Ω → ℝ := fun k => Xr (-((k + 1 : ℕ) : ℤ))
    let Yf : ℕ → Ω → ℝ := fun j => Xr (j : ℤ)
    have hindYb : iIndepFun Yb P :=
      hindXr.precomp (fun _ _ (h : -((_ + 1 : ℕ) : ℤ) = -((_ + 1 : ℕ) : ℤ)) => by omega)
    let Qr : Ω → ℝ := fun ω => ⨆ n : ℕ, ∑ k ∈ Finset.range n, (Yb k ω - β * ((S : ℝ) * Δ))
    let Wr : Ω → ℝ := fun ω => ∑ j ∈ Finset.range K_fwd, Yf j ω
    have hmQr : Measurable Qr :=
      Measurable.iSup fun n => Finset.measurable_sum _ fun k _ => (hmXr _).sub measurable_const
    have hmWr : Measurable Wr := Finset.measurable_sum _ fun j _ => hmXr _
    have hindQW : IndepFun Qr Wr P := by
      have hdisj : Disjoint ({k : ℤ | k < 0} : Set ℤ) ({k : ℤ | 0 ≤ k} : Set ℤ) :=
        Set.disjoint_left.2 fun k (h1 : k < 0) (h2 : 0 ≤ k) => not_le.2 h1 h2
      have hsup := indep_iSup_of_disjoint (fun k => (hmXr k).comap_le)
        ((iIndepFun_iff_iIndep _ _ _).1 hindXr) hdisj
      have hQle : MeasurableSpace.comap Qr inferInstance
          ≤ ⨆ k ∈ ({k : ℤ | k < 0} : Set ℤ), MeasurableSpace.comap (Xr k) inferInstance :=
        measurable_iff_comap_le.1 (Measurable.iSup fun n => Finset.measurable_sum _ fun k _ =>
          (Measurable.of_comap_le (le_iSup₂_of_le (-((k + 1 : ℕ) : ℤ))
            (show (-((k + 1 : ℕ) : ℤ)) ∈ {k : ℤ | k < 0} by simp only [Set.mem_ofPred_eq]; omega)
            le_rfl)).sub measurable_const)
      have hWle : MeasurableSpace.comap Wr inferInstance
          ≤ ⨆ k ∈ ({k : ℤ | 0 ≤ k} : Set ℤ), MeasurableSpace.comap (Xr k) inferInstance :=
        measurable_iff_comap_le.1 (Finset.measurable_sum _ fun j _ =>
          Measurable.of_comap_le (le_iSup₂_of_le (j : ℤ)
            (show (j : ℤ) ∈ {k : ℤ | 0 ≤ k} by simp only [Set.mem_ofPred_eq]; omega) le_rfl))
      exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hsup hQle) hWle
    have hQr_tail : ∀ x : ℝ, P {ω | x < Qr ω} ≤ ENNReal.ofReal (Real.exp (-θ * x)) := fun x => by
      by_cases hx0 : x ≤ 0
      · refine prob_le_one.trans ?_
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by nlinarith))
      · push Not at hx0
        have hsub' : {ω | x < Qr ω}
            ⊆ {ω | ∃ n ≥ 1,
                x < ∑ k ∈ Finset.range n, (Yb k ω - β * ((S : ℝ) * Δ))} := fun ω hω => by
          obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup (show x < ⨆ n : ℕ,
            ∑ k ∈ Finset.range n, (Yb k ω - β * ((S : ℝ) * Δ)) from hω)
          rcases Nat.eq_zero_or_pos n with rfl | hn'
          · simp only [Finset.range_zero, Finset.sum_empty] at hn; linarith
          · exact ⟨n, hn', hn⟩
        refine (measure_mono hsub').trans (measure_exists_partialSum_gt_le hindYb (fun k => hmXr _)
          hθ (fun k => ?_) x)
        refine (hstep_mgf _).trans (ENNReal.ofReal_le_ofReal ?_)
        rw [Real.exp_log h1q]
        simpa [mul_assoc] using hmgf
    have hWr_mgf : ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * Wr ω)) ∂P
        ≤ ENNReal.ofReal (Real.exp ((K_fwd : ℝ) * ψ_B)) := by
      have hinj : Function.Injective (fun j : ℕ => (j : ℤ)) :=
        fun a b h => by dsimp only at h; omega
      have hind_Yf : iIndepFun (fun j ω => ENNReal.ofReal (Real.exp (θ * Yf j ω))) P :=
        (hindXr.precomp hinj).comp
          (fun _ y => ENNReal.ofReal (Real.exp (θ * y)))
          (fun _ => ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
            (measurable_const.mul measurable_id)))
      have hprod_W : ∀ ω, ENNReal.ofReal (Real.exp (θ * Wr ω))
          = ∏ j ∈ Finset.range K_fwd, ENNReal.ofReal (Real.exp (θ * Yf j ω)) := fun ω => by
        dsimp only [Wr]
        rw [Finset.mul_sum, Real.exp_sum,
          ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
      simp_rw [hprod_W]
      rw [lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range K_fwd) _ hind_Yf
        (fun j => ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (measurable_const.mul (hmXr _))))]
      calc ∏ j ∈ Finset.range K_fwd, ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * Yf j ω)) ∂P
          ≤ ∏ _j ∈ Finset.range K_fwd, ENNReal.ofReal (Real.exp ψ_B) :=
            Finset.prod_le_prod fun j _ => hstep_mgf _
        _ = ENNReal.ofReal (Real.exp ψ_B) ^ K_fwd := by
            rw [Finset.prod_const, Finset.card_range]
        _ = ENNReal.ofReal (Real.exp ((K_fwd : ℝ) * ψ_B)) := by
            rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul]
    -- Almost surely `Qr` is `BddAbove`, giving `E_r r ≤ᵐ {T - β * S * Δ < Qr + Wr}`
    have hQr_bdd : ∀ᵐ ω ∂P, BddAbove (Set.range fun n : ℕ =>
        ∑ k ∈ Finset.range n, (Yb k ω - β * ((S : ℝ) * Δ))) := by
      have hnb : P {ω | ¬ BddAbove (Set.range fun n : ℕ =>
          ∑ k ∈ Finset.range n, (Yb k ω - β * ((S : ℝ) * Δ)))} = 0 := by
        refine le_antisymm ?_ bot_le
        have hsub2 : {ω | ¬ BddAbove (Set.range fun n : ℕ =>
              ∑ k ∈ Finset.range n, (Yb k ω - β * ((S : ℝ) * Δ)))}
            ⊆ ⋂ N : ℕ, {ω | ∃ n ≥ 1, ((N + 1 : ℕ) : ℝ)
              < ∑ k ∈ Finset.range n, (Yb k ω - β * ((S : ℝ) * Δ))} := by
          intro ω hω
          refine Set.mem_iInter.2 fun N => ?_
          have hnot : ¬ BddAbove (Set.range fun n : ℕ =>
              ∑ k ∈ Finset.range n, (Yb k ω - β * ((S : ℝ) * Δ))) := hω
          rw [bddAbove_def] at hnot; push Not at hnot
          obtain ⟨_, ⟨n, rfl⟩, hgt⟩ := hnot ((N + 1 : ℕ) : ℝ)
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · simp only [Finset.range_zero, Finset.sum_empty] at hgt
            exact absurd hgt (not_lt.2 (by positivity))
          · exact ⟨n, hn, hgt⟩
        refine (measure_mono hsub2).trans (le_of_forall_pos_le_add fun ε hε => ?_)
        rw [zero_add]
        have htend : Tendsto (fun N : ℕ => ENNReal.ofReal (Real.exp (-θ * ((N + 1 : ℕ) : ℝ))))
            atTop (𝓝 0) := by
          have h1 : Tendsto (fun N : ℕ => Real.exp (-θ * ((N + 1 : ℕ) : ℝ))) atTop (𝓝 0) :=
            Real.tendsto_exp_atBot.comp
              (((tendsto_natCast_atTop_atTop (R := ℝ)).comp
                (tendsto_add_atTop_nat 1)).const_mul_atTop_of_neg (show -θ < 0 by linarith))
          simpa [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h1
        obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.1 htend ε hε
        refine (measure_mono (Set.iInter_subset _ N)).trans ?_
        refine (measure_exists_partialSum_gt_le hindYb (fun k => hmXr _) hθ
          (fun k => ?_) _).trans (hN N le_rfl)
        refine (hstep_mgf _).trans (ENNReal.ofReal_le_ofReal ?_)
        rw [Real.exp_log h1q]; simpa [mul_assoc] using hmgf
      exact ae_iff.2 hnb
    have hEr_sub : E_r r ≤ᵐ[P] {ω | T - β * ((S : ℝ) * Δ) < Qr ω + Wr ω} := by
      filter_upwards [hQr_bdd] with ω hbdd ⟨m_r, hgt⟩
      rw [Finset.sum_range_add] at hgt
      have hback_eq : ∑ j ∈ Finset.range m_r,
            (if B ((-((m_r : ℤ)) + (j : ℤ)) * (S : ℤ) + (r.1 : ℤ)) ω = true
             then (S : ℝ) * Δ else 0)
          = ∑ k ∈ Finset.range m_r, Yb k ω := by
        rw [← Finset.sum_range_reflect (fun k => Yb k ω) m_r]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := Finset.mem_range.1 hj
        dsimp only [Yb, Xr]
        have heq : -((m_r : ℤ)) + (j : ℤ) = -(((m_r - 1 - j + 1 : ℕ) : ℤ)) := by omega
        rw [heq]
      have hfwd_eq : ∑ j ∈ Finset.range K_fwd,
            (if B ((-((m_r : ℤ)) + ((m_r + j : ℕ) : ℤ)) * (S : ℤ) + (r.1 : ℤ)) ω = true
             then (S : ℝ) * Δ else 0)
          = Wr ω := by
        dsimp only [Wr, Yf, Xr]
        refine Finset.sum_congr rfl fun j _ => ?_
        have heq : -((m_r : ℤ)) + ((m_r + j : ℕ) : ℤ) = (j : ℤ) := by omega
        rw [heq]
      rw [hback_eq, hfwd_eq] at hgt
      have hsub_eq : (∑ k ∈ Finset.range m_r, Yb k ω) - β * ((m_r : ℝ) * ((S : ℝ) * Δ))
          = ∑ k ∈ Finset.range m_r, (Yb k ω - β * ((S : ℝ) * Δ)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      have hle_Q : ∑ k ∈ Finset.range m_r, (Yb k ω - β * ((S : ℝ) * Δ)) ≤ Qr ω :=
        le_ciSup hbdd m_r
      linarith
    refine (measure_mono_ae hEr_sub).trans ?_
    refine (measure_lindley_add_after_gt_le hindQW hmQr hmWr (Real.exp_pos _).le hQr_tail hWr_mgf
      (T - β * ((S : ℝ) * Δ))).trans_eq ?_
    congr 1; rw [← Real.exp_add]; congr 1; ring
  calc P _
      ≤ P (⋃ r : Fin S, E_r r) := measure_mono hcov
    _ ≤ ∑ r : Fin S, P (E_r r) := measure_iUnion_fintype_le P E_r
    _ ≤ ∑ _r : Fin S,
          ENNReal.ofReal (Real.exp ((K_fwd : ℝ) * ψ_B - θ * (T - β * ((S : ℝ) * Δ)))) :=
        Finset.sum_le_sum fun r _ => hEr_le r
    _ = (S : ℝ≥0∞) * ENNReal.ofReal
          (Real.exp ((K_fwd : ℝ) * ψ_B - θ * (T - β * ((S : ℝ) * Δ)))) := by
        simp [Finset.sum_const, nsmul_eq_mul]

end StepJitterStride

end Unisono.Solutions.Adaptive
