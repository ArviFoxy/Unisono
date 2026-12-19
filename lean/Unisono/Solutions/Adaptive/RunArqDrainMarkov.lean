/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunArqDrainSup

/-!
# Single-Component Redrawn Exponential Global Tail and 2×2 Markov MGF

Two self-contained bounds for a single `Redrawn` exponential process `(C, L)` with
`C ~ EpisodeProcess r (Measure.dirac 1)` and independent i.i.d. `L ~ Exp(a)`:

1. **`measure_sup_redrawn1_gt_le`**: global union bound over `[t₁, t₂]`,
   `P {ω | ∃ t ∈ [t₁, t₂], d < L ω ⌊C ω t⌋} ≤ ofReal ((1 + r * (t₂ - t₁)) * exp (-a * d))`.
2. **`lintegral_exp_redrawn1_markov_le`**: exact 2×2 Markov transition-matrix Perron-Frobenius MGF
   bound over non-overlapping windows `[u₀ + k * step, u₀ + k * step + W]` (`0 ≤ W ≤ step`),
   valid for any explicit right super-eigenvector `(v₀, v₁, ρ)` of `redrawn1MarkovMat`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
open Unisono.Spec Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

section Redrawn1Markov

private theorem lintegral_mul_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hind : IndepFun f g P) :
    ∫⁻ ω, f ω * g ω ∂P = (∫⁻ ω, f ω ∂P) * (∫⁻ ω, g ω ∂P) :=
  lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hf hg hind

private theorem sumLaw_dirac_one (n : ℕ) :
    GenerativeWorld.sumLaw (Measure.dirac (1 : ℝ)) n = Measure.dirac (n : ℝ) := by
  induction n with
  | zero => simp [GenerativeWorld.sumLaw]
  | succ n ih =>
    simp only [GenerativeWorld.sumLaw, ih, Measure.dirac_conv_dirac, Nat.cast_add, Nat.cast_one]

private theorem episode_dirac_ae_nat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r : ℝ} {C : Ω → Time → ℝ}
    (hEp : EpisodeProcess r (Measure.dirac 1) C P) {s t : Time} (hst : s ≤ t) :
    ∀ᵐ ω ∂P, ∃ n : ℕ, C ω t - C ω s = (n : ℝ) := by
  have hlaw := hEp.law s t hst
  let S : Set ℝ := Set.range (fun n : ℕ => (n : ℝ))
  have hmS : MeasurableSet S := Set.Countable.measurableSet (Set.countable_range _)
  let cnt : ℝ≥0 := Real.toNNReal (r * (t - s))
  have hS1 : GenerativeWorld.pauseLaw cnt (Measure.dirac 1) S = 1 := by
    unfold GenerativeWorld.pauseLaw
    rw [Measure.sum_apply _ hmS]
    have hterm : ∀ n : ℕ, (poissonMeasure cnt {n}
        • GenerativeWorld.sumLaw (Measure.dirac 1) n) S
        = poissonMeasure cnt {n} := fun n => by
      rw [smul_apply, smul_eq_mul, sumLaw_dirac_one, Measure.dirac_apply' _ hmS,
        Set.indicator_of_mem (show (n : ℝ) ∈ S from ⟨n, rfl⟩), Pi.one_apply, mul_one]
    simp_rw [hterm]
    exact tsum_poissonMeasure_singleton cnt
  have hcomp : GenerativeWorld.pauseLaw cnt (Measure.dirac 1) Sᶜ = 0 := by
    rw [prob_compl_eq_zero_iff hmS]; exact hS1
  rw [ae_iff]
  have hpre : {ω | ¬ ∃ n : ℕ, C ω t - C ω s = (n : ℝ)} = (fun ω => C ω t - C ω s) ⁻¹' Sᶜ := by
    ext ω; simp [S, eq_comm]
  rw [hpre, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hmS.compl, hlaw.map_eq]
  exact hcomp

private theorem episode_dirac_ae_int {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r : ℝ} {C : Ω → Time → ℝ}
    (hEp : EpisodeProcess r (Measure.dirac 1) C P) (t : Time) :
    ∀ᵐ ω ∂P, ∃ z : ℤ, C ω t = (z : ℝ) := by
  rcases le_total 0 t with ht | ht
  · filter_upwards [episode_dirac_ae_nat hEp ht] with ω ⟨n, hn⟩
    rw [hEp.zero ω, sub_zero] at hn
    exact ⟨(n : ℤ), by simpa using hn⟩
  · filter_upwards [episode_dirac_ae_nat hEp ht] with ω ⟨n, hn⟩
    rw [hEp.zero ω, zero_sub] at hn
    exact ⟨-(n : ℤ), by push_cast; linarith⟩

/-- **Global union bound for a single `Redrawn` exponential (`measure_sup_redrawn1_gt_le`):**
for `C ~ EpisodeProcess r (dirac 1)` and independent i.i.d. `L ~ Exp(a)` (`0 < a`),
`P {ω | ∃ t ∈ [t₁, t₂], d < L ω ⌊C ω t⌋} ≤ ofReal ((1 + r * (t₂ - t₁)) * exp (-a * d))`. -/
theorem measure_sup_redrawn1_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {C : Ω → Time → ℝ} {L : Ω → ℤ → ℝ} {r a d : ℝ}
    (hr : 0 ≤ r) (ha : 0 < a) (hd : 0 ≤ d)
    (hmC : Measurable C) (_hmL : Measurable L)
    (hC_ep : EpisodeProcess r (Measure.dirac 1) C P)
    (hL_law : ∀ z, HasLaw (fun ω => L ω z) (expMeasure a) P)
    (hind_CL : IndepFun C L P) {t₁ t₂ : Time} (ht : t₁ ≤ t₂) :
    P {ω | ∃ t ∈ Set.Icc t₁ t₂, d < L ω ⌊C ω t⌋}
      ≤ ENNReal.ofReal ((1 + r * (t₂ - t₁)) * Real.exp (-a * d)) := by
  let G : Ω → ℤ × ℤ := fun ω => (⌊C ω t₁⌋, ⌊C ω t₂⌋)
  have hmG_C : Measurable fun f : Time → ℝ => (⌊f t₁⌋, ⌊f t₂⌋) :=
    (Int.measurable_floor.comp (measurable_pi_apply t₁)).prodMk
      (Int.measurable_floor.comp (measurable_pi_apply t₂))
  have hmG : Measurable G := hmG_C.comp hmC
  have hind_GL : IndepFun G L P := hind_CL.comp hmG_C measurable_id
  have hcov : {ω | ∃ t ∈ Set.Icc t₁ t₂, d < L ω ⌊C ω t⌋}
      ⊆ ⋃ g : ℤ × ℤ, {ω | G ω = g}
          ∩ {ω | ∃ k ∈ Finset.range ((g.2 - g.1).toNat + 1), d < L ω (g.1 + (k : ℤ))} := by
    intro ω ⟨t, ⟨ht1, ht2⟩, hlt⟩
    refine Set.mem_iUnion.2 ⟨G ω, rfl, ?_⟩
    have hle1 : ⌊C ω t₁⌋ ≤ ⌊C ω t⌋ := Int.floor_mono (hC_ep.monotone ω ht1)
    have hle2 : ⌊C ω t⌋ ≤ ⌊C ω t₂⌋ := Int.floor_mono (hC_ep.monotone ω ht2)
    let k : ℕ := (⌊C ω t⌋ - ⌊C ω t₁⌋).toNat
    have hk_eq : ⌊C ω t₁⌋ + (k : ℤ) = ⌊C ω t⌋ := by
      dsimp only [k]; rw [Int.toNat_of_nonneg (by omega)]; ring
    have hk_lt : k < (⌊C ω t₂⌋ - ⌊C ω t₁⌋).toNat + 1 := by omega
    exact ⟨k, Finset.mem_range.2 hk_lt, by rwa [hk_eq]⟩
  have hterm : ∀ g : ℤ × ℤ,
      P ({ω | G ω = g}
          ∩ {ω | ∃ k ∈ Finset.range ((g.2 - g.1).toNat + 1), d < L ω (g.1 + (k : ℤ))})
        ≤ P {ω | G ω = g} * ENNReal.ofReal ((((g.2 - g.1).toNat + 1 : ℕ) : ℝ)
            * Real.exp (-a * d)) := by
    intro g
    let E_L : Set (ℤ → ℝ) := {f | ∃ k ∈ Finset.range ((g.2 - g.1).toNat + 1), d < f (g.1 + (k : ℤ))}
    have hmEL : MeasurableSet E_L := by
      have heq : E_L = ⋃ k ∈ Finset.range ((g.2 - g.1).toNat + 1),
          {f : ℤ → ℝ | d < f (g.1 + (k : ℤ))} := by ext f; simp [E_L]
      rw [heq]
      exact Finset.measurableSet_biUnion _ fun k _ =>
        measurableSet_lt measurable_const (measurable_pi_apply _)
    have hsplit := indepFun_iff_measure_inter_preimage_eq_mul.1 hind_GL {g} E_L
      (measurableSet_singleton g) hmEL
    change P (G ⁻¹' {g} ∩ L ⁻¹' E_L) ≤ _
    rw [hsplit]
    refine mul_le_mul_right ?_ _
    have hcov2 : L ⁻¹' E_L = ⋃ k ∈ Finset.range ((g.2 - g.1).toNat + 1),
        {ω | d < L ω (g.1 + (k : ℤ))} := by ext ω; simp [E_L]
    rw [hcov2]
    calc P (⋃ k ∈ Finset.range ((g.2 - g.1).toNat + 1), {ω | d < L ω (g.1 + (k : ℤ))})
        ≤ ∑ k ∈ Finset.range ((g.2 - g.1).toNat + 1), P {ω | d < L ω (g.1 + (k : ℤ))} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ Finset.range ((g.2 - g.1).toNat + 1), ENNReal.ofReal (Real.exp (-a * d)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hlaw := hL_law (g.1 + (k : ℤ))
          have hpre : {ω | d < L ω (g.1 + (k : ℤ))}
              = (fun ω => L ω (g.1 + (k : ℤ))) ⁻¹' Set.Ioi d := rfl
          rw [hpre, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Ioi,
            hlaw.map_eq, expMeasure_Ioi_eq ha hd]
      _ = ENNReal.ofReal ((((g.2 - g.1).toNat + 1 : ℕ) : ℝ) * Real.exp (-a * d)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  let wG : ℤ × ℤ → ℝ≥0∞ := fun g =>
    ENNReal.ofReal ((((g.2 - g.1).toNat + 1 : ℕ) : ℝ) * Real.exp (-a * d))
  have hsum_eq : ∑' g : ℤ × ℤ, P {ω | G ω = g} * wG g = ∫⁻ ω, wG (G ω) ∂P := by
    have hdisj : Pairwise fun g₁ g₂ : ℤ × ℤ => Disjoint (G ⁻¹' {g₁}) (G ⁻¹' {g₂}) :=
      fun _ _ hne => Set.disjoint_left.2 fun _ h1 h2 => hne (h1.symm.trans h2)
    have huniv : (⋃ g : ℤ × ℤ, G ⁻¹' {g}) = Set.univ := by ext ω; simp
    rw [← setLIntegral_univ, ← huniv, lintegral_iUnion (fun g => hmG (measurableSet_singleton g))
      hdisj]
    refine tsum_congr fun g => ?_
    rw [setLIntegral_congr_fun (hmG (measurableSet_singleton g)) (g := fun _ => wG g)
        (fun ω (hω : G ω = g) => by rw [hω]), setLIntegral_const, mul_comm]; rfl
  have hae_eq : ∀ᵐ ω ∂P,
      wG (G ω) = ENNReal.ofReal ((((⌊C ω t₂ - C ω t₁⌋.toNat + 1 : ℕ) : ℝ))
        * Real.exp (-a * d)) := by
    filter_upwards [episode_dirac_ae_int hC_ep t₁, episode_dirac_ae_nat hC_ep ht] with ω
      ⟨z₁, hz₁⟩ ⟨n, hn⟩
    have hz₂ : C ω t₂ = ((z₁ + (n : ℤ) : ℤ) : ℝ) := by push_cast; linarith
    dsimp only [wG, G]
    rw [hn, hz₁, hz₂, Int.floor_intCast, Int.floor_intCast, Int.floor_natCast,
      show z₁ + (n : ℤ) - z₁ = (n : ℤ) by ring]
  have hlint_le : ∫⁻ ω, ENNReal.ofReal ((((⌊C ω t₂ - C ω t₁⌋.toNat + 1 : ℕ) : ℝ))
        * Real.exp (-a * d)) ∂P
      ≤ ENNReal.ofReal ((1 + r * (t₂ - t₁)) * Real.exp (-a * d)) := by
    have hlaw := hC_ep.law t₁ t₂ ht
    let f : ℝ → ℝ≥0∞ := fun x =>
      ((⌊x⌋.toNat + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-a * d))
    have hmf : Measurable f :=
      ((measurable_from_top (f := fun z : ℤ => ((z.toNat + 1 : ℕ) : ℝ≥0∞))).comp
        Int.measurable_floor).mul measurable_const
    have hpt : ∀ ω, ENNReal.ofReal ((((⌊C ω t₂ - C ω t₁⌋.toNat + 1 : ℕ) : ℝ))
          * Real.exp (-a * d)) = f (C ω t₂ - C ω t₁) := fun ω => by
      dsimp only [f]; rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    simp_rw [hpt]
    rw [← lintegral_map' hmf.aemeasurable hlaw.aemeasurable, hlaw.map_eq,
      GenerativeWorld.pauseLaw, lintegral_sum_measure]
    have htn : ∀ n : ℕ, ∫⁻ x, f x ∂(poissonMeasure (Real.toNNReal (r * (t₂ - t₁))) {n}
          • GenerativeWorld.sumLaw (Measure.dirac 1) n)
        = poissonMeasure (Real.toNNReal (r * (t₂ - t₁))) {n}
          * ((n + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-a * d)) := fun n => by
      rw [lintegral_smul_measure, smul_eq_mul, sumLaw_dirac_one, lintegral_dirac' _ hmf]
      dsimp only [f]; rw [Int.floor_natCast, Int.toNat_natCast, mul_assoc]
    simp_rw [htn]
    rw [ENNReal.tsum_mul_right]
    have hpoi := lintegral_poisson_add_one (Real.toNNReal (r * (t₂ - t₁)))
    rw [lintegral_countable'] at hpoi
    have hrew : ∑' n : ℕ, poissonMeasure (Real.toNNReal (r * (t₂ - t₁))) {n} * ((n + 1 : ℕ) : ℝ≥0∞)
        = ENNReal.ofReal (1 + r * (t₂ - t₁)) := by
      calc ∑' n : ℕ, poissonMeasure (Real.toNNReal (r * (t₂ - t₁))) {n} * ((n + 1 : ℕ) : ℝ≥0∞)
          = ∑' n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) * poissonMeasure (Real.toNNReal (r * (t₂ - t₁))) {n} :=
            tsum_congr fun n => mul_comm _ _
        _ = ENNReal.ofReal (1 + (Real.toNNReal (r * (t₂ - t₁)) : ℝ)) := hpoi
        _ = ENNReal.ofReal (1 + r * (t₂ - t₁)) := by
            rw [Real.coe_toNNReal _ (mul_nonneg hr (sub_nonneg.2 ht))]
    rw [hrew, ← ENNReal.ofReal_mul (by nlinarith)]
  calc P {ω | ∃ t ∈ Set.Icc t₁ t₂, d < L ω ⌊C ω t⌋}
      ≤ ∑' g : ℤ × ℤ, P ({ω | G ω = g}
          ∩ {ω | ∃ k ∈ Finset.range ((g.2 - g.1).toNat + 1), d < L ω (g.1 + (k : ℤ))}) :=
        (measure_mono hcov).trans (measure_iUnion_le _)
    _ ≤ ∑' g : ℤ × ℤ, P {ω | G ω = g} * wG g := tsum_le_tsum hterm
    _ = ∫⁻ ω, wG (G ω) ∂P := hsum_eq
    _ = ∫⁻ ω, ENNReal.ofReal ((((⌊C ω t₂ - C ω t₁⌋.toNat + 1 : ℕ) : ℝ))
          * Real.exp (-a * d)) ∂P := lintegral_congr_ae hae_eq
    _ ≤ ENNReal.ofReal ((1 + r * (t₂ - t₁)) * Real.exp (-a * d)) := hlint_le

/-- Elementary convexity of `t ↦ exp (-t)`: for `0 ≤ x` and `0 ≤ p ≤ 1`,
`exp (-x * p) ≤ (1 - p) + p * exp (-x)`. -/
private theorem exp_neg_mul_le_linear {x p : ℝ} (hx : 0 ≤ x) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Real.exp (-x * p) ≤ (1 - p) + p * Real.exp (-x) := by
  let f : ℝ → ℝ := fun t => (1 - p) + p * Real.exp (-t) - Real.exp (-t * p)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ deriv f t := by
    intro t ht
    have ht0 : 0 ≤ t := ht
    have h1 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have h2 : HasDerivAt (fun s : ℝ => (1 - p) + p * Real.exp (-s))
        (p * (Real.exp (-t) * (-1))) t := by
      simpa using (h1.const_mul p).const_add (1 - p)
    have h3 : HasDerivAt (fun s : ℝ => Real.exp (-s * p)) (Real.exp (-t * p) * (-p)) t := by
      have hlin : HasDerivAt (fun s : ℝ => -s * p) (-p) t := by
        simpa using (hasDerivAt_neg t).mul_const p
      exact (Real.hasDerivAt_exp (-t * p)).comp t hlin
    have hd : HasDerivAt f (p * (Real.exp (-t) * (-1)) - Real.exp (-t * p) * (-p)) t := h2.sub h3
    rw [hd.deriv]
    have hle : Real.exp (-t) ≤ Real.exp (-t * p) := Real.exp_le_exp.2 (by nlinarith)
    nlinarith
  have hdiff : Differentiable ℝ f :=
    ((Real.differentiable_exp.comp differentiable_neg).const_mul p |>.const_add (1 - p)).sub
      (Real.differentiable_exp.comp (differentiable_neg.mul_const p))
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
      hdiff.differentiableOn fun t ht => hderiv t (interior_subset ht)
  have hf0 : f 0 = 0 := by simp [f]
  have hle := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hx hx
  rw [hf0] at hle; dsimp only [f] at hle; linarith

/-- Exact geometric moment of `poissonMeasure lam`:
`∑' n, poissonMeasure lam {n} * ofReal (c ^ n) = ofReal (exp (-lam * (1 - c)))` for `0 ≤ c`. -/
private theorem tsum_poissonMeasure_pow (lam : ℝ≥0) {c : ℝ} (hc : 0 ≤ c) :
    ∑' n : ℕ, poissonMeasure lam {n} * ENNReal.ofReal (c ^ n)
      = ENNReal.ofReal (Real.exp (-(lam : ℝ) * (1 - c))) := by
  let lamC : ℝ≥0 := ⟨(lam : ℝ) * c, mul_nonneg lam.coe_nonneg hc⟩
  have h1 := (hasSum_one_poissonMeasure lamC).mul_left (Real.exp (-(lam : ℝ) * (1 - c)))
  have hterm_eq : ∀ n : ℕ,
      Real.exp (-(lam : ℝ) * (1 - c))
        * (Real.exp (-(lamC : ℝ)) * (lamC : ℝ) ^ n / (Nat.factorial n : ℝ))
      = Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ n / (Nat.factorial n : ℝ) * c ^ n := fun n => by
    have hcoe : (lamC : ℝ) = (lam : ℝ) * c := rfl
    rw [hcoe, mul_pow]
    have hexp : Real.exp (-(lam : ℝ) * (1 - c)) * Real.exp (-((lam : ℝ) * c))
        = Real.exp (-(lam : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-(lam : ℝ) * (1 - c))
            * (Real.exp (-((lam : ℝ) * c)) * ((lam : ℝ) ^ n * c ^ n) / (Nat.factorial n : ℝ))
        = (Real.exp (-(lam : ℝ) * (1 - c)) * Real.exp (-((lam : ℝ) * c)))
            * ((lam : ℝ) ^ n * c ^ n) / (Nat.factorial n : ℝ) := by ring
      _ = Real.exp (-(lam : ℝ)) * ((lam : ℝ) ^ n * c ^ n) / (Nat.factorial n : ℝ) := by rw [hexp]
      _ = Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ n / (Nat.factorial n : ℝ) * c ^ n := by ring
  have hsum : HasSum (fun n : ℕ =>
        Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ n / (Nat.factorial n : ℝ) * c ^ n)
      (Real.exp (-(lam : ℝ) * (1 - c))) := by
    convert h1 using 1
    · funext n; exact (hterm_eq n).symm
    · ring
  have hrew : ∀ n : ℕ, poissonMeasure lam {n} * ENNReal.ofReal (c ^ n)
      = ENNReal.ofReal (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ n / (Nat.factorial n : ℝ) * c ^ n) :=
    fun n => by
      rw [poissonMeasure_singleton_eq, ← ENNReal.ofReal_mul (by positivity)]
  simp_rw [hrew]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum.summable, hsum.tsum_eq]

/-- Exact 2×2 Markov transition-MGF matrix entries `(A00, A01, A10, A11)` for a single `Redrawn`
exponential `(r, Exp(a))` over non-overlapping windows `[u₀ + k * step, u₀ + k * step + W]`
(`0 ≤ W ≤ step`) at threshold `d ≥ 0` and tilt `θ ≥ 0`. -/
def redrawn1MarkovMat (r a W step d θ : ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  let p := Real.exp (-a * d)
  let q_gap := Real.exp (-r * (step - W))
  let p00_g := q_gap + (1 - q_gap) * (1 - p)
  let p01_g := (1 - q_gap) * p
  let p10_g := (1 - q_gap) * (1 - p)
  let p11_g := q_gap + (1 - q_gap) * p
  let qW := Real.exp (-r * W)
  let eWp := Real.exp (-r * W * p)
  let ew := Real.exp θ
  let W00 := eWp + ((1 - p) * (1 - qW) - (eWp - qW)) * ew
  let W01 := p * (1 - qW) * ew
  let W10 := (1 - p) * (1 - qW) * ew
  let W11 := (qW + p * (1 - qW)) * ew
  ((p00_g * W00 + p01_g * W10, p00_g * W01 + p01_g * W11),
   (p10_g * W00 + p11_g * W10, p10_g * W01 + p11_g * W11))

private def mwDet (p ew : ℝ) (dw : ℕ) : (ℝ≥0∞ × ℝ≥0∞) × (ℝ≥0∞ × ℝ≥0∞) :=
  if dw = 0 then ((1, 0), (0, ENNReal.ofReal ew))
  else
    ((ENNReal.ofReal ((1 - p) ^ dw + ((1 - p) - (1 - p) ^ dw) * ew),
      ENNReal.ofReal (p * ew)),
     (ENNReal.ofReal ((1 - p) * ew),
      ENNReal.ofReal (p * ew)))

private def pgDet (p : ℝ) (dg : ℕ) : (ℝ≥0∞ × ℝ≥0∞) × (ℝ≥0∞ × ℝ≥0∞) :=
  if dg = 0 then ((1, 0), (0, 1))
  else ((ENNReal.ofReal (1 - p), ENNReal.ofReal p),
        (ENNReal.ofReal (1 - p), ENNReal.ofReal p))

private def vmMul (v : ℝ≥0∞ × ℝ≥0∞) (M : (ℝ≥0∞ × ℝ≥0∞) × (ℝ≥0∞ × ℝ≥0∞)) : ℝ≥0∞ × ℝ≥0∞ :=
  (v.1 * M.1.1 + v.2 * M.2.1, v.1 * M.1.2 + v.2 * M.2.2)

private theorem exp_le_prob_le_one {a d : ℝ} (ha : 0 < a) (hd : 0 ≤ d) :
    0 ≤ 1 - Real.exp (-a * d) ∧ Real.exp (-a * d) ≤ 1 := by
  have h1 : Real.exp (-a * d) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  exact ⟨by linarith, h1⟩

private theorem measure_L_Iic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L : Ω → ℤ → ℝ} {a d : ℝ} (ha : 0 < a) (hd : 0 ≤ d)
    (hL_law : ∀ z, HasLaw (fun ω => L ω z) (expMeasure a) P) (z : ℤ) :
    P {ω | L ω z ≤ d} = ENNReal.ofReal (1 - Real.exp (-a * d))
      ∧ P {ω | d < L ω z} = ENNReal.ofReal (Real.exp (-a * d)) := by
  have hlaw := hL_law z
  have hgt : P {ω | d < L ω z} = ENNReal.ofReal (Real.exp (-a * d)) := by
    have hpre : {ω | d < L ω z} = (fun ω => L ω z) ⁻¹' Set.Ioi d := rfl
    rw [hpre, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Ioi,
      hlaw.map_eq, expMeasure_Ioi_eq ha hd]
  have hle : P {ω | L ω z ≤ d} = ENNReal.ofReal (1 - Real.exp (-a * d)) := by
    have hcompl : {ω | L ω z ≤ d} = {ω | d < L ω z}ᶜ := by ext ω; simp
    have hm : NullMeasurableSet {ω | d < L ω z} P :=
      hlaw.aemeasurable.nullMeasurable measurableSet_Ioi
    rw [hcompl, prob_compl_eq_one_sub₀ hm, hgt,
      ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one]
  exact ⟨hle, hgt⟩

open Classical in
/-- Exact 1-window `L`-integral for fixed `z₁ ≤ z₂`, returning the pair of `L`-integrals
restricted to `{L ω z₂ ≤ d}` and `{d < L ω z₂}`. -/
private theorem lintegral_window_L {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L : Ω → ℤ → ℝ} {a d θ : ℝ} (ha : 0 < a) (hd : 0 ≤ d)
    (hL_iid : iIndepFun (fun z ω => L ω z) P) (hmL : Measurable L)
    (hL_law : ∀ z, HasLaw (fun ω => L ω z) (expMeasure a) P)
    {z₁ z₂ : ℤ} (hz : z₁ ≤ z₂) :
    let p := Real.exp (-a * d)
    let ew := Real.exp θ
    let bad : Ω → Prop := fun ω => ∃ z : ℤ, z₁ ≤ z ∧ z ≤ z₂ ∧ d < L ω z
    (∫⁻ ω, (if L ω z₂ ≤ d then ENNReal.ofReal (Real.exp (if bad ω then θ else 0)) else 0) ∂P,
     ∫⁻ ω, (if d < L ω z₂ then ENNReal.ofReal (Real.exp (if bad ω then θ else 0)) else 0) ∂P)
      = vmMul (ENNReal.ofReal (1 - p), ENNReal.ofReal p) (mwDet p ew (z₂ - z₁).toNat) := by
  intro p ew bad
  have ⟨h1mp, hp1⟩ := exp_le_prob_le_one ha hd
  have h1mp_le1 : 1 - p ≤ 1 := by linarith [Real.exp_pos (-a * d)]
  have hmLz : ∀ z : ℤ, Measurable fun ω => L ω z := fun z => (measurable_pi_apply z).comp hmL
  have hbad_eq : ∀ ω, bad ω ↔ ∃ k ∈ Finset.range ((z₂ - z₁).toNat + 1), d < L ω (z₁ + (k : ℤ)) := by
    intro ω; constructor
    · rintro ⟨z, h1, h2, hlt⟩
      refine ⟨(z - z₁).toNat, Finset.mem_range.2 (by omega), ?_⟩
      rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel]
    · rintro ⟨k, hk, hlt⟩
      have hk' := Finset.mem_range.1 hk
      exact ⟨z₁ + (k : ℤ), by omega, by omega, hlt⟩
  have hmBad : MeasurableSet {ω | bad ω} := by
    have heq : {ω | bad ω} = ⋃ k ∈ Finset.range ((z₂ - z₁).toNat + 1),
        {ω | d < L ω (z₁ + (k : ℤ))} := by ext ω; simp [hbad_eq]
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun k _ => measurableSet_lt measurable_const (hmLz _)
  have hgt_rhs : ∫⁻ ω, (if d < L ω z₂ then ENNReal.ofReal (Real.exp (if bad ω then θ else 0))
        else 0) ∂P = ENNReal.ofReal (p * ew) := by
    have hpt : ∀ ω, (if d < L ω z₂ then ENNReal.ofReal (Real.exp (if bad ω then θ else 0)) else 0)
        = ({ω | d < L ω z₂}).indicator (fun _ => ENNReal.ofReal ew) ω := fun ω => by
      by_cases h : d < L ω z₂
      · have hb : bad ω := ⟨z₂, hz, le_rfl, h⟩
        simp [h, hb, ew]
      · simp [h]
    simp_rw [hpt]
    rw [lintegral_indicator (measurableSet_lt measurable_const (hmLz z₂)), setLIntegral_const,
      (measure_L_Iic ha hd hL_law z₂).2, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
  have hnobad_meas : P {ω | ¬ bad ω} = ENNReal.ofReal ((1 - p) ^ ((z₂ - z₁).toNat + 1)) := by
    let S : Finset ℤ := Finset.Icc z₁ z₂
    have hcard : S.card = (z₂ - z₁).toNat + 1 := by
      dsimp only [S]; rw [Int.card_Icc]; omega
    have hset : {ω | ¬ bad ω} = ⋂ z ∈ S, (fun ω => L ω z) ⁻¹' Set.Iic d := by
      ext ω; simp [bad, S]
    rw [hset, (iIndepFun_iff_measure_inter_preimage_eq_mul.1 hL_iid) S
      (fun _ _ => measurableSet_Iic)]
    calc ∏ z ∈ S, P ((fun ω => L ω z) ⁻¹' Set.Iic d)
        = ∏ _z ∈ S, ENNReal.ofReal (1 - p) :=
          Finset.prod_congr rfl fun z _ => (measure_L_Iic ha hd hL_law z).1
      _ = ENNReal.ofReal ((1 - p) ^ ((z₂ - z₁).toNat + 1)) := by
          rw [Finset.prod_const, hcard, ← ENNReal.ofReal_pow h1mp]
  have hle_rhs : ∫⁻ ω, (if L ω z₂ ≤ d then ENNReal.ofReal (Real.exp (if bad ω then θ else 0))
        else 0) ∂P
      = ENNReal.ofReal ((1 - p) ^ ((z₂ - z₁).toNat + 1)
          + ((1 - p) - (1 - p) ^ ((z₂ - z₁).toNat + 1)) * ew) := by
    have hsub : {ω | ¬ bad ω} ⊆ {ω | L ω z₂ ≤ d} := fun ω hnb =>
      not_lt.1 fun hlt => hnb ⟨z₂, hz, le_rfl, hlt⟩
    have hmNotBad : MeasurableSet {ω | ¬ bad ω} := hmBad.compl
    have hpt : ∀ ω, (if L ω z₂ ≤ d then ENNReal.ofReal (Real.exp (if bad ω then θ else 0)) else 0)
        = ({ω | ¬ bad ω}).indicator (fun _ => (1 : ℝ≥0∞)) ω
          + ({ω | L ω z₂ ≤ d} \ {ω | ¬ bad ω}).indicator (fun _ => ENNReal.ofReal ew) ω := by
      intro ω
      by_cases h1 : L ω z₂ ≤ d
      · by_cases h2 : bad ω
        · simp [h1, h2, ew]
        · simp [h1, h2]
      · have h2 : bad ω := ⟨z₂, hz, le_rfl, not_le.1 h1⟩
        simp [h1, h2]
    simp_rw [hpt]
    rw [lintegral_add_left (measurable_const.indicator hmNotBad),
      lintegral_indicator hmNotBad, setLIntegral_one,
      lintegral_indicator ((measurableSet_le (hmLz z₂) measurable_const).diff hmNotBad),
      setLIntegral_const, measure_sdiff hsub hmNotBad.nullMeasurableSet
        (measure_ne_top P _), (measure_L_Iic ha hd hL_law z₂).1, hnobad_meas]
    have hpow_le : (1 - p) ^ ((z₂ - z₁).toNat + 1) ≤ 1 - p :=
      (pow_le_pow_of_le_one h1mp h1mp_le1 (Nat.succ_pos _)).trans_eq (pow_one _)
    rw [← ENNReal.ofReal_sub _ (pow_nonneg h1mp _),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm ew,
      ← ENNReal.ofReal_add (pow_nonneg h1mp _) (mul_nonneg (by linarith) (Real.exp_pos _).le)]
  ext
  · change ∫⁻ ω, (if L ω z₂ ≤ d then ENNReal.ofReal (Real.exp (if bad ω then θ else 0)) else 0) ∂P
        = (vmMul (ENNReal.ofReal (1 - p), ENNReal.ofReal p) (mwDet p ew (z₂ - z₁).toNat)).1
    rw [hle_rhs]; dsimp only [vmMul, mwDet]
    rcases Nat.eq_zero_or_pos (z₂ - z₁).toNat with h0 | hpos
    · rw [h0]; simp
    · rw [ite_eq_right hpos.ne']
      have hpow_le : (1 - p) ^ (z₂ - z₁).toNat ≤ 1 - p :=
        (pow_le_pow_of_le_one h1mp h1mp_le1 hpos).trans_eq (pow_one _)
      rw [← ENNReal.ofReal_mul h1mp, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_add (mul_nonneg h1mp (by positivity))
          (mul_nonneg (Real.exp_pos _).le (mul_nonneg h1mp (Real.exp_pos _).le))]
      congr 1; rw [pow_succ]; ring
  · change ∫⁻ ω, (if d < L ω z₂ then ENNReal.ofReal (Real.exp (if bad ω then θ else 0)) else 0) ∂P
        = (vmMul (ENNReal.ofReal (1 - p), ENNReal.ofReal p) (mwDet p ew (z₂ - z₁).toNat)).2
    rw [hgt_rhs]; dsimp only [vmMul, mwDet]
    rcases Nat.eq_zero_or_pos (z₂ - z₁).toNat with h0 | hpos
    · rw [h0]; simp only [↓reduceIte, mul_zero, zero_add]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    · rw [ite_eq_right hpos.ne', ← ENNReal.ofReal_mul h1mp,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring

private def matChainAux (p ew : ℝ) (lo hi : ℕ → ℤ) : ℕ → ℝ≥0∞ × ℝ≥0∞
  | 0 => vmMul (ENNReal.ofReal (1 - p), ENNReal.ofReal p) (mwDet p ew (hi 0 - lo 0).toNat)
  | n + 1 => vmMul (vmMul (matChainAux p ew lo hi n) (pgDet p (lo (n + 1) - hi n).toNat))
      (mwDet p ew (hi (n + 1) - lo (n + 1)).toNat)

open Classical in
/-- Stage 1 induction: for ANY fixed monotone intervals `[lo k, hi k]`, the `L`-integral of
`exp (θ * ∑_{k < n + 1} bad k)` split on `{L (hi n) ≤ d}` vs `{d < L (hi n)}` equals the exact
deterministic matrix product `matChainAux`. -/
private theorem lintegral_chain_L {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L : Ω → ℤ → ℝ} {a d θ : ℝ} (ha : 0 < a) (hd : 0 ≤ d)
    (hL_iid : iIndepFun (fun z ω => L ω z) P) (hmL : Measurable L)
    (hL_law : ∀ z, HasLaw (fun ω => L ω z) (expMeasure a) P)
    (lo hi : ℕ → ℤ) (hlo : ∀ k, lo k ≤ hi k) (hstep : ∀ k, hi k ≤ lo (k + 1)) (n : ℕ) :
    let p := Real.exp (-a * d)
    let ew := Real.exp θ
    let bad : ℕ → Ω → Prop := fun k ω => ∃ z : ℤ, lo k ≤ z ∧ z ≤ hi k ∧ d < L ω z
    (∫⁻ ω, (if L ω (hi n) ≤ d then ENNReal.ofReal (Real.exp
          (θ * ∑ k ∈ Finset.range (n + 1), if bad k ω then (1 : ℝ) else 0)) else 0) ∂P,
     ∫⁻ ω, (if d < L ω (hi n) then ENNReal.ofReal (Real.exp
          (θ * ∑ k ∈ Finset.range (n + 1), if bad k ω then (1 : ℝ) else 0)) else 0) ∂P)
      = matChainAux p ew lo hi n := by
  intro p ew bad
  have ⟨h1mp, hp1⟩ := exp_le_prob_le_one ha hd
  have h1mp_le1 : 1 - p ≤ 1 := by linarith [Real.exp_pos (-a * d)]
  have hmLz : ∀ z : ℤ, Measurable fun ω => L ω z := fun z => (measurable_pi_apply z).comp hmL
  have hbad_m : ∀ k, MeasurableSet {ω | bad k ω} := fun k => by
    have hlk := hlo k
    have heq : {ω | bad k ω} = ⋃ j ∈ Finset.range ((hi k - lo k).toNat + 1),
        {ω | d < L ω (lo k + (j : ℤ))} := by
      ext ω; constructor
      · rintro ⟨z, h1, h2, hlt⟩
        refine Set.mem_iUnion₂.2 ⟨(z - lo k).toNat, Finset.mem_range.2 (by omega), ?_⟩
        rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel]
      · intro h
        obtain ⟨j, hj, hlt⟩ := Set.mem_iUnion₂.1 h
        have hj' := Finset.mem_range.1 hj
        exact ⟨lo k + (j : ℤ), by omega, by omega, hlt⟩
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun j _ => measurableSet_lt measurable_const (hmLz _)
  induction n with
  | zero =>
    have h0 := lintegral_window_L ha hd hL_iid hmL hL_law (hlo 0) (θ := θ)
    ext
    · change ∫⁻ ω, (if L ω (hi 0) ≤ d then _ else 0) ∂P = (matChainAux p ew lo hi 0).1
      rw [show (matChainAux p ew lo hi 0).1 = _ from (congrArg Prod.fst h0).symm]
      refine lintegral_congr fun ω => ?_
      have hs : (∑ k ∈ Finset.range 1, if bad k ω then (1 : ℝ) else 0)
          = if bad 0 ω then 1 else 0 := by rw [Finset.range_one, Finset.sum_singleton]
      rw [hs]; by_cases h : bad 0 ω <;> simp [h, bad]
    · change ∫⁻ ω, (if d < L ω (hi 0) then _ else 0) ∂P = (matChainAux p ew lo hi 0).2
      rw [show (matChainAux p ew lo hi 0).2 = _ from (congrArg Prod.snd h0).symm]
      refine lintegral_congr fun ω => ?_
      have hs : (∑ k ∈ Finset.range 1, if bad k ω then (1 : ℝ) else 0)
          = if bad 0 ω then 1 else 0 := by rw [Finset.range_one, Finset.sum_singleton]
      rw [hs]; by_cases h : bad 0 ω <;> simp [h, bad]
  | succ n ih =>
    let F_past : Ω → ℝ≥0∞ := fun ω =>
      ENNReal.ofReal (Real.exp (θ * ∑ k ∈ Finset.range (n + 1), if bad k ω then (1 : ℝ) else 0))
    let S_past : Finset ℤ := Finset.Icc (lo 0) (hi n)
    have hmono_lo : ∀ k ≤ n, lo 0 ≤ lo k := fun k hk => by
      induction k with
      | zero => exact le_rfl
      | succ k ihk => exact (ihk (by omega)).trans ((hlo k).trans (hstep k))
    have hmono_hi : ∀ k ≤ n, hi k ≤ hi n := fun k hk =>
      monotone_nat_of_le_succ (fun j => (hstep j).trans (hlo (j + 1))) hk
    have hind_past_fut : ∀ (S_fut : Finset ℤ), (∀ z ∈ S_fut, hi n < z) →
        IndepFun (fun ω (z : S_past) => L ω z.1) (fun ω (z : S_fut) => L ω z.1) P := by
      intro S_fut hfut
      have hdisj : Disjoint S_past S_fut := Finset.disjoint_left.2 fun z hz1 hz2 => by
        have := (Finset.mem_Icc.1 hz1).2; have := hfut z hz2; omega
      exact hL_iid.indepFun_finset S_past S_fut hdisj hmLz
    have hFp_of_Spast : ∃ φ : (S_past → ℝ) → ℝ≥0∞, Measurable φ
        ∧ (∀ ω, F_past ω = φ (fun z : S_past => L ω z.1)) := by
      let badP : (k : ℕ) → k ≤ n → (S_past → ℝ) → Prop := fun k _ f =>
        ∃ z : S_past, lo k ≤ z.1 ∧ z.1 ≤ hi k ∧ d < f z
      have hbmP : ∀ (k : ℕ) (hk : k ≤ n), MeasurableSet {f : S_past → ℝ | badP k hk f} :=
        fun k hk => by
          have heq : {f : S_past → ℝ | badP k hk f}
              = ⋃ z ∈ (Finset.univ : Finset S_past).filter (fun z => lo k ≤ z.1 ∧ z.1 ≤ hi k),
                  {f : S_past → ℝ | d < f z} := by ext f; simp [badP, and_assoc]
          rw [heq]
          exact Finset.measurableSet_biUnion _ fun z _ =>
            measurableSet_lt measurable_const (measurable_pi_apply z)
      refine ⟨fun f => ENNReal.ofReal (Real.exp (θ * ∑ k ∈ Finset.attach (Finset.range (n + 1)),
          if badP k.1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 k.2)) f then (1 : ℝ) else 0)), ?_, ?_⟩
      · exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (measurable_const.mul (Finset.measurable_sum _ fun k _ =>
            Measurable.ite (hbmP k.1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 k.2)))
              measurable_const measurable_const)))
      · intro ω; dsimp only [F_past]; congr 3
        rw [← Finset.sum_attach (Finset.range (n + 1))]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk : k.1 ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 k.2)
        have hiff : bad k.1 ω ↔ badP k.1 hk (fun z : S_past => L ω z.1) := by
          constructor
          · rintro ⟨z, h1, h2, hlt⟩
            have hzS : z ∈ S_past := Finset.mem_Icc.2
              ⟨(hmono_lo k.1 hk).trans h1, h2.trans (hmono_hi k.1 hk)⟩
            exact ⟨⟨z, hzS⟩, h1, h2, hlt⟩
          · rintro ⟨⟨z, _⟩, h1, h2, hlt⟩; exact ⟨z, h1, h2, hlt⟩
        simp [hiff]
    obtain ⟨φP, hmφP, hφP_eq⟩ := hFp_of_Spast
    have hhi_in : hi n ∈ S_past := Finset.mem_Icc.2 ⟨(hmono_lo n le_rfl).trans (hlo n), le_rfl⟩
    let φP0 : (S_past → ℝ) → ℝ≥0∞ := fun f => if f ⟨hi n, hhi_in⟩ ≤ d then φP f else 0
    let φP1 : (S_past → ℝ) → ℝ≥0∞ := fun f => if d < f ⟨hi n, hhi_in⟩ then φP f else 0
    have hmφP0 : Measurable φP0 :=
      Measurable.ite (measurableSet_le (measurable_pi_apply _) measurable_const) hmφP
        measurable_const
    have hmφP1 : Measurable φP1 :=
      Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply _)) hmφP
        measurable_const
    have hP0_int : ∫⁻ ω, φP0 (fun z : S_past => L ω z.1) ∂P = (matChainAux p ew lo hi n).1 := by
      have h1 := congrArg Prod.fst ih
      convert h1 using 1; refine lintegral_congr fun ω => ?_
      dsimp only [φP0]; rw [← hφP_eq ω]
    have hP1_int : ∫⁻ ω, φP1 (fun z : S_past => L ω z.1) ∂P = (matChainAux p ew lo hi n).2 := by
      have h1 := congrArg Prod.snd ih
      convert h1 using 1; refine lintegral_congr fun ω => ?_
      dsimp only [φP1]; rw [← hφP_eq ω]
    have hsum_step : ∀ ω, ENNReal.ofReal (Real.exp
          (θ * ∑ k ∈ Finset.range (n + 2), if bad k ω then (1 : ℝ) else 0))
        = F_past ω * ENNReal.ofReal (Real.exp (if bad (n + 1) ω then θ else 0)) := fun ω => by
      dsimp only [F_past]
      rw [Finset.sum_range_succ, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
      by_cases hb : bad (n + 1) ω <;> simp [hb]
    rcases Nat.eq_zero_or_pos (lo (n + 1) - hi n).toNat with hdg0 | hdg_pos
    · have hlo_eq : lo (n + 1) = hi n := by have := hstep n; omega
      rcases Nat.eq_zero_or_pos (hi (n + 1) - lo (n + 1)).toNat with hdw0 | hdw_pos
      · have hhi_eq : hi (n + 1) = hi n := by have := hlo (n + 1); omega
        have hbad_iff : ∀ ω, bad (n + 1) ω ↔ d < L ω (hi n) := fun ω => by
          dsimp only [bad]; rw [hlo_eq, hhi_eq]; constructor
          · rintro ⟨z, h1, h2, hlt⟩; have : z = hi n := le_antisymm h2 h1; rwa [← this]
          · intro hlt; exact ⟨hi n, le_rfl, le_rfl, hlt⟩
        ext
        · change ∫⁻ ω, (if L ω (hi (n + 1)) ≤ d then _ else 0) ∂P
              = (vmMul (vmMul (matChainAux p ew lo hi n) (pgDet p _)) (mwDet p ew _)).1
          rw [hdg0, hdw0]; dsimp only [vmMul, pgDet, mwDet]; simp only [↓reduceIte, mul_one,
            mul_zero, add_zero, zero_add]
          rw [← hP0_int]; refine lintegral_congr fun ω => ?_
          rw [hsum_step ω, hhi_eq]; dsimp only [φP0]; rw [← hφP_eq ω]
          by_cases h1 : L ω (hi n) ≤ d
          · have hnb : ¬ bad (n + 1) ω := by rw [hbad_iff]; exact not_lt.2 h1
            simp [h1, hnb]
          · simp [h1]
        · change ∫⁻ ω, (if d < L ω (hi (n + 1)) then _ else 0) ∂P
              = (vmMul (vmMul (matChainAux p ew lo hi n) (pgDet p _)) (mwDet p ew _)).2
          rw [hdg0, hdw0]; dsimp only [vmMul, pgDet, mwDet]; simp only [↓reduceIte, mul_one,
            mul_zero, add_zero, zero_add]
          have hm1 : Measurable fun ω => φP1 (fun z : S_past => L ω z.1) :=
            hmφP1.comp (measurable_pi_iff.2 fun z => hmLz z.1)
          rw [← hP1_int, ← lintegral_mul_const _ hm1]
          refine lintegral_congr fun ω => ?_
          rw [hsum_step ω, hhi_eq]; dsimp only [φP1]; rw [← hφP_eq ω]
          by_cases h1 : d < L ω (hi n)
          · have hb : bad (n + 1) ω := (hbad_iff ω).2 h1
            simp [h1, hb, ew]
          · simp [h1]
      · have hlt_hi : hi n < hi (n + 1) := by have := hlo (n + 1); omega
        let S_fut : Finset ℤ := Finset.Icc (hi n + 1) (hi (n + 1))
        have hfut_gt : ∀ z ∈ S_fut, hi n < z := fun z hz => by
          have := (Finset.mem_Icc.1 hz).1; omega
        have hsf_card : S_fut.card = (hi (n + 1) - lo (n + 1)).toNat := by
          dsimp only [S_fut]; rw [Int.card_Icc]; omega
        have hind_pf := hind_past_fut S_fut hfut_gt
        have hhi1_in : hi (n + 1) ∈ S_fut := Finset.mem_Icc.2 ⟨by omega, le_rfl⟩
        let futBad : (S_fut → ℝ) → Prop := fun f => ∃ z : S_fut, d < f z
        have hm_futBad : MeasurableSet {f : S_fut → ℝ | futBad f} := by
          have heq : {f : S_fut → ℝ | futBad f} = ⋃ z : S_fut, {f : S_fut → ℝ | d < f z} := by
            ext f; simp [futBad]
          rw [heq]
          exact MeasurableSet.iUnion fun z =>
            measurableSet_lt measurable_const (measurable_pi_apply z)
        have hno_fut : P {ω | ¬ futBad (fun z : S_fut => L ω z.1)}
            = ENNReal.ofReal ((1 - p) ^ (hi (n + 1) - lo (n + 1)).toNat) := by
          have hset : {ω | ¬ futBad (fun z : S_fut => L ω z.1)}
              = ⋂ z ∈ S_fut, (fun ω => L ω z) ⁻¹' Set.Iic d := by ext ω; simp [futBad]
          rw [hset, (iIndepFun_iff_measure_inter_preimage_eq_mul.1 hL_iid) S_fut
            (fun _ _ => measurableSet_Iic)]
          calc ∏ z ∈ S_fut, P ((fun ω => L ω z) ⁻¹' Set.Iic d)
              = ∏ _z ∈ S_fut, ENNReal.ofReal (1 - p) :=
                Finset.prod_congr rfl fun z _ => (measure_L_Iic ha hd hL_law z).1
            _ = ENNReal.ofReal ((1 - p) ^ (hi (n + 1) - lo (n + 1)).toNat) := by
                rw [Finset.prod_const, hsf_card, ← ENNReal.ofReal_pow h1mp]
        have hbad_split : ∀ ω, bad (n + 1) ω ↔
            d < L ω (hi n) ∨ futBad (fun z : S_fut => L ω z.1) := fun ω => by
          dsimp only [bad, futBad]; rw [hlo_eq]; constructor
          · rintro ⟨z, h1, h2, hlt⟩
            rcases eq_or_lt_of_le h1 with rfl | hgt
            · exact Or.inl hlt
            · exact Or.inr ⟨⟨z, Finset.mem_Icc.2 ⟨by omega, h2⟩⟩, hlt⟩
          · rintro (hlt | ⟨⟨z, hz⟩, hlt⟩)
            · exact ⟨hi n, le_rfl, hlt_hi.le, hlt⟩
            · obtain ⟨hz1, hz2⟩ := Finset.mem_Icc.1 hz; exact ⟨z, by omega, hz2, hlt⟩
        let ψ00 : (S_fut → ℝ) → ℝ≥0∞ := fun f =>
          if f ⟨hi (n + 1), hhi1_in⟩ ≤ d then
            if futBad f then ENNReal.ofReal ew else 1
          else 0
        let ψ10 : (S_fut → ℝ) → ℝ≥0∞ := fun f =>
          if f ⟨hi (n + 1), hhi1_in⟩ ≤ d then ENNReal.ofReal ew else 0
        let ψ1 : (S_fut → ℝ) → ℝ≥0∞ := fun f =>
          if d < f ⟨hi (n + 1), hhi1_in⟩ then ENNReal.ofReal ew else 0
        have hmψ00 : Measurable ψ00 := Measurable.ite
          (measurableSet_le (measurable_pi_apply _) measurable_const)
          (Measurable.ite hm_futBad measurable_const measurable_const) measurable_const
        have hmψ10 : Measurable ψ10 := Measurable.ite
          (measurableSet_le (measurable_pi_apply _) measurable_const)
          measurable_const measurable_const
        have hmψ1 : Measurable ψ1 := Measurable.ite
          (measurableSet_lt measurable_const (measurable_pi_apply _))
          measurable_const measurable_const
        have hIψ00 : ∫⁻ ω, ψ00 (fun z : S_fut => L ω z.1) ∂P
            = ENNReal.ofReal ((1 - p) ^ (hi (n + 1) - lo (n + 1)).toNat
                + ((1 - p) - (1 - p) ^ (hi (n + 1) - lo (n + 1)).toNat) * ew) := by
          have hsub : {ω | ¬ futBad (fun z : S_fut => L ω z.1)} ⊆ {ω | L ω (hi (n + 1)) ≤ d} :=
            fun ω hnb => not_lt.1 fun hlt => hnb ⟨⟨hi (n + 1), hhi1_in⟩, hlt⟩
          have hmf_ev : MeasurableSet {ω | ¬ futBad (fun z : S_fut => L ω z.1)} :=
            (hm_futBad.preimage (measurable_pi_iff.2 fun z => hmLz z.1)).compl
          have hpt : ∀ ω, ψ00 (fun z : S_fut => L ω z.1)
              = ({ω | ¬ futBad (fun z : S_fut => L ω z.1)}).indicator (fun _ => (1 : ℝ≥0∞)) ω
                + ({ω | L ω (hi (n + 1)) ≤ d}
                    \ {ω | ¬ futBad (fun z : S_fut => L ω z.1)}).indicator
                    (fun _ => ENNReal.ofReal ew) ω := by
            intro ω; dsimp only [ψ00]
            by_cases h1 : L ω (hi (n + 1)) ≤ d
            · by_cases h2 : futBad (fun z : S_fut => L ω z.1) <;> simp [h1, h2]
            · have h2 : futBad (fun z : S_fut => L ω z.1) :=
                ⟨⟨hi (n + 1), hhi1_in⟩, not_le.1 h1⟩
              simp [h1, h2]
          simp_rw [hpt]
          rw [lintegral_add_left (measurable_const.indicator hmf_ev),
            lintegral_indicator hmf_ev, setLIntegral_one,
            lintegral_indicator ((measurableSet_le (hmLz _) measurable_const).diff hmf_ev),
            setLIntegral_const, measure_sdiff hsub hmf_ev.nullMeasurableSet
              (measure_ne_top P _), (measure_L_Iic ha hd hL_law _).1, hno_fut]
          have hpow_le : (1 - p) ^ (hi (n + 1) - lo (n + 1)).toNat ≤ 1 - p :=
            (pow_le_pow_of_le_one h1mp h1mp_le1 hdw_pos).trans_eq (pow_one _)
          rw [← ENNReal.ofReal_sub _ (pow_nonneg h1mp _),
            ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm ew,
            ← ENNReal.ofReal_add (pow_nonneg h1mp _)
              (mul_nonneg (by linarith) (Real.exp_pos _).le)]
        have hIψ10 : ∫⁻ ω, ψ10 (fun z : S_fut => L ω z.1) ∂P = ENNReal.ofReal ((1 - p) * ew) := by
          have hpt : ∀ ω, ψ10 (fun z : S_fut => L ω z.1)
              = ({ω | L ω (hi (n + 1)) ≤ d}).indicator (fun _ => ENNReal.ofReal ew) ω := fun ω => by
            dsimp only [ψ10]; by_cases h : L ω (hi (n + 1)) ≤ d <;> simp [h]
          simp_rw [hpt]
          rw [lintegral_indicator (measurableSet_le (hmLz _) measurable_const), setLIntegral_const,
            (measure_L_Iic ha hd hL_law _).1, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
        have hIψ1 : ∫⁻ ω, ψ1 (fun z : S_fut => L ω z.1) ∂P = ENNReal.ofReal (p * ew) := by
          have hpt : ∀ ω, ψ1 (fun z : S_fut => L ω z.1)
              = ({ω | d < L ω (hi (n + 1))}).indicator (fun _ => ENNReal.ofReal ew) ω := fun ω => by
            dsimp only [ψ1]; by_cases h : d < L ω (hi (n + 1)) <;> simp [h]
          simp_rw [hpt]
          rw [lintegral_indicator (measurableSet_lt measurable_const (hmLz _)), setLIntegral_const,
            (measure_L_Iic ha hd hL_law _).2, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
        have hmP_vec : Measurable fun ω (z : S_past) => L ω z.1 :=
          measurable_pi_iff.2 fun z => hmLz z.1
        have hmF_vec : Measurable fun ω (z : S_fut) => L ω z.1 :=
          measurable_pi_iff.2 fun z => hmLz z.1
        ext
        · change ∫⁻ ω, (if L ω (hi (n + 1)) ≤ d then _ else 0) ∂P
              = (vmMul (vmMul (matChainAux p ew lo hi n) (pgDet p _)) (mwDet p ew _)).1
          rw [hdg0]; dsimp only [vmMul, pgDet, mwDet]
          rw [ite_eq_left rfl, ite_eq_right hdw_pos.ne']
          simp only [mul_one, mul_zero, add_zero, zero_add]
          have hpt : ∀ ω, (if L ω (hi (n + 1)) ≤ d then ENNReal.ofReal (Real.exp
                (θ * ∑ k ∈ Finset.range (n + 2), if bad k ω then (1 : ℝ) else 0)) else 0)
              = φP0 (fun z : S_past => L ω z.1) * ψ00 (fun z : S_fut => L ω z.1)
                + φP1 (fun z : S_past => L ω z.1) * ψ10 (fun z : S_fut => L ω z.1) := fun ω => by
            rw [hsum_step ω]; dsimp only [φP0, φP1, ψ00, ψ10]; rw [← hφP_eq ω]
            by_cases h1 : L ω (hi (n + 1)) ≤ d
            · by_cases h2 : L ω (hi n) ≤ d
              · have h2' : ¬ d < L ω (hi n) := not_lt.2 h2
                by_cases h3 : futBad (fun z : S_fut => L ω z.1) <;>
                  simp [h1, h2, h2', h3, hbad_split ω, ew]
              · have h2' : d < L ω (hi n) := not_le.1 h2
                simp [h1, h2, h2', hbad_split ω, ew]
            · simp [h1]
          simp_rw [hpt]
          have hmT : Measurable fun ω =>
              φP0 (fun z : S_past => L ω z.1) * ψ00 (fun z : S_fut => L ω z.1) :=
            (hmφP0.comp hmP_vec).mul (hmψ00.comp hmF_vec)
          rw [lintegral_add_left hmT,
            lintegral_mul_indep (f := fun ω => φP0 (fun z => L ω z.1))
              (g := fun ω => ψ00 (fun z => L ω z.1))
              (hmφP0.comp hmP_vec) (hmψ00.comp hmF_vec) (hind_pf.comp hmφP0 hmψ00),
            lintegral_mul_indep (f := fun ω => φP1 (fun z => L ω z.1))
              (g := fun ω => ψ10 (fun z => L ω z.1))
              (hmφP1.comp hmP_vec) (hmψ10.comp hmF_vec) (hind_pf.comp hmφP1 hmψ10),
            hP0_int, hP1_int, hIψ00, hIψ10]
        · change ∫⁻ ω, (if d < L ω (hi (n + 1)) then _ else 0) ∂P
              = (vmMul (vmMul (matChainAux p ew lo hi n) (pgDet p _)) (mwDet p ew _)).2
          rw [hdg0]; dsimp only [vmMul, pgDet, mwDet]
          rw [ite_eq_left rfl, ite_eq_right hdw_pos.ne']
          simp only [mul_one, mul_zero, add_zero, zero_add]
          have hpt : ∀ ω, (if d < L ω (hi (n + 1)) then ENNReal.ofReal (Real.exp
                (θ * ∑ k ∈ Finset.range (n + 2), if bad k ω then (1 : ℝ) else 0)) else 0)
              = φP0 (fun z : S_past => L ω z.1) * ψ1 (fun z : S_fut => L ω z.1)
                + φP1 (fun z : S_past => L ω z.1) * ψ1 (fun z : S_fut => L ω z.1) := fun ω => by
            rw [hsum_step ω]; dsimp only [φP0, φP1, ψ1]; rw [← hφP_eq ω]
            by_cases h1 : d < L ω (hi (n + 1))
            · have hf : futBad (fun z : S_fut => L ω z.1) := ⟨⟨hi (n + 1), hhi1_in⟩, h1⟩
              by_cases h2 : L ω (hi n) ≤ d
              · have h2' : ¬ d < L ω (hi n) := not_lt.2 h2
                simp [h1, hf, h2, h2', hbad_split ω, ew]
              · have h2' : d < L ω (hi n) := not_le.1 h2
                simp [h1, hf, h2, h2', hbad_split ω, ew]
            · simp [h1]
          simp_rw [hpt]
          have hmT : Measurable fun ω =>
              φP0 (fun z : S_past => L ω z.1) * ψ1 (fun z : S_fut => L ω z.1) :=
            (hmφP0.comp hmP_vec).mul (hmψ1.comp hmF_vec)
          rw [lintegral_add_left hmT,
            lintegral_mul_indep (f := fun ω => φP0 (fun z => L ω z.1))
              (g := fun ω => ψ1 (fun z => L ω z.1))
              (hmφP0.comp hmP_vec) (hmψ1.comp hmF_vec) (hind_pf.comp hmφP0 hmψ1),
            lintegral_mul_indep (f := fun ω => φP1 (fun z => L ω z.1))
              (g := fun ω => ψ1 (fun z => L ω z.1))
              (hmφP1.comp hmP_vec) (hmψ1.comp hmF_vec) (hind_pf.comp hmφP1 hmψ1),
            hP0_int, hP1_int, hIψ1]
    · have hlt_lo : hi n < lo (n + 1) := by have := hstep n; omega
      let S_fut : Finset ℤ := Finset.Icc (lo (n + 1)) (hi (n + 1))
      have hfut_gt : ∀ z ∈ S_fut, hi n < z := fun z hz => by
        have := (Finset.mem_Icc.1 hz).1; omega
      have hind_pf := hind_past_fut S_fut hfut_gt
      have hhi1_in : hi (n + 1) ∈ S_fut := Finset.mem_Icc.2 ⟨hlo (n + 1), le_rfl⟩
      let futBad : (S_fut → ℝ) → Prop := fun f => ∃ z : S_fut, d < f z
      have hm_futBad : MeasurableSet {f : S_fut → ℝ | futBad f} := by
        have heq : {f : S_fut → ℝ | futBad f} = ⋃ z : S_fut, {f : S_fut → ℝ | d < f z} := by
          ext f; simp [futBad]
        rw [heq]
        exact MeasurableSet.iUnion fun z =>
          measurableSet_lt measurable_const (measurable_pi_apply z)
      have hbad_iff : ∀ ω, bad (n + 1) ω ↔ futBad (fun z : S_fut => L ω z.1) := fun ω => by
        dsimp only [bad, futBad]; constructor
        · rintro ⟨z, h1, h2, hlt⟩; exact ⟨⟨z, Finset.mem_Icc.2 ⟨h1, h2⟩⟩, hlt⟩
        · rintro ⟨⟨z, hz⟩, hlt⟩
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hz; exact ⟨z, h1, h2, hlt⟩
      let ψ0 : (S_fut → ℝ) → ℝ≥0∞ := fun f =>
        if f ⟨hi (n + 1), hhi1_in⟩ ≤ d then
          ENNReal.ofReal (Real.exp (if futBad f then θ else 0))
        else 0
      let ψ1 : (S_fut → ℝ) → ℝ≥0∞ := fun f =>
        if d < f ⟨hi (n + 1), hhi1_in⟩ then
          ENNReal.ofReal (Real.exp (if futBad f then θ else 0))
        else 0
      have hmψ0 : Measurable ψ0 := Measurable.ite
        (measurableSet_le (measurable_pi_apply _) measurable_const)
        (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (Measurable.ite hm_futBad measurable_const measurable_const))) measurable_const
      have hmψ1 : Measurable ψ1 := Measurable.ite
        (measurableSet_lt measurable_const (measurable_pi_apply _))
        (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (Measurable.ite hm_futBad measurable_const measurable_const))) measurable_const
      have hwin := lintegral_window_L ha hd hL_iid hmL hL_law (hlo (n + 1)) (θ := θ)
      have hIψ0 : ∫⁻ ω, ψ0 (fun z : S_fut => L ω z.1) ∂P
          = (vmMul (ENNReal.ofReal (1 - p), ENNReal.ofReal p)
              (mwDet p ew (hi (n + 1) - lo (n + 1)).toNat)).1 := by
        rw [← congrArg Prod.fst hwin]; refine lintegral_congr fun ω => ?_
        dsimp only [ψ0]; simp [hbad_iff ω, bad]
      have hIψ1 : ∫⁻ ω, ψ1 (fun z : S_fut => L ω z.1) ∂P
          = (vmMul (ENNReal.ofReal (1 - p), ENNReal.ofReal p)
              (mwDet p ew (hi (n + 1) - lo (n + 1)).toNat)).2 := by
        rw [← congrArg Prod.snd hwin]; refine lintegral_congr fun ω => ?_
        dsimp only [ψ1]; simp [hbad_iff ω, bad]
      have hmP_vec : Measurable fun ω (z : S_past) => L ω z.1 :=
        measurable_pi_iff.2 fun z => hmLz z.1
      have hmF_vec : Measurable fun ω (z : S_fut) => L ω z.1 :=
        measurable_pi_iff.2 fun z => hmLz z.1
      have hPtot : ∫⁻ ω, φP (fun z : S_past => L ω z.1) ∂P
          = (matChainAux p ew lo hi n).1 + (matChainAux p ew lo hi n).2 := by
        have hm0 : Measurable fun ω => φP0 (fun z : S_past => L ω z.1) := hmφP0.comp hmP_vec
        rw [← hP0_int, ← hP1_int, ← lintegral_add_left hm0]
        refine lintegral_congr fun ω => ?_
        dsimp only [φP0, φP1]
        by_cases h : L ω (hi n) ≤ d
        · simp [h, not_lt.2 h]
        · simp [h, not_le.1 h]
      have hpg_mul : vmMul (matChainAux p ew lo hi n) (pgDet p (lo (n + 1) - hi n).toNat)
          = (((matChainAux p ew lo hi n).1 + (matChainAux p ew lo hi n).2)
              * ENNReal.ofReal (1 - p),
             ((matChainAux p ew lo hi n).1 + (matChainAux p ew lo hi n).2)
              * ENNReal.ofReal p) := by
        dsimp only [vmMul, pgDet]; rw [ite_eq_right hdg_pos.ne']
        ext <;> ring
      ext
      · change ∫⁻ ω, (if L ω (hi (n + 1)) ≤ d then _ else 0) ∂P
            = (vmMul (vmMul (matChainAux p ew lo hi n) (pgDet p _)) (mwDet p ew _)).1
        have hpt : ∀ ω, (if L ω (hi (n + 1)) ≤ d then ENNReal.ofReal (Real.exp
              (θ * ∑ k ∈ Finset.range (n + 2), if bad k ω then (1 : ℝ) else 0)) else 0)
            = φP (fun z : S_past => L ω z.1) * ψ0 (fun z : S_fut => L ω z.1) := fun ω => by
          rw [hsum_step ω]; dsimp only [ψ0]; rw [← hφP_eq ω]
          by_cases h : L ω (hi (n + 1)) ≤ d <;> simp [h, hbad_iff ω]
        simp_rw [hpt]
        rw [lintegral_mul_indep (f := fun ω => φP (fun z => L ω z.1))
            (g := fun ω => ψ0 (fun z => L ω z.1))
            (hmφP.comp hmP_vec) (hmψ0.comp hmF_vec) (hind_pf.comp hmφP hmψ0),
          hPtot, hIψ0, hpg_mul]
        dsimp only [vmMul]; ring
      · change ∫⁻ ω, (if d < L ω (hi (n + 1)) then _ else 0) ∂P
            = (vmMul (vmMul (matChainAux p ew lo hi n) (pgDet p _)) (mwDet p ew _)).2
        have hpt : ∀ ω, (if d < L ω (hi (n + 1)) then ENNReal.ofReal (Real.exp
              (θ * ∑ k ∈ Finset.range (n + 2), if bad k ω then (1 : ℝ) else 0)) else 0)
            = φP (fun z : S_past => L ω z.1) * ψ1 (fun z : S_fut => L ω z.1) := fun ω => by
          rw [hsum_step ω]; dsimp only [ψ1]; rw [← hφP_eq ω]
          by_cases h : d < L ω (hi (n + 1)) <;> simp [h, hbad_iff ω]
        simp_rw [hpt]
        rw [lintegral_mul_indep (f := fun ω => φP (fun z => L ω z.1))
            (g := fun ω => ψ1 (fun z => L ω z.1))
            (hmφP.comp hmP_vec) (hmψ1.comp hmF_vec) (hind_pf.comp hmφP hmψ1),
          hPtot, hIψ1, hpg_mul]
        dsimp only [vmMul]; ring

private theorem tsum_poisson_pos (lam : ℝ≥0) :
    ∑' n : ℕ, (if n = 0 then (0 : ℝ≥0∞) else poissonMeasure lam {n})
      = ENNReal.ofReal (1 - Real.exp (-(lam : ℝ))) := by
  have h1 := tsum_poissonMeasure_singleton lam
  rw [tsum_eq_zero_add' CompleteLattice.summable] at h1
  have h0 : poissonMeasure lam {0} = ENNReal.ofReal (Real.exp (-(lam : ℝ))) := by
    rw [poissonMeasure_singleton_eq]; simp
  rw [h0] at h1
  have hshift : ∑' n : ℕ, (if n = 0 then (0 : ℝ≥0∞) else poissonMeasure lam {n})
      = ∑' n : ℕ, poissonMeasure lam {n + 1} := by
    rw [tsum_eq_zero_add' CompleteLattice.summable]; simp
  rw [hshift, ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one]
  exact ENNReal.eq_sub_of_add_eq' ENNReal.one_ne_top ((add_comm _ _).trans h1)

private theorem poisson_exp_mwDet {lam : ℝ≥0} {p ew : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hew : 0 ≤ ew) :
    let qW := Real.exp (-(lam : ℝ))
    let eWp := Real.exp (-(lam : ℝ) * p)
    (∑' n : ℕ, poissonMeasure lam {n} * (mwDet p ew n).1.1
        = ENNReal.ofReal (eWp + ((1 - p) * (1 - qW) - (eWp - qW)) * ew))
    ∧ (∑' n : ℕ, poissonMeasure lam {n} * (mwDet p ew n).1.2
        = ENNReal.ofReal (p * (1 - qW) * ew))
    ∧ (∑' n : ℕ, poissonMeasure lam {n} * (mwDet p ew n).2.1
        = ENNReal.ofReal ((1 - p) * (1 - qW) * ew))
    ∧ (∑' n : ℕ, poissonMeasure lam {n} * (mwDet p ew n).2.2
        = ENNReal.ofReal ((qW + p * (1 - qW)) * ew)) := by
  intro qW eWp
  have h1mp : 0 ≤ 1 - p := by linarith
  have h1mp_le1 : 1 - p ≤ 1 := by linarith
  have hqW0 : 0 ≤ qW := (Real.exp_pos _).le
  have hqW1 : qW ≤ 1 := Real.exp_le_one_iff.2 (by linarith [lam.coe_nonneg])
  have heWp_ge : qW ≤ eWp := Real.exp_le_exp.2 (by nlinarith [lam.coe_nonneg])
  have hconv : eWp ≤ (1 - p) + p * qW := exp_neg_mul_le_linear lam.coe_nonneg hp0 hp1
  have hdiff_tot_nn : 0 ≤ (1 - p) * (1 - qW) - (eWp - qW) := by linarith
  have hpoi_pos := tsum_poisson_pos lam
  have hpoi_pow := tsum_poissonMeasure_pow lam h1mp
  have h1m1mp : -(lam : ℝ) * (1 - (1 - p)) = -(lam : ℝ) * p := by ring
  rw [h1m1mp] at hpoi_pow
  have hpoi_pow_pos : ∑' n : ℕ,
      (if n = 0 then (0 : ℝ≥0∞) else poissonMeasure lam {n} * ENNReal.ofReal ((1 - p) ^ n))
      = ENNReal.ofReal (eWp - qW) := by
    have hsplit := hpoi_pow
    rw [tsum_eq_zero_add' CompleteLattice.summable] at hsplit
    have h0 : poissonMeasure lam {0} * ENNReal.ofReal ((1 - p) ^ 0) = ENNReal.ofReal qW := by
      rw [poissonMeasure_singleton_eq]; simp [qW]
    rw [h0] at hsplit
    have hshift : ∑' n : ℕ, (if n = 0 then (0 : ℝ≥0∞)
          else poissonMeasure lam {n} * ENNReal.ofReal ((1 - p) ^ n))
        = ∑' n : ℕ, poissonMeasure lam {n + 1} * ENNReal.ofReal ((1 - p) ^ (n + 1)) := by
      rw [tsum_eq_zero_add' CompleteLattice.summable]; simp
    rw [hshift, ENNReal.ofReal_sub _ hqW0]
    exact ENNReal.eq_sub_of_add_eq' ENNReal.ofReal_ne_top ((add_comm _ _).trans hsplit)
  have hdiff_nn : ∀ n : ℕ, n ≠ 0 → 0 ≤ (1 - p) - (1 - p) ^ n := fun n hn =>
    sub_nonneg.2 ((pow_le_pow_of_le_one h1mp h1mp_le1 (Nat.pos_of_ne_zero hn)).trans_eq (pow_one _))
  have hpoi_diff_pos : ∑' n : ℕ, (if n = 0 then (0 : ℝ≥0∞) else
        poissonMeasure lam {n} * ENNReal.ofReal ((1 - p) - (1 - p) ^ n))
      = ENNReal.ofReal ((1 - p) * (1 - qW) - (eWp - qW)) := by
    have hadd : (∑' n : ℕ, (if n = 0 then (0 : ℝ≥0∞) else
            poissonMeasure lam {n} * ENNReal.ofReal ((1 - p) - (1 - p) ^ n)))
          + ENNReal.ofReal (eWp - qW)
        = ENNReal.ofReal ((1 - p) * (1 - qW)) := by
      rw [← hpoi_pow_pos, ← tsum_add]
      have hterm : ∀ n : ℕ, (if n = 0 then (0 : ℝ≥0∞) else
            poissonMeasure lam {n} * ENNReal.ofReal ((1 - p) - (1 - p) ^ n))
          + (if n = 0 then (0 : ℝ≥0∞) else
            poissonMeasure lam {n} * ENNReal.ofReal ((1 - p) ^ n))
          = (if n = 0 then (0 : ℝ≥0∞) else poissonMeasure lam {n}) * ENNReal.ofReal (1 - p) :=
        fun n => by
          by_cases h0 : n = 0
          · simp [h0]
          · simp only [h0, ↓reduceIte, ← mul_add, ← ENNReal.ofReal_add (hdiff_nn n h0)
              (pow_nonneg h1mp n), sub_add_cancel]
      simp_rw [hterm]
      rw [ENNReal.tsum_mul_right, hpoi_pos, ← ENNReal.ofReal_mul (by linarith), mul_comm]
    rw [ENNReal.ofReal_sub _ (by linarith)]
    exact ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top hadd
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hterm : ∀ n : ℕ, poissonMeasure lam {n} * (mwDet p ew n).1.1
        = (poissonMeasure lam {n} * ENNReal.ofReal ((1 - p) ^ n))
          + (if n = 0 then (0 : ℝ≥0∞) else
              poissonMeasure lam {n} * ENNReal.ofReal ((1 - p) - (1 - p) ^ n))
            * ENNReal.ofReal ew := fun n => by
      dsimp only [mwDet]
      by_cases h0 : n = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte,
          ENNReal.ofReal_add (pow_nonneg h1mp n) (mul_nonneg (hdiff_nn n h0) hew),
          ENNReal.ofReal_mul (hdiff_nn n h0), mul_add, mul_assoc]
    simp_rw [hterm]
    rw [tsum_add, ENNReal.tsum_mul_right, hpoi_pow, hpoi_diff_pos,
      ← ENNReal.ofReal_mul hdiff_tot_nn,
      ← ENNReal.ofReal_add (Real.exp_pos _).le (mul_nonneg hdiff_tot_nn hew)]
  · have hterm : ∀ n : ℕ, poissonMeasure lam {n} * (mwDet p ew n).1.2
        = (if n = 0 then (0 : ℝ≥0∞) else poissonMeasure lam {n})
            * ENNReal.ofReal (p * ew) := fun n => by
      dsimp only [mwDet]; by_cases h0 : n = 0 <;> simp [h0]
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_right, hpoi_pos, ← ENNReal.ofReal_mul (by linarith)]
    congr 1; ring
  · have hterm : ∀ n : ℕ, poissonMeasure lam {n} * (mwDet p ew n).2.1
        = (if n = 0 then (0 : ℝ≥0∞) else poissonMeasure lam {n})
            * ENNReal.ofReal ((1 - p) * ew) := fun n => by
      dsimp only [mwDet]; by_cases h0 : n = 0 <;> simp [h0]
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_right, hpoi_pos, ← ENNReal.ofReal_mul (by linarith)]
    congr 1; ring
  · have hterm : ∀ n : ℕ, poissonMeasure lam {n} * (mwDet p ew n).2.2
        = (if n = 0 then poissonMeasure lam {0}
           else poissonMeasure lam {n} * ENNReal.ofReal p) * ENNReal.ofReal ew := fun n => by
      dsimp only [mwDet]
      by_cases h0 : n = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte, ENNReal.ofReal_mul hp0, mul_assoc]
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_right]
    have hsplit : ∑' n : ℕ, (if n = 0 then poissonMeasure lam {0}
            else poissonMeasure lam {n} * ENNReal.ofReal p)
        = ENNReal.ofReal (qW + p * (1 - qW)) := by
      rw [tsum_eq_zero_add' CompleteLattice.summable]
      have h0 : (if (0 : ℕ) = 0 then poissonMeasure lam {0}
          else poissonMeasure lam {0} * ENNReal.ofReal p) = ENNReal.ofReal qW := by
        simp only [↓reduceIte, poissonMeasure_singleton_eq]; simp [qW]
      rw [h0]
      have hrest : ∑' n : ℕ, (if n + 1 = 0 then poissonMeasure lam {0}
            else poissonMeasure lam {n + 1} * ENNReal.ofReal p)
          = (∑' n : ℕ, if n = 0 then (0 : ℝ≥0∞) else poissonMeasure lam {n})
            * ENNReal.ofReal p := by
        rw [← ENNReal.tsum_mul_right]
        symm; rw [tsum_eq_zero_add' CompleteLattice.summable]; simp
      rw [hrest, hpoi_pos, ← ENNReal.ofReal_mul (by linarith),
        ← ENNReal.ofReal_add hqW0 (mul_nonneg (by linarith) hp0), mul_comm (1 - qW)]
    rw [hsplit, ← ENNReal.ofReal_mul (add_nonneg hqW0 (mul_nonneg hp0 (by linarith)))]

private theorem poisson_exp_pgDet {lam : ℝ≥0} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let qg := Real.exp (-(lam : ℝ))
    (∑' n : ℕ, poissonMeasure lam {n} * (pgDet p n).1.1
        = ENNReal.ofReal (qg + (1 - qg) * (1 - p)))
    ∧ (∑' n : ℕ, poissonMeasure lam {n} * (pgDet p n).1.2
        = ENNReal.ofReal ((1 - qg) * p))
    ∧ (∑' n : ℕ, poissonMeasure lam {n} * (pgDet p n).2.1
        = ENNReal.ofReal ((1 - qg) * (1 - p)))
    ∧ (∑' n : ℕ, poissonMeasure lam {n} * (pgDet p n).2.2
        = ENNReal.ofReal (qg + (1 - qg) * p)) := by
  intro qg
  have h1mp : 0 ≤ 1 - p := by linarith
  have hqg0 : 0 ≤ qg := (Real.exp_pos _).le
  have hqg1 : qg ≤ 1 := Real.exp_le_one_iff.2 (by linarith [lam.coe_nonneg])
  have hpoi_pos := tsum_poisson_pos lam
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [tsum_eq_zero_add' CompleteLattice.summable]
    have h0 : poissonMeasure lam {0} * (pgDet p 0).1.1 = ENNReal.ofReal qg := by
      simp only [pgDet, ↓reduceIte, mul_one, poissonMeasure_singleton_eq]; simp [qg]
    have hrest : ∑' n : ℕ, poissonMeasure lam {n + 1} * (pgDet p (n + 1)).1.1
        = (∑' n : ℕ, if n = 0 then (0 : ℝ≥0∞) else poissonMeasure lam {n})
            * ENNReal.ofReal (1 - p) := by
      rw [← ENNReal.tsum_mul_right]
      symm; rw [tsum_eq_zero_add' CompleteLattice.summable]; simp [pgDet]
    rw [h0, hrest, hpoi_pos, ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_add hqg0 (mul_nonneg (by linarith) h1mp)]
  · have hterm : ∀ n : ℕ, poissonMeasure lam {n} * (pgDet p n).1.2
        = (if n = 0 then (0 : ℝ≥0∞) else poissonMeasure lam {n}) * ENNReal.ofReal p := fun n => by
      by_cases h : n = 0 <;> simp [h, pgDet]
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_right, hpoi_pos, ← ENNReal.ofReal_mul (by linarith)]
  · have hterm : ∀ n : ℕ, poissonMeasure lam {n} * (pgDet p n).2.1
        = (if n = 0 then (0 : ℝ≥0∞) else poissonMeasure lam {n}) * ENNReal.ofReal (1 - p) :=
      fun n => by by_cases h : n = 0 <;> simp [h, pgDet]
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_right, hpoi_pos, ← ENNReal.ofReal_mul (by linarith)]
  · rw [tsum_eq_zero_add' CompleteLattice.summable]
    have h0 : poissonMeasure lam {0} * (pgDet p 0).2.2 = ENNReal.ofReal qg := by
      simp only [pgDet, ↓reduceIte, mul_one, poissonMeasure_singleton_eq]; simp [qg]
    have hrest : ∑' n : ℕ, poissonMeasure lam {n + 1} * (pgDet p (n + 1)).2.2
        = (∑' n : ℕ, if n = 0 then (0 : ℝ≥0∞) else poissonMeasure lam {n})
            * ENNReal.ofReal p := by
      rw [← ENNReal.tsum_mul_right]
      symm; rw [tsum_eq_zero_add' CompleteLattice.summable]; simp [pgDet]
    rw [h0, hrest, hpoi_pos, ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_add hqg0 (mul_nonneg (by linarith) hp0)]

private def chainOfAux (p ew : ℝ) {M : ℕ} (dw : Fin (M + 1) → ℕ) (dg : Fin M → ℕ) :
    (n : ℕ) → n ≤ M → ℝ≥0∞ × ℝ≥0∞
  | 0, _ => vmMul (ENNReal.ofReal (1 - p), ENNReal.ofReal p) (mwDet p ew (dw ⟨0, Nat.succ_pos M⟩))
  | n + 1, hle => vmMul (vmMul (chainOfAux p ew dw dg n (by omega)) (pgDet p (dg ⟨n, by omega⟩)))
      (mwDet p ew (dw ⟨n + 1, by omega⟩))

private def expVecAux (v_init : ℝ≥0∞ × ℝ≥0∞) (MW PG : (ℝ≥0∞ × ℝ≥0∞) × (ℝ≥0∞ × ℝ≥0∞)) :
    ℕ → ℝ≥0∞ × ℝ≥0∞
  | 0 => vmMul v_init MW
  | n + 1 => vmMul (vmMul (expVecAux v_init MW PG n) PG) MW

/-- Stage 3 Perron-Frobenius bound: iterating `expVecAux` against a right super-eigenvector
`(v₀, v₁, ρ)` of `redrawn1MarkovMat`. -/
private theorem expVecAux_pf_le {r a W step d θ v₀ v₁ ρ : ℝ}
    (hr : 0 ≤ r) (ha : 0 < a) (hW0 : 0 ≤ W) (hWle : W ≤ step) (hd : 0 ≤ d)
    (hv₀ : 0 ≤ v₀) (hv₁ : 0 ≤ v₁) (hρ : 0 ≤ ρ)
    (hA0 : (redrawn1MarkovMat r a W step d θ).1.1 * v₀
        + (redrawn1MarkovMat r a W step d θ).1.2 * v₁ ≤ ρ * v₀)
    (hA1 : (redrawn1MarkovMat r a W step d θ).2.1 * v₀
        + (redrawn1MarkovMat r a W step d θ).2.2 * v₁ ≤ ρ * v₁) (n : ℕ) :
    let p := Real.exp (-a * d)
    let ew := Real.exp θ
    let qW := Real.exp (-r * W)
    let eWp := Real.exp (-r * W * p)
    let qg := Real.exp (-r * (step - W))
    let MW : (ℝ≥0∞ × ℝ≥0∞) × (ℝ≥0∞ × ℝ≥0∞) :=
      ((ENNReal.ofReal (eWp + ((1 - p) * (1 - qW) - (eWp - qW)) * ew),
        ENNReal.ofReal (p * (1 - qW) * ew)),
       (ENNReal.ofReal ((1 - p) * (1 - qW) * ew),
        ENNReal.ofReal ((qW + p * (1 - qW)) * ew)))
    let PG : (ℝ≥0∞ × ℝ≥0∞) × (ℝ≥0∞ × ℝ≥0∞) :=
      ((ENNReal.ofReal (qg + (1 - qg) * (1 - p)), ENNReal.ofReal ((1 - qg) * p)),
       (ENNReal.ofReal ((1 - qg) * (1 - p)), ENNReal.ofReal (qg + (1 - qg) * p)))
    let v_init : ℝ≥0∞ × ℝ≥0∞ := (ENNReal.ofReal (1 - p), ENNReal.ofReal p)
    (expVecAux v_init MW PG n).1 * ENNReal.ofReal v₀
      + (expVecAux v_init MW PG n).2 * ENNReal.ofReal v₁
      ≤ ENNReal.ofReal (((1 - p) * v₀ + p * v₁) * ρ ^ (n + 1)) := by
  intro p ew qW eWp qg MW PG v_init
  have ⟨h1mp, hp1⟩ := exp_le_prob_le_one ha hd
  have hp0 : 0 < p := Real.exp_pos _
  have hew0 : 0 < ew := Real.exp_pos _
  have hqW1 : qW ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hqg1 : qg ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hconvW : eWp ≤ (1 - p) + p * qW := by
    have := exp_neg_mul_le_linear (mul_nonneg hr hW0) hp0.le hp1
    simpa [eWp, qW, neg_mul] using this
  have hW00_nn : 0 ≤ eWp + ((1 - p) * (1 - qW) - (eWp - qW)) * ew := by
    have h1 : 0 ≤ (1 - p) * (1 - qW) - (eWp - qW) := by linarith
    have h2 : 0 ≤ eWp := (Real.exp_pos _).le
    positivity
  have hpg00_nn : 0 ≤ qg + (1 - qg) * (1 - p) :=
    add_nonneg (Real.exp_pos _).le (mul_nonneg (by linarith) h1mp)
  have hpg01_nn : 0 ≤ (1 - qg) * p := mul_nonneg (by linarith) hp0.le
  have hpg10_nn : 0 ≤ (1 - qg) * (1 - p) := mul_nonneg (by linarith) h1mp
  have hpg11_nn : 0 ≤ qg + (1 - qg) * p :=
    add_nonneg (Real.exp_pos _).le (mul_nonneg (by linarith) hp0.le)
  have hmw01_nn : 0 ≤ p * (1 - qW) * ew := mul_nonneg (mul_nonneg hp0.le (by linarith)) hew0.le
  have hmw10_nn : 0 ≤ (1 - p) * (1 - qW) * ew :=
    mul_nonneg (mul_nonneg h1mp (by linarith)) hew0.le
  have hmw11_nn : 0 ≤ (qW + p * (1 - qW)) * ew :=
    mul_nonneg (add_nonneg (Real.exp_pos _).le (mul_nonneg hp0.le (by linarith))) hew0.le
  have hstat : vmMul v_init PG = v_init := by
    dsimp only [vmMul, v_init, PG]
    ext
    · change ENNReal.ofReal (1 - p) * ENNReal.ofReal (qg + (1 - qg) * (1 - p))
          + ENNReal.ofReal p * ENNReal.ofReal ((1 - qg) * (1 - p)) = ENNReal.ofReal (1 - p)
      rw [← ENNReal.ofReal_mul h1mp, ← ENNReal.ofReal_mul hp0.le,
        ← ENNReal.ofReal_add (mul_nonneg h1mp hpg00_nn) (mul_nonneg hp0.le hpg10_nn)]
      congr 1; ring
    · change ENNReal.ofReal (1 - p) * ENNReal.ofReal ((1 - qg) * p)
          + ENNReal.ofReal p * ENNReal.ofReal (qg + (1 - qg) * p) = ENNReal.ofReal p
      rw [← ENNReal.ofReal_mul h1mp, ← ENNReal.ofReal_mul hp0.le,
        ← ENNReal.ofReal_add (mul_nonneg h1mp hpg01_nn) (mul_nonneg hp0.le hpg11_nn)]
      congr 1; ring
  let A := redrawn1MarkovMat r a W step d θ
  have hA_eq00 : PG.1.1 * MW.1.1 + PG.1.2 * MW.2.1 = ENNReal.ofReal A.1.1 := by
    dsimp only [PG, MW, A, redrawn1MarkovMat]
    rw [← ENNReal.ofReal_mul hpg00_nn, ← ENNReal.ofReal_mul hpg01_nn,
      ← ENNReal.ofReal_add (mul_nonneg hpg00_nn hW00_nn) (mul_nonneg hpg01_nn hmw10_nn)]
  have hA_eq01 : PG.1.1 * MW.1.2 + PG.1.2 * MW.2.2 = ENNReal.ofReal A.1.2 := by
    dsimp only [PG, MW, A, redrawn1MarkovMat]
    rw [← ENNReal.ofReal_mul hpg00_nn, ← ENNReal.ofReal_mul hpg01_nn,
      ← ENNReal.ofReal_add (mul_nonneg hpg00_nn hmw01_nn) (mul_nonneg hpg01_nn hmw11_nn)]
  have hA_eq10 : PG.2.1 * MW.1.1 + PG.2.2 * MW.2.1 = ENNReal.ofReal A.2.1 := by
    dsimp only [PG, MW, A, redrawn1MarkovMat]
    rw [← ENNReal.ofReal_mul hpg10_nn, ← ENNReal.ofReal_mul hpg11_nn,
      ← ENNReal.ofReal_add (mul_nonneg hpg10_nn hW00_nn) (mul_nonneg hpg11_nn hmw10_nn)]
  have hA_eq11 : PG.2.1 * MW.1.2 + PG.2.2 * MW.2.2 = ENNReal.ofReal A.2.2 := by
    dsimp only [PG, MW, A, redrawn1MarkovMat]
    rw [← ENNReal.ofReal_mul hpg10_nn, ← ENNReal.ofReal_mul hpg11_nn,
      ← ENNReal.ofReal_add (mul_nonneg hpg10_nn hmw01_nn) (mul_nonneg hpg11_nn hmw11_nn)]
  have hA0_nn : 0 ≤ A.1.1 ∧ 0 ≤ A.1.2 ∧ 0 ≤ A.2.1 ∧ 0 ≤ A.2.2 := by
    dsimp only [A, redrawn1MarkovMat]
    exact ⟨add_nonneg (mul_nonneg hpg00_nn hW00_nn) (mul_nonneg hpg01_nn hmw10_nn),
      add_nonneg (mul_nonneg hpg00_nn hmw01_nn) (mul_nonneg hpg01_nn hmw11_nn),
      add_nonneg (mul_nonneg hpg10_nn hW00_nn) (mul_nonneg hpg11_nn hmw10_nn),
      add_nonneg (mul_nonneg hpg10_nn hmw01_nn) (mul_nonneg hpg11_nn hmw11_nn)⟩
  have hA_step : ∀ x : ℝ≥0∞ × ℝ≥0∞,
      (vmMul (vmMul x PG) MW).1 * ENNReal.ofReal v₀
        + (vmMul (vmMul x PG) MW).2 * ENNReal.ofReal v₁
      ≤ ENNReal.ofReal ρ * (x.1 * ENNReal.ofReal v₀ + x.2 * ENNReal.ofReal v₁) := by
    intro x
    have hre : (vmMul (vmMul x PG) MW).1 * ENNReal.ofReal v₀
          + (vmMul (vmMul x PG) MW).2 * ENNReal.ofReal v₁
        = x.1 * ((PG.1.1 * MW.1.1 + PG.1.2 * MW.2.1) * ENNReal.ofReal v₀
              + (PG.1.1 * MW.1.2 + PG.1.2 * MW.2.2) * ENNReal.ofReal v₁)
          + x.2 * ((PG.2.1 * MW.1.1 + PG.2.2 * MW.2.1) * ENNReal.ofReal v₀
              + (PG.2.1 * MW.1.2 + PG.2.2 * MW.2.2) * ENNReal.ofReal v₁) := by
      dsimp only [vmMul]; ring
    rw [hre, hA_eq00, hA_eq01, hA_eq10, hA_eq11,
      ← ENNReal.ofReal_mul hA0_nn.1, ← ENNReal.ofReal_mul hA0_nn.2.1,
      ← ENNReal.ofReal_add (mul_nonneg hA0_nn.1 hv₀) (mul_nonneg hA0_nn.2.1 hv₁),
      ← ENNReal.ofReal_mul hA0_nn.2.2.1, ← ENNReal.ofReal_mul hA0_nn.2.2.2,
      ← ENNReal.ofReal_add (mul_nonneg hA0_nn.2.2.1 hv₀) (mul_nonneg hA0_nn.2.2.2 hv₁)]
    calc x.1 * ENNReal.ofReal (A.1.1 * v₀ + A.1.2 * v₁)
            + x.2 * ENNReal.ofReal (A.2.1 * v₀ + A.2.2 * v₁)
        ≤ x.1 * ENNReal.ofReal (ρ * v₀) + x.2 * ENNReal.ofReal (ρ * v₁) :=
          add_le_add (mul_le_mul_right (ENNReal.ofReal_le_ofReal hA0) _)
            (mul_le_mul_right (ENNReal.ofReal_le_ofReal hA1) _)
      _ = ENNReal.ofReal ρ * (x.1 * ENNReal.ofReal v₀ + x.2 * ENNReal.ofReal v₁) := by
          rw [ENNReal.ofReal_mul hρ, ENNReal.ofReal_mul hρ]; ring
  induction n with
  | zero =>
    change (vmMul v_init MW).1 * ENNReal.ofReal v₀ + (vmMul v_init MW).2 * ENNReal.ofReal v₁ ≤ _
    rw [← hstat]
    refine (hA_step v_init).trans_eq ?_
    dsimp only [v_init]
    rw [pow_one, ← ENNReal.ofReal_mul h1mp, ← ENNReal.ofReal_mul hp0.le,
      ← ENNReal.ofReal_add (mul_nonneg h1mp hv₀) (mul_nonneg hp0.le hv₁),
      ← ENNReal.ofReal_mul hρ, mul_comm ρ]
  | succ n ihn =>
    change (vmMul (vmMul (expVecAux v_init MW PG n) PG) MW).1 * ENNReal.ofReal v₀
        + (vmMul (vmMul (expVecAux v_init MW PG n) PG) MW).2 * ENNReal.ofReal v₁ ≤ _
    refine (hA_step (expVecAux v_init MW PG n)).trans ((mul_le_mul_right ihn _).trans_eq ?_)
    rw [← ENNReal.ofReal_mul hρ, pow_succ]; congr 1; ring

open Classical in
/-- **Exact 2×2 Markov Perron-Frobenius MGF bound for a single `Redrawn` exponential
(`lintegral_exp_redrawn1_markov_le`):**
for `C ~ EpisodeProcess r (dirac 1)` and independent i.i.d. `L ~ Exp(a)`, non-overlapping windows
`[u₀ + k * step, u₀ + k * step + W]` (`0 ≤ W ≤ step`), threshold `d ≥ 0`, tilt `θ ≥ 0`, and ANY
explicit right super-eigenvector `(v₀, v₁, ρ)` of `redrawn1MarkovMat r a W step d θ` with
`1 ≤ v₀`, `1 ≤ v₁`, `0 ≤ ρ`:
`∫⁻ ω, ofReal (exp (θ * ∑ k ∈ range N, if bad k ω then 1 else 0)) ∂P`
`≤ ofReal (((1 - exp (-a * d)) * v₀ + exp (-a * d) * v₁) * ρ ^ N)`. -/
theorem lintegral_exp_redrawn1_markov_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {C : Ω → Time → ℝ} {L : Ω → ℤ → ℝ}
    {r a W step d θ v₀ v₁ ρ : ℝ}
    (hr : 0 ≤ r) (ha : 0 < a) (hW0 : 0 ≤ W) (hWle : W ≤ step) (hd : 0 ≤ d) (_hθ : 0 ≤ θ)
    (hv₀ : 1 ≤ v₀) (hv₁ : 1 ≤ v₁) (hρ : 0 ≤ ρ)
    (hmC : Measurable C) (hmL : Measurable L)
    (hC_ep : EpisodeProcess r (Measure.dirac 1) C P)
    (hL_iid : iIndepFun (fun z ω => L ω z) P)
    (hL_law : ∀ z, HasLaw (fun ω => L ω z) (expMeasure a) P)
    (hind_CL : IndepFun C L P)
    (hA0 : (redrawn1MarkovMat r a W step d θ).1.1 * v₀
        + (redrawn1MarkovMat r a W step d θ).1.2 * v₁ ≤ ρ * v₀)
    (hA1 : (redrawn1MarkovMat r a W step d θ).2.1 * v₀
        + (redrawn1MarkovMat r a W step d θ).2.2 * v₁ ≤ ρ * v₁)
    (u₀ : Time) (N : ℕ) :
    let u : ℕ → Time := fun k => u₀ + (k : ℝ) * step
    let bad : ℕ → Ω → Prop := fun k ω =>
      ∃ z : ℤ, ⌊C ω (u k)⌋ ≤ z ∧ z ≤ ⌊C ω (u k + W)⌋ ∧ d < L ω z
    ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * ∑ k ∈ Finset.range N, if bad k ω then (1 : ℝ) else 0)) ∂P
      ≤ ENNReal.ofReal (((1 - Real.exp (-a * d)) * v₀ + Real.exp (-a * d) * v₁) * ρ ^ N) := by
  intro u bad
  set p : ℝ := Real.exp (-a * d)
  set ew : ℝ := Real.exp θ
  have ⟨h1mp, hp1⟩ := exp_le_prob_le_one ha hd
  have hp0 : 0 < p := Real.exp_pos _
  have hew0 : 0 < ew := Real.exp_pos _
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp only [Finset.range_zero, Finset.sum_empty, mul_zero, Real.exp_zero, ENNReal.ofReal_one,
      lintegral_const, measure_univ, mul_one, pow_zero]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  · obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN_pos.ne'
    let pt : Fin (2 * (M + 1)) → Time := fun i =>
      if i.1 % 2 = 0 then u (i.1 / 2) else u (i.1 / 2) + W
    have hpt_mono : Monotone pt := by
      intro i j hij
      dsimp only [pt, u]
      have hdiv : i.1 / 2 ≤ j.1 / 2 := Nat.div_le_div_right hij
      rcases eq_or_lt_of_le hdiv with hdeq | hdlt
      · by_cases hi : i.1 % 2 = 0 <;> by_cases hj : j.1 % 2 = 0
        · simp [hi, hj, hdeq]
        · simp [hi, hj, hdeq, hW0]
        · omega
        · simp [hi, hj, hdeq]
      · have hstep_le : ((i.1 / 2 : ℕ) : ℝ) + 1 ≤ ((j.1 / 2 : ℕ) : ℝ) := by exact_mod_cast hdlt
        by_cases hi : i.1 % 2 = 0 <;> by_cases hj : j.1 % 2 = 0 <;>
          simp only [hi, hj, ↓reduceIte] <;> nlinarith
    let G : Ω → (Fin (2 * (M + 1)) → ℤ) := fun ω i => ⌊C ω (pt i)⌋
    have hmG_C : Measurable fun f : Time → ℝ => (fun i : Fin (2 * (M + 1)) => ⌊f (pt i)⌋) :=
      measurable_pi_iff.2 fun i => Int.measurable_floor.comp (measurable_pi_apply (pt i))
    have hmG : Measurable G := hmG_C.comp hmC
    have hind_GL : IndepFun G L P := hind_CL.comp hmG_C measurable_id
    let badG : (Fin (2 * (M + 1)) → ℤ) → ℕ → (ℤ → ℝ) → Prop := fun g k f =>
      if hk : k < M + 1 then
        ∃ z : ℤ, g ⟨2 * k, by omega⟩ ≤ z ∧ z ≤ g ⟨2 * k + 1, by omega⟩ ∧ d < f z
      else False
    let exprG : (Fin (2 * (M + 1)) → ℤ) → (ℤ → ℝ) → ℝ≥0∞ := fun g f =>
      ENNReal.ofReal (Real.exp (θ * ∑ k ∈ Finset.range (M + 1), if badG g k f then (1 : ℝ) else 0))
    have hm_exprG : ∀ g, Measurable (exprG g) := fun g =>
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_const.mul
        (Finset.measurable_sum _ fun k _ => Measurable.ite (by
          dsimp only [badG]
          by_cases hk : k < M + 1
          · simp only [hk, ↓reduceDIte]
            let z₁ := g ⟨2 * k, by omega⟩
            let z₂ := g ⟨2 * k + 1, by omega⟩
            have heq : {f : ℤ → ℝ | ∃ z : ℤ, z₁ ≤ z ∧ z ≤ z₂ ∧ d < f z}
                = ⋃ z ∈ Finset.Icc z₁ z₂, {f : ℤ → ℝ | d < f z} := by ext f; simp
            rw [heq]
            exact Finset.measurableSet_biUnion _ fun z _ =>
              measurableSet_lt measurable_const (measurable_pi_apply z)
          · simp only [hk, ↓reduceDIte]; exact MeasurableSet.empty)
          measurable_const measurable_const)))
    have hpt_G : ∀ ω, ENNReal.ofReal (Real.exp
          (θ * ∑ k ∈ Finset.range (M + 1), if bad k ω then (1 : ℝ) else 0))
        = exprG (G ω) (L ω) := fun ω => by
      dsimp only [exprG]; congr 3; refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.1 hk
      have h2k : pt ⟨2 * k, by omega⟩ = u k := by
        dsimp only [pt]; simp [Nat.mul_mod_right, Nat.mul_div_right k two_pos]
      have h2k1 : pt ⟨2 * k + 1, by omega⟩ = u k + W := by
        dsimp only [pt]
        have hd1 : (2 * k + 1) / 2 = k := by omega
        simp [hd1]
      have hiff : bad k ω ↔ badG (G ω) k (L ω) := by
        dsimp only [bad, badG, G]; rw [dite_eq_left hk', h2k, h2k1]
      simp [hiff]
    have hdisint : ∫⁻ ω, exprG (G ω) (L ω) ∂P
        = ∑' g : Fin (2 * (M + 1)) → ℤ, P {ω | G ω = g} * ∫⁻ ω, exprG g (L ω) ∂P := by
      have hdisj : Pairwise fun g₁ g₂ : Fin (2 * (M + 1)) → ℤ =>
          Disjoint (G ⁻¹' {g₁}) (G ⁻¹' {g₂}) :=
        fun _ _ hne => Set.disjoint_left.2 fun _ h1 h2 => hne (h1.symm.trans h2)
      have huniv : (⋃ g : Fin (2 * (M + 1)) → ℤ, G ⁻¹' {g}) = Set.univ := by ext ω; simp
      rw [← setLIntegral_univ, ← huniv,
        lintegral_iUnion (fun g => hmG (measurableSet_singleton g)) hdisj]
      refine tsum_congr fun g => ?_
      have hcon : ∫⁻ ω in G ⁻¹' {g}, exprG (G ω) (L ω) ∂P
          = ∫⁻ ω, (G ⁻¹' {g}).indicator (fun _ => (1 : ℝ≥0∞)) ω * exprG g (L ω) ∂P := by
        rw [← lintegral_indicator (hmG (measurableSet_singleton g))]
        refine lintegral_congr fun ω => ?_
        by_cases h : ω ∈ G ⁻¹' {g}
        · have hg : G ω = g := h; simp [h, hg]
        · simp [h]
      rw [hcon]
      let ind_g : (Fin (2 * (M + 1)) → ℤ) → ℝ≥0∞ :=
        ({g} : Set (Fin (2 * (M + 1)) → ℤ)).indicator (fun _ => 1)
      have hm_ind_g : Measurable ind_g := measurable_const.indicator (measurableSet_singleton g)
      have hsplit := lintegral_mul_indep (f := fun ω => ind_g (G ω)) (g := fun ω => exprG g (L ω))
        (hm_ind_g.comp hmG) ((hm_exprG g).comp hmL) (hind_GL.comp hm_ind_g (hm_exprG g))
      have hind_eq : ∀ ω, (G ⁻¹' {g}).indicator (fun _ => (1 : ℝ≥0∞)) ω = ind_g (G ω) :=
        fun ω => by by_cases h : G ω = g <;> simp [ind_g, h]
      simp_rw [hind_eq]
      rw [hsplit]
      have hI1 : ∫⁻ ω, ind_g (G ω) ∂P = P {ω | G ω = g} := by
        simp_rw [← hind_eq]
        rw [lintegral_indicator (hmG (measurableSet_singleton g)), setLIntegral_one]; rfl
      rw [hI1]
    let dwOf : (Fin (2 * (M + 1)) → ℤ) → (Fin (M + 1) → ℕ) := fun g k =>
      (g ⟨2 * k.1 + 1, by omega⟩ - g ⟨2 * k.1, by omega⟩).toNat
    let dgOf : (Fin (2 * (M + 1)) → ℤ) → (Fin M → ℕ) := fun g k =>
      (g ⟨2 * (k.1 + 1), by omega⟩ - g ⟨2 * k.1 + 1, by omega⟩).toNat
    have hL_eval : ∀ g : Fin (2 * (M + 1)) → ℤ, Monotone g →
        ∫⁻ ω, exprG g (L ω) ∂P
          = (chainOfAux p ew (dwOf g) (dgOf g) M le_rfl).1
            + (chainOfAux p ew (dwOf g) (dgOf g) M le_rfl).2 := by
      intro g hg
      let lo : ℕ → ℤ := fun k =>
        if hk : k < M + 1 then g ⟨2 * k, by omega⟩ else g ⟨2 * M + 1, by omega⟩
      let hi : ℕ → ℤ := fun k =>
        if hk : k < M + 1 then g ⟨2 * k + 1, by omega⟩ else g ⟨2 * M + 1, by omega⟩
      have hlo : ∀ k, lo k ≤ hi k := fun k => by
        dsimp only [lo, hi]; split_ifs with hk
        · exact hg (Fin.le_iff_val_le_val.2 (by dsimp; omega))
        · exact le_rfl
      have hst : ∀ k, hi k ≤ lo (k + 1) := fun k => by
        dsimp only [lo, hi]; split_ifs with h1 h2
        · exact hg (Fin.le_iff_val_le_val.2 (by dsimp; omega))
        · exact hg (Fin.le_iff_val_le_val.2 (by dsimp; omega))
        · omega
        · exact le_rfl
      have hch := lintegral_chain_L ha hd hL_iid hmL hL_law lo hi hlo hst M (θ := θ)
      have hch_eq : ∀ (n : ℕ) (hn : n ≤ M),
          matChainAux p ew lo hi n = chainOfAux p ew (dwOf g) (dgOf g) n hn := by
        intro n; induction n with
        | zero =>
          intro hn; dsimp only [matChainAux, chainOfAux, dwOf, lo, hi]
          simp only [Nat.succ_pos, ↓reduceDIte]
        | succ n ihn =>
          intro hn; dsimp only [matChainAux, chainOfAux]
          rw [ihn (by omega)]
          dsimp only [dwOf, dgOf, lo, hi]
          have h1 : n + 1 < M + 1 := by omega
          have h2 : n < M + 1 := by omega
          simp only [h1, h2, ↓reduceDIte]
      have htot : ∫⁻ ω, exprG g (L ω) ∂P
          = (∫⁻ ω, (if L ω (hi M) ≤ d then exprG g (L ω) else 0) ∂P)
            + (∫⁻ ω, (if d < L ω (hi M) then exprG g (L ω) else 0) ∂P) := by
        have hm0 : Measurable fun ω => if L ω (hi M) ≤ d then exprG g (L ω) else 0 :=
          Measurable.ite (measurableSet_le ((measurable_pi_apply _).comp hmL) measurable_const)
            ((hm_exprG g).comp hmL) measurable_const
        rw [← lintegral_add_left hm0]
        refine lintegral_congr fun ω => ?_
        by_cases h : L ω (hi M) ≤ d <;> simp [h, not_lt.2, not_le.1]
      have hbad_eq' : ∀ k ∈ Finset.range (M + 1), ∀ ω,
          badG g k (L ω) ↔ (∃ z : ℤ, lo k ≤ z ∧ z ≤ hi k ∧ d < L ω z) := fun k hk ω => by
        have hk' := Finset.mem_range.1 hk
        dsimp only [badG, lo, hi]; simp only [hk', ↓reduceDIte]
      have hf1 : ∫⁻ ω, (if L ω (hi M) ≤ d then exprG g (L ω) else 0) ∂P
          = (chainOfAux p ew (dwOf g) (dgOf g) M le_rfl).1 := by
        rw [← hch_eq M le_rfl, ← congrArg Prod.fst hch]
        refine lintegral_congr fun ω => ?_; dsimp only [exprG]
        by_cases h : L ω (hi M) ≤ d
        · simp only [h, ↓reduceIte]; congr 3
          refine Finset.sum_congr rfl fun k hk => by simp [hbad_eq' k hk ω]
        · simp [h]
      have hf2 : ∫⁻ ω, (if d < L ω (hi M) then exprG g (L ω) else 0) ∂P
          = (chainOfAux p ew (dwOf g) (dgOf g) M le_rfl).2 := by
        rw [← hch_eq M le_rfl, ← congrArg Prod.snd hch]
        refine lintegral_congr fun ω => ?_; dsimp only [exprG]
        by_cases h : d < L ω (hi M)
        · simp only [h, ↓reduceIte]; congr 3
          refine Finset.sum_congr rfl fun k hk => by simp [hbad_eq' k hk ω]
        · simp [h]
      rw [htot, hf1, hf2]
    have hreass : ∑' g : Fin (2 * (M + 1)) → ℤ, P {ω | G ω = g} * ∫⁻ ω, exprG g (L ω) ∂P
        = ∫⁻ ω, ((chainOfAux p ew (dwOf (G ω)) (dgOf (G ω)) M le_rfl).1
            + (chainOfAux p ew (dwOf (G ω)) (dgOf (G ω)) M le_rfl).2) ∂P := by
      have hterm_g : ∀ g : Fin (2 * (M + 1)) → ℤ,
          P {ω | G ω = g} * ∫⁻ ω, exprG g (L ω) ∂P
            = P {ω | G ω = g} * ((chainOfAux p ew (dwOf g) (dgOf g) M le_rfl).1
                + (chainOfAux p ew (dwOf g) (dgOf g) M le_rfl).2) := fun g => by
        by_cases hg : Monotone g
        · rw [hL_eval g hg]
        · have hemp : {ω | G ω = g} = ∅ := Set.eq_empty_of_forall_notMem fun ω hω => hg <| by
            rw [← hω]; intro i j hij; exact Int.floor_mono (hC_ep.monotone ω (hpt_mono hij))
          rw [hemp, measure_empty, zero_mul, zero_mul]
      simp_rw [hterm_g]
      have hdisj : Pairwise fun g₁ g₂ : Fin (2 * (M + 1)) → ℤ =>
          Disjoint (G ⁻¹' {g₁}) (G ⁻¹' {g₂}) :=
        fun _ _ hne => Set.disjoint_left.2 fun _ h1 h2 => hne (h1.symm.trans h2)
      have huniv : (⋃ g : Fin (2 * (M + 1)) → ℤ, G ⁻¹' {g}) = Set.univ := by ext ω; simp
      rw [← setLIntegral_univ, ← huniv,
        lintegral_iUnion (fun g => hmG (measurableSet_singleton g)) hdisj]
      refine tsum_congr fun g => ?_
      rw [setLIntegral_congr_fun (hmG (measurableSet_singleton g))
        (g := fun _ => (chainOfAux p ew (dwOf g) (dgOf g) M le_rfl).1
          + (chainOfAux p ew (dwOf g) (dgOf g) M le_rfl).2)
        (fun ω (hω : G ω = g) => by rw [hω]), setLIntegral_const, mul_comm]; rfl
    let incC : Fin (2 * M + 1) → Ω → ℕ := fun j ω =>
      ⌊C ω (pt ⟨j.1 + 1, by omega⟩) - C ω (pt ⟨j.1, by omega⟩)⌋.toNat
    have hm_incC : ∀ j : Fin (2 * M + 1), Measurable (incC j) := fun j =>
      (measurable_from_top (f := Int.toNat)).comp (Int.measurable_floor.comp
        (((measurable_pi_apply _).comp hmC).sub ((measurable_pi_apply _).comp hmC)))
    have hind_incC : iIndepFun incC P := by
      have hraw := hC_ep.increments (2 * M + 1) (fun i => pt ⟨i.1, by omega⟩) (by
        intro i j hij; exact hpt_mono (Fin.le_iff_val_le_val.2 hij))
      have hcomp := hraw.comp (fun _ x => ⌊x⌋.toNat)
        (fun _ => (measurable_from_top (f := Int.toNat)).comp Int.measurable_floor)
      convert hcomp using 1; funext i ω; rfl
    have hlaw_incC : ∀ j : Fin (2 * M + 1),
        HasLaw (incC j) (poissonMeasure (Real.toNNReal
          (r * (pt ⟨j.1 + 1, by omega⟩ - pt ⟨j.1, by omega⟩)))) P := by
      intro j
      have hle : pt ⟨j.1, by omega⟩ ≤ pt ⟨j.1 + 1, by omega⟩ :=
        hpt_mono (Fin.le_iff_val_le_val.2 (Nat.le_succ _))
      have hlaw := hC_ep.law _ _ hle
      refine ⟨(hm_incC j).aemeasurable, ?_⟩
      have hphi : Measurable (fun x : ℝ => ⌊x⌋.toNat) :=
        (measurable_from_top (f := Int.toNat)).comp Int.measurable_floor
      change P.map ((fun x : ℝ => ⌊x⌋.toNat) ∘ fun ω => C ω (pt ⟨j.1 + 1, by omega⟩)
          - C ω (pt ⟨j.1, by omega⟩)) = _
      rw [← AEMeasurable.map_map_of_aemeasurable hphi.aemeasurable hlaw.aemeasurable, hlaw.map_eq]
      ext s hs
      rw [Measure.map_apply hphi hs]
      unfold GenerativeWorld.pauseLaw
      rw [Measure.sum_apply _ (hphi hs)]
      have hterm : ∀ n : ℕ, (poissonMeasure (Real.toNNReal
          (r * (pt ⟨j.1 + 1, by omega⟩ - pt ⟨j.1, by omega⟩))) {n}
          • GenerativeWorld.sumLaw (Measure.dirac 1) n) ((fun x : ℝ => ⌊x⌋.toNat) ⁻¹' s)
          = if n ∈ s then poissonMeasure (Real.toNNReal
              (r * (pt ⟨j.1 + 1, by omega⟩ - pt ⟨j.1, by omega⟩))) {n} else 0 := fun n => by
        rw [smul_apply, smul_eq_mul, sumLaw_dirac_one, Measure.dirac_apply' _ (hphi hs)]
        by_cases hn : n ∈ s
        · have hmem : (n : ℝ) ∈ (fun x : ℝ => ⌊x⌋.toNat) ⁻¹' s := by
            simp only [Set.mem_preimage, Int.floor_natCast, Int.toNat_natCast]; exact hn
          simp [hn, hmem]
        · have hmem : (n : ℝ) ∉ (fun x : ℝ => ⌊x⌋.toNat) ⁻¹' s := by
            simp only [Set.mem_preimage, Int.floor_natCast, Int.toNat_natCast]; exact hn
          simp [hn, hmem]
      simp_rw [hterm]
      rw [← Set.biUnion_of_singleton s, measure_biUnion (Set.to_countable s)
        (fun a _ b _ hab => Set.disjoint_singleton.2 hab) (fun a _ => measurableSet_singleton a),
        tsum_subtype s fun n => poissonMeasure _ {n}]
      refine tsum_congr fun n => ?_; by_cases hn : n ∈ s <;> simp [hn]
    have hae_inc : ∀ᵐ ω ∂P,
        (∀ k : Fin (M + 1), dwOf (G ω) k = incC ⟨2 * k.1, by omega⟩ ω)
          ∧ (∀ k : Fin M, dgOf (G ω) k = incC ⟨2 * k.1 + 1, by omega⟩ ω) := by
      have hall_int : ∀ᵐ ω ∂P, ∀ i : Fin (2 * (M + 1)), ∃ z : ℤ, C ω (pt i) = (z : ℝ) :=
        ae_all_iff.2 fun i => episode_dirac_ae_int hC_ep (pt i)
      filter_upwards [hall_int] with ω hint
      constructor
      · intro k
        obtain ⟨z₁, hz₁⟩ := hint ⟨2 * k.1, by omega⟩
        obtain ⟨z₂, hz₂⟩ := hint ⟨2 * k.1 + 1, by omega⟩
        dsimp only [dwOf, G, incC]
        rw [hz₁, hz₂, Int.floor_intCast, Int.floor_intCast,
          show (z₂ : ℝ) - (z₁ : ℝ) = ((z₂ - z₁ : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast]
      · intro k
        obtain ⟨z₁, hz₁⟩ := hint ⟨2 * k.1 + 1, by omega⟩
        obtain ⟨z₂, hz₂⟩ := hint ⟨2 * (k.1 + 1), by omega⟩
        dsimp only [dgOf, G, incC]
        have hidx_eq : (⟨2 * k.1 + 1 + 1, by omega⟩ : Fin (2 * (M + 1)))
            = ⟨2 * (k.1 + 1), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx_eq, hz₁, hz₂, Int.floor_intCast, Int.floor_intCast,
          show (z₂ : ℝ) - (z₁ : ℝ) = ((z₂ - z₁ : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast]
    let lamW : ℝ≥0 := Real.toNNReal (r * W)
    let lamG : ℝ≥0 := Real.toNNReal (r * (step - W))
    have hlamW_coe : (lamW : ℝ) = r * W := Real.coe_toNNReal _ (mul_nonneg hr hW0)
    have hlamG_coe : (lamG : ℝ) = r * (step - W) :=
      Real.coe_toNNReal _ (mul_nonneg hr (by linarith))
    let qW : ℝ := Real.exp (-r * W)
    let eWp : ℝ := Real.exp (-r * W * p)
    let qg : ℝ := Real.exp (-r * (step - W))
    let MW : (ℝ≥0∞ × ℝ≥0∞) × (ℝ≥0∞ × ℝ≥0∞) :=
      ((ENNReal.ofReal (eWp + ((1 - p) * (1 - qW) - (eWp - qW)) * ew),
        ENNReal.ofReal (p * (1 - qW) * ew)),
       (ENNReal.ofReal ((1 - p) * (1 - qW) * ew),
        ENNReal.ofReal ((qW + p * (1 - qW)) * ew)))
    let PG : (ℝ≥0∞ × ℝ≥0∞) × (ℝ≥0∞ × ℝ≥0∞) :=
      ((ENNReal.ofReal (qg + (1 - qg) * (1 - p)), ENNReal.ofReal ((1 - qg) * p)),
       (ENNReal.ofReal ((1 - qg) * (1 - p)), ENNReal.ofReal (qg + (1 - qg) * p)))
    let v_init : ℝ≥0∞ × ℝ≥0∞ := (ENNReal.ofReal (1 - p), ENNReal.ofReal p)
    have hpt_W : ∀ k : Fin (M + 1),
        pt ⟨2 * k.1 + 1, by omega⟩ - pt ⟨2 * k.1, by omega⟩ = W := fun k => by
      dsimp only [pt]
      have hm0 : (2 * k.1) % 2 = 0 := by omega
      have hd0 : (2 * k.1) / 2 = k.1 := by omega
      have hd1 : (2 * k.1 + 1) / 2 = k.1 := by omega
      simp [hm0, hd0, hd1]
    have hpt_G_diff : ∀ k : Fin M,
        pt ⟨2 * k.1 + 1 + 1, by omega⟩ - pt ⟨2 * k.1 + 1, by omega⟩ = step - W := fun k => by
      dsimp only [pt, u]
      have hm0 : (2 * k.1 + 1 + 1) % 2 = 0 := by omega
      have hm1 : (2 * k.1 + 1) % 2 ≠ 0 := by omega
      have hd0 : (2 * k.1 + 1 + 1) / 2 = k.1 + 1 := by omega
      have hd1 : (2 * k.1 + 1) / 2 = k.1 := by omega
      simp only [hm0, hm1, hd0, hd1, ↓reduceIte]; push_cast; ring
    have h_exp_mw : ∀ (k : Fin (M + 1)),
        (∫⁻ ω, (mwDet p ew (incC ⟨2 * k.1, by omega⟩ ω)).1.1 ∂P = MW.1.1)
        ∧ (∫⁻ ω, (mwDet p ew (incC ⟨2 * k.1, by omega⟩ ω)).1.2 ∂P = MW.1.2)
        ∧ (∫⁻ ω, (mwDet p ew (incC ⟨2 * k.1, by omega⟩ ω)).2.1 ∂P = MW.2.1)
        ∧ (∫⁻ ω, (mwDet p ew (incC ⟨2 * k.1, by omega⟩ ω)).2.2 ∂P = MW.2.2) := by
      intro k
      have hlaw := hlaw_incC ⟨2 * k.1, by omega⟩
      rw [hpt_W k] at hlaw
      have hl : ∀ f : ℕ → ℝ≥0∞, ∫⁻ ω, f (incC ⟨2 * k.1, by omega⟩ ω) ∂P
          = ∑' n : ℕ, poissonMeasure lamW {n} * f n := fun f => by
        rw [← lintegral_map' measurable_from_top.aemeasurable hlaw.aemeasurable, hlaw.map_eq,
          lintegral_countable']
        exact tsum_congr fun n => mul_comm _ _
      have hexp := poisson_exp_mwDet (lam := lamW) hp0.le hp1 hew0.le
      have hqW_eq : Real.exp (-(lamW : ℝ)) = qW := by dsimp only [qW]; rw [hlamW_coe]; congr 1; ring
      have heWp_eq : Real.exp (-(lamW : ℝ) * p) = eWp := by
        dsimp only [eWp]; rw [hlamW_coe]; congr 1; ring
      rw [hqW_eq, heWp_eq] at hexp
      refine ⟨(hl fun n => (mwDet p ew n).1.1).trans hexp.1,
        (hl fun n => (mwDet p ew n).1.2).trans hexp.2.1,
        (hl fun n => (mwDet p ew n).2.1).trans hexp.2.2.1,
        (hl fun n => (mwDet p ew n).2.2).trans hexp.2.2.2⟩
    have h_exp_pg : ∀ (k : Fin M),
        (∫⁻ ω, (pgDet p (incC ⟨2 * k.1 + 1, by omega⟩ ω)).1.1 ∂P = PG.1.1)
        ∧ (∫⁻ ω, (pgDet p (incC ⟨2 * k.1 + 1, by omega⟩ ω)).1.2 ∂P = PG.1.2)
        ∧ (∫⁻ ω, (pgDet p (incC ⟨2 * k.1 + 1, by omega⟩ ω)).2.1 ∂P = PG.2.1)
        ∧ (∫⁻ ω, (pgDet p (incC ⟨2 * k.1 + 1, by omega⟩ ω)).2.2 ∂P = PG.2.2) := by
      intro k
      have hlaw := hlaw_incC ⟨2 * k.1 + 1, by omega⟩
      rw [hpt_G_diff k] at hlaw
      have hl : ∀ f : ℕ → ℝ≥0∞, ∫⁻ ω, f (incC ⟨2 * k.1 + 1, by omega⟩ ω) ∂P
          = ∑' n : ℕ, poissonMeasure lamG {n} * f n := fun f => by
        rw [← lintegral_map' measurable_from_top.aemeasurable hlaw.aemeasurable, hlaw.map_eq,
          lintegral_countable']
        exact tsum_congr fun n => mul_comm _ _
      have hexp := poisson_exp_pgDet (lam := lamG) hp0.le hp1
      have hqg_eq : Real.exp (-(lamG : ℝ)) = qg := by dsimp only [qg]; rw [hlamG_coe]; congr 1; ring
      rw [hqg_eq] at hexp
      refine ⟨(hl fun n => (pgDet p n).1.1).trans hexp.1,
        (hl fun n => (pgDet p n).1.2).trans hexp.2.1,
        (hl fun n => (pgDet p n).2.1).trans hexp.2.2.1,
        (hl fun n => (pgDet p n).2.2).trans hexp.2.2.2⟩
    let dwI : Ω → Fin (M + 1) → ℕ := fun ω k => incC ⟨2 * k.1, by omega⟩ ω
    let dgI : Ω → Fin M → ℕ := fun ω k => incC ⟨2 * k.1 + 1, by omega⟩ ω
    have hvm_ind : ∀ {X : Ω → ℝ≥0∞ × ℝ≥0∞} {Mr : Ω → (ℝ≥0∞ × ℝ≥0∞) × (ℝ≥0∞ × ℝ≥0∞)}
        {eX : ℝ≥0∞ × ℝ≥0∞} {eM : (ℝ≥0∞ × ℝ≥0∞) × (ℝ≥0∞ × ℝ≥0∞)},
        Measurable (fun ω => (X ω).1) → Measurable (fun ω => (X ω).2) →
        Measurable (fun ω => (Mr ω).1.1) → Measurable (fun ω => (Mr ω).1.2) →
        Measurable (fun ω => (Mr ω).2.1) → Measurable (fun ω => (Mr ω).2.2) →
        IndepFun X Mr P →
        ∫⁻ ω, (X ω).1 ∂P = eX.1 → ∫⁻ ω, (X ω).2 ∂P = eX.2 →
        ∫⁻ ω, (Mr ω).1.1 ∂P = eM.1.1 → ∫⁻ ω, (Mr ω).1.2 ∂P = eM.1.2 →
        ∫⁻ ω, (Mr ω).2.1 ∂P = eM.2.1 → ∫⁻ ω, (Mr ω).2.2 ∂P = eM.2.2 →
        (∫⁻ ω, (vmMul (X ω) (Mr ω)).1 ∂P = (vmMul eX eM).1
          ∧ ∫⁻ ω, (vmMul (X ω) (Mr ω)).2 ∂P = (vmMul eX eM).2) := by
      intro X Mr eX eM hX1 hX2 hM11 hM12 hM21 hM22 hind h1 h2 hm11 hm12 hm21 hm22
      dsimp only [vmMul]
      constructor
      · have hmA : Measurable fun ω => (X ω).1 * (Mr ω).1.1 := hX1.mul hM11
        rw [lintegral_add_left hmA,
          lintegral_mul_indep hX1 hM11
            (hind.comp measurable_fst (measurable_fst.comp measurable_fst)),
          lintegral_mul_indep hX2 hM21
            (hind.comp measurable_snd (measurable_fst.comp measurable_snd)),
          h1, h2, hm11, hm21]
      · have hmB : Measurable fun ω => (X ω).1 * (Mr ω).1.2 := hX1.mul hM12
        rw [lintegral_add_left hmB,
          lintegral_mul_indep hX1 hM12
            (hind.comp measurable_fst (measurable_snd.comp measurable_fst)),
          lintegral_mul_indep hX2 hM22
            (hind.comp measurable_snd (measurable_snd.comp measurable_snd)),
          h1, h2, hm12, hm22]
    have hstage2 : ∀ (n : ℕ) (hn : n ≤ M),
        (∃ φ : ((Finset.univ.filter fun j : Fin (2 * M + 1) => j.1 ≤ 2 * n) → ℕ) → ℝ≥0∞ × ℝ≥0∞,
          ∀ ω, chainOfAux p ew (dwI ω) (dgI ω) n hn = φ (fun j => incC j.1 ω))
        ∧ ∫⁻ ω, (chainOfAux p ew (dwI ω) (dgI ω) n hn).1 ∂P = (expVecAux v_init MW PG n).1
        ∧ ∫⁻ ω, (chainOfAux p ew (dwI ω) (dgI ω) n hn).2 ∂P = (expVecAux v_init MW PG n).2 := by
      intro n; induction n with
      | zero =>
        intro hn
        have h0_mem : (⟨0, by omega⟩ : Fin (2 * M + 1))
            ∈ Finset.univ.filter fun j : Fin (2 * M + 1) => j.1 ≤ 0 := by simp
        refine ⟨⟨fun x => vmMul v_init (mwDet p ew (x ⟨⟨0, by omega⟩, h0_mem⟩)), fun _ => rfl⟩, ?_⟩
        obtain ⟨h11, h12, h21, h22⟩ := h_exp_mw ⟨0, by omega⟩
        dsimp only [Fin.val_zero, mul_zero] at h11 h12 h21 h22
        dsimp only [chainOfAux, expVecAux, vmMul, dwI]
        have hm11 : Measurable fun ω => (mwDet p ew (incC ⟨0, by omega⟩ ω)).1.1 :=
          (measurable_from_top (f := fun n => (mwDet p ew n).1.1)).comp (hm_incC _)
        have hm12 : Measurable fun ω => (mwDet p ew (incC ⟨0, by omega⟩ ω)).1.2 :=
          (measurable_from_top (f := fun n => (mwDet p ew n).1.2)).comp (hm_incC _)
        have hm21 : Measurable fun ω => (mwDet p ew (incC ⟨0, by omega⟩ ω)).2.1 :=
          (measurable_from_top (f := fun n => (mwDet p ew n).2.1)).comp (hm_incC _)
        have hm22 : Measurable fun ω => (mwDet p ew (incC ⟨0, by omega⟩ ω)).2.2 :=
          (measurable_from_top (f := fun n => (mwDet p ew n).2.2)).comp (hm_incC _)
        constructor
        · have hmL1 : Measurable fun ω => v_init.1 * (mwDet p ew (incC ⟨0, by omega⟩ ω)).1.1 :=
            measurable_const.mul hm11
          rw [lintegral_add_left hmL1, lintegral_const_mul _ hm11, lintegral_const_mul _ hm21,
            h11, h21]
        · have hmL2 : Measurable fun ω => v_init.1 * (mwDet p ew (incC ⟨0, by omega⟩ ω)).1.2 :=
            measurable_const.mul hm12
          rw [lintegral_add_left hmL2, lintegral_const_mul _ hm12, lintegral_const_mul _ hm22,
            h12, h22]
      | succ n ihn =>
        intro hn
        obtain ⟨⟨φn, hφ_eq⟩, hI1, hI2⟩ := ihn (by omega)
        let S0 : Finset (Fin (2 * M + 1)) := Finset.univ.filter fun j => j.1 ≤ 2 * n
        let jg : Fin (2 * M + 1) := ⟨2 * n + 1, by omega⟩
        let jw : Fin (2 * M + 1) := ⟨2 * (n + 1), by omega⟩
        let S1 : Finset (Fin (2 * M + 1)) := Finset.univ.filter fun j => j.1 ≤ 2 * n + 1
        let S2 : Finset (Fin (2 * M + 1)) := Finset.univ.filter fun j => j.1 ≤ 2 * (n + 1)
        have hdisj1 : Disjoint S0 {jg} := Finset.disjoint_singleton_right.2 (by
          simp only [S0, jg, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
        have hdisj2 : Disjoint S1 {jw} := Finset.disjoint_singleton_right.2 (by
          simp only [S1, jw, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
        have hind1_raw := hind_incC.indepFun_finset S0 {jg} hdisj1 hm_incC
        have hind2_raw := hind_incC.indepFun_finset S1 {jw} hdisj2 hm_incC
        have hm_S0 : Measurable fun ω (j : S0) => incC j.1 ω :=
          measurable_pi_iff.2 fun j => hm_incC j.1
        have hm_S1 : Measurable fun ω (j : S1) => incC j.1 ω :=
          measurable_pi_iff.2 fun j => hm_incC j.1
        have hm_φn_eq : (fun ω => chainOfAux p ew (dwI ω) (dgI ω) n (by omega))
            = fun ω => φn (fun j : S0 => incC j.1 ω) := funext hφ_eq
        have hm_ch1 : Measurable fun ω => (chainOfAux p ew (dwI ω) (dgI ω) n (by omega)).1 := by
          have : (fun ω => (chainOfAux p ew (dwI ω) (dgI ω) n (by omega)).1)
              = (fun x : S0 → ℕ => (φn x).1) ∘ fun ω (j : S0) => incC j.1 ω :=
            funext fun ω => congrArg Prod.fst (hφ_eq ω)
          rw [this]; exact (measurable_of_countable _).comp hm_S0
        have hm_ch2 : Measurable fun ω => (chainOfAux p ew (dwI ω) (dgI ω) n (by omega)).2 := by
          have : (fun ω => (chainOfAux p ew (dwI ω) (dgI ω) n (by omega)).2)
              = (fun x : S0 → ℕ => (φn x).2) ∘ fun ω (j : S0) => incC j.1 ω :=
            funext fun ω => congrArg Prod.snd (hφ_eq ω)
          rw [this]; exact (measurable_of_countable _).comp hm_S0
        have hind1 : IndepFun (fun ω => chainOfAux p ew (dwI ω) (dgI ω) n (by omega))
            (fun ω => pgDet p (incC jg ω)) P := by
          have h1 := hind1_raw.comp (measurable_of_countable φn)
            (measurable_of_countable (fun f : ({jg} : Finset _) → ℕ =>
              pgDet p (f ⟨jg, Finset.mem_singleton_self jg⟩)))
          rw [hm_φn_eq]; exact h1
        obtain ⟨hpg11, hpg12, hpg21, hpg22⟩ := h_exp_pg ⟨n, by omega⟩
        have hstep1 := hvm_ind hm_ch1 hm_ch2
          ((measurable_from_top (f := fun n => (pgDet p n).1.1)).comp (hm_incC jg))
          ((measurable_from_top (f := fun n => (pgDet p n).1.2)).comp (hm_incC jg))
          ((measurable_from_top (f := fun n => (pgDet p n).2.1)).comp (hm_incC jg))
          ((measurable_from_top (f := fun n => (pgDet p n).2.2)).comp (hm_incC jg))
          hind1 hI1 hI2 hpg11 hpg12 hpg21 hpg22
        let φ1 : (S1 → ℕ) → ℝ≥0∞ × ℝ≥0∞ := fun x =>
          vmMul (φn fun j => x ⟨j.1, by
            have := (Finset.mem_filter.1 j.2).2
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩⟩)
            (pgDet p (x ⟨jg, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [jg]⟩⟩))
        have hφ1_eq : ∀ ω, vmMul (chainOfAux p ew (dwI ω) (dgI ω) n (by omega))
              (pgDet p (incC jg ω)) = φ1 (fun j : S1 => incC j.1 ω) := fun ω => by
          dsimp only [φ1]; rw [hφ_eq ω]
        have hm_st1 : Measurable fun ω =>
            (vmMul (chainOfAux p ew (dwI ω) (dgI ω) n (by omega)) (pgDet p (incC jg ω))).1 := by
          have : (fun ω => (vmMul (chainOfAux p ew (dwI ω) (dgI ω) n (by omega))
                (pgDet p (incC jg ω))).1)
              = (fun x : S1 → ℕ => (φ1 x).1) ∘ fun ω (j : S1) => incC j.1 ω :=
            funext fun ω => congrArg Prod.fst (hφ1_eq ω)
          rw [this]; exact (measurable_of_countable _).comp hm_S1
        have hm_st2 : Measurable fun ω =>
            (vmMul (chainOfAux p ew (dwI ω) (dgI ω) n (by omega)) (pgDet p (incC jg ω))).2 := by
          have : (fun ω => (vmMul (chainOfAux p ew (dwI ω) (dgI ω) n (by omega))
                (pgDet p (incC jg ω))).2)
              = (fun x : S1 → ℕ => (φ1 x).2) ∘ fun ω (j : S1) => incC j.1 ω :=
            funext fun ω => congrArg Prod.snd (hφ1_eq ω)
          rw [this]; exact (measurable_of_countable _).comp hm_S1
        have hind2 : IndepFun (fun ω => vmMul (chainOfAux p ew (dwI ω) (dgI ω) n (by omega))
              (pgDet p (incC jg ω)))
            (fun ω => mwDet p ew (incC jw ω)) P := by
          have h1 := hind2_raw.comp (measurable_of_countable φ1)
            (measurable_of_countable (fun f : ({jw} : Finset _) → ℕ =>
              mwDet p ew (f ⟨jw, Finset.mem_singleton_self jw⟩)))
          have hfun : (fun ω => vmMul (chainOfAux p ew (dwI ω) (dgI ω) n (by omega))
                (pgDet p (incC jg ω))) = fun ω => φ1 (fun j : S1 => incC j.1 ω) := funext hφ1_eq
          rw [hfun]; exact h1
        obtain ⟨hmw11, hmw12, hmw21, hmw22⟩ := h_exp_mw ⟨n + 1, by omega⟩
        have hstep2 := hvm_ind hm_st1 hm_st2
          ((measurable_from_top (f := fun n => (mwDet p ew n).1.1)).comp (hm_incC jw))
          ((measurable_from_top (f := fun n => (mwDet p ew n).1.2)).comp (hm_incC jw))
          ((measurable_from_top (f := fun n => (mwDet p ew n).2.1)).comp (hm_incC jw))
          ((measurable_from_top (f := fun n => (mwDet p ew n).2.2)).comp (hm_incC jw))
          hind2 hstep1.1 hstep1.2 hmw11 hmw12 hmw21 hmw22
        let φ2 : (S2 → ℕ) → ℝ≥0∞ × ℝ≥0∞ := fun x =>
          vmMul (φ1 fun j => x ⟨j.1, by
            have := (Finset.mem_filter.1 j.2).2
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩⟩)
            (mwDet p ew (x ⟨jw, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [jw]⟩⟩))
        refine ⟨⟨φ2, fun ω => ?_⟩, hstep2⟩
        dsimp only [chainOfAux, φ2, dgI, dwI]; rw [← hφ1_eq ω]
    obtain ⟨⟨φM, hφM⟩, hI1M, hI2M⟩ := hstage2 M le_rfl
    have hsum_I : ∫⁻ ω, ((chainOfAux p ew (dwI ω) (dgI ω) M le_rfl).1
          + (chainOfAux p ew (dwI ω) (dgI ω) M le_rfl).2) ∂P
        = (expVecAux v_init MW PG M).1 + (expVecAux v_init MW PG M).2 := by
      have hm1' : Measurable fun ω => (chainOfAux p ew (dwI ω) (dgI ω) M le_rfl).1 := by
        have : (fun ω => (chainOfAux p ew (dwI ω) (dgI ω) M le_rfl).1)
            = (fun x => (φM x).1) ∘ fun ω j => incC j.1 ω :=
          funext fun ω => congrArg Prod.fst (hφM ω)
        rw [this]; exact (measurable_of_countable _).comp (measurable_pi_iff.2 fun j => hm_incC j.1)
      rw [lintegral_add_left hm1', hI1M, hI2M]
    have hae_chain : ∀ᵐ ω ∂P,
        (chainOfAux p ew (dwOf (G ω)) (dgOf (G ω)) M le_rfl).1
          + (chainOfAux p ew (dwOf (G ω)) (dgOf (G ω)) M le_rfl).2
        = (chainOfAux p ew (dwI ω) (dgI ω) M le_rfl).1
          + (chainOfAux p ew (dwI ω) (dgI ω) M le_rfl).2 := by
      filter_upwards [hae_inc] with ω ⟨h1, h2⟩
      have hdw_eq : dwOf (G ω) = dwI ω := funext h1
      have hdg_eq : dgOf (G ω) = dgI ω := funext h2
      rw [hdw_eq, hdg_eq]
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp
            (θ * ∑ k ∈ Finset.range (M + 1), if bad k ω then (1 : ℝ) else 0)) ∂P
        = ∫⁻ ω, exprG (G ω) (L ω) ∂P := lintegral_congr hpt_G
      _ = ∑' g : Fin (2 * (M + 1)) → ℤ, P {ω | G ω = g} * ∫⁻ ω, exprG g (L ω) ∂P := hdisint
      _ = ∫⁻ ω, ((chainOfAux p ew (dwOf (G ω)) (dgOf (G ω)) M le_rfl).1
            + (chainOfAux p ew (dwOf (G ω)) (dgOf (G ω)) M le_rfl).2) ∂P := hreass
      _ = ∫⁻ ω, ((chainOfAux p ew (dwI ω) (dgI ω) M le_rfl).1
            + (chainOfAux p ew (dwI ω) (dgI ω) M le_rfl).2) ∂P := lintegral_congr_ae hae_chain
      _ = (expVecAux v_init MW PG M).1 + (expVecAux v_init MW PG M).2 := hsum_I
      _ ≤ (expVecAux v_init MW PG M).1 * ENNReal.ofReal v₀
            + (expVecAux v_init MW PG M).2 * ENNReal.ofReal v₁ := by
          refine add_le_add ?_ ?_
          · calc (expVecAux v_init MW PG M).1
                = (expVecAux v_init MW PG M).1 * ENNReal.ofReal 1 := by simp
              _ ≤ (expVecAux v_init MW PG M).1 * ENNReal.ofReal v₀ :=
                  mul_le_mul_right (ENNReal.ofReal_le_ofReal hv₀) _
          · calc (expVecAux v_init MW PG M).2
                = (expVecAux v_init MW PG M).2 * ENNReal.ofReal 1 := by simp
              _ ≤ (expVecAux v_init MW PG M).2 * ENNReal.ofReal v₁ :=
                  mul_le_mul_right (ENNReal.ofReal_le_ofReal hv₁) _
      _ ≤ ENNReal.ofReal (((1 - p) * v₀ + p * v₁) * ρ ^ (M + 1)) :=
          expVecAux_pf_le hr ha hW0 hWle hd (by linarith) (by linarith) hρ hA0 hA1 M

end Redrawn1Markov

end Unisono.Solutions.Adaptive
