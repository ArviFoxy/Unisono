/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Objectives
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public noncomputable section

namespace Unisono.Spec.Streaming

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

variable {H : Type} {R : ℕ}

/-- Uniform `(N + 1)`-point left Riemann sum of `g` on `[a, b]`. -/
def riemannSum (g : ℝ → ℝ) (a b : ℝ) (N : ℕ) : ℝ :=
  ((b - a) / ((N : ℝ) + 1)) * ∑ j ∈ Finset.range (N + 1),
    g (a + (j : ℝ) * (b - a) / ((N : ℝ) + 1))

theorem tendsto_riemannSum {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hg : Continuous g) :
    Tendsto (riemannSum g a b) atTop (𝓝 (∫ x in a..b, g x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have huc : UniformContinuousOn g (Set.Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  have hden : 0 < b - a + 1 := by linarith
  obtain ⟨δ, hδ, hδg⟩ := huc (ε / (b - a + 1)) (div_pos hε hden)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b - a) / δ)
  refine ⟨N₀, fun N hN => ?_⟩
  rw [Real.dist_eq]
  set h : ℝ := (b - a) / ((N : ℝ) + 1)
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hh0 : 0 ≤ h := div_nonneg (sub_nonneg.mpr hab) hNpos.le
  have hhlt : h < δ := by
    have h1 : (b - a) / δ < (N : ℝ) + 1 :=
      lt_of_lt_of_le hN₀ (by exact_mod_cast Nat.le_succ_of_le hN)
    rw [div_lt_iff₀ hδ] at h1
    exact (div_lt_iff₀ hNpos).mpr (by linarith)
  let pts : ℕ → ℝ := fun j => a + (j : ℝ) * h
  have hpts0 : pts 0 = a := by simp [pts]
  have hptsN : pts (N + 1) = b := by
    simp only [pts, h]
    push_cast
    field_simp [hNpos.ne']
    ring
  have hsplit : ∑ j ∈ Finset.range (N + 1), ∫ x in pts j..pts (j + 1), g x = ∫ x in a..b, g x := by
    have h1 := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := g)
      (a := pts) (n := N + 1) (fun k _ => hg.intervalIntegrable _ _)
    rw [hpts0, hptsN] at h1
    exact h1
  have hstep : ∀ j, pts (j + 1) - pts j = h := fun j => by
    simp only [pts]; push_cast; ring
  have hriem : riemannSum g a b N
      = ∑ j ∈ Finset.range (N + 1), ∫ _ in pts j..pts (j + 1), g (pts j) := by
    unfold riemannSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, hstep j]
    have hpt : a + (j : ℝ) * (b - a) / ((N : ℝ) + 1) = pts j := by
      simp only [pts, h]; ring
    rw [hpt]
  rw [hriem, ← hsplit, ← Finset.sum_sub_distrib]
  have hsum_le : |∑ j ∈ Finset.range (N + 1),
        ((∫ _ in pts j..pts (j + 1), g (pts j)) - ∫ x in pts j..pts (j + 1), g x)|
      ≤ ∑ j ∈ Finset.range (N + 1), h * (ε / (b - a + 1)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    have hjlt : j < N + 1 := Finset.mem_range.mp hj
    rw [← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _)]
    have hbound : ∀ x ∈ Set.uIoc (pts j) (pts (j + 1)),
        ‖g (pts j) - g x‖ ≤ ε / (b - a + 1) := by
      intro x hx
      have hle : pts j ≤ pts (j + 1) := by linarith [hstep j]
      rw [Set.uIoc_of_le hle] at hx
      have hja : a ≤ pts j := by
        simp only [pts]
        have : 0 ≤ (j : ℝ) * h := mul_nonneg (Nat.cast_nonneg j) hh0
        linarith
      have hjb : pts (j + 1) ≤ b := by
        have h1 : ((j + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast hjlt
        have h2 : pts (j + 1) ≤ pts (N + 1) := by
          simp only [pts]
          have := mul_le_mul_of_nonneg_right h1 hh0
          push_cast at this ⊢
          linarith
        rwa [hptsN] at h2
      have hpt_mem : pts j ∈ Set.Icc a b := ⟨hja, hle.trans hjb⟩
      have hx_mem : x ∈ Set.Icc a b := ⟨hja.trans hx.1.le, hx.2.trans hjb⟩
      have hdist : dist (pts j) x < δ := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith [hx.1])]
        linarith [hx.2, hstep j]
      have hg_lt := hδg (pts j) hpt_mem x hx_mem hdist
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      exact hg_lt.le
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x => g (pts j) - g x) hbound
    rw [Real.norm_eq_abs, hstep j, abs_of_nonneg hh0] at h1
    linarith
  have hsum_eq : ∑ _ ∈ Finset.range (N + 1), h * (ε / (b - a + 1))
      = (b - a) * (ε / (b - a + 1)) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp only [h]
    push_cast
    field_simp [hNpos.ne']
  rw [hsum_eq] at hsum_le
  have hlt : (b - a) * (ε / (b - a + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ hden]
    nlinarith
  exact lt_of_le_of_lt hsum_le hlt

/-- Measurable Riemann-sum integral on `[a, b]` (handling both `a ≤ b` and `b < a`). -/
def integralM (g : ℝ → ℝ) (a b : ℝ) : ℝ :=
  if a ≤ b then limsup (riemannSum g a b) atTop
  else -limsup (riemannSum g b a) atTop

theorem integralM_eq {g : ℝ → ℝ} (hg : Continuous g) (a b : ℝ) :
    integralM g a b = ∫ x in a..b, g x := by
  unfold integralM
  by_cases h : a ≤ b
  · rw [ite_eq_left h]
    exact (tendsto_riemannSum h hg).limsup_eq
  · rw [ite_eq_right h, intervalIntegral.integral_symm b a]
    congr 1
    exact (tendsto_riemannSum (le_of_not_ge h) hg).limsup_eq

/-- Finite-grid approximation of the inverse of `F` at `y` with resolution `1 / (n + 1)`
on `[-n, n]`. -/
def invGrid (F : ℝ → ℝ) (y : ℝ) (n : ℕ) : ℝ :=
  (Finset.Icc (-(n : ℤ) * ((n : ℤ) + 1)) ((n : ℤ) * ((n : ℤ) + 1))).fold max (-(n : ℝ))
    (fun k : ℤ => if F ((k : ℝ) / ((n : ℝ) + 1)) ≤ y then (k : ℝ) / ((n : ℝ) + 1) else -(n : ℝ))

/-- Measurable inverse of a strictly increasing function `F : ℝ → ℝ`. -/
def invMonoM (F : ℝ → ℝ) (y : ℝ) : ℝ :=
  limsup (invGrid F y) atTop

private theorem measurable_finset_fold_max {α ι : Type*} [MeasurableSpace α] [DecidableEq ι]
    (s : Finset ι) {b : α → ℝ} (hb : Measurable b) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable fun ω => s.fold max (b ω) (fun i => f i ω) := by
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | insert a s ha ih =>
    have hf' : ∀ i ∈ s, Measurable (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfold : (fun ω => (insert a s).fold max (b ω) (fun i => f i ω))
        = fun ω => max (f a ω) (s.fold max (b ω) (fun i => f i ω)) :=
      funext fun ω => Finset.fold_insert ha
    rw [hfold]
    exact (hf a (Finset.mem_insert_self a s)).max (ih hf')

theorem measurable_invGrid {α : Type*} [MeasurableSpace α]
    {F : α → ℝ → ℝ} (hF : ∀ q : ℝ, Measurable fun ω => F ω q)
    {y : α → ℝ} (hy : Measurable y) (n : ℕ) :
    Measurable fun ω => invGrid (F ω) (y ω) n := by
  unfold invGrid
  refine measurable_finset_fold_max _ measurable_const fun k _ => ?_
  exact Measurable.ite (measurableSet_le (hF _) hy) measurable_const measurable_const

theorem measurable_invMonoM {α : Type*} [MeasurableSpace α]
    {F : α → ℝ → ℝ} (hF : ∀ q : ℝ, Measurable fun ω => F ω q)
    {y : α → ℝ} (hy : Measurable y) :
    Measurable fun ω => invMonoM (F ω) (y ω) :=
  Measurable.limsup fun n => measurable_invGrid hF hy n

private theorem finset_fold_max_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (b c : ℝ)
    (f : ι → ℝ) (hb : b ≤ c) (hf : ∀ i ∈ s, f i ≤ c) :
    s.fold max b f ≤ c := by
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact max_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem le_finset_fold_max {ι : Type*} [DecidableEq ι] (s : Finset ι) (b : ℝ)
    (f : ι → ℝ) {i : ι} (hi : i ∈ s) :
    f i ≤ s.fold max b f := by
  induction s using Finset.induction_on with
  | empty => exact absurd hi (Finset.notMem_empty i)
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact le_max_left _ _
    · exact (ih his).trans (le_max_right _ _)

theorem invMonoM_eq {F : ℝ → ℝ} (hmono : StrictMono F) {t y : ℝ} (ht : F t = y) :
    invMonoM F y = t := by
  unfold invMonoM
  have hlim : Tendsto (invGrid F y) atTop (𝓝 t) := by
    have hlow : Tendsto (fun n : ℕ => t - 1 / ((n : ℝ) + 1)) atTop (𝓝 t) := by
      simpa using (tendsto_const_nhds (x := t)).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (⌈|t|⌉₊ + 1)] with n hn
      have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have habs : |t| + 1 ≤ (n : ℝ) := by
        have h1 : |t| ≤ (⌈|t|⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : ((⌈|t|⌉₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        push_cast at h2; linarith
      set k : ℤ := ⌊t * ((n : ℝ) + 1)⌋
      have hk_le : (k : ℝ) ≤ t * ((n : ℝ) + 1) := Int.floor_le _
      have hk_gt : t * ((n : ℝ) + 1) - 1 < (k : ℝ) := by linarith [Int.lt_floor_add_one (t * ((n : ℝ) + 1))]
      have hq_le : (k : ℝ) / ((n : ℝ) + 1) ≤ t := (div_le_iff₀ hnpos).mpr hk_le
      have hq_gt : t - 1 / ((n : ℝ) + 1) < (k : ℝ) / ((n : ℝ) + 1) := by
        rw [lt_div_iff₀ hnpos]; linarith [div_mul_cancel₀ (1 : ℝ) hnpos.ne']
      have hk_mem : k ∈ Finset.Icc (-(n : ℤ) * ((n : ℤ) + 1)) ((n : ℤ) * ((n : ℤ) + 1)) := by
        rw [Finset.mem_Icc]
        have h1 : -(n : ℝ) + 1 ≤ t := by linarith [(abs_le.mp (le_refl |t|)).1]
        have h2 : t ≤ (n : ℝ) := by linarith [(abs_le.mp (le_refl |t|)).2]
        have hlo : ((-(n : ℤ) * ((n : ℤ) + 1) : ℤ) : ℝ) ≤ (k : ℝ) := by
          push_cast
          have : -(n : ℝ) * ((n : ℝ) + 1) ≤ t * ((n : ℝ) + 1) - 1 := by nlinarith
          linarith
        have hhi : (k : ℝ) ≤ (((n : ℤ) * ((n : ℤ) + 1) : ℤ) : ℝ) := by
          push_cast
          have : t * ((n : ℝ) + 1) ≤ (n : ℝ) * ((n : ℝ) + 1) := by nlinarith
          linarith
        exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
      have hFk : F ((k : ℝ) / ((n : ℝ) + 1)) ≤ y := ht ▸ hmono.monotone hq_le
      have hle := le_finset_fold_max _ (-(n : ℝ))
        (fun j : ℤ => if F ((j : ℝ) / ((n : ℝ) + 1)) ≤ y then (j : ℝ) / ((n : ℝ) + 1) else -(n : ℝ))
        hk_mem
      rw [ite_eq_left hFk] at hle
      exact hq_gt.le.trans hle
    · filter_upwards [eventually_ge_atTop (⌈|t|⌉₊ + 1)] with n hn
      have h1 : |t| ≤ (⌈|t|⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ((⌈|t|⌉₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      push_cast at h2
      have hneg : -(n : ℝ) ≤ t := by linarith [(abs_le.mp (le_refl |t|)).1]
      refine finset_fold_max_le _ (-(n : ℝ)) t _ hneg fun k _ => ?_
      split_ifs with hFk
      · exact hmono.le_iff_le.mp (ht.symm ▸ hFk)
      · exact hneg
  exact hlim.limsup_eq

/-- **For any monotone accrued cost `A : Time → ℝ≥0∞`, `longRun A` equals the
limit superior over natural horizons `n : ℕ`.** -/
theorem longRun_eq_nat {A : Time → ℝ≥0∞} (hA : Monotone A) :
    longRun A = limsup (fun n : ℕ => A n / ENNReal.ofReal (n : ℝ)) atTop := by
  unfold longRun
  refine le_antisymm ?_ ?_
  · by_contra hlt
    push Not at hlt
    obtain ⟨B, hB, hBlt⟩ := exists_between hlt
    obtain ⟨C, hLC, hCB⟩ := exists_between hB
    have hev : ∀ᶠ n : ℕ in atTop, A n / ENNReal.ofReal (n : ℝ) < C :=
      eventually_lt_of_limsup_lt hLC (by isBoundedDefault)
    rw [eventually_atTop] at hev
    obtain ⟨N₀, hN₀⟩ := hev
    have hCB_ratio : Tendsto (fun n : ℕ => C * (ENNReal.ofReal ((n : ℝ) + 1) / ENNReal.ofReal (n : ℝ)))
        atTop (𝓝 (C * 1)) := by
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
        have : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) / (n : ℝ) = 1 + 1 / (n : ℝ) := by
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hnpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hnpos]
        refine Tendsto.congr' (this.mono fun _ h => h.symm) ?_
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      have h2 : Tendsto (fun n : ℕ => ENNReal.ofReal ((n : ℝ) + 1) / ENNReal.ofReal (n : ℝ))
          atTop (𝓝 1) := by
        have heq : ∀ᶠ n : ℕ in atTop,
            ENNReal.ofReal ((n : ℝ) + 1) / ENNReal.ofReal (n : ℝ)
              = ENNReal.ofReal (((n : ℝ) + 1) / (n : ℝ)) := by
          filter_upwards [eventually_ge_atTop 1] with n hn
          rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast (by omega : 0 < n))]
        refine Tendsto.congr' (heq.mono fun _ h => h.symm) ?_
        have hcomp : Tendsto (fun n : ℕ => ENNReal.ofReal (((n : ℝ) + 1) / (n : ℝ)))
            atTop (𝓝 (ENNReal.ofReal 1)) :=
          (ENNReal.continuous_ofReal.tendsto 1).comp h1
        simpa [ENNReal.ofReal_one] using hcomp
      exact ENNReal.Tendsto.const_mul h2 (Or.inr (ne_top_of_lt hCB))
    rw [mul_one] at hCB_ratio
    have hevB : ∀ᶠ n : ℕ in atTop,
        C * (ENNReal.ofReal ((n : ℝ) + 1) / ENNReal.ofReal (n : ℝ)) < B :=
      hCB_ratio.eventually (gt_mem_nhds hCB)
    rw [eventually_atTop] at hevB
    obtain ⟨N₁, hN₁⟩ := hevB
    have hle : limsup (fun T : ℝ => A T / ENNReal.ofReal T) atTop ≤ B := by
      refine limsup_le_of_le
        (isCoboundedUnder_le_of_le (l := atTop) (x := (0 : ℝ≥0∞))
          (f := fun T : ℝ => A T / ENNReal.ofReal T) fun _ => zero_le) ?_
      rw [eventually_atTop]
      refine ⟨max (max N₀ N₁) 1, fun T hT => ?_⟩
      set n := ⌊T⌋₊
      have hT1 : (1 : ℝ) ≤ T := (le_max_right _ _).trans hT
      have hN₀n : N₀ ≤ n := Nat.le_floor ((le_max_left _ _).trans ((le_max_left _ _).trans hT))
      have hN₁n : N₁ ≤ n := Nat.le_floor ((le_max_right _ _).trans ((le_max_left _ _).trans hT))
      have hn1 : 1 ≤ n := Nat.le_floor (by simpa using hT1)
      have hn_le_T : (n : ℝ) ≤ T := Nat.floor_le (by linarith)
      have hT_lt_n1 : T < (n : ℝ) + 1 := Nat.lt_floor_add_one T
      have hAn1 : A ((n + 1 : ℕ) : ℝ) / ENNReal.ofReal ((n + 1 : ℕ) : ℝ) < C :=
        hN₀ (n + 1) (Nat.le_succ_of_le hN₀n)
      have hAT : A T ≤ A ((n + 1 : ℕ) : ℝ) := hA (by push_cast; exact hT_lt_n1.le)
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn1pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
      have hstep : A T / ENNReal.ofReal T
          ≤ (A ((n + 1 : ℕ) : ℝ) / ENNReal.ofReal ((n + 1 : ℕ) : ℝ))
              * (ENNReal.ofReal ((n : ℝ) + 1) / ENNReal.ofReal (n : ℝ)) := by
        have hdiv : A T / ENNReal.ofReal T ≤ A ((n + 1 : ℕ) : ℝ) / ENNReal.ofReal (n : ℝ) :=
          ENNReal.div_le_div hAT (ENNReal.ofReal_le_ofReal hn_le_T)
        refine hdiv.trans_eq ?_
        have hcast : ENNReal.ofReal ((n + 1 : ℕ) : ℝ) = ENNReal.ofReal ((n : ℝ) + 1) := by push_cast; rfl
        rw [hcast, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
        congr 1
        have hne0 : ENNReal.ofReal ((n : ℝ) + 1) ≠ 0 := (ENNReal.ofReal_pos.mpr hn1pos).ne'
        have hnetop : ENNReal.ofReal ((n : ℝ) + 1) ≠ ⊤ := ENNReal.ofReal_ne_top
        rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 hnetop, one_mul]
      have hmul : (A ((n + 1 : ℕ) : ℝ) / ENNReal.ofReal ((n + 1 : ℕ) : ℝ))
            * (ENNReal.ofReal ((n : ℝ) + 1) / ENNReal.ofReal (n : ℝ))
          ≤ C * (ENNReal.ofReal ((n : ℝ) + 1) / ENNReal.ofReal (n : ℝ)) := by
        gcongr
      exact (hstep.trans hmul).trans (hN₁ n hN₁n).le
    exact not_lt.mpr hle hBlt
  · by_contra hlt
    push Not at hlt
    obtain ⟨B, hB1, hB2⟩ := exists_between hlt
    have hev : ∀ᶠ T : ℝ in atTop, A T / ENNReal.ofReal T < B :=
      eventually_lt_of_limsup_lt hB1 (by isBoundedDefault)
    rw [eventually_atTop] at hev
    obtain ⟨T₀, hT₀⟩ := hev
    have hle : limsup (fun n : ℕ => A n / ENNReal.ofReal (n : ℝ)) atTop ≤ B := by
      refine limsup_le_of_le
        (isCoboundedUnder_le_of_le (l := atTop) (x := (0 : ℝ≥0∞))
          (f := fun n : ℕ => A n / ENNReal.ofReal (n : ℝ)) fun _ => zero_le) ?_
      rw [eventually_atTop]
      exact ⟨⌈max 0 T₀⌉₊, fun n hn => (hT₀ n ((le_max_right 0 T₀).trans
        ((Nat.le_ceil _).trans (by exact_mod_cast hn)))).le⟩
    exact not_lt.mpr hle hB2

/-- Reconstruct an `Option ℝ`-valued playback from a measurable indicator/value pair `(S, G)`. -/
def playsSG {α : Type*} (S : Fin R → ℕ → Set α) (G : Fin R → ℕ → α → ℝ)
    (ω : α) (r : Fin R) (k : ℕ) : Option ℝ := by
  classical
  exact if ω ∈ S r k then some (G r k ω) else none

end Unisono.Spec.Streaming
