/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.StreamingDrawLaw
public import Unisono.Spec.Models.MeasurableDelay
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Measurable world primitives and automatic cost measurability in `StreamingWorld`

Every continuous-time component of the world built from a draw `d : Draw H R`
— smoothed clock rates, integrated clock readings, inverse clock times,
capture/playback sample times — admits an explicit measurable version on
`Draw H R` that agrees with `drawWorld` on every regular draw.

As a direct consequence:
* `longRun_eq_nat`: for any monotone `A : Time → ℝ≥0∞`, the continuous-horizon
  `longRun A` equals the countable `limsup` over natural horizons `n : ℕ`.
* `measurableCost_of_measurablePlays`: **for any solution `σ` and any weights
  `c`, `measurablePlays` automatically implies `measurableCost`** in every
  member `f : Member m`.
-/

@[expose] public noncomputable section

namespace Unisono.Spec.StreamingWorld

open MeasureTheory Filter Topology
open scoped ENNReal NNReal
open GenerativeWorld (backlogM measurable_backlogM backlogM_eq)

variable {H : Type} {R : ℕ}

/-! ## Measurable Riemann sums for continuous functions -/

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

theorem measurable_riemannSum {α : Type*} [MeasurableSpace α]
    {g : α → ℝ → ℝ} (hg : ∀ x, Measurable fun ω => g ω x) (a b : ℝ) (N : ℕ) :
    Measurable fun ω => riemannSum (g ω) a b N := by
  unfold riemannSum
  exact measurable_const.mul (Finset.measurable_sum _ fun j _ => hg _)

theorem measurable_integralM {α : Type*} [MeasurableSpace α]
    {g : α → ℝ → ℝ} (hg : ∀ x, Measurable fun ω => g ω x) (a b : ℝ) :
    Measurable fun ω => integralM (g ω) a b := by
  unfold integralM
  split_ifs
  · exact Measurable.limsup fun N => measurable_riemannSum hg a b N
  · exact (Measurable.limsup fun N => measurable_riemannSum hg b a N).neg

/-! ## Measurable inverse of a strictly increasing function via finite rational grid -/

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

/-! ## Measurable clocks, devices, and sample times on `Draw H R` -/

private theorem continuous_real_tanh : Continuous Real.tanh := by
  have heq : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [heq]
  exact Real.continuous_sinh.div Real.continuous_cosh fun x => (Real.cosh_pos x).ne'

/-- Measurable version of `smoothBand`. -/
def smoothBandM (ν ϑ : ℝ) (Z : Time → ℝ) (t : Time) : ℝ :=
  (ν / ϑ) * integralM (fun u => Real.tanh (Z u)) (t - ϑ) t

theorem smoothBandM_eq {ν ϑ : ℝ} {Z : Time → ℝ} (hZ : Continuous Z) (t : Time) :
    smoothBandM ν ϑ Z t = smoothBand ν ϑ Z t := by
  unfold smoothBandM smoothBand
  congr 1
  exact integralM_eq (continuous_real_tanh.comp hZ) (t - ϑ) t

theorem measurable_smoothBandM (ν ϑ : ℝ) (t : Time) :
    Measurable fun Z : Time → ℝ => smoothBandM ν ϑ Z t :=
  measurable_const.mul (measurable_integralM (fun u =>
    continuous_real_tanh.measurable.comp (measurable_pi_apply u)) (t - ϑ) t)

/-- Measurable instantaneous host log-rate. -/
def Draw.logRateAtM {m : Told H R} (f : Member m) (d : Draw H R) (h : H) (t : Time) : ℝ :=
  d.logRate h + ∑ k ∈ Finset.range f.scales,
    smoothBandM (f.wanderSize h k) (f.wanderTime h k) (d.wander h k) t

theorem Draw.logRateAtM_eq {m : Told H R} {f : Member m} {d : Draw H R} (hd : d.Regular f)
    (h : H) (t : Time) : d.logRateAtM f h t = d.logRateAt f h t := by
  unfold Draw.logRateAtM Draw.logRateAt
  congr 1
  refine Finset.sum_congr rfl fun k _ => smoothBandM_eq (hd.wander_continuous h k) t

theorem measurable_logRateAtM {m : Told H R} (f : Member m) (h : H) (t : Time) :
    Measurable fun d : Draw H R => d.logRateAtM f h t :=
  ((measurable_pi_apply h).comp measurable_draw_logRate).add
    (Finset.measurable_sum _ fun k _ =>
      (measurable_smoothBandM _ _ t).comp
        ((measurable_pi_apply k).comp ((measurable_pi_apply h).comp measurable_draw_wander)))

/-- Measurable instantaneous audio device log-rate. -/
def Draw.deviceLogRateAtM {m : Told H R} (f : Member m) (d : Draw H R)
    (x : Option (Fin R)) (t : Time) : ℝ :=
  d.deviceLogRate x + ∑ k ∈ Finset.range f.scales,
    smoothBandM (f.deviceWanderSize x k) (f.deviceWanderTime x k) (d.deviceWander x k) t

theorem Draw.deviceLogRateAtM_eq {m : Told H R} {f : Member m} {d : Draw H R} (hd : d.Regular f)
    (x : Option (Fin R)) (t : Time) : d.deviceLogRateAtM f x t = d.deviceLogRateAt f x t := by
  unfold Draw.deviceLogRateAtM Draw.deviceLogRateAt
  congr 1
  refine Finset.sum_congr rfl fun k _ => smoothBandM_eq (hd.deviceWander_continuous x k) t

theorem measurable_deviceLogRateAtM {m : Told H R} (f : Member m) (x : Option (Fin R))
    (t : Time) : Measurable fun d : Draw H R => d.deviceLogRateAtM f x t :=
  ((measurable_pi_apply x).comp measurable_draw_deviceLogRate).add
    (Finset.measurable_sum _ fun k _ =>
      (measurable_smoothBandM _ _ t).comp
        ((measurable_pi_apply k).comp ((measurable_pi_apply x).comp measurable_draw_deviceWander)))

/-- Measurable host clock advance from `0` to `t`. -/
def Draw.clockAdvanceM {m : Told H R} (f : Member m) (d : Draw H R) (h : H) (t : Time) : ℝ :=
  integralM (fun u => Real.exp (d.logRateAtM f h u)) 0 t

theorem Draw.clockAdvanceM_eq {m : Told H R} {f : Member m} {d : Draw H R} (hd : d.Regular f)
    (h : H) (t : Time) : d.clockAdvanceM f h t = clockAdvance (d.logRateAt f h) t := by
  unfold Draw.clockAdvanceM clockAdvance
  have hfun : (fun u => Real.exp (d.logRateAtM f h u)) = fun u => Real.exp (d.logRateAt f h u) :=
    funext fun u => congrArg Real.exp (Draw.logRateAtM_eq hd h u)
  rw [hfun]
  exact integralM_eq (Real.continuous_exp.comp (hd.clock_continuous h)) 0 t

theorem measurable_clockAdvanceM {m : Told H R} (f : Member m) (h : H) (t : Time) :
    Measurable fun d : Draw H R => d.clockAdvanceM f h t :=
  measurable_integralM (fun u => Real.continuous_exp.measurable.comp (measurable_logRateAtM f h u)) 0 t

/-- Measurable device clock advance from `0` to `t`. -/
def Draw.deviceReadingM {m : Told H R} (f : Member m) (d : Draw H R)
    (x : Option (Fin R)) (t : Time) : ℝ :=
  integralM (fun u => Real.exp (d.deviceLogRateAtM f x u)) 0 t

theorem Draw.deviceReadingM_eq {m : Told H R} {f : Member m} {d : Draw H R} (hd : d.Regular f)
    (x : Option (Fin R)) (t : Time) : d.deviceReadingM f x t = d.deviceReading f x t := by
  unfold Draw.deviceReadingM Draw.deviceReading
  have hfun : (fun u => Real.exp (d.deviceLogRateAtM f x u))
      = fun u => Real.exp (d.deviceLogRateAt f x u) :=
    funext fun u => congrArg Real.exp (Draw.deviceLogRateAtM_eq hd x u)
  rw [hfun]
  exact integralM_eq (Real.continuous_exp.comp (hd.device_continuous x)) 0 t

theorem measurable_deviceReadingM {m : Told H R} (f : Member m) (x : Option (Fin R)) (t : Time) :
    Measurable fun d : Draw H R => d.deviceReadingM f x t :=
  measurable_integralM
    (fun u => Real.continuous_exp.measurable.comp (measurable_deviceLogRateAtM f x u)) 0 t

/-- Measurable true time at which host `h`'s clock reads `c`. -/
def Draw.timeOfM {m : Told H R} (f : Member m) (d : Draw H R) (h : H) (c : ℝ) : Time :=
  invMonoM (d.clockAdvanceM f h) (c - d.offset h)

theorem Draw.timeOfM_eq {m : Told H R} {f : Member m} {d : Draw H R} (hd : d.Regular f)
    (h : H) (c : ℝ) : d.timeOfM f h c = d.timeOf f h c := by
  unfold Draw.timeOfM Draw.timeOf
  have hF : d.clockAdvanceM f h = clockAdvance (d.logRateAt f h) :=
    funext fun t => Draw.clockAdvanceM_eq hd h t
  rw [hF]
  exact invMonoM_eq (clockAdvance_strictMono (hd.clock_continuous h))
    (clockAdvance_clockAdvanceTime
      (clockAdvance_surjective (hd.clock_continuous h) (hd.clock_top h) (hd.clock_bot h)) _)

theorem measurable_timeOfM {m : Told H R} (f : Member m) (h : H)
    {c : Draw H R → ℝ} (hc : Measurable c) :
    Measurable fun d : Draw H R => d.timeOfM f h (c d) :=
  measurable_invMonoM (fun q => measurable_clockAdvanceM f h q)
    (hc.sub ((measurable_pi_apply h).comp measurable_draw_offset))

/-- Measurable joint evaluation of `deviceReadingM f x` at a random time `t d`,
via right-hand rational approximation (`ratAfter`). -/
def Draw.deviceReadingAtM {m : Told H R} (f : Member m) (d : Draw H R)
    (x : Option (Fin R)) (t : Time) : ℝ :=
  limsup (fun n : ℕ => d.deviceReadingM f x (GenerativeWorld.ratAfter n t : ℝ)) atTop

theorem Draw.deviceReadingAtM_eq {m : Told H R} {f : Member m} {d : Draw H R} (hd : d.Regular f)
    (x : Option (Fin R)) (t : Time) : d.deviceReadingAtM f x t = d.deviceReading f x t := by
  unfold Draw.deviceReadingAtM
  have hfun : (fun n : ℕ => d.deviceReadingM f x (GenerativeWorld.ratAfter n t : ℝ))
      = fun n : ℕ => d.deviceReading f x (GenerativeWorld.ratAfter n t : ℝ) :=
    funext fun n => Draw.deviceReadingM_eq hd x _
  rw [hfun]
  have hcont : Continuous (d.deviceReading f x) :=
    intervalIntegral.continuous_primitive
      (fun a b => (Real.continuous_exp.comp (hd.device_continuous x)).intervalIntegrable a b) 0
  exact ((hcont.continuousWithinAt (s := Set.Ici t)).tendsto.comp
    (GenerativeWorld.tendsto_ratAfter t)).limsup_eq

theorem measurable_deviceReadingAtM {m : Told H R} (f : Member m) (x : Option (Fin R))
    {t : Draw H R → Time} (ht : Measurable t) :
    Measurable fun d : Draw H R => d.deviceReadingAtM f x (t d) := by
  refine Measurable.limsup fun n => ?_
  have heval : Measurable fun p : Draw H R × ℚ => p.1.deviceReadingM f x (p.2 : ℝ) :=
    measurable_from_prod_countable_left fun q => measurable_deviceReadingM f x (q : ℝ)
  exact heval.comp (measurable_id.prodMk ((GenerativeWorld.measurable_ratAfter n).comp ht))

/-- Measurable capture time of frame `n`. -/
def Draw.captureAtM {m : Told H R} (f : Member m) (d : Draw H R) (n : ℕ) : Time :=
  invMonoM (d.deviceReadingM f none)
    (d.deviceReadingAtM f none (d.timeOfM f m.sender f.captureStart) + (n : ℝ) / m.rate)

theorem Draw.captureAtM_eq {m : Told H R} {f : Member m} {d : Draw H R} (hd : d.Regular f)
    (n : ℕ) : d.captureAtM f n = d.captureAt f n := by
  unfold Draw.captureAtM Draw.captureAt Draw.deviceTime
  have hF : d.deviceReadingM f none = clockAdvance (d.deviceLogRateAt f none) :=
    funext fun t => Draw.deviceReadingM_eq hd none t
  rw [hF, Draw.timeOfM_eq hd m.sender f.captureStart, Draw.deviceReadingAtM_eq hd none]
  exact invMonoM_eq (clockAdvance_strictMono (hd.device_continuous none))
    (clockAdvance_clockAdvanceTime
      (clockAdvance_surjective (hd.device_continuous none) (hd.device_top none) (hd.device_bot none)) _)

theorem measurable_captureAtM {m : Told H R} (f : Member m) (n : ℕ) :
    Measurable fun d : Draw H R => d.captureAtM f n :=
  measurable_invMonoM (fun q => measurable_deviceReadingM f none q)
    ((measurable_deviceReadingAtM f none (measurable_timeOfM f m.sender measurable_const)).add
      measurable_const)

/-- Measurable output time of sample `k` of speaker `r`. -/
def Draw.outAtM {m : Told H R} (f : Member m) (d : Draw H R) (r : Fin R) (k : ℕ) : Time :=
  invMonoM (d.deviceReadingM f (some (m.device r)))
    (d.deviceReadingAtM f (some (m.device r))
      (d.timeOfM f (m.host r) (f.speakerStart (m.device r))) + (k : ℝ) / m.rate)

theorem Draw.outAtM_eq {m : Told H R} {f : Member m} {d : Draw H R} (hd : d.Regular f)
    (r : Fin R) (k : ℕ) : d.outAtM f r k = d.outAt f r k := by
  unfold Draw.outAtM Draw.outAt Draw.deviceTime
  have hF : d.deviceReadingM f (some (m.device r))
      = clockAdvance (d.deviceLogRateAt f (some (m.device r))) :=
    funext fun t => Draw.deviceReadingM_eq hd (some (m.device r)) t
  rw [hF, Draw.timeOfM_eq hd (m.host r) (f.speakerStart (m.device r)),
    Draw.deviceReadingAtM_eq hd (some (m.device r))]
  exact invMonoM_eq (clockAdvance_strictMono (hd.device_continuous (some (m.device r))))
    (clockAdvance_clockAdvanceTime
      (clockAdvance_surjective (hd.device_continuous (some (m.device r)))
        (hd.device_top (some (m.device r))) (hd.device_bot (some (m.device r)))) _)

theorem measurable_outAtM {m : Told H R} (f : Member m) (r : Fin R) (k : ℕ) :
    Measurable fun d : Draw H R => d.outAtM f r k :=
  measurable_invMonoM (fun q => measurable_deviceReadingM f (some (m.device r)) q)
    ((measurable_deviceReadingAtM f (some (m.device r))
      (measurable_timeOfM f (m.host r) measurable_const)).add measurable_const)

/-! ## Countable-horizon equality for `longRun` of monotone accrued costs -/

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

/-! ## Automatic cost measurability from `measurablePlays` -/

/-- Helper: countable sum of measurable `ℝ≥0∞`-valued functions is measurable. -/
private theorem measurable_tsum_ennreal {α : Type*} [MeasurableSpace α]
    {f : ℕ → α → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) :
    Measurable fun ω => ∑' n, f n ω := by
  have heq : (fun ω => ∑' n, f n ω) = fun ω => ⨆ s : Finset ℕ, ∑ n ∈ s, f n ω :=
    funext fun ω => tsum_eq_iSup_sum
  rw [heq]
  exact Measurable.iSup fun s => Finset.measurable_sum s fun n _ => hf n

/-- Reconstruct an `Option ℝ`-valued playback from a measurable indicator/value pair `(S, G)`. -/
def playsSG {α : Type*} (S : Fin R → ℕ → Set α) (G : Fin R → ℕ → α → ℝ)
    (ω : α) (r : Fin R) (k : ℕ) : Option ℝ := by
  classical
  exact if ω ∈ S r k then some (G r k ω) else none

section CostMeasurable

variable {α : Type*} [MeasurableSpace α]
  {cap : α → ℕ → Time}
  {out : α → Fin R → ℕ → Time}
  {S : Fin R → ℕ → Set α}
  {G : Fin R → ℕ → α → ℝ}

private theorem measurableSet_playsContinuously
    (hS : ∀ r k, MeasurableSet (S r k)) (hG : ∀ r k, Measurable (G r k)) (r : Fin R) (k : ℕ) :
    MeasurableSet {ω : α | PlaysContinuously (playsSG S G ω r) k} := by
  have heq : {ω : α | PlaysContinuously (playsSG S G ω r) k}
      = S r k ∩ S r (k + 1)
        ∩ {ω | G r k ω < G r (k + 1) ω}
        ∩ {ω | G r (k + 1) ω < G r k ω + 2} := by
    ext ω
    simp only [PlaysContinuously, playsSG, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, y, hx, hy, h1, h2⟩
      by_cases hSk : ω ∈ S r k <;> by_cases hSk1 : ω ∈ S r (k + 1) <;> simp_all
    · rintro ⟨⟨⟨hSk, hSk1⟩, h1⟩, h2⟩
      exact ⟨G r k ω, G r (k + 1) ω, by simp [hSk], by simp [hSk1], h1, h2⟩
  rw [heq]
  exact (((hS r k).inter (hS r (k + 1))).inter (measurableSet_lt (hG r k) (hG r (k + 1)))).inter
    (measurableSet_lt (hG r (k + 1)) ((hG r k).add measurable_const))

private theorem measurableSet_covers
    (hS : ∀ r k, MeasurableSet (S r k)) (hG : ∀ r k, Measurable (G r k)) (r : Fin R) (k n : ℕ) :
    MeasurableSet {ω : α | Covers (playsSG S G ω r) k n} := by
  have heq : {ω : α | Covers (playsSG S G ω r) k n}
      = {ω | PlaysContinuously (playsSG S G ω r) k}
        ∩ {ω | G r k ω ≤ (n : ℝ)}
        ∩ {ω | (n : ℝ) ≤ G r (k + 1) ω} := by
    ext ω
    simp only [Covers, PlaysContinuously, playsSG, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, y, hx, hy, h1, h2, h3, h4⟩
      by_cases hSk : ω ∈ S r k <;> by_cases hSk1 : ω ∈ S r (k + 1) <;> simp_all
    · rintro ⟨⟨⟨x, y, hx, hy, h1, h2⟩, h3⟩, h4⟩
      by_cases hSk : ω ∈ S r k <;> by_cases hSk1 : ω ∈ S r (k + 1) <;> simp_all
  rw [heq]
  exact ((measurableSet_playsContinuously hS hG r k).inter
    (measurableSet_le (hG r k) measurable_const)).inter
    (measurableSet_le measurable_const (hG r (k + 1)))

private theorem measurable_playTime_indicator
    (hout : ∀ r k, Measurable fun ω => out ω r k)
    (hS : ∀ r k, MeasurableSet (S r k)) (hG : ∀ r k, Measurable (G r k)) (r : Fin R) (n : ℕ) :
    MeasurableSet {ω : α | (Spec.playTime (out ω r) (playsSG S G ω r) n).isSome}
    ∧ Measurable fun ω : α => (Spec.playTime (out ω r) (playsSG S G ω r) n).getD 0 := by
  classical
  let cov : ℕ → Set α := fun k => {ω | Covers (playsSG S G ω r) k n}
  have hcov : ∀ k, MeasurableSet (cov k) := fun k => measurableSet_covers hS hG r k n
  let firstSet : ℕ → Set α := fun k => cov k ∩ ⋂ j < k, (cov j)ᶜ
  have hfirst : ∀ k, MeasurableSet (firstSet k) := fun k =>
    (hcov k).inter (MeasurableSet.biInter (Set.to_countable _) fun j _ => (hcov j).compl)
  let valAt : ℕ → α → ℝ := fun k ω =>
    out ω r k + ((n : ℝ) - G r k ω) / (G r (k + 1) ω - G r k ω) * (out ω r (k + 1) - out ω r k)
  have hval : ∀ k, Measurable (valAt k) := fun k =>
    (hout r k).add (((measurable_const.sub (hG r k)).div ((hG r (k + 1)).sub (hG r k))).mul
      ((hout r (k + 1)).sub (hout r k)))
  have hpt_eq : ∀ ω,
      ((Spec.playTime (out ω r) (playsSG S G ω r) n).isSome ↔ ∃ k, ω ∈ firstSet k)
      ∧ (Spec.playTime (out ω r) (playsSG S G ω r) n).getD 0
          = limsup (fun N : ℕ => ∑ k ∈ Finset.range N, if ω ∈ firstSet k then valAt k ω else 0)
              atTop := by
    intro ω
    by_cases hex : ∃ k, Covers (playsSG S G ω r) k n
    · set k₀ := Nat.find hex
      have hk₀ : Covers (playsSG S G ω r) k₀ n := Nat.find_spec hex
      have hmin : ∀ j < k₀, ¬ Covers (playsSG S G ω r) j n := fun j hj => Nat.find_min hex hj
      obtain ⟨x, y, hx, hy, h1, h2, h3, h4⟩ := hk₀
      have hk₀' : Covers (playsSG S G ω r) k₀ n := ⟨x, y, hx, hy, h1, h2, h3, h4⟩
      have hmem₀ : ω ∈ firstSet k₀ := ⟨hk₀', by simpa [cov] using hmin⟩
      have huniq : ∀ k, ω ∈ firstSet k ↔ k = k₀ := fun k => by
        constructor
        · rintro ⟨hk, hkmin⟩
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hmin k hlt hk
          · exact (Set.mem_iInter₂.mp hkmin k₀ hgt) hk₀'
        · rintro rfl; exact hmem₀
      have hSk₀ : ω ∈ S r k₀ := by
        by_contra h; simp [playsSG, h] at hx
      have hSk₁ : ω ∈ S r (k₀ + 1) := by
        by_contra h; simp [playsSG, h] at hy
      have hxG : G r k₀ ω = x := by simpa [playsSG, hSk₀] using hx
      have hyG : G r (k₀ + 1) ω = y := by simpa [playsSG, hSk₁] using hy
      have hpt : Spec.playTime (out ω r) (playsSG S G ω r) n = some (valAt k₀ ω) := by
        unfold Spec.playTime
        rw [dite_eq_left hex]
        change (match playsSG S G ω r k₀, playsSG S G ω r (k₀ + 1) with
          | some x, some y => some (out ω r k₀ + (n - x) / (y - x) * (out ω r (k₀ + 1) - out ω r k₀))
          | _, _ => none) = some (valAt k₀ ω)
        rw [hx, hy, ← hxG, ← hyG]
      refine ⟨by simp [hpt]; exact ⟨k₀, hmem₀⟩, ?_⟩
      rw [hpt, Option.getD_some]
      have hev : ∀ᶠ N : ℕ in atTop,
          (∑ k ∈ Finset.range N, if ω ∈ firstSet k then valAt k ω else 0) = valAt k₀ ω := by
        filter_upwards [eventually_ge_atTop (k₀ + 1)] with N hN
        rw [Finset.sum_eq_single k₀]
        · rw [ite_eq_left hmem₀]
        · intro k _ hne; rw [ite_eq_right (mt (huniq k).mp hne)]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      exact (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)).limsup_eq.symm
    · have hpt : Spec.playTime (out ω r) (playsSG S G ω r) n = none := by
        unfold Spec.playTime; rw [dite_eq_right hex]
      have hno : ∀ k, ω ∉ firstSet k := fun k ⟨hk, _⟩ => hex ⟨k, hk⟩
      refine ⟨by simp [hpt]; exact hno, ?_⟩
      rw [hpt, Option.getD_none]
      have hzero : (fun N : ℕ => ∑ k ∈ Finset.range N, if ω ∈ firstSet k then valAt k ω else 0)
          = fun _ => 0 := funext fun N => Finset.sum_eq_zero fun k _ => ite_eq_right (hno k)
      rw [hzero]
      exact tendsto_const_nhds.limsup_eq.symm
  refine ⟨?_, ?_⟩
  · have hset : {ω : α | (Spec.playTime (out ω r) (playsSG S G ω r) n).isSome} = ⋃ k, firstSet k := by
      ext ω; exact (hpt_eq ω).1.trans Set.mem_iUnion.symm
    rw [hset]
    exact MeasurableSet.iUnion hfirst
  · have hfun : (fun ω => (Spec.playTime (out ω r) (playsSG S G ω r) n).getD 0)
        = fun ω => limsup (fun N : ℕ => ∑ k ∈ Finset.range N, if ω ∈ firstSet k then valAt k ω else 0)
            atTop := funext fun ω => (hpt_eq ω).2
    rw [hfun]
    exact Measurable.limsup fun N => Finset.measurable_sum _ fun k _ =>
      Measurable.ite (hfirst k) (hval k) measurable_const

private theorem measurable_missedAt_SG
    (hS : ∀ r k, MeasurableSet (S r k)) (hG : ∀ r k, Measurable (G r k)) (r : Fin R) (k : ℕ) :
    Measurable fun ω : α => (missedAt (playsSG S G ω r) k : ℝ≥0∞) := by
  classical
  let lastSet : ℕ → Set α := fun j => S r j ∩ ⋂ i ∈ Finset.Ioo j k, (S r i)ᶜ
  have hlast : ∀ j, MeasurableSet (lastSet j) := fun j =>
    (hS r j).inter (MeasurableSet.biInter (Set.to_countable _) fun i _ => (hS r i).compl)
  let missWith : ℕ → α → ℝ≥0∞ := fun j ω =>
    ((((⌊G r k ω - G r j ω - 1⌋ - ((k - 1 - j : ℕ) : ℤ)).toNat
      + ⌊1 - (G r k ω - G r j ω)⌋.toNat : ℕ) : ℝ≥0∞))
  have hmissWith : ∀ j, Measurable (missWith j) := fun j => by
    have hdiff : Measurable fun ω => G r k ω - G r j ω := (hG r k).sub (hG r j)
    have h1 : Measurable fun ω => (⌊G r k ω - G r j ω - 1⌋ - ((k - 1 - j : ℕ) : ℤ)).toNat :=
      (Measurable.of_discrete (f := Int.toNat)).comp
        ((Int.measurable_floor.comp (hdiff.sub measurable_const)).sub measurable_const)
    have h2 : Measurable fun ω => ⌊1 - (G r k ω - G r j ω)⌋.toNat :=
      (Measurable.of_discrete (f := Int.toNat)).comp
        (Int.measurable_floor.comp (measurable_const.sub hdiff))
    exact (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ≥0∞))).comp (h1.add h2)
  have heq : (fun ω : α => (missedAt (playsSG S G ω r) k : ℝ≥0∞))
      = fun ω => if ω ∈ S r k then
          ∑ j ∈ Finset.range k, if ω ∈ lastSet j then missWith j ω else 0
        else 1 := by
    funext ω
    unfold missedAt
    by_cases hSk : ω ∈ S r k
    · rw [ite_eq_left hSk]
      have hpk : playsSG S G ω r k = some (G r k ω) := by simp [playsSG, hSk]
      rw [hpk]
      dsimp only
      by_cases hex : ∃ j < k, (playsSG S G ω r j).isSome
      · rw [ite_eq_left hex]
        set j₀ := Nat.findGreatest (fun j => (playsSG S G ω r j).isSome) (k - 1)
        obtain ⟨j₁, hj₁lt, hj₁s⟩ := hex
        have hj₀_le : j₀ ≤ k - 1 := Nat.findGreatest_le (k - 1)
        have hj₀_lt : j₀ < k := by omega
        have hj₀_some : (playsSG S G ω r j₀).isSome :=
          Nat.findGreatest_spec (P := fun j => (playsSG S G ω r j).isSome)
            (m := j₁) (by omega) hj₁s
        have hSj₀ : ω ∈ S r j₀ := by
          by_contra h; simp [playsSG, h] at hj₀_some
        have hpj₀ : playsSG S G ω r j₀ = some (G r j₀ ω) := by simp [playsSG, hSj₀]
        have hmem₀ : ω ∈ lastSet j₀ := by
          refine ⟨hSj₀, Set.mem_iInter₂.mpr fun i hi => ?_⟩
          rw [Finset.mem_Ioo] at hi
          intro hSi
          have his : (playsSG S G ω r i).isSome := by simp [playsSG, hSi]
          have hle := Nat.le_findGreatest (P := fun j => (playsSG S G ω r j).isSome)
            (n := k - 1) (by omega) his
          omega
        have huniq : ∀ j ∈ Finset.range k, ω ∈ lastSet j → j = j₀ := by
          intro j hj hlj
          rw [Finset.mem_range] at hj
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hnot := Set.mem_iInter₂.mp hlj.2 j₀ (Finset.mem_Ioo.mpr ⟨hlt, hj₀_lt⟩)
            exact hnot hSj₀
          · have hjs : (playsSG S G ω r j).isSome := by simp [playsSG, hlj.1]
            have hle := Nat.le_findGreatest (P := fun i => (playsSG S G ω r i).isSome)
              (n := k - 1) (by omega) hjs
            omega
        rw [hpj₀, Finset.sum_eq_single j₀]
        · rw [ite_eq_left hmem₀]
        · intro j hj hne; rw [ite_eq_right (fun h => hne (huniq j hj h))]
        · intro hnot; exact absurd (Finset.mem_range.mpr hj₀_lt) hnot
      · rw [ite_eq_right hex, Nat.cast_zero]
        symm
        refine Finset.sum_eq_zero fun j hj => ite_eq_right fun hlj => ?_
        exact hex ⟨j, Finset.mem_range.mp hj, by simp [playsSG, hlj.1]⟩
    · rw [ite_eq_right hSk]
      have hpk : playsSG S G ω r k = none := by simp [playsSG, hSk]
      rw [hpk]; simp
  rw [heq]
  exact Measurable.ite (hS r k)
    (Finset.measurable_sum _ fun j _ => Measurable.ite (hlast j) (hmissWith j) measurable_const)
    measurable_const

private theorem measurable_discontinuityAt_SG
    (hS : ∀ r k, MeasurableSet (S r k)) (hG : ∀ r k, Measurable (G r k)) (r : Fin R) (k : ℕ) :
    Measurable fun ω : α => (discontinuityAt (playsSG S G ω r) k : ℝ≥0∞) := by
  classical
  have hset : MeasurableSet (S r k ∩ {ω | PlaysContinuously (playsSG S G ω r) k}ᶜ) :=
    (hS r k).inter (measurableSet_playsContinuously hS hG r k).compl
  have heq : (fun ω : α => (discontinuityAt (playsSG S G ω r) k : ℝ≥0∞))
      = fun ω => if ω ∈ S r k ∩ {ω | PlaysContinuously (playsSG S G ω r) k}ᶜ then 1 else 0 := by
    funext ω
    unfold discontinuityAt
    by_cases h1 : ω ∈ S r k
    · by_cases h2 : PlaysContinuously (playsSG S G ω r) k
      · simp [playsSG, h1, h2]
      · simp [playsSG, h1, h2]
    · simp [playsSG, h1]
  rw [heq]
  exact Measurable.ite hset measurable_const measurable_const

private theorem measurable_captured_SG
    (hcap : ∀ n, Measurable fun ω => cap ω n) (hG : ∀ r k, Measurable (G r k))
    (r : Fin R) (k : ℕ) :
    Measurable fun ω : α =>
      cap ω ⌊G r k ω⌋₊ + (G r k ω - ⌊G r k ω⌋₊) * (cap ω (⌊G r k ω⌋₊ + 1) - cap ω ⌊G r k ω⌋₊) := by
  have hfl : Measurable fun ω => ⌊G r k ω⌋₊ := Nat.measurable_floor.comp (hG r k)
  have hcap_at : ∀ s : ℕ, Measurable fun ω => cap ω (⌊G r k ω⌋₊ + s) := fun s =>
    (measurable_from_prod_countable_left (f := fun p : α × ℕ => cap p.1 (p.2 + s))
      fun n => hcap (n + s)).comp (measurable_id.prodMk hfl)
  have hc0 : Measurable fun ω => cap ω ⌊G r k ω⌋₊ := by simpa using hcap_at 0
  have hc1 : Measurable fun ω => cap ω (⌊G r k ω⌋₊ + 1) := hcap_at 1
  exact hc0.add (((hG r k).sub (Measurable.of_discrete.comp hfl)).mul (hc1.sub hc0))

private theorem measurable_roughness_SG
    (hcap : ∀ n, Measurable fun ω => cap ω n) (hout : ∀ r k, Measurable fun ω => out ω r k)
    (hS : ∀ r k, MeasurableSet (S r k)) (hG : ∀ r k, Measurable (G r k))
    (r : Fin R) (k : ℕ) :
    Measurable fun ω : α =>
      let cont (j : ℕ) := {ω : α | PlaysContinuously (playsSG S G ω r) j}
      let spd (j : ℕ) (ω : α) : ℝ :=
        ((cap ω ⌊G r (j + 1) ω⌋₊
            + (G r (j + 1) ω - ⌊G r (j + 1) ω⌋₊) * (cap ω (⌊G r (j + 1) ω⌋₊ + 1) - cap ω ⌊G r (j + 1) ω⌋₊))
          - (cap ω ⌊G r j ω⌋₊
            + (G r j ω - ⌊G r j ω⌋₊) * (cap ω (⌊G r j ω⌋₊ + 1) - cap ω ⌊G r j ω⌋₊)))
        / (out ω r (j + 1) - out ω r j)
      if Classical.propDecidable (ω ∈ cont k) |>.decide then
        ∑' j : ℕ,
          if Classical.propDecidable
              (k < j ∧ ω ∈ cont j ∧ ∀ i, k < i → i < j → ω ∉ cont i) |>.decide then
            ENNReal.ofReal ((spd j ω - spd k ω) ^ 2
              / ((out ω r j + out ω r (j + 1) - out ω r k - out ω r (k + 1)) / 2))
          else 0
      else 0 := by
  classical
  have hcont : ∀ j, MeasurableSet {ω : α | PlaysContinuously (playsSG S G ω r) j} :=
    fun j => measurableSet_playsContinuously hS hG r j
  have hspd : ∀ j, Measurable fun ω : α =>
      ((cap ω ⌊G r (j + 1) ω⌋₊
          + (G r (j + 1) ω - ⌊G r (j + 1) ω⌋₊) * (cap ω (⌊G r (j + 1) ω⌋₊ + 1) - cap ω ⌊G r (j + 1) ω⌋₊))
        - (cap ω ⌊G r j ω⌋₊
          + (G r j ω - ⌊G r j ω⌋₊) * (cap ω (⌊G r j ω⌋₊ + 1) - cap ω ⌊G r j ω⌋₊)))
      / (out ω r (j + 1) - out ω r j) := fun j =>
    ((measurable_captured_SG hcap hG r (j + 1)).sub (measurable_captured_SG hcap hG r j)).div
      ((hout r (j + 1)).sub (hout r j))
  simp only [decide_eq_true_eq]
  refine Measurable.ite (hcont k) (measurable_tsum_ennreal fun j => ?_) measurable_const
  have hcond_meas : MeasurableSet
      {ω : α | k < j ∧ ω ∈ {ω | PlaysContinuously (playsSG S G ω r) j}
        ∧ ∀ i, k < i → i < j → ω ∉ {ω | PlaysContinuously (playsSG S G ω r) i}} := by
    by_cases hkj : k < j
    · have hset : {ω : α | k < j ∧ ω ∈ {ω | PlaysContinuously (playsSG S G ω r) j}
            ∧ ∀ i, k < i → i < j → ω ∉ {ω | PlaysContinuously (playsSG S G ω r) i}}
          = {ω : α | PlaysContinuously (playsSG S G ω r) j}
            ∩ ⋂ i ∈ Finset.Ioo k j, {ω : α | PlaysContinuously (playsSG S G ω r) i}ᶜ := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, Finset.mem_Ioo,
          Set.mem_ofPred_eq]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨h1, fun i ⟨a, b⟩ => h2 i a b⟩
        · rintro ⟨h1, h2⟩; exact ⟨hkj, h1, fun i a b => h2 i ⟨a, b⟩⟩
      rw [hset]
      exact (hcont j).inter (MeasurableSet.biInter (Set.to_countable _) fun i _ => (hcont i).compl)
    · have hset : {ω : α | k < j ∧ ω ∈ {ω | PlaysContinuously (playsSG S G ω r) j}
            ∧ ∀ i, k < i → i < j → ω ∉ {ω | PlaysContinuously (playsSG S G ω r) i}} = ∅ := by
        ext ω; simp [hkj]
      rw [hset]; exact MeasurableSet.empty
  refine Measurable.ite hcond_meas ?_ measurable_const
  exact ENNReal.measurable_ofReal.comp
    ((((hspd j).sub (hspd k)).pow_const 2).div
      (((((hout r j).add (hout r (j + 1))).sub (hout r k)).sub (hout r (k + 1))).div_const 2))

end CostMeasurable

/-- Explicit measurable cost function on `Draw H R` built from measurable playback `(S, G)`. -/
def costFromPlaysM (m : Told H R) (f : Member m) (c : Weights)
    (S : Fin R → ℕ → Set (Draw H R)) (G : Fin R → ℕ → Draw H R → ℝ) (d : Draw H R) : ℝ≥0∞ := by
  classical
  let cap : ℕ → Time := d.captureAtM f
  let out : Fin R → ℕ → Time := d.outAtM f
  let plays : Fin R → ℕ → Option ℝ := playsSG S G d
  let pt (r : Fin R) (n : ℕ) := Spec.playTime (out r) (plays r) n
  let sync (n : ℕ) : ℝ≥0∞ :=
    ((R : ℝ≥0∞) ^ 2)⁻¹ * ∑ p ∈ Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2),
      match pt p.1 n, pt p.2 n with
      | some t, some t' => ENNReal.ofReal ((t - t') ^ 2)
      | _, _ => 0
  let lat (n : ℕ) : ℝ≥0∞ :=
    (R : ℝ≥0∞)⁻¹ * ∑ r,
      match pt r n with
      | some t => ENNReal.ofReal (t - cap n)
      | none => 0
  let trk (n : ℕ) : ℝ≥0∞ :=
    (R : ℝ≥0∞)⁻¹ * ∑ r,
      match pt r n with
      | some t => ENNReal.ofReal ((t - cap n - m.targetLatency) ^ 2)
      | none => 0
  let spd (r : Fin R) (j : ℕ) : ℝ :=
    ((cap ⌊G r (j + 1) d⌋₊
        + (G r (j + 1) d - ⌊G r (j + 1) d⌋₊) * (cap (⌊G r (j + 1) d⌋₊ + 1) - cap ⌊G r (j + 1) d⌋₊))
      - (cap ⌊G r j d⌋₊
        + (G r j d - ⌊G r j d⌋₊) * (cap (⌊G r j d⌋₊ + 1) - cap ⌊G r j d⌋₊)))
    / (out r (j + 1) - out r j)
  let rough (r : Fin R) (k : ℕ) : ℝ≥0∞ :=
    if PlaysContinuously (plays r) k then
      ∑' j : ℕ,
        if k < j ∧ PlaysContinuously (plays r) j
            ∧ ∀ i, k < i → i < j → ¬ PlaysContinuously (plays r) i then
          ENNReal.ofReal ((spd r j - spd r k) ^ 2
            / ((out r j + out r (j + 1) - out r k - out r (k + 1)) / 2))
        else 0
    else 0
  let accF (cost : ℕ → ℝ≥0∞) (N : ℕ) : ℝ≥0∞ :=
    ∑' n, if cap n < (N : ℝ) then cost n * ENNReal.ofReal (cap (n + 1) - cap n) else 0
  let accO (cost : Fin R → ℕ → ℝ≥0∞) (N : ℕ) : ℝ≥0∞ :=
    (R : ℝ≥0∞)⁻¹ * ∑ r, ∑' k, if out r k < (N : ℝ) then cost r k else 0
  exact limsup (fun N : ℕ =>
    (c.sync * accF sync N
      + c.latency * accF lat N
      + c.tracking * accF trk N
      + c.roughness * accO rough N
      + c.missed * accO (fun r k => (missedAt (plays r) k : ℝ≥0∞)) N
      + c.discontinuities * accO (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) N)
    / ENNReal.ofReal (N : ℝ)) atTop

theorem measurable_costFromPlaysM (m : Told H R) (f : Member m) (c : Weights)
    {S : Fin R → ℕ → Set (Draw H R)} (hS : ∀ r k, MeasurableSet (S r k))
    {G : Fin R → ℕ → Draw H R → ℝ} (hG : ∀ r k, Measurable (G r k)) :
    Measurable (costFromPlaysM m f c S G) := by
  classical
  have hcap : ∀ n, Measurable fun d : Draw H R => d.captureAtM f n := measurable_captureAtM f
  have hout : ∀ r k, Measurable fun d : Draw H R => d.outAtM f r k := measurable_outAtM f
  have hpt := fun r n => measurable_playTime_indicator hout hS hG r n
  have hsync : ∀ n, Measurable fun d : Draw H R =>
      ((R : ℝ≥0∞) ^ 2)⁻¹ * ∑ p ∈ Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2),
        match Spec.playTime (d.outAtM f p.1) (playsSG S G d p.1) n,
              Spec.playTime (d.outAtM f p.2) (playsSG S G d p.2) n with
        | some t, some t' => ENNReal.ofReal ((t - t') ^ 2)
        | _, _ => 0 := fun n => by
    refine measurable_const.mul (Finset.measurable_sum _ fun p _ => ?_)
    have heq : (fun d : Draw H R =>
          match Spec.playTime (d.outAtM f p.1) (playsSG S G d p.1) n,
                Spec.playTime (d.outAtM f p.2) (playsSG S G d p.2) n with
          | some t, some t' => ENNReal.ofReal ((t - t') ^ 2)
          | _, _ => 0)
        = fun d => if d ∈ {d | (Spec.playTime (d.outAtM f p.1) (playsSG S G d p.1) n).isSome}
            ∩ {d | (Spec.playTime (d.outAtM f p.2) (playsSG S G d p.2) n).isSome} then
            ENNReal.ofReal (((Spec.playTime (d.outAtM f p.1) (playsSG S G d p.1) n).getD 0
              - (Spec.playTime (d.outAtM f p.2) (playsSG S G d p.2) n).getD 0) ^ 2)
          else 0 := by
      funext d
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      cases Spec.playTime (d.outAtM f p.1) (playsSG S G d p.1) n <;>
        cases Spec.playTime (d.outAtM f p.2) (playsSG S G d p.2) n <;> simp
    rw [heq]
    exact Measurable.ite ((hpt p.1 n).1.inter (hpt p.2 n).1)
      (ENNReal.measurable_ofReal.comp (((hpt p.1 n).2.sub (hpt p.2 n).2).pow_const 2))
      measurable_const
  have hlat : ∀ n, Measurable fun d : Draw H R =>
      (R : ℝ≥0∞)⁻¹ * ∑ r,
        match Spec.playTime (d.outAtM f r) (playsSG S G d r) n with
        | some t => ENNReal.ofReal (t - d.captureAtM f n)
        | none => 0 := fun n => by
    refine measurable_const.mul (Finset.measurable_sum _ fun r _ => ?_)
    have heq : (fun d : Draw H R =>
          match Spec.playTime (d.outAtM f r) (playsSG S G d r) n with
          | some t => ENNReal.ofReal (t - d.captureAtM f n)
          | none => 0)
        = fun d => if d ∈ {d | (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome} then
            ENNReal.ofReal ((Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0 - d.captureAtM f n)
          else 0 := by
      funext d
      simp only [Set.mem_ofPred_eq]
      have hopt : ∀ o : Option Time,
          (match o with | some t => ENNReal.ofReal (t - d.captureAtM f n) | none => 0)
            = if o.isSome then ENNReal.ofReal (o.getD 0 - d.captureAtM f n) else 0 :=
        fun o => by cases o <;> simp
      exact hopt _
    rw [heq]
    exact Measurable.ite (hpt r n).1
      (ENNReal.measurable_ofReal.comp ((hpt r n).2.sub (hcap n))) measurable_const
  have htrk : ∀ n, Measurable fun d : Draw H R =>
      (R : ℝ≥0∞)⁻¹ * ∑ r,
        match Spec.playTime (d.outAtM f r) (playsSG S G d r) n with
        | some t => ENNReal.ofReal ((t - d.captureAtM f n - m.targetLatency) ^ 2)
        | none => 0 := fun n => by
    refine measurable_const.mul (Finset.measurable_sum _ fun r _ => ?_)
    have heq : (fun d : Draw H R =>
          match Spec.playTime (d.outAtM f r) (playsSG S G d r) n with
          | some t => ENNReal.ofReal ((t - d.captureAtM f n - m.targetLatency) ^ 2)
          | none => 0)
        = fun d => if d ∈ {d | (Spec.playTime (d.outAtM f r) (playsSG S G d r) n).isSome} then
            ENNReal.ofReal (((Spec.playTime (d.outAtM f r) (playsSG S G d r) n).getD 0
              - d.captureAtM f n - m.targetLatency) ^ 2)
          else 0 := by
      funext d
      simp only [Set.mem_ofPred_eq]
      have hopt : ∀ o : Option Time,
          (match o with | some t => ENNReal.ofReal ((t - d.captureAtM f n - m.targetLatency) ^ 2) | none => 0)
            = if o.isSome then ENNReal.ofReal ((o.getD 0 - d.captureAtM f n - m.targetLatency) ^ 2) else 0 :=
        fun o => by cases o <;> simp
      exact hopt _
    rw [heq]
    exact Measurable.ite (hpt r n).1
      (ENNReal.measurable_ofReal.comp ((((hpt r n).2.sub (hcap n)).sub measurable_const).pow_const 2))
      measurable_const
  have haccF : ∀ (cf : Draw H R → ℕ → ℝ≥0∞), (∀ n, Measurable fun d => cf d n) → ∀ N : ℕ,
      Measurable fun d : Draw H R =>
        ∑' n, if d.captureAtM f n < (N : ℝ) then
          cf d n * ENNReal.ofReal (d.captureAtM f (n + 1) - d.captureAtM f n) else 0 :=
    fun cf hcf N => measurable_tsum_ennreal fun n =>
      Measurable.ite (measurableSet_lt (hcap n) measurable_const)
        ((hcf n).mul (ENNReal.measurable_ofReal.comp ((hcap (n + 1)).sub (hcap n))))
        measurable_const
  have haccO : ∀ (co : Draw H R → Fin R → ℕ → ℝ≥0∞),
      (∀ r k, Measurable fun d => co d r k) → ∀ N : ℕ,
      Measurable fun d : Draw H R =>
        (R : ℝ≥0∞)⁻¹ * ∑ r, ∑' k, if d.outAtM f r k < (N : ℝ) then co d r k else 0 :=
    fun co hco N => measurable_const.mul (Finset.measurable_sum _ fun r _ =>
      measurable_tsum_ennreal fun k =>
        Measurable.ite (measurableSet_lt (hout r k) measurable_const) (hco r k) measurable_const)
  have hrough : ∀ r k, Measurable fun d : Draw H R =>
      if PlaysContinuously (playsSG S G d r) k then
        ∑' j : ℕ,
          if k < j ∧ PlaysContinuously (playsSG S G d r) j
              ∧ ∀ i, k < i → i < j → ¬ PlaysContinuously (playsSG S G d r) i then
            ENNReal.ofReal
              ((((d.captureAtM f ⌊G r (j + 1) d⌋₊
                  + (G r (j + 1) d - ⌊G r (j + 1) d⌋₊)
                      * (d.captureAtM f (⌊G r (j + 1) d⌋₊ + 1) - d.captureAtM f ⌊G r (j + 1) d⌋₊))
                - (d.captureAtM f ⌊G r j d⌋₊
                  + (G r j d - ⌊G r j d⌋₊)
                      * (d.captureAtM f (⌊G r j d⌋₊ + 1) - d.captureAtM f ⌊G r j d⌋₊)))
                / (d.outAtM f r (j + 1) - d.outAtM f r j)
              - ((d.captureAtM f ⌊G r (k + 1) d⌋₊
                  + (G r (k + 1) d - ⌊G r (k + 1) d⌋₊)
                      * (d.captureAtM f (⌊G r (k + 1) d⌋₊ + 1) - d.captureAtM f ⌊G r (k + 1) d⌋₊))
                - (d.captureAtM f ⌊G r k d⌋₊
                  + (G r k d - ⌊G r k d⌋₊)
                      * (d.captureAtM f (⌊G r k d⌋₊ + 1) - d.captureAtM f ⌊G r k d⌋₊)))
                / (d.outAtM f r (k + 1) - d.outAtM f r k)) ^ 2
              / ((d.outAtM f r j + d.outAtM f r (j + 1)
                  - d.outAtM f r k - d.outAtM f r (k + 1)) / 2))
          else 0
      else 0 := fun r k => by
    have h0 := measurable_roughness_SG hcap hout hS hG r k
    convert h0 using 1
    funext d
    simp only [decide_eq_true_eq, Set.mem_ofPred_eq]
  unfold costFromPlaysM
  refine Measurable.limsup fun N => Measurable.div_const ?_ _
  refine (((((measurable_const.mul (haccF _ hsync N)).add
    (measurable_const.mul (haccF _ hlat N))).add
    (measurable_const.mul (haccF _ htrk N))).add
    (measurable_const.mul (haccO _ hrough N))).add
    (measurable_const.mul (haccO _ (fun r k => measurable_missedAt_SG hS hG r k) N))).add
    (measurable_const.mul (haccO _ (fun r k => measurable_discontinuityAt_SG hS hG r k) N))

theorem cost_eq_costFromPlaysM {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}
    (hB : Builds m f d w) (hd : d.Regular f) (c : Weights)
    {S : Fin R → ℕ → Set (Draw H R)} {G : Fin R → ℕ → Draw H R → ℝ}
    {plays : Fin R → ℕ → Option ℝ}
    (hplays : ∀ r k x, plays r k = some x ↔ d ∈ S r k ∧ G r k d = x) :
    w.cost plays c = costFromPlaysM m f c S G d := by
  classical
  have hpeq : plays = playsSG S G d := by
    funext r k
    unfold playsSG
    by_cases hmem : d ∈ S r k
    · rw [ite_eq_left hmem]
      exact (hplays r k (G r k d)).mpr ⟨hmem, rfl⟩
    · rw [ite_eq_right hmem]
      cases hp : plays r k with
      | none => rfl
      | some x => exact absurd ((hplays r k x).mp hp).1 hmem
  have hcap_eq : ∀ n, w.source.capture n = d.captureAtM f n := fun n => by
    rw [Draw.captureAtM_eq hd n]
    have hclock_inj : Function.Injective (d.reading f m.sender) :=
      StrictMono.injective fun a b hab => by
        have := clockAdvance_strictMono (hd.clock_continuous m.sender) hab
        rw [Draw.reading_eq, Draw.reading_eq]; linarith
    have hdev_inj : Function.Injective (d.deviceReading f none) :=
      (clockAdvance_strictMono (hd.device_continuous none)).injective
    have hcap0 : w.source.capture 0 = d.timeOf f m.sender f.captureStart := by
      apply hclock_inj
      have h1 := hB.capture_start
      rw [hB.sender_eq, hB.clock] at h1
      rw [h1, Draw.reading_eq, Draw.timeOf,
        clockAdvance_clockAdvanceTime
          (clockAdvance_surjective (hd.clock_continuous m.sender)
            (hd.clock_top m.sender) (hd.clock_bot m.sender))]
      ring
    apply hdev_inj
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
  have hout_eq : ∀ r k, (w.speaker r).out k = d.outAtM f r k := fun r k => by
    rw [Draw.outAtM_eq hd r k]
    have hclock_inj : Function.Injective (d.reading f (m.host r)) :=
      StrictMono.injective fun a b hab => by
        have := clockAdvance_strictMono (hd.clock_continuous (m.host r)) hab
        rw [Draw.reading_eq, Draw.reading_eq]; linarith
    have hdev_inj : Function.Injective (d.deviceReading f (some (m.device r))) :=
      (clockAdvance_strictMono (hd.device_continuous (some (m.device r)))).injective
    have hout0 : (w.speaker r).out 0 = d.timeOf f (m.host r) (f.speakerStart (m.device r)) := by
      apply hclock_inj
      have h1 := hB.speaker_start r
      rw [hB.host_eq, hB.clock] at h1
      rw [h1, Draw.reading_eq, Draw.timeOf,
        clockAdvance_clockAdvanceTime
          (clockAdvance_surjective (hd.clock_continuous (m.host r))
            (hd.clock_top (m.host r)) (hd.clock_bot (m.host r)))]
      ring
    apply hdev_inj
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
  have hmono_accF : ∀ cost, Monotone (w.accruedFrames cost) := fun cost T₁ T₂ hT => by
    unfold World.accruedFrames
    refine tsum_le_tsum fun n => ?_
    by_cases h1 : w.source.capture n < T₁
    · rw [ite_eq_left h1, ite_eq_left (lt_of_lt_of_le h1 hT)]
    · rw [ite_eq_right h1]; exact zero_le
  have hmono_accO : ∀ cost, Monotone (w.accruedOutputs cost) := fun cost T₁ T₂ hT => by
    unfold World.accruedOutputs
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => tsum_le_tsum fun k => ?_) zero_le
    by_cases h1 : (w.speaker r).out k < T₁
    · rw [ite_eq_left h1, ite_eq_left (lt_of_lt_of_le h1 hT)]
    · rw [ite_eq_right h1]; exact zero_le
  have hmono_tot : Monotone fun T =>
      c.sync * w.accruedFrames (w.syncCost plays) T
        + c.latency * w.accruedFrames (w.latencyCost plays) T
        + c.tracking * w.accruedFrames (w.trackingCost plays) T
        + c.roughness * w.accruedOutputs (w.roughnessCost plays) T
        + c.missed * w.accruedOutputs (fun r k => (missedAt (plays r) k : ℝ≥0∞)) T
        + c.discontinuities * w.accruedOutputs (fun r k => (discontinuityAt (plays r) k : ℝ≥0∞)) T :=
    fun T₁ T₂ hT =>
      add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (hmono_accF _ hT) zero_le)
        (mul_le_mul_of_nonneg_left (hmono_accF _ hT) zero_le))
        (mul_le_mul_of_nonneg_left (hmono_accF _ hT) zero_le))
        (mul_le_mul_of_nonneg_left (hmono_accO _ hT) zero_le))
        (mul_le_mul_of_nonneg_left (hmono_accO _ hT) zero_le))
        (mul_le_mul_of_nonneg_left (hmono_accO _ hT) zero_le)
  rw [World.cost, longRun_eq_nat hmono_tot]
  unfold costFromPlaysM
  congr 1
  funext N
  congr 1
  have hpt_eq : ∀ r n, w.playTime plays r n = Spec.playTime (d.outAtM f r) (playsSG S G d r) n := by
    intro r n
    unfold World.playTime
    rw [hpeq]
    have ho : (w.speaker r).out = d.outAtM f r := funext (hout_eq r)
    rw [ho]
  have hsync_eq : ∀ n, w.syncCost plays n = ((R : ℝ≥0∞) ^ 2)⁻¹ *
      ∑ p ∈ Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2),
        match Spec.playTime (d.outAtM f p.1) (playsSG S G d p.1) n,
              Spec.playTime (d.outAtM f p.2) (playsSG S G d p.2) n with
        | some t, some t' => ENNReal.ofReal ((t - t') ^ 2)
        | _, _ => 0 := fun n => by
    unfold World.syncCost World.pairCost
    congr 1
    refine Finset.sum_congr (by ext p; simp) fun p _ => ?_
    rw [hpt_eq p.1 n, hpt_eq p.2 n]
    cases Spec.playTime (d.outAtM f p.1) (playsSG S G d p.1) n <;>
      cases Spec.playTime (d.outAtM f p.2) (playsSG S G d p.2) n <;> rfl
  have hlat_eq : ∀ n, w.latencyCost plays n = (R : ℝ≥0∞)⁻¹ * ∑ r,
      match Spec.playTime (d.outAtM f r) (playsSG S G d r) n with
      | some t => ENNReal.ofReal (t - d.captureAtM f n)
      | none => 0 := fun n => by
    unfold World.latencyCost World.latencyAt World.latency
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hpt_eq, hcap_eq]
    cases Spec.playTime (d.outAtM f r) (playsSG S G d r) n <;> rfl
  have htrk_eq : ∀ n, w.trackingCost plays n = (R : ℝ≥0∞)⁻¹ * ∑ r,
      match Spec.playTime (d.outAtM f r) (playsSG S G d r) n with
      | some t => ENNReal.ofReal ((t - d.captureAtM f n - m.targetLatency) ^ 2)
      | none => 0 := fun n => by
    unfold World.trackingCost World.trackingAt World.latency
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hpt_eq, hcap_eq, hB.target_eq]
    cases Spec.playTime (d.outAtM f r) (playsSG S G d r) n <;> rfl
  have hspd_eq : ∀ r j, PlaysContinuously (playsSG S G d r) j →
      w.speed plays r j = some
        (((d.captureAtM f ⌊G r (j + 1) d⌋₊
            + (G r (j + 1) d - ⌊G r (j + 1) d⌋₊)
                * (d.captureAtM f (⌊G r (j + 1) d⌋₊ + 1) - d.captureAtM f ⌊G r (j + 1) d⌋₊))
          - (d.captureAtM f ⌊G r j d⌋₊
            + (G r j d - ⌊G r j d⌋₊)
                * (d.captureAtM f (⌊G r j d⌋₊ + 1) - d.captureAtM f ⌊G r j d⌋₊)))
        / (d.outAtM f r (j + 1) - d.outAtM f r j)) := by
    intro r j ⟨x, y, hx, hy, h1, h2⟩
    have hSj : d ∈ S r j := by by_contra h; simp [playsSG, h] at hx
    have hSj1 : d ∈ S r (j + 1) := by by_contra h; simp [playsSG, h] at hy
    have hxG : G r j d = x := by simpa [playsSG, hSj] using hx
    have hyG : G r (j + 1) d = y := by simpa [playsSG, hSj1] using hy
    unfold World.speed World.captured
    rw [hpeq, hx, hy]
    dsimp only
    rw [ite_eq_left ⟨h1, h2⟩, ← hxG, ← hyG, hcap_eq, hcap_eq, hcap_eq, hcap_eq,
      hout_eq, hout_eq]
  have hrough_eq : ∀ r k, w.roughnessCost plays r k =
      if PlaysContinuously (playsSG S G d r) k then
        ∑' j : ℕ,
          if k < j ∧ PlaysContinuously (playsSG S G d r) j
              ∧ ∀ i, k < i → i < j → ¬ PlaysContinuously (playsSG S G d r) i then
            ENNReal.ofReal
              ((((d.captureAtM f ⌊G r (j + 1) d⌋₊
                  + (G r (j + 1) d - ⌊G r (j + 1) d⌋₊)
                      * (d.captureAtM f (⌊G r (j + 1) d⌋₊ + 1) - d.captureAtM f ⌊G r (j + 1) d⌋₊))
                - (d.captureAtM f ⌊G r j d⌋₊
                  + (G r j d - ⌊G r j d⌋₊)
                      * (d.captureAtM f (⌊G r j d⌋₊ + 1) - d.captureAtM f ⌊G r j d⌋₊)))
                / (d.outAtM f r (j + 1) - d.outAtM f r j)
              - ((d.captureAtM f ⌊G r (k + 1) d⌋₊
                  + (G r (k + 1) d - ⌊G r (k + 1) d⌋₊)
                      * (d.captureAtM f (⌊G r (k + 1) d⌋₊ + 1) - d.captureAtM f ⌊G r (k + 1) d⌋₊))
                - (d.captureAtM f ⌊G r k d⌋₊
                  + (G r k d - ⌊G r k d⌋₊)
                      * (d.captureAtM f (⌊G r k d⌋₊ + 1) - d.captureAtM f ⌊G r k d⌋₊)))
                / (d.outAtM f r (k + 1) - d.outAtM f r k)) ^ 2
              / ((d.outAtM f r j + d.outAtM f r (j + 1)
                  - d.outAtM f r k - d.outAtM f r (k + 1)) / 2))
          else 0
      else 0 := fun r k => by
    unfold World.roughnessCost
    by_cases hck : PlaysContinuously (playsSG S G d r) k
    · rw [ite_eq_left hck, hspd_eq r k hck]
      unfold nextContinuous
      rw [hpeq]
      by_cases hex : ∃ j, k < j ∧ PlaysContinuously (playsSG S G d r) j
      · rw [dite_eq_left hex]
        set j₀ := Nat.find hex
        have hj₀ := Nat.find_spec hex
        have hmin : ∀ i, k < i → i < j₀ → ¬ PlaysContinuously (playsSG S G d r) i :=
          fun i h1 h2 hc => Nat.find_min hex h2 ⟨h1, hc⟩
        dsimp only
        have hsj := hspd_eq r j₀ hj₀.2
        rw [hpeq] at hsj
        rw [hsj]
        dsimp only
        rw [tsum_eq_single j₀]
        · rw [ite_eq_left ⟨hj₀.1, hj₀.2, hmin⟩, hout_eq, hout_eq, hout_eq, hout_eq]
        · intro j hne
          refine ite_eq_right fun ⟨h1, h2, h3⟩ => ?_
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Nat.find_min hex hlt ⟨h1, h2⟩
          · exact h3 j₀ hj₀.1 hgt hj₀.2
      · rw [dite_eq_right hex]
        dsimp only
        symm
        refine (tsum_eq_zero_iff).mpr fun j => ite_eq_right fun ⟨h1, h2, _⟩ => hex ⟨j, h1, h2⟩
    · rw [ite_eq_right hck]
      have hnone : w.speed plays r k = none := by
        unfold World.speed
        rw [hpeq]
        cases h1 : playsSG S G d r k with
        | none => rfl
        | some x =>
          cases h2 : playsSG S G d r (k + 1) with
          | none => rfl
          | some y =>
            dsimp only
            have hnot : ¬ (x < y ∧ y < x + 2) := fun ⟨a, b⟩ => hck ⟨x, y, h1, h2, a, b⟩
            rw [ite_eq_right hnot]
      rw [hnone]
  simp only [World.accruedFrames, World.accruedOutputs]
  have hFcongr : ∀ (a b : ℕ → ℝ≥0∞), (∀ n, a n = b n) →
      (∑' n, if w.source.capture n < (N : ℝ) then a n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) else 0)
      = ∑' n, if d.captureAtM f n < (N : ℝ) then b n * ENNReal.ofReal (d.captureAtM f (n + 1) - d.captureAtM f n) else 0 :=
    fun a b hab => tsum_congr fun n => by rw [hcap_eq n, hcap_eq (n + 1), hab n]
  have hOcongr : ∀ (a b : Fin R → ℕ → ℝ≥0∞), (∀ r k, a r k = b r k) →
      ((R : ℝ≥0∞)⁻¹ * ∑ r, ∑' k, if (w.speaker r).out k < (N : ℝ) then a r k else 0)
      = (R : ℝ≥0∞)⁻¹ * ∑ r, ∑' k, if d.outAtM f r k < (N : ℝ) then b r k else 0 :=
    fun a b hab => congrArg ((R : ℝ≥0∞)⁻¹ * ·) (Finset.sum_congr rfl fun r _ => tsum_congr fun k => by
      rw [hout_eq r k, hab r k])
  rw [hFcongr _ _ hsync_eq, hFcongr _ _ hlat_eq, hFcongr _ _ htrk_eq,
    hOcongr _ _ hrough_eq, hOcongr _ _ (fun r k => by rw [hpeq]),
    hOcongr _ _ (fun r k => by rw [hpeq])]
  convert rfl
  cases Spec.playTime (d.outAtM f _) (playsSG S G d _) _ <;>
    cases Spec.playTime (d.outAtM f _) (playsSG S G d _) _ <;> rfl

private theorem measurableSet_tame : MeasurableSet {X : Time → ℝ | GenerativeWorld.Tame X} := by
  have heq : {X : Time → ℝ | GenerativeWorld.Tame X}
      = ⋃ B : ℕ, ⋂ n : ℕ, {X : Time → ℝ | X 0 - X (-(n : ℝ)) - (n : ℝ) ≤ (B : ℝ)} := by
    ext X
    simp [GenerativeWorld.Tame]
  rw [heq]
  exact MeasurableSet.iUnion fun B => MeasurableSet.iInter fun n =>
    measurableSet_le (((measurable_pi_apply (0 : Time)).sub
      (measurable_pi_apply (-(n : ℝ)))).sub measurable_const) measurable_const

/-- In any random world of member `f`, the draw is almost surely regular. -/
theorem Prior.ae_regular [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m} {P : Measure Ω}
    {D : Ω → Draw H R} (hD : Prior m f P D) :
    ∀ᵐ ω ∂P, (D ω).Regular f := by
  have hprob := hD.prob
  have hm := hD.aemeasurable
  have hcan_prior := canonicalDraw_prior m f
  have hcan_m := hcan_prior.aemeasurable
  have hmap := hD.map_draw_eq hcan_prior
  have hlp_tame : ∀ i j, ∀ᵐ ω ∂P, GenerativeWorld.Tame ((D ω).linkPaused i j) := fun i j => by
    rw [ae_iff]
    have hset : MeasurableSet {d : Draw H R | ¬ GenerativeWorld.Tame (d.linkPaused i j)} :=
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_draw_linkPaused))
        measurableSet_tame.compl
    change P (D ⁻¹' {d | ¬ GenerativeWorld.Tame (d.linkPaused i j)}) = 0
    rw [← Measure.map_apply_of_aemeasurable hm hset, hmap,
      Measure.map_apply_of_aemeasurable hcan_m hset]
    have hemp : canonicalDraw f ⁻¹' {d | ¬ GenerativeWorld.Tame (d.linkPaused i j)} = ∅ := by
      ext y; simp [(canonicalDraw_regular f y).linkPaused_tame i j]
    rw [hemp, measure_empty]
  have hhp_tame : ∀ h, ∀ᵐ ω ∂P, GenerativeWorld.Tame ((D ω).hostPaused h) := fun h => by
    rw [ae_iff]
    have hset : MeasurableSet {d : Draw H R | ¬ GenerativeWorld.Tame (d.hostPaused h)} :=
      ((measurable_pi_apply h).comp measurable_draw_hostPaused) measurableSet_tame.compl
    change P (D ⁻¹' {d | ¬ GenerativeWorld.Tame (d.hostPaused h)}) = 0
    rw [← Measure.map_apply_of_aemeasurable hm hset, hmap,
      Measure.map_apply_of_aemeasurable hcan_m hset]
    have hemp : canonicalDraw f ⁻¹' {d | ¬ GenerativeWorld.Tame (d.hostPaused h)} = ∅ := by
      ext y; simp [(canonicalDraw_regular f y).hostPaused_tame h]
    rw [hemp, measure_empty]
  have hlp_all : ∀ᵐ ω ∂P, ∀ i j, GenerativeWorld.Tame ((D ω).linkPaused i j) :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hlp_tame i j
  have hhp_all : ∀ᵐ ω ∂P, ∀ h, GenerativeWorld.Tame ((D ω).hostPaused h) :=
    ae_all_iff.mpr hhp_tame
  filter_upwards [hlp_all, hhp_all] with ω hlp hhp
  exact
    { split_mem := hD.split_mem ω
      logRate_mem := hD.logRate_mem ω
      wander_continuous := hD.wander_continuous ω
      deviceLogRate_mem := hD.deviceLogRate_mem ω
      deviceWander_continuous := hD.deviceWander_continuous ω
      deviceJitter_nonneg := hD.deviceJitter_nonneg ω
      jitter_nonneg := hD.jitterLevel_nonneg ω
      txJitter_nonneg := hD.txJitterLevel_nonneg ω
      rxJitter_nonneg := hD.rxJitterLevel_nonneg ω
      pktJitter_nonneg := hD.pktJitter_nonneg ω
      linkPaused_monotone := fun i j => (hD.linkPaused_law i j).monotone ω
      linkPaused_tame := hlp
      hostPaused_monotone := fun h => (hD.hostPaused_law h).monotone ω
      hostPaused_tame := hhp }

/-- **Automatic cost measurability:** in every member `f` of `StreamingWorld`,
any solution with `measurablePlays` automatically has `measurableCost` for all
objective weights `c`. -/
theorem measurableCost_of_measurablePlays [DecidableEq H] [Countable H]
    {m : Told H R} {f : Member m} {lookahead : ℕ+} {c : Weights} {Msg : Type}
    {σ : Solution H R Msg} (hplays : StreamingWorld.measurablePlays m f lookahead Msg σ) :
    StreamingWorld.measurableCost m f lookahead c Msg σ := by
  obtain ⟨S, G, hS, hG, hEq⟩ := hplays
  refine ⟨costFromPlaysM m f c S G, measurable_costFromPlaysM m f c hS hG, ?_⟩
  intro Ω' _ P D world hD hB
  have hpeq : ∀ᵐ ω ∂P, ∀ r k x,
      σ.plays (world ω) lookahead r k = some x ↔ D ω ∈ S r k ∧ G r k (D ω) = x :=
    ae_all_iff.mpr fun r => ae_all_iff.mpr fun k => hEq Ω' P D world hD hB r k
  filter_upwards [hD.ae_regular, hpeq] with ω hr hp
  exact cost_eq_costFromPlaysM (hB ω) hr c hp

end Unisono.Spec.StreamingWorld
