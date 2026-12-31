-- SPDX-License-Identifier: AGPL-3.0-only
module

public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Work above a linear boundary

After fixing the regime and intensity paths, disjoint intervals of the
queue input have independent increments. Scan backward from the report.
At the first crossing pay one and stop. On paths still below the boundary
carry the squared centered work divided by the squared boundary. This
charges each interval's variance once even for inhomogeneous intensities.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified.QueueMaximal

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private def hit (M : ℕ → Ω → ℝ) (b : ℕ → ℝ) (k : ℕ) : Set Ω :=
  {ω | ∃ j ≤ k, b j < M j ω}

private def live (M : ℕ → Ω → ℝ) (b : ℕ → ℝ) (k : ℕ) : Ω → ℝ :=
  (hit M b k)ᶜ.indicator (M k)

private theorem hit_nullMeasurable {M : ℕ → Ω → ℝ} (hm : ∀ k, MemLp (M k) 2 μ)
    (b : ℕ → ℝ) (k : ℕ) : NullMeasurableSet (hit M b k) μ := by
  rw [show hit M b k = ⋃ j, ⋃ _ : j ≤ k, {ω | b j < M j ω} by ext; simp [hit]]
  exact NullMeasurableSet.iUnion fun j => NullMeasurableSet.iUnion fun _ =>
    nullMeasurableSet_lt aemeasurable_const (hm j).aemeasurable

omit [MeasurableSpace Ω] in
private theorem charge_step {M : ℕ → Ω → ℝ} {b : ℕ → ℝ} {k : ℕ} (hb : 0 < b (k + 1))
    {d : Ω → ℝ} (hstep : ∀ ω, M (k + 1) ω = M k ω + d ω) (ω : Ω) :
    (hit M b (k + 1)).indicator (fun _ => (1 : ℝ)) ω
        + live M b (k + 1) ω ^ 2 / b (k + 1) ^ 2 ≤
      (hit M b k).indicator (fun _ => (1 : ℝ)) ω
        + (live M b k ω + d ω) ^ 2 / b (k + 1) ^ 2 := by
  unfold live
  by_cases h : ω ∈ hit M b k
  · obtain ⟨j, hj, hj'⟩ := h
    have h' : ω ∈ hit M b (k+1) := ⟨j, Nat.le_succ_of_le hj, hj'⟩
    have hh : ω ∈ hit M b k := ⟨j, hj, hj'⟩
    rw [Set.indicator_of_mem h', Set.indicator_of_mem hh,
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h'), zero_pow (by decide : 2 ≠ 0),
      zero_div]
    exact add_le_add le_rfl (by positivity)
  rw [Set.indicator_of_notMem h, Set.indicator_of_mem (Set.mem_compl h), ← hstep]
  by_cases h' : ω ∈ hit M b (k+1)
  · rw [Set.indicator_of_mem h', Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h'),
      zero_pow (by decide : 2 ≠ 0), zero_div, add_zero, zero_add, one_le_div (by positivity)]
    obtain ⟨j, hj, hj'⟩ := h'
    have he : j = k + 1 := by
      by_contra hn
      exact h ⟨j, Nat.le_of_lt_succ (lt_of_le_of_ne hj hn), hj'⟩
    subst j
    exact pow_le_pow_left₀ hb.le hj'.le 2
  rw [Set.indicator_of_notMem h', Set.indicator_of_mem (Set.mem_compl h')]

private theorem square_add {a d : Ω → ℝ} (ha : MemLp a 2 μ) (hd : MemLp d 2 μ)
    (hi : IndepFun a d μ) (hz : ∫ ω, d ω ∂μ = 0) :
    (∫ ω, (a ω + d ω) ^ 2 ∂μ) = (∫ ω, a ω ^ 2 ∂μ) + ∫ ω, d ω ^ 2 ∂μ := by
  have hprod := hi.integral_mul_eq_mul_integral ha.aestronglyMeasurable hd.aestronglyMeasurable
  have hid : ∀ ω, (a ω + d ω) ^ 2 = a ω ^ 2 + d ω ^ 2 + 2 * (a * d) ω :=
    fun ω => by rw [Pi.mul_apply]; ring
  simp_rw [hid]
  rw [integral_add (f := fun ω => a ω ^ 2 + d ω ^ 2) (ha.integrable_sq.add hd.integrable_sq) ((ha.integrable_mul hd).const_mul _),
    integral_add ha.integrable_sq hd.integrable_sq, integral_const_mul, hprod, hz, mul_zero,
    mul_zero, add_zero]

variable [IsProbabilityMeasure μ]

private theorem maximal {M D : ℕ → Ω → ℝ} {b : ℕ → ℝ} (hb : ∀ k, 0 < b k)
    (hb' : Monotone b) (hm : ∀ k, MemLp (M k) 2 μ) (hd : ∀ k, MemLp (D k) 2 μ)
    (h0 : ∀ ω, M 0 ω = 0) (hstep : ∀ k ω, M (k+1) ω = M k ω + D k ω)
    (hi : ∀ k, IndepFun (live M b k) (D k) μ) (hz : ∀ k, ∫ ω, D k ω ∂μ = 0) (N : ℕ) :
    μ (hit M b N) ≤ ∑ k ∈ Finset.range N,
      ENNReal.ofReal ((∫ ω, D k ω ^ 2 ∂μ) / (b k * b (k+1))) := by
  have hhit := hit_nullMeasurable hm b
  have hA : ∀ k, MemLp (live M b k) 2 μ := fun k => (hm k).indicator (hhit k).compl
  let I (k : ℕ) := (hit M b k).indicator (fun _ => (1 : ℝ))
  have hI : ∀ k, Integrable (I k) μ := fun k => (integrable_const _).indicator₀ (hhit k)
  have hmain : ∀ n, (∫ ω, I n ω ∂μ) + (∫ ω, live M b n ω ^ 2 ∂μ) / b n ^ 2 ≤
      ∑ k ∈ Finset.range n, (∫ ω, D k ω ^ 2 ∂μ) / (b k * b (k+1)) := by
    intro n
    induction n with
    | zero =>
      have hem : hit M b 0 = ∅ := by ext; simp [hit, h0, (hb 0).not_gt]
      simp [I, live, hem, h0]
    | succ k ih =>
      have hmono := integral_mono
        ((hI (k+1)).add ((hA (k+1)).integrable_sq.div_const (b (k+1) ^ 2)))
        ((hI k).add (((hA k).add (hd k)).integrable_sq.div_const (b (k+1) ^ 2)))
        (charge_step (hb (k+1)) (hstep k))
      simp only [Pi.add_apply, integral_add (hI (k+1))
          ((hA (k+1)).integrable_sq.div_const _),
        integral_add (hI k) (show Integrable
          (fun ω => (live M b k ω + D k ω) ^ 2 / b (k+1) ^ 2) μ from
          ((hA k).add (hd k)).integrable_sq.div_const _),
        integral_div, square_add (hA k) (hd k) (hi k) (hz k), add_div, ← add_assoc] at hmono
      rw [Finset.sum_range_succ]
      refine hmono.trans (add_le_add (le_trans (add_le_add le_rfl ?_) ih) ?_)
      · exact div_le_div_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)
          (pow_pos (hb k) 2) (pow_le_pow_left₀ (hb k).le (hb' (Nat.le_succ k)) 2)
      · exact div_le_div_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)
          (mul_pos (hb k) (hb (k+1))) (by
            rw [sq]; exact mul_le_mul_of_nonneg_right (hb' (Nat.le_succ k)) (hb _).le)
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => div_nonneg
    (integral_nonneg fun _ => sq_nonneg _) (mul_pos (hb k) (hb _)).le, ← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (hmain N))
  dsimp only [I]
  rw [integral_indicator₀ (hhit N), setIntegral_const, smul_eq_mul, mul_one]
  exact le_add_of_nonneg_right (div_nonneg (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _))


omit [IsProbabilityMeasure μ] in
/-- Read the independent forward increments in reverse order. The live
value only uses indices 1 through k. Index 0 is the next increment. -/
private theorem live_indep {X : ℝ → Ω → ℝ} (hi : HasIndepIncrements X μ)
    (hm : ∀ s t, s ≤ t → MemLp (fun ω => X t ω - X s ω) 2 μ)
    {u : ℕ → ℝ} (hu : Antitone u) (b c : ℕ → ℝ) (k : ℕ) (δ : ℝ) :
    IndepFun (live (fun j ω => X (u 0) ω - X (u j) ω - c j) b k)
      (fun ω => X (u k) ω - X (u (k+1)) ω - δ) μ := by
  let f (i : ℕ) := u (k + 1 - i)
  have hf : Monotone f := fun _ _ hij => hu (Nat.sub_le_sub_left hij _)
  let g (i : ℕ) (ω : Ω) := X (f (i+1)) ω - X (f i) ω
  let S := Finset.Ico 1 (k+1)
  let T : Finset ℕ := {0}
  have hST : Disjoint S T := by simp [S, T]
  have hg : iIndepFun g μ := hi.nat hf
  have hpair := hg.indepFun_finset₀ S T hST fun i =>
    (hm _ _ (hf (Nat.le_succ i))).aemeasurable
  let proj (i : ℕ) (z : S → ℝ) := if h : i ∈ S then z ⟨i,h⟩ else 0
  have hp : ∀ i, Measurable (proj i) := by
    intro i
    unfold proj
    split <;> first | exact measurable_pi_apply _ | exact measurable_const
  let past (j : ℕ) (z : S → ℝ) :=
    (∑ i ∈ Finset.Ico (k + 1 - j) (k + 1), proj i z) - c j
  have hmeas : ∀ j, Measurable (past j) :=
    fun _ => (Finset.measurable_sum _ fun i _ => hp i).sub_const _
  have hl : Measurable (live past b k) := by
    apply (hmeas k).indicator
    apply MeasurableSet.compl
    rw [show hit past b k = ⋃ j, ⋃ _ : j ≤ k, {z | b j < past j z} by ext; simp [hit]]
    exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
      measurableSet_lt measurable_const (hmeas j)
  have hs : ∀ j ≤ k, ∀ ω, past j (fun i => g i.val ω) = X (u 0) ω - X (u j) ω - c j := by
    intro j hj ω
    have hproj : ∀ i ∈ Finset.Ico (k+1-j) (k+1), proj i (fun r => g r.val ω) = g i ω := by
      intro i hi
      have hmem : i ∈ S := Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hi).1; omega,
        (Finset.mem_Ico.mp hi).2⟩
      exact dite_eq_left hmem
    unfold past
    rw [Finset.sum_congr rfl hproj, Finset.sum_Ico_eq_sub _ (Nat.sub_le ..),
      Finset.sum_range_sub (fun i => X (f i) ω), Finset.sum_range_sub (fun i => X (f i) ω),
      sub_sub_sub_cancel_right]
    simp [f, Nat.sub_sub_self (Nat.le_succ_of_le hj)]
  have he : live past b k ∘ (fun ω (i : S) => g i.val ω) =
      live (fun j ω => X (u 0) ω - X (u j) ω - c j) b k := by
    funext ω
    have hhit : (fun i : S => g i.val ω) ∈ hit past b k ↔
        ω ∈ hit (fun j ω => X (u 0) ω - X (u j) ω - c j) b k :=
      exists_congr fun j => and_congr_right fun hj => by rw [hs j hj]
    dsimp only [Function.comp_apply, live]
    by_cases h : (fun i : S => g i.val ω) ∈ hit past b k
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h),
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (hhit.mp h))]
    rw [Set.indicator_of_mem (Set.mem_compl h),
      Set.indicator_of_mem (Set.mem_compl (mt hhit.mpr h)), hs k le_rfl]
  have h := hpair.comp hl ((measurable_pi_apply (⟨0, by simp [T]⟩ : T)).sub_const δ)
  rw [he] at h
  simpa only [Function.comp_def, g, f, Nat.add_sub_cancel, Nat.sub_zero] using h


/-- At resolution n the grid extends n+1 time units into the past. -/
def step (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
def time (t : ℝ) (n k : ℕ) : ℝ := t - k * step n
def line (ρ x : ℝ) (n k : ℕ) : ℝ := x + (1 - ρ) * (k * step n)
def den (ρ x : ℝ) (n k : ℕ) : ℝ := line ρ x n k * line ρ x n (k + 1)

theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

theorem time_sub (t : ℝ) (n k : ℕ) : time t n k - time t n (k + 1) = step n := by
  unfold time
  push_cast
  ring

theorem time_anti (t : ℝ) (n : ℕ) : Antitone (time t n) :=
  fun _ _ h => sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (step_pos n).le) _

variable {ρ x : ℝ}

private theorem line_pos (hρ : ρ < 1) (hx : 0 < x) (n k : ℕ) : 0 < line ρ x n k :=
  add_pos_of_pos_of_nonneg hx (mul_nonneg (sub_pos.mpr hρ).le
    (mul_nonneg (Nat.cast_nonneg k) (step_pos n).le))

theorem den_pos (hρ : ρ < 1) (hx : 0 < x) (n k : ℕ) : 0 < den ρ x n k :=
  mul_pos (line_pos hρ hx n k) (line_pos hρ hx n _)

/-- Use the product of consecutive boundaries to telescope exactly. -/
theorem sum_le (hρ : ρ < 1) (hx : 0 < x) (n N : ℕ) :
    ∑ k ∈ Finset.range N, step n / den ρ x n k ≤ 1 / ((1 - ρ) * x) := by
  let a (k : ℕ) := 1 / ((1 - ρ) * line ρ x n k)
  have h := sub_pos.mpr hρ
  have he : ∀ k, step n / den ρ x n k = a k - a (k+1) := by
    intro k
    have h₀ := line_pos hρ hx n k
    have h₁ := line_pos hρ hx n (k+1)
    unfold a den
    field_simp
    unfold line
    push_cast
    ring
  simp_rw [he]
  rw [Finset.sum_range_sub']
  have hn : 0 ≤ a N := (one_div_pos.mpr (mul_pos h (line_pos hρ hx n N))).le
  exact (sub_le_self _ hn).trans_eq (by simp [a, line])

private def event (X : ℝ → Ω → ℝ) (t x : ℝ) (n : ℕ) : Set Ω :=
  {ω | ∃ k ≤ (n+1)^2, x + k * step n < X t ω - X (time t n k) ω}

private theorem grid {X : ℝ → Ω → ℝ} (hi : HasIndepIncrements X μ)
    (hm : ∀ s t, s ≤ t → MemLp (fun ω => X t ω - X s ω) 2 μ)
    (hmean : ∀ s t, s ≤ t → (∫ ω, X t ω - X s ω ∂μ) ≤ ρ * (t - s))
    (hρ : ρ < 1) (hx : 0 < x) (t : ℝ) (n : ℕ) :
    μ (event X t x n) ≤ ∑ k ∈ Finset.range ((n+1)^2),
      ENNReal.ofReal (Var[fun ω => X (time t n k) ω - X (time t n (k+1)) ω; μ] / den ρ x n k) := by
  let u := time t n
  have hu : Antitone u := time_anti t n
  have hu0 : u 0 = t := by simp [u, time]
  let Y (k : ℕ) (ω : Ω) := X (u 0) ω - X (u k) ω
  let Z (k : ℕ) (ω : Ω) := X (u k) ω - X (u (k+1)) ω
  let M (k : ℕ) (ω : Ω) := Y k ω - ∫ a, Y k a ∂μ
  let D (k : ℕ) (ω : Ω) := Z k ω - ∫ a, Z k a ∂μ
  have hy : ∀ k, MemLp (Y k) 2 μ := fun k => hm _ _ (hu (Nat.zero_le k))
  have hz : ∀ k, MemLp (Z k) 2 μ := fun k => hm _ _ (hu (Nat.le_succ k))
  have h0 : ∀ ω, M 0 ω = 0 := by simp [M, Y]
  have hstep : ∀ k ω, M (k+1) ω = M k ω + D k ω := by
    intro k ω
    have he : Y (k+1) = fun a => Y k a + Z k a := by ext; unfold Y Z; ring
    unfold M D
    rw [he, integral_add ((hy k).integrable one_le_two) ((hz k).integrable one_le_two)]
    ring
  have hd : ∀ k, ∫ ω, D k ω ∂μ = 0 := by
    intro k
    unfold D
    rw [integral_sub ((hz k).integrable one_le_two) (integrable_const _)]
    simp
  have hb : Monotone (line ρ x n) := fun _ _ h => add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (step_pos n).le)
      (sub_pos.mpr hρ).le)
  have hsub : event X t x n ⊆ hit M (line ρ x n) ((n+1)^2) := by
    rintro ω ⟨k, hk, hgt⟩
    refine ⟨k, hk, ?_⟩
    have he := hmean _ _ (hu (Nat.zero_le k))
    unfold M Y
    rw [hu0] at he ⊢
    rw [show t - u k = k * step n by unfold u time; ring] at he
    change x + k * step n < X t ω - X (u k) ω at hgt
    unfold line
    linarith only [he, hgt]
  refine (measure_mono hsub).trans ?_
  have hv : ∀ k, Var[Z k; μ] = ∫ ω, D k ω ^ 2 ∂μ :=
    fun k => variance_eq_integral (hz k).aemeasurable
  change _ ≤ ∑ k ∈ Finset.range ((n+1)^2), ENNReal.ofReal (Var[Z k; μ] / den ρ x n k)
  simp_rw [hv]
  exact maximal (line_pos hρ hx n) hb (M := M) (D := D)
    (fun k => (hy k).sub (memLp_const _)) (fun k => (hz k).sub (memLp_const _))
    h0 hstep (fun k => live_indep hi hm hu _ (fun j => ∫ a, Y j a ∂μ) k _) hd _


omit [MeasurableSpace Ω] in
private theorem eventually_event {X : ℝ → Ω → ℝ} {ω : Ω} (hX : Monotone fun t => X t ω)
    {s t : ℝ} (hst : s ≤ t) (hgt : x < X t ω - X s ω - (t - s)) :
    ∀ᶠ n in atTop, ω ∈ event X t x n := by
  have hlim : Tendsto step atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hlim.eventually (gt_mem_nhds (sub_pos.mpr hgt)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (t-s))] with n hn hn'
  let k := ⌈(t-s) * (n+1 : ℝ)⌉₊
  have hp : 0 < (n+1 : ℝ) := by positivity
  have hlen : (t-s) * (n+1 : ℝ) * step n = t-s := by unfold step; field_simp
  have hlow : t-s ≤ k * step n := hlen.symm.le.trans
    (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (step_pos n).le)
  have hhigh := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one
    (mul_nonneg (sub_nonneg.mpr hst) hp.le)) (step_pos n)
  rw [add_mul, hlen, one_mul] at hhigh
  refine ⟨k, Nat.ceil_le.mpr ?_, ?_⟩
  · push_cast
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hn'.trans (le_add_of_nonneg_right zero_le_one)) hp.le
  have hle : time t n k ≤ s := by unfold time; linarith only [hlow]
  change step n < X t ω - X s ω - (t-s) - x at hn
  change k * step n < _ at hhigh
  linarith only [hn, hhigh, show X (time t n k) ω ≤ X s ω from hX hle]

/-- Any strict crossing is eventually detected because rounding the
lookback up only increases work and adds at most one mesh to the service.
The weight stays inside the limit for integration over the other marks. -/
theorem crossing_le {X : ℝ → Ω → ℝ} (hi : HasIndepIncrements X μ)
    (hm : ∀ s t, s ≤ t → MemLp (fun ω => X t ω - X s ω) 2 μ)
    (hmean : ∀ s t, s ≤ t → (∫ ω, X t ω - X s ω ∂μ) ≤ ρ * (t - s))
    (hmono : ∀ ω, Monotone fun t => X t ω) (hρ : ρ < 1) (hx : 0 < x)
    (t : ℝ) (w : ℝ≥0∞) :
    w * μ {ω | ∃ s ≤ t, x < X t ω - X s ω - (t - s)} ≤
      liminf (fun n => w * ∑ k ∈ Finset.range ((n+1)^2), ENNReal.ofReal
        (Var[fun ω => X (time t n k) ω - X (time t n (k+1)) ω; μ] / den ρ x n k)) atTop := by
  let E (m : ℕ) := {ω | ∀ n ≥ m, ω ∈ event X t x n}
  have he : Monotone E := fun _ _ hij _ h n hn => h n (hij.trans hn)
  have hsub : {ω | ∃ s ≤ t, x < X t ω - X s ω - (t - s)} ⊆ ⋃ m, E m := by
    rintro ω ⟨s, hst, hs⟩
    exact Set.mem_iUnion.mpr (eventually_atTop.1 (eventually_event (hmono ω) hst hs))
  refine (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans ?_
  rw [he.measure_iUnion, ENNReal.mul_iSup]
  refine iSup_le fun m => le_liminf_of_le (h := ?_)
  filter_upwards [eventually_ge_atTop m] with n hn
  exact mul_le_mul_of_nonneg_left ((measure_mono (show E m ⊆ event X t x n from
    fun _ h => h n hn)).trans (grid hi hm hmean hρ hx t n)) zero_le

/-- Integrate the conditional variance rate over each disjoint interval. -/
def budget (ρ x t : ℝ) (V : ℝ → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range ((n+1)^2),
    (∫⁻ r in Set.Ioc (time t n (k+1)) (time t n k), V r) *
      ENNReal.ofReal (den ρ x n k)⁻¹

omit [IsProbabilityMeasure μ] in
/-- A bound on the mean variance rate suffices. The rate may be
correlated over time. Fatou passes the grid estimate to the full past. -/
theorem integral_budget_le [SFinite μ] {V : Ω → ℝ → ℝ≥0∞} (hv : Measurable (Function.uncurry V))
    {v : ℝ} (hv0 : 0 ≤ v) (hcap : ∀ r, ∫⁻ z, V z r ∂μ ≤ ENNReal.ofReal v)
    (hρ : ρ < 1) (hx : 0 < x) (t : ℝ) :
    ∫⁻ z, liminf (budget ρ x t (V z)) atTop ∂μ ≤ ENNReal.ofReal (v / ((1 - ρ) * x)) := by
  let term (n k : ℕ) (z : Ω) :=
    (∫⁻ r in Set.Ioc (time t n (k+1)) (time t n k), V z r) *
      ENNReal.ofReal (den ρ x n k)⁻¹
  have hm : ∀ n k, Measurable (term n k) :=
    fun n k => (Measurable.lintegral_prod_right' (ν := volume.restrict
      (Set.Ioc (time t n (k+1)) (time t n k))) hv).mul_const _
  have hbound (n k : ℕ) :
      ∫⁻ z, term n k z ∂μ ≤ ENNReal.ofReal (v * (step n / den ρ x n k)) := by
    unfold term
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap hv.aemeasurable]
    refine (mul_le_mul_of_nonneg_right (lintegral_mono fun r => hcap r) zero_le).trans_eq ?_
    rw [setLIntegral_const, Real.volume_Ioc, time_sub, ← ENNReal.ofReal_mul hv0,
      ← ENNReal.ofReal_mul (mul_nonneg hv0 (step_pos n).le), div_eq_mul_inv, mul_assoc]
  refine (lintegral_liminf_le (f := fun n z => budget ρ x t (V z) n)
    (fun n => Finset.measurable_sum _ fun k _ => hm n k)).trans ?_
  refine liminf_le_of_frequently_le (Frequently.of_forall fun n => ?_)
  change ∫⁻ z, ∑ k ∈ Finset.range ((n+1)^2), term n k z ∂μ ≤ _
  rw [lintegral_finsetSum' _ fun k _ => (hm n k).aemeasurable]
  refine (Finset.sum_le_sum fun k _ => hbound n k).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg hv0
    (div_nonneg (step_pos n).le (den_pos hρ hx n k).le), ← Finset.mul_sum]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (sum_le hρ hx n _) hv0).trans_eq
    (by rw [← mul_div_assoc, mul_one]))

end Unisono.Solutions.Adaptive.Unified.QueueMaximal
