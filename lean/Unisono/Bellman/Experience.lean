-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.ExperienceKernel
public import Unisono.Spec.Models.UnifiedWorldKernelBridge
public import Mathlib.Probability.Moments.Variance

/-!
# The value of learning a signed timer decision

The sampling unit is an entire world. A world may contain an arbitrary
number of dependent decisions. The price of an incorrect sign depends
on the variance of their total signed contribution to the cell.
-/
@[expose] public noncomputable section

namespace Unisono.Solutions.Tight.Bellman.Experience
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Classical

theorem add_read (t : Table ℝ) (k j : Cell) (x : ℝ) :
    (t.add x j).read k = t.read k + if j = k then x else 0 := by
  rcases j with ⟨_|_,_|_⟩ <;> rcases k with ⟨_|_,_|_⟩ <;>
    simp [Table.read,Table.add] <;> rfl

/-- The same streaming update as the executable. -/
theorem fit_read (data : List (Cell × ℝ)) (k : Cell) :
    (fit data).read k = (data.map fun a => if a.1 = k then a.2 else 0).sum := by
  have aux (t : Table ℝ) : (data.foldl (fun z a => z.add a.2 a.1) t).read k =
      t.read k + (data.map fun a => if a.1 = k then a.2 else 0).sum := by
    induction data generalizing t with
    | nil => simp
    | cons a l ih => rw [List.foldl_cons, ih, add_read, List.map_cons, List.sum_cons, add_assoc]
  rw [fit, aux, show (empty : Table ℝ).read k = 0 by rcases k with ⟨_|_,_|_⟩ <;> rfl, zero_add]

/-- Value on a new world, conditional on the table fitted on the old ones. -/
def selected (score mean : ℝ) : ℝ := if take score then mean else 0

theorem sign_regret (x m : ℝ) :
    max 0 m - selected x m ∈ Set.Icc (0 : ℝ) |x-m| := by
  change max 0 m - (if decide (0 < x) then m else 0) ∈ Set.Icc (0 : ℝ) |x-m|
  simp only [decide_eq_true_eq]
  split
  · next hx =>
    refine ⟨sub_nonneg.mpr (le_max_right ..), sub_le_iff_le_add.mpr (max_le ?_ (le_add_of_nonneg_left (abs_nonneg _)))⟩
    linarith only [le_abs_self (x-m), hx]
  · next hx =>
    rw [sub_zero]
    refine ⟨le_max_left .., max_le (abs_nonneg _) ?_⟩
    linarith only [neg_le_abs (x-m), hx]

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (X : Ω → ℝ) (N : ℕ)

def draws : Measure (Fin N → Ω) := Measure.pi fun _ => μ

instance : IsProbabilityMeasure (draws μ N) := by unfold draws; infer_instance

def total (w : Fin N → Ω) := ∑ i, X (w i)

def earned : ℝ := ∫ w, selected (total X N w) (∫ p, X p ∂μ) ∂draws μ N

private theorem total_mem (h : MemLp X 2 μ) : MemLp (total X N) 2 (draws μ N) := by
  exact memLp_finsetSum univ fun i _ =>
    h.comp_measurePreserving (measurePreserving_eval (fun _ : Fin N => μ) i)

private theorem total_mean (h : MemLp X 2 μ) :
    (∫ w, total X N w ∂draws μ N) = N * ∫ p, X p ∂μ := by
  have hi (i : Fin N) := measurePreserving_eval (fun _ : Fin N => μ) i
  have he (i : Fin N) : (∫ w, X (w i) ∂draws μ N) = ∫ p, X p ∂μ := by
    exact (integral_map (hi i).aemeasurable
      (show AEStronglyMeasurable X _ from (hi i).map_eq.symm ▸ h.aestronglyMeasurable)).symm.trans
        (by rw [(hi i).map_eq])
  unfold total
  rw [integral_finsetSum univ (μ := draws μ N) (f := fun i w => X (w i))
    (fun i _ => (h.comp_measurePreserving (hi i)).integrable (by norm_num))]
  simp only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem total_variance (h : MemLp X 2 μ) :
    variance (total X N) (draws μ N) = N * variance X μ := by
  have ht := variance_sum_pi (μ := fun _ : Fin N => μ) (X := fun _ => X) (fun _ => h)
  rw [show total X N = ∑ i, fun w : Fin N → Ω => X (w i) by
    funext w; exact (Finset.sum_apply w univ (fun i w => X (w i))).symm, draws, ht]
  simp

theorem signPrice_eq (m v : ℝ) (hv : 0 ≤ v) :
    signPrice m v N = |m| * (v / (v + N * m ^ 2)) := by
  change (if decide (0 < v + N * (m*m)) then |m| * (v / (v + N * (m*m))) else 0) = _
  simp only [← sq,decide_eq_true_eq]
  split
  · rfl
  · next h =>
    have hz := le_antisymm (not_lt.mp h) (add_nonneg hv (mul_nonneg (Nat.cast_nonneg N) (sq_nonneg m)))
    rw [hz, div_zero, mul_zero]

/-- The square on the right is large enough to pay the entire margin
whenever the fitted sign is wrong. -/
private theorem regret_square (m t r : ℝ) (hr : 0 ≤ r) :
    r^2 * (max 0 m - selected t m) ≤ |m| * (m*t-r)^2 := by
  have hn := mul_nonneg (abs_nonneg m) (sq_nonneg (m*t-r))
  have he (h : m*t ≤ 0) : r^2 * |m| ≤ |m| * (m*t-r)^2 := by
    rw [mul_comm, ← neg_sq (m*t-r)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr (by linarith only [h]) 2) (abs_nonneg _)
  change r^2 * (max 0 m - (if decide (0 < t) then m else 0)) ≤ _
  simp only [decide_eq_true_eq]
  by_cases hm : 0 ≤ m
  · rw [max_eq_right hm]
    split
    · rwa [sub_self,mul_zero]
    · next ht =>
      rw [sub_zero]; nth_rw 1 [← abs_of_nonneg hm]
      exact he (mul_nonpos_of_nonneg_of_nonpos hm (not_lt.mp ht))
  · have h := (not_le.mp hm).le
    rw [max_eq_left h]
    split
    · next ht =>
      rw [zero_sub,← abs_of_nonpos h]
      exact he (mul_nonpos_of_nonpos_of_nonneg h ht.le)
    · rwa [sub_zero,mul_zero]

private theorem shifted_square (Y : Ω → ℝ) (h : MemLp Y 2 μ) (m r : ℝ) :
    (∫ p, (m*Y p-r)^2 ∂μ) = m^2 * variance Y μ + (m*(∫ p, Y p ∂μ)-r)^2 := by
  have hm := h.const_mul m
  have hg : MemLp (fun p => m*Y p-r) 2 μ := hm.sub (memLp_const r)
  have he := variance_eq_sub hg
  rw [variance_sub_const hm.aestronglyMeasurable,variance_const_mul] at he
  simp only [Pi.pow_apply] at he
  rw [integral_sub (hm.integrable (by norm_num)) (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul] at he
  exact (eq_sub_iff_add_eq.mp he).symm

/-- Cost of learning the best sign in one cell. No lower bound on the
probability of visiting that cell or separation from a tie is needed. -/
theorem cell_bound (h : MemLp X 2 μ) (hN : 0 < N) :
    max 0 (∫ p, X p ∂μ) - earned μ X N ∈
      Set.Icc (0 : ℝ) (signPrice (∫ p, X p ∂μ) (variance X μ) N) := by
  let m := ∫ p, X p ∂μ
  let T := total X N
  let ν := draws μ N
  have hT : MemLp T 2 ν := total_mem μ X N h
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : Integrable (fun w => selected (T w) m) ν := by
    have ha : NullMeasurableSet {w | 0 < T w} ν :=
      nullMeasurableSet_lt aemeasurable_const hT.aemeasurable
    rw [show (fun w => selected (T w) m) = {w | 0 < T w}.indicator (fun _ => m) by
      funext w
      change (if decide (0 < T w) then m else 0) = if w ∈ {u | 0 < T u} then m else 0
      simp only [decide_eq_true_eq, Set.mem_ofPred_eq]]
    exact (integrable_const m (μ := ν)).indicator₀ ha
  let f := fun w => max 0 m - selected (T w) m
  have hf : Integrable f ν := (integrable_const _).sub hs
  have he : max 0 m - earned μ X N = ∫ w, f w ∂ν := by
    unfold f
    rw [integral_sub (integrable_const _) hs, integral_const, probReal_univ, one_smul]
    rfl
  change max 0 m - earned μ X N ∈ _
  rw [he]
  refine ⟨integral_nonneg (fun w => (sign_regret (T w) m).1), ?_⟩
  let v := variance X μ
  let r := v + N * m^2
  have hv : 0 ≤ v := variance_nonneg _ _
  rw [signPrice_eq N m v hv]
  by_cases hm : m = 0
  · simp [f,hm,selected]
  have hr : 0 < r := add_pos_of_nonneg_of_pos hv (mul_pos hpos (sq_pos_of_ne_zero hm))
  have hi : Integrable (fun w => (m*T w-r)^2) ν :=
    ((hT.const_mul m).sub (memLp_const r)).integrable_sq
  have hsquare : (∫ w, (m*T w-r)^2 ∂ν) = v*r := by
    rw [shifted_square ν T hT m r, show variance T ν = N * v from total_variance μ X N h,
      show (∫ w, T w ∂ν) = N * m from total_mean μ X N h]
    unfold r
    ring
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
  rw [← integral_const_mul]
  refine (integral_mono (hf.const_mul _) (hi.const_mul |m|)
    (fun w => regret_square m (T w) r hr.le)).trans ?_
  rw [integral_const_mul,hsquare]
  change |m| * (v*r) ≤ r^2 * (|m| * (v/r))
  exact le_of_eq (by field_simp)

/-- Even without knowing the margin, the one-sided price is at most
half the standard deviation of the sample mean. -/
theorem signPrice_uniform (m v : ℝ) (hv : 0 ≤ v) (hN : 0 < N) :
    signPrice m v N ≤ Real.sqrt (v / N) / 2 := by
  rw [signPrice_eq N m v hv]
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  let z := Real.sqrt (v / N)
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have he : v = N * z^2 := by
    rw [show z^2 = v / N from Real.sq_sqrt (div_nonneg hv hp.le), mul_div_cancel₀ _ hp.ne']
  rcases hv.eq_or_lt with h | h
  · rw [← h,zero_div,mul_zero]
    exact div_nonneg (Real.sqrt_nonneg _) (by norm_num)
  have hd := add_pos_of_pos_of_nonneg h (mul_nonneg hp.le (sq_nonneg m))
  rw [← mul_div_assoc,div_le_div_iff₀ hd (by norm_num : (0 : ℝ) < 2)]
  change |m| * v * 2 ≤ z * (v + N * m^2)
  rw [he]
  have hsq := mul_nonneg (mul_nonneg hp.le hz) (sq_nonneg (|m| - z))
  rw [sub_sq,sq_abs] at hsq
  linarith only [hsq]

variable (D : Cell → Ω → ℝ)

/-- Best expected savings of any fixed table of signs. All visits to a
cell in one world contribute to the same random variable. -/
def value := ∑ k, max 0 (∫ p, D k p ∂μ)

def trained := ∑ k, earned μ (D k) N

def sampling := ∑ k, signPrice (∫ p, D k p ∂μ) (variance (D k) μ) N

theorem table_bound (hD : ∀ k, MemLp (D k) 2 μ) (hN : 0 < N) :
    value μ D - trained μ N D ∈ Set.Icc (0 : ℝ) (sampling μ N D) := by
  unfold value trained sampling
  rw [← sum_sub_distrib]
  exact ⟨sum_nonneg fun i _ => (cell_bound μ _ _ (hD i) hN).1,
    sum_le_sum fun i _ => (cell_bound μ _ _ (hD i) hN).2⟩

/-- Bounding the total absolute price on a path controls the sum of the
variances. The rate has no factor for the length of the playback. -/
theorem sampling_bound (hD : ∀ k, MemLp (D k) 2 μ) (hN : 0 < N)
    {M : ℝ} (hm : ∀ p, ∑ k, |D k p| ≤ M) :
    sampling μ N D ≤ Real.sqrt (Fintype.card Cell * (M ^ 2 / N)) / 2 := by
  refine (sum_le_sum fun k _ => signPrice_uniform N _ _ (variance_nonneg (D k) μ) hN).trans ?_
  rw [← sum_div]
  apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
  have hvar : ∑ k, variance (D k) μ ≤ M ^ 2 := by
    refine (sum_le_sum fun k _ => variance_le_expectation_sq (hD k).aestronglyMeasurable).trans ?_
    simp only [Pi.pow_apply]
    rw [← integral_finsetSum univ (fun k _ => (hD k).integrable_sq)]
    have hI := integrable_finsetSum univ (fun k _ => (hD k).integrable_sq)
    refine (integral_mono hI (integrable_const (M^2)) ?_).trans ?_
    · intro p
      have hu := sum_sq_le_sq_sum_of_nonneg (s := univ) (f := fun k => |D k p|)
        (fun k _ => abs_nonneg _)
      simp only [sq_abs] at hu
      exact hu.trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) (hm p) 2)
    rw [integral_const, probReal_univ, one_smul]
  apply Real.le_sqrt_of_sq_le
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : Cell => (1 : ℝ))
    (fun k => Real.sqrt (variance (D k) μ / N))
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one,
    Real.sq_sqrt (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _))] at cs
  refine cs.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [← sum_div]
  exact div_le_div_of_nonneg_right hvar (Nat.cast_nonneg _)

end Unisono.Solutions.Tight.Bellman.Experience
