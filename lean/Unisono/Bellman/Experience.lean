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

private theorem mean_abs (Y : Ω → ℝ) (h : MemLp Y 2 μ) :
    (∫ p, |Y p - ∫ x, Y x ∂μ| ∂μ) ≤ Real.sqrt (variance Y μ) := by
  let z := fun p => |Y p - ∫ x, Y x ∂μ|
  have hz : MemLp z 2 μ := (h.sub (memLp_const _)).abs
  have hb := variance_nonneg z μ
  rw [variance_eq_sub hz] at hb
  rw [variance_eq_integral h.aemeasurable]
  apply Real.le_sqrt_of_sq_le
  simpa only [Pi.pow_apply,z,sq_abs] using (sub_nonneg.mp hb)

/-- Cost of learning the best sign in one cell. No lower bound on the
probability of visiting that cell or separation from a tie is needed. -/
theorem cell_bound (h : MemLp X 2 μ) (hN : 0 < N) :
    max 0 (∫ p, X p ∂μ) - earned μ X N ∈
      Set.Icc (0 : ℝ) (Real.sqrt (variance X μ / N)) := by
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
  have hz : Integrable (fun w => |T w - ∫ u, T u ∂ν|) ν :=
    ((hT.sub (memLp_const _)).abs).integrable (by norm_num)
  have hu : (N : ℝ) * (∫ w, f w ∂ν) ≤ Real.sqrt (variance T ν) := by
    rw [← integral_const_mul]
    refine (integral_mono (hf.const_mul _) hz ?_).trans (mean_abs ν T hT)
    intro w
    change (N : ℝ) * (max 0 m - selected (T w) m) ≤ |T w - ∫ u, T u ∂ν|
    rw [show (∫ u, T u ∂ν) = N * m from total_mean μ X N h]
    have eq : selected (T w) m = selected (T w / N) m := by
      change (if decide (0 < T w) then m else 0) = (if decide (0 < T w / N) then m else 0)
      simp only [decide_eq_true_eq, div_pos_iff_of_pos_right hpos]
    rw [eq]
    refine (mul_le_mul_of_nonneg_left (sign_regret (T w / N) m).2 hpos.le).trans ?_
    rw [← abs_of_pos hpos, ← abs_mul]
    simp only [abs_of_pos hpos, mul_sub, mul_div_cancel₀ _ hpos.ne']
    exact le_rfl
  rw [show variance T ν = N * variance X μ from total_variance μ X N h] at hu
  rw [Real.sqrt_mul hpos.le] at hu
  rw [Real.sqrt_div (variance_nonneg _ _)]
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hpos)).mpr
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hpos)
  rw [mul_left_comm, ← sq, Real.sq_sqrt hpos.le, mul_comm]
  exact hu

variable (D : Cell → Ω → ℝ)

/-- Best expected savings of any fixed table of signs. All visits to a
cell in one world contribute to the same random variable. -/
def value := ∑ k, max 0 (∫ p, D k p ∂μ)

def trained := ∑ k, earned μ (D k) N

def sampling := ∑ k, Real.sqrt (variance (D k) μ / N)

theorem table_bound (hD : ∀ k, MemLp (D k) 2 μ) (hN : 0 < N) :
    value μ D - trained μ N D ∈ Set.Icc (0 : ℝ) (sampling μ N D) := by
  unfold value trained sampling
  rw [← sum_sub_distrib]
  exact ⟨sum_nonneg fun i _ => (cell_bound μ _ _ (hD i) hN).1,
    sum_le_sum fun i _ => (cell_bound μ _ _ (hD i) hN).2⟩

/-- Bounding the total absolute price on a path controls the sum of the
variances. The rate has no factor for the length of the playback. -/
theorem sampling_bound (hD : ∀ k, MemLp (D k) 2 μ)
    {M : ℝ} (hm : ∀ p, ∑ k, |D k p| ≤ M) :
    sampling μ N D ≤ Real.sqrt (Fintype.card Cell * (M ^ 2 / N)) := by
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
