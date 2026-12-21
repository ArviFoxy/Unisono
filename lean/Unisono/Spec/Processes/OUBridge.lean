-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Spec.Processes.OUKernel
public import Unisono.Spec.Processes.StationaryGaussian
public import Unisono.Spec.Models.UnifiedWorldKernelBridge
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-!
# The two conditional draws used for off-grid Gaussian sampling

Decompose a coordinate of the stationary process into the prediction
from the known values and an independent standard Gaussian. For a mesh
step the known path is the past. For a bisection it includes the entire
path outside the open cell. These are real-arithmetic laws for one draw.
-/
@[expose] public noncomputable section

namespace Unisono.Spec.Processes.OU
open MeasureTheory ProbabilityTheory
open scoped NNReal Classical

abbrev Path := ℝ≥0 → ℝ

def value (τ t : ℝ) (ω : Path) := stationaryPath 1 τ ω t

/-- The sampler can recover the coordinate at t with one fresh normal
independent of the values at all previously sampled times in S. -/
def ConditionalDraw (τ t : ℝ) (S : Set ℝ) (input : Path → ℝ) (c : Coefficients ℝ) : Prop :=
  ∃ z : Path → ℝ, HasLaw z (gaussianReal 0 1) (stationaryLaw 1 τ) ∧
    IndepFun z (fun ω (u : S) => value τ u ω) (stationaryLaw 1 τ) ∧
    ∀ ω, c.draw (input ω) (z ω) = value τ t ω

variable {τ : ℝ} (hτ : 0 < τ)
local notation "X" => value τ
local notation "P" => stationaryLaw 1 τ

include hτ

private theorem gaussian : IsGaussianProcess X P := isGaussianProcess_stationaryPath 1 hτ

private theorem l2 (s : ℝ) : MemLp (X s) 2 P :=
  ((gaussian hτ).hasGaussianLaw_eval s).memLp_two

private theorem cov_eq (s t : ℝ) : cov[X s, X t; P] = Real.exp (-|s-t| / τ) := by
  simpa only [one_pow, one_mul] using! covariance_stationaryPath 1 hτ s t

private theorem mean (s : ℝ) : ∫ ω, X s ω ∂P = 0 := integral_stationaryPath 1 hτ s

/-- The prediction may use either one endpoint or the sum of two.
A linear combination with the queried value is jointly Gaussian with
all of the previously observed coordinates. -/
private theorem joint (t l r w k : ℝ) (S : Set ℝ) :
    IsGaussianProcess (Sum.elim
      (fun _ : Unit => X t - w • (X l + k • X r))
      (fun u : S => X u)) P := by
  apply (gaussian hτ).of_isGaussianProcess
  rintro (u | u)
  · refine ⟨{t,l,r}, {
        toFun := fun x => x ⟨t, by simp⟩ - w * (x ⟨l, by simp⟩ + k * x ⟨r, by simp⟩)
        map_add' := by intro x y; simp; ring
        map_smul' := by intro a x; simp; ring }, fun _ => rfl⟩
  · exact ⟨{u.val}, { toFun := fun x => x ⟨u.val, by simp⟩
                      map_add' := by simp
                      map_smul' := by simp }, fun _ => rfl⟩

private theorem residual_mean (t l r w k : ℝ) :
    ∫ ω, (X t - w • (X l + k • X r)) ω ∂P = 0 := by
  have hl := l2 hτ
  rw [integral_sub' (hl t |>.integrable (by simp))
    (((hl l).add ((hl r).const_smul k)).const_smul w |>.integrable (by simp))]
  simp only [Pi.smul_apply, integral_smul, integral_add' ((hl l).integrable (by simp))
    (((hl r).const_smul k).integrable (by simp)), mean hτ, smul_zero, add_zero, sub_zero]

omit hτ in
private theorem normalize {t : ℝ} {S : Set ℝ} {input : Path → ℝ} {c : Coefficients ℝ}
    (hn : 0 < c.noise) (d : Path → ℝ) (heq : d = X t - c.weight • input)
    (hg : HasGaussianLaw d P) (hm : ∫ ω, d ω ∂P = 0) (hv : cov[d,d; P] = c.noise ^ 2)
    (hi : IndepFun d (fun ω (u : S) => X u ω) P) :
    ConditionalDraw τ t S input c := by
  let z := c.noise⁻¹ • d
  have hz : HasGaussianLaw z P := hg.smul _
  have hzv : Var[z; P] = 1 := by
    rw [← covariance_self hz.aemeasurable]
    unfold z
    rw [covariance_smul_left, covariance_smul_right, hv]
    field_simp
  refine ⟨z, ⟨hz.aemeasurable, ?_⟩, ?_, ?_⟩
  · rw [hz.map_eq_gaussianReal, hzv]
    have hzm : ∫ ω, z ω ∂P = 0 := by
      simp only [z, Pi.smul_apply, integral_smul, hm, smul_zero]
    rw [hzm, Real.toNNReal_one]
  · exact hi.comp (measurable_const.mul measurable_id) measurable_id
  · intro ω
    change c.weight * input ω + c.noise * (c.noise⁻¹ * d ω) = _
    rw [mul_inv_cancel_left₀ hn.ne', heq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      add_sub_cancel]

/-- Two scalar covariance identities suffice. Orthogonality on S gives
independence, and covariance with the new sample gives residual variance
because all the regressors belong to S. -/
private theorem conditional_of_cov (t l r k : ℝ) (c : Coefficients ℝ)
    (S : Set ℝ) (hl : l ∈ S) (hr : r ∈ S) (hn : 0 < c.noise)
    (hcov : ∀ u ∈ S, cov[X t, X u; P] =
      c.weight * (cov[X l, X u; P] + k * cov[X r, X u; P]))
    (hvar : cov[X t, X t; P] - c.weight * (cov[X l, X t; P] + k * cov[X r, X t; P]) =
      c.noise^2) : ConditionalDraw τ t S (X l + k • X r) c := by
  let d := X t - c.weight • (X l + k • X r)
  have hj := joint hτ t l r c.weight k S
  have hd : HasGaussianLaw d P := hj.hasGaussianLaw_eval (.inl ())
  have h := l2 hτ
  have ha := (h l).add ((h r).const_smul k)
  have cross (u : ℝ) : cov[d, X u; P] = cov[X t, X u; P] -
      c.weight * (cov[X l, X u; P] + k * cov[X r, X u; P]) := by
    unfold d
    rw [covariance_sub_left (h t) (ha.const_smul _) (h u), covariance_smul_left,
      covariance_add_left (h l) ((h r).const_smul _) (h u), covariance_smul_left]
  have zero (u : ℝ) (hu : u ∈ S) : cov[d, X u; P] = 0 :=
    (cross u).trans (sub_eq_zero.mpr (hcov u hu))
  refine normalize hn d rfl hd (residual_mean hτ _ _ _ _ _) ?_ ?_
  · change cov[d, X t - c.weight • (X l + k • X r); P] = _
    rw [covariance_sub_right hd.memLp_two (h t) (ha.const_smul _), covariance_smul_right,
      covariance_add_right hd.memLp_two (h l) ((h r).const_smul _), covariance_smul_right,
      zero l hl, zero r hr, mul_zero, add_zero, mul_zero, sub_zero, cross t, hvar]
  · have hi := hj.indepFun_of_covariance_eq_zero (fun _ => hd.aemeasurable)
      (fun u => (h u).aemeasurable) (fun _ u => zero u u.property)
    exact hi.comp (measurable_pi_apply ()) measurable_id

private theorem cov_forward (s h u : ℝ) (hh : 0 ≤ h) (hu : u ≤ s) :
    cov[X (s+h), X u; P] = Real.exp (-(h/τ)) * cov[X s, X u; P] := by
  rw [cov_eq hτ, cov_eq hτ, abs_of_nonneg (sub_nonneg.mpr (hu.trans (le_add_of_nonneg_right hh))),
    abs_of_nonneg (sub_nonneg.mpr hu), ← Real.exp_add]
  congr 1
  ring

private theorem cov_back (s h u : ℝ) (hh : 0 ≤ h) (hu : s ≤ u) :
    cov[X (s-h), X u; P] = Real.exp (-(h/τ)) * cov[X s, X u; P] := by
  rw [cov_eq hτ, cov_eq hτ, abs_of_nonpos (sub_nonpos.mpr ((sub_le_self _ hh).trans hu)),
    abs_of_nonpos (sub_nonpos.mpr hu), ← Real.exp_add]
  congr 1
  ring

omit hτ in
private theorem tanh_eq (x : ℝ) :
    Real.tanh x = (1 - Real.exp (-x)^2) / (1 + Real.exp (-x)^2) := by
  rw [Real.tanh_eq, Real.exp_neg]
  field_simp

omit hτ in
private theorem positive (x : ℝ) (hx : 0 < x) : 0 < 1 - Real.exp (-x)^2 := by
  have h : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)
  exact sub_pos.mpr (pow_lt_one₀ (Real.exp_pos _).le h (by decide))

omit hτ in
private theorem step_noise (x : ℝ) (hx : 0 < x) :
    0 < (transition x).noise ∧ (transition x).noise^2 = 1 - Real.exp (-x)^2 := by
  change 0 < Real.sqrt ((1 + Real.exp (-x)*Real.exp (-x)) * Real.tanh x) ∧
    (Real.sqrt ((1 + Real.exp (-x)*Real.exp (-x)) * Real.tanh x))^2 = _
  rw [← sq, tanh_eq, mul_div_cancel₀ _ (by positivity)]
  exact ⟨Real.sqrt_pos.mpr (positive x hx), Real.sq_sqrt (positive x hx).le⟩

/-- The mesh transition uses the exact stationary innovation law for
any positive step and correlation time, independently of the past. -/
theorem transition_law (s h : ℝ) (hh : 0 < h) :
    ConditionalDraw τ (s+h) (Set.Iic s) (X s) (transition (h/τ)) := by
  obtain ⟨hn, he⟩ := step_noise _ (div_pos hh hτ)
  have hw : (transition (h/τ)).weight = Real.exp (-(h/τ)) := rfl
  have hs : s ∈ Set.Iic s := le_rfl
  have hcov (u : ℝ) (hu : u ∈ Set.Iic s) : cov[X (s+h), X u; P] =
      (transition (h/τ)).weight * (cov[X s, X u; P] + 0 * cov[X s, X u; P]) := by
    simpa only [hw, zero_mul, add_zero] using cov_forward hτ s h u hh.le hu
  have hvar : cov[X (s+h), X (s+h); P] - (transition (h/τ)).weight *
      (cov[X s, X (s+h); P] + 0 * cov[X s, X (s+h); P]) = (transition (h/τ)).noise^2 := by
    rw [he, hw, zero_mul, add_zero, covariance_comm (X s), cov_forward hτ s h s hh.le le_rfl,
      cov_eq hτ, cov_eq hτ]
    simp only [sub_self, abs_zero, neg_zero, zero_div, Real.exp_zero, mul_one, sq]
  simpa only [zero_smul, add_zero] using
    conditional_of_cov hτ (s+h) s s 0 _ _ hs hs hn hcov hvar

omit hτ in
private theorem bridge_noise (x : ℝ) (hx : 0 < x) :
    0 < (midpoint x).noise ∧ (midpoint x).noise^2 =
      1 - (midpoint x).weight * (Real.exp (-x) + Real.exp (-x)) := by
  let a := Real.exp (-x)
  change 0 < Real.sqrt (Real.tanh x) ∧ Real.sqrt (Real.tanh x)^2 = 1 - a / (1+a*a) * (a+a)
  have ht : 0 < Real.tanh x := by rw [tanh_eq]; exact div_pos (positive x hx) (by positivity)
  refine ⟨Real.sqrt_pos.mpr ht, ?_⟩
  rw [Real.sq_sqrt ht.le, tanh_eq]
  change (1-a^2)/(1+a^2) = _
  rw [← sq]
  field_simp
  ring

omit hτ in
private theorem project (x v : ℝ) :
    Real.exp (-x) * v = (midpoint x).weight * (v + Real.exp (-x) * (Real.exp (-x) * v)) := by
  let a := Real.exp (-x)
  change a*v = a / (1+a*a) * (v + a*(a*v))
  rw [← sq]
  field_simp

private theorem bridge_cov (m h u : ℝ) (hh : 0 < h)
    (hu : u ∈ Set.Iic (m-h) ∪ Set.Ici (m+h)) :
    cov[X m, X u; P] = (midpoint (h/τ)).weight *
      (cov[X (m-h), X u; P] + 1 * cov[X (m+h), X u; P]) := by
  rw [one_mul]
  rcases hu with hu | hu
  · have hv := cov_forward hτ (m-h) h u hh.le hu
    rw [sub_add_cancel] at hv
    rw [cov_forward hτ m h u hh.le (le_trans hu (sub_le_self _ hh.le)), hv]
    exact project _ _
  · have hv := cov_back hτ (m+h) h u hh.le hu
    rw [add_sub_cancel_right] at hv
    rw [cov_back hτ m h u hh.le ((le_add_of_nonneg_right hh.le).trans hu), hv, add_comm (_ * _) (cov[X (m+h), X u; P])]
    exact project _ _

/-- Given samples on both sides of a cell, the next midpoint uses
one standard normal independent of the entire exterior path. This
includes the two endpoints, their ancestors and all other cells. -/
theorem midpoint_law (m h : ℝ) (hh : 0 < h) :
    ConditionalDraw τ m (Set.Iic (m-h) ∪ Set.Ici (m+h)) (X (m-h) + X (m+h))
      (midpoint (h/τ)) := by
  obtain ⟨hn, he⟩ := bridge_noise _ (div_pos hh hτ)
  have hvar : cov[X m, X m; P] - (midpoint (h/τ)).weight *
      (cov[X (m-h), X m; P] + 1 * cov[X (m+h), X m; P]) = (midpoint (h/τ)).noise^2 := by
    rw [he, cov_back hτ m h m hh.le le_rfl, cov_forward hτ m h m hh.le le_rfl, cov_eq hτ]
    simp only [sub_self, abs_zero, neg_zero, zero_div, Real.exp_zero, mul_one, one_mul]
  simpa only [one_smul] using
    conditional_of_cov hτ m (m-h) (m+h) 1 _ (Set.Iic (m-h) ∪ Set.Ici (m+h))
      (.inl le_rfl) (.inr le_rfl) hn (fun u => bridge_cov hτ m h u hh) hvar

end Unisono.Spec.Processes.OU
