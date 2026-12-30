-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.ProbeAttempts
import Unisono.Solutions.Adaptive.UnifiedTightSyncDelay
import Unisono.Solutions.Adaptive.UnifiedIntensity
import Unisono.Solutions.Adaptive.UnifiedQueueModulation

/-!
# Ordinary drops at the sender's admission probes

The packet uniform is already bounded on the remaining attempts. A
drop then requires a high logit in some link regime seen by the time
of release. Charge all such regimes in one window per frame, retaining
the base RTT cutoff. Average in true time to allow capture, transmission
and release times to depend on the environment.
-/

@[expose] public noncomputable section
namespace Unisono.Solutions.Tight.Bellman.ProbeGrid
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.Streaming
open Unisono.Spec.Processes (pausedPath_monotone pairOf)
open Unisono.Spec.UnifiedWorld.PathSample (baseRtt linkRegime)
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.Unified
open Unisono.Solutions.Adaptive.Unified.QueueModulation (Reads)

set_option linter.concreteInstances false
variable {H : Type} {R : ℕ} [DecidableEq H] [pop : WorldPrior ℝ]
local notation "U" => UnifiedSpace H R
local notation "Θ" => HyperSpace H R
local notation "E" => Real.exp maxClockLogRate
local notation "D" => Real.exp (-maxClockLogRate)

section Regimes
variable (i j : H) (gate z : ℝ)

/-- A necessary condition for an ordinary drop on a short route
with uniform at least exp(-z). The modulation is bounded by one. -/
def highDrop (a b : Time) (θ : Θ) : Prop :=
  baseRtt (extractHyper θ) i j ≤ gate ∧ ∃ m : ℤ,
    linkRegime (extractHyper θ) i j a ≤ m ∧ m ≤ linkRegime (extractHyper θ) i j b ∧
    0 ≤ pop.drop.intercept + 1 + z + pop.drop.slope * PathSample.xiPairNet (extractHyper θ) i j +
      pop.drop.sd * θ (.linkRegimeParam i j .drop m)

omit [DecidableEq H] in
private theorem regime_mono (θ : Θ) {a b : Time} (h : a ≤ b) :
    linkRegime (extractHyper θ) i j a ≤ linkRegime (extractHyper θ) i j b :=
  Int.floor_mono (pausedPath_monotone _ (mul_le_mul_of_nonneg_left h
    (PathSample.logNorm_pos _ _ _).le))

private theorem highDrop_mono {a b a' b' : Time} (θ : Θ) (ha : a' ≤ a) (hb : b ≤ b')
    (h : highDrop i j gate z a b θ) : highDrop i j gate z a' b' θ := by
  obtain ⟨hg,m,hl,hu,hm⟩ := h
  exact ⟨hg,m,(regime_mono i j θ ha).trans hl,hu.trans (regime_mono i j θ hb),hm⟩

private theorem highDrop_meas {Ω : Type} [MeasurableSpace Ω] {θ : Ω → HyperSpace H R}
    {a b : Ω → Time} (hθ : Measurable θ) (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet {x | highDrop i j gate z (a x) (b x) (θ x)} := by
  have hsw := (measurable_pi_apply (.swLinkCells i j : HyperCoord H R)).comp hθ
  have hrate : Measurable fun t : Θ => PathSample.linkSwRate (extractHyper t) i j := by
    unfold PathSample.linkSwRate PathSample.logNorm extractHyper extractHyperCoord
    dsimp only
    fun_prop
  have hreg (t : Ω → Time) (ht : Measurable t) :
      Measurable fun x => linkRegime (extractHyper (θ x)) i j (t x) :=
    Int.measurable_floor.comp
      (measurable_pausedPath_uncurry.comp (hsw.prodMk ((hrate.comp hθ).mul ht)))
  have hxi : Measurable fun t : Θ => PathSample.xiPairNet (extractHyper t) i j := by
    unfold PathSample.xiPairNet PathSample.xiNet extractHyper extractHyperCoord
    dsimp only
    fun_prop
  simp only [highDrop,Set.ofPred_and,Set.ofPred_exists]
  refine (measurableSet_le ((measurable_baseRtt_hyper i j).comp hθ) measurable_const).inter
    (.iUnion fun m => (measurableSet_le (hreg a ha) measurable_const).inter
      ((measurableSet_le measurable_const (hreg b hb)).inter (measurableSet_le measurable_const ?_)))
  exact (((hxi.comp hθ).const_mul _).const_add _).add
    (((measurable_pi_apply (.linkRegimeParam i j .drop m : HyperCoord H R)).comp hθ).const_mul _)

private def legRisk (width β : ℝ) : ℝ :=
  Real.exp (β*(pop.drop.intercept + 1 + z)) * Real.exp ((β*pop.drop.sd)^2/2) *
    fpLinkSwFactor1 width * (2*fpTruncXiNetExp (β*pop.drop.slope) gate)

variable [support : TimingSupport pop]
omit support in
private theorem legRisk_nonneg {width : ℝ} (hw : 0 ≤ width) (β : ℝ) :
    0 ≤ legRisk gate z width β := by
  unfold legRisk
  exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    (fpLinkSwFactor1_nonneg hw)) (mul_nonneg (by norm_num) (fpTruncXiNetExp_nonneg _ _))

/-- The regime sum includes both endpoints, including the regime
already active when the window starts. -/
private theorem highDrop_bound (hij : i ≠ j) {a b β : ℝ} (hab : a ≤ b) (hβ : 0 ≤ β) :
    (∫⁻ θ : Θ, if highDrop i j gate z a b θ then 1 else 0 ∂hyperMeasure) ≤
      ENNReal.ofReal (legRisk gate z (b-a) β) := by
  refine le_trans (lintegral_mono ?_)
    (unified_linkRegimeLogNormSum_trunc_moments_le (R := R) hij
      (Real.exp_pos (β*(pop.drop.intercept + 1 + z))) (β*pop.drop.slope) (β*pop.drop.sd)
        .drop hab gate).1
  intro θ
  dsimp only
  split
  · next h =>
    obtain ⟨hg,m,hl,hu,hm⟩ := h
    rw [Set.indicator_of_mem (show θ ∈ {t : Θ | baseRtt (extractHyper t) i j ≤ gate} from hg),
      ← ENNReal.ofReal_one]
    let lo := linkRegime (extractHyper θ) i j a
    let k := (m-lo).toNat
    have hmem : k ∈ range ((linkRegime (extractHyper θ) i j b - lo).toNat + 1) := by
      rw [mem_range]
      dsimp only [k,lo]
      omega
    have heq : lo + (k : ℤ) = m := by dsimp only [k,lo]; omega
    refine ENNReal.ofReal_le_ofReal (le_trans ?_ (single_le_sum
      (f := fun n : ℕ => PathSample.logNorm _ _ (θ (.linkRegimeParam i j .drop (lo+n))))
      (fun _ _ => (PathSample.logNorm_pos _ _ _).le) hmem))
    rw [heq,PathSample.logNorm,Real.log_exp,Real.one_le_exp_iff]
    linarith only [mul_nonneg hβ hm]
  exact zero_le

end Regimes

section Projection
private theorem dropVariance_eq (γ : ℝ) :
    dropVariance γ =
      ((γ*pop.rtt.slope - pop.drop.slope)*pop.sharedNetwork)^2 +
      (γ*pop.rtt.slope*pop.routeRtt)^2 + (γ*pop.rtt.logSd)^2 +
      (((γ*pop.rtt.slope - pop.drop.slope)*pop.privateNetwork)^2 + (-pop.drop.sd)^2) := by
  let r := γ * pop.rtt.slope
  let a := r - pop.drop.slope
  change (a*a*(pop.sharedNetwork*pop.sharedNetwork + pop.privateNetwork*pop.privateNetwork) +
    pop.drop.sd*pop.drop.sd) + (r*pop.routeRtt*(r*pop.routeRtt) +
    γ*pop.rtt.logSd*(γ*pop.rtt.logSd)) = _
  dsimp only [a,r]
  ring

private theorem dropDirection_eq (x y : ℝ) :
    dropDirection x y =
      let k := pop.drop.slope * pop.rtt.slope * networkVariance
      let u := -(x*rttLogVariance + y*k)
      let v := -(y*dropVariance 0 + x*k)
      if 0 < u then max 0 (v/u) else 0 := by
  dsimp only [dropDirection]
  simp only [show ∀ a b : ℝ, AlgScalar.lt a b = true ↔ a < b from
    fun _ _ => ⟨of_decide_eq_true,decide_eq_true⟩]
  rfl

private theorem direction_nonneg (x y : ℝ) : 0 ≤ dropDirection x y := by
  rw [dropDirection_eq]
  dsimp only
  split
  · exact le_max_left ..
  exact le_rfl

variable [support : TimingSupport pop]

private theorem variance_pos (γ : ℝ) : 0 < dropVariance γ := by
  rw [dropVariance_eq]
  have h := support.positive pop.drop.sd (by simp [WorldPrior.positiveInputs])
  rw [neg_sq]
  positivity

/-- Covariance of the unmodulated logit and log RTT for a specified
endpoint. Only its network score occurs in both expressions. -/
def dropCovariance : ℝ := pop.drop.slope * pop.rtt.slope * networkVariance

omit support in
private theorem variance_quad (t : ℝ) :
    dropVariance t = dropVariance 0 - 2*dropCovariance*t + rttLogVariance*t^2 := by
  rw [dropVariance_eq,dropVariance_eq,rttLogVariance_eq]
  unfold dropCovariance
  rw [show (networkVariance : ℝ) = pop.sharedNetwork^2 + pop.privateNetwork^2 by
    simp only [sq]; rfl]
  ring

private theorem det_pos :
    0 < dropVariance 0 * rttLogVariance - dropCovariance^2 := by
  have hv := rttLogVariance_pos
  have h := mul_pos (variance_pos (dropCovariance/rttLogVariance)) hv
  rw [variance_quad] at h
  convert h using 1
  field_simp
  ring

omit pop support in
private theorem ratio_le {p q a b : ℝ} (hp : p ≤ 0) (ha : 0 < a) (hb : 0 < b)
    (h : q < 0 → q^2 * a ≤ p^2 * b) : p/Real.sqrt a ≤ q/Real.sqrt b := by
  have ha' := Real.sqrt_pos.mpr ha
  have hb' := Real.sqrt_pos.mpr hb
  rw [div_le_div_iff₀ ha' hb']
  have h₁ := mul_nonpos_of_nonpos_of_nonneg hp hb'.le
  rcases le_or_gt 0 q with hq | hq
  · exact h₁.trans (mul_nonneg hq ha'.le)
  have hs : (q * Real.sqrt a)^2 ≤ (p * Real.sqrt b)^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt ha.le,Real.sq_sqrt hb.le]
    exact h hq
  have habs := sq_le_sq.mp hs
  rwa [abs_of_neg (mul_neg_of_neg_of_pos hq ha'),abs_of_nonpos h₁,neg_le_neg_iff] at habs

/-- The nonnegative projection minimizing the standardized Gaussian
cutoff for a rare logit and nonnegative covariance. The probability
bound itself does not require either restriction. -/
theorem dropDirection_cutoff_le {x : ℝ} (hx : x < 0) (hc : 0 ≤ dropCovariance)
    (y : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let g := dropDirection x y
    (x + g*y)/Real.sqrt (dropVariance g) ≤ (x+t*y)/Real.sqrt (dropVariance t) := by
  let d := dropVariance (0 : ℝ)
  let r := (rttLogVariance : ℝ)
  let c := dropCovariance
  let u := -(x*r + y*c)
  let v := -(y*d + x*c)
  let g := dropDirection x y
  have hg : g = if 0 < u then max 0 (v/u) else 0 := dropDirection_eq x y
  have hd : 0 < d := variance_pos _
  have hquad : 0 ≤ x^2*r + 2*x*y*c + y^2*d := by
    by_cases hy : y = 0
    · simpa [hy] using mul_nonneg (sq_nonneg x) rttLogVariance_pos.le
    have h := mul_nonneg (sq_nonneg y) (variance_pos (-x/y)).le
    rw [variance_quad] at h
    convert h using 1
    change _ = y^2 * (d - 2*c*(-x/y) + r*(-x/y)^2)
    field_simp
    ring
  have hchoice : x+g*y ≤ 0 ∧ (v-g*u ≤ 0 ∧ g*(v-g*u) = 0) := by
    rcases le_or_gt v 0 with hv | hv
    · have hg0 : g = 0 := by
        rw [hg]
        split
        · exact max_eq_left (div_nonpos_of_nonpos_of_nonneg hv (by positivity))
        rfl
      rw [hg0,zero_mul,zero_mul,zero_mul,add_zero,sub_zero]
      exact ⟨hx.le,hv,rfl⟩
    have hu : 0 < u := by
      apply pos_of_mul_pos_right _ hd.le
      have he : d*u = (-x)*(d*r-c^2) + c*v := by unfold u v; ring
      rw [he]
      exact add_pos_of_pos_of_nonneg (mul_pos (neg_pos.mpr hx) det_pos) (mul_nonneg hc hv.le)
    have he : g*u = v := by rw [hg,ite_eq_left hu,max_eq_right (div_pos hv hu).le,div_mul_cancel₀ _ hu.ne']
    refine ⟨?_,by rw [he,sub_self,mul_zero]; exact ⟨le_rfl,rfl⟩⟩
    apply nonpos_of_mul_nonpos_right _ hu
    rw [mul_add,← mul_assoc u g,mul_comm u g,he]
    dsimp only [u,v]
    linarith only [hquad]
  refine ratio_le hchoice.1 (variance_pos g) (variance_pos t) fun hq => ?_
  have hres : t*(v-g*u) - g*(v-g*u) ≤ 0 := by
    rw [hchoice.2.2,sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos ht hchoice.2.1
  rw [variance_quad g,variance_quad t]
  have hrem := mul_nonneg_of_nonpos_of_nonpos (show x+t*y ≤ 0 from hq.le) hres
  dsimp only [u,v] at hrem
  change (x+t*y)^2 * (d-2*c*g+r*g^2) ≤ (x+g*y)^2 * (d-2*c*t+r*t^2)
  linarith only [mul_nonneg hquad (sq_nonneg (t-g)),hrem]

variable (i j k : H) (route : {s : Sym2 H // ¬ s.IsDiag}) (γ : ℝ)

/-- The score for a specified endpoint is Gaussian. Selecting the
endpoint with higher load comes later, by a union bound. -/
private def projected (m : ℤ) (θ : Θ) : ℝ :=
  let r := γ*pop.rtt.slope
  let w := r - pop.drop.slope
  (w*pop.sharedNetwork * θ .xiGlobalNet + r*pop.routeRtt * θ (.xiPairRoute route) +
    γ*pop.rtt.logSd * θ (.pairBaseRttG route)) +
  (w*pop.privateNetwork * θ (.xiHostNet k) +
    (-pop.drop.sd) * θ (.linkRegimeParam i j .drop m))

omit [DecidableEq H] in
private theorem projection_law (m : ℤ) :
    HasLaw (fun θ : Θ => projected i j k route γ m θ / Real.sqrt (dropVariance γ))
      (gaussianReal 0 1) hyperMeasure := by
  let r := γ*pop.rtt.slope
  let w := r - pop.drop.slope
  let s := Real.sqrt (dropVariance γ)
  let A := w*pop.sharedNetwork
  let B := r*pop.routeRtt
  let C := γ*pop.rtt.logSd
  let F := w*pop.privateNetwork
  let G := -pop.drop.sd
  have h₁ := sharedRoute_law (R := R) route A B C
  have h₂ := hasLaw_gaussian_const_mul (hasLaw_hyperCoord_fp (R := R) (.xiHostNet k)) F
  have h₃ := hasLaw_gaussian_const_mul
    (hasLaw_hyperCoord_fp (R := R) (.linkRegimeParam i j .drop m)) G
  have he := hasLaw_gaussian_add_indep h₂ h₃
    (((iIndepFun_hyperCoords_fp (H := H) (R := R)).indepFun
      (show HyperCoord.xiHostNet k ≠ .linkRegimeParam i j .drop m by simp)).comp
      (measurable_const_mul F) (measurable_const_mul G))
  have hglobal : Reads {.xiGlobalNet,.xiPairRoute route,.pairBaseRttG route}
      (fun θ : Θ => A * θ .xiGlobalNet + B * θ (.xiPairRoute route) +
        C * θ (.pairBaseRttG route)) := by
    refine ⟨by fun_prop,fun θ θ' h => ?_⟩
    rw [h .xiGlobalNet (by simp),h (.xiPairRoute route) (by simp),
      h (.pairBaseRttG route) (by simp)]
  have hlocal : Reads {.xiHostNet k,.linkRegimeParam i j .drop m}
      (fun θ : Θ => F * θ (.xiHostNet k) + G * θ (.linkRegimeParam i j .drop m)) := by
    refine ⟨by fun_prop,fun θ θ' h => ?_⟩
    rw [h (.xiHostNet k) (by simp),h (.linkRegimeParam i j .drop m) (by simp)]
  have h := hasLaw_gaussian_const_mul
    (hasLaw_gaussian_add_indep h₁ he (hglobal.indep hlocal (by simp))) s⁻¹
  have hv : s⁻¹^2 * (A^2+B^2+C^2+(F^2*1+G^2*1)) = 1 := by
    rw [mul_one,mul_one,show A^2+B^2+C^2+(F^2+G^2) = dropVariance γ from
      (dropVariance_eq _).symm,inv_pow,Real.sq_sqrt (variance_pos γ).le,
      inv_mul_cancel₀ (variance_pos γ).ne']
  convert h using 1
  · funext θ
    rw [div_eq_inv_mul]
    rfl
  · congr 1
    exact NNReal.eq hv.symm

private def hit (a b x : ℝ) : Set Θ :=
  {θ | ∃ m, linkWindowRegime i j a θ ≤ m ∧ m ≤ linkWindowRegime i j b θ ∧
    projected i j k route γ m θ ≤ x}

omit [DecidableEq H] in
private theorem hit_le {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    hyperMeasure (hit (R := R) i j k route γ a b x) ≤
      ENNReal.ofReal (fpLinkSwFactor1 (b-a)) *
        ENNReal.ofReal (komatsuCdfHi (x / Real.sqrt (dropVariance γ))) := by
  refine linkWindow_hit_le i j hab (projected i j k route γ) ?_ ?_ x ?_
  · intro m
    unfold projected
    fun_prop
  · intro m θ θ' h
    dsimp only [projected]
    rw [h .xiGlobalNet (by simp) (by simp),h (.xiPairRoute route) (by simp) (by simp),
      h (.pairBaseRttG route) (by simp) (by simp),h (.xiHostNet k) (by simp) (by simp),
      h (.linkRegimeParam i j .drop m) (by simp) (by simp)]
  intro m
  have h := (projection_law (R := R) i j k route γ m).measure_eq
    (p := fun t => t ≤ x/Real.sqrt (dropVariance γ)) measurableSet_Iic
  refine le_trans (measure_mono ?_) (h.le.trans (gaussianReal_Iic_le_komatsuCdfHi _))
  exact fun _ hθ => div_le_div_of_nonneg_right hθ (Real.sqrt_nonneg _)

variable (gate z : ℝ)

private theorem project_drop (hij : i ≠ j) (hγ : 0 ≤ γ) (m : ℤ) (θ : Θ)
    (hk : PathSample.xiPairNet (extractHyper θ) i j = PathSample.xiNet (extractHyper θ) k)
    (hg : baseRtt (extractHyper θ) i j ≤ gate)
    (hd : 0 ≤ pop.drop.intercept + 1 + z + pop.drop.slope *
      PathSample.xiPairNet (extractHyper θ) i j + pop.drop.sd * θ (.linkRegimeParam i j .drop m)) :
    projected i j k (pairOf i j hij) γ m θ ≤
      pop.drop.intercept + 1 + z + γ * Real.log (gate/pop.rtt.median) := by
  have hp := support.positive pop.rtt.median (by simp [WorldPrior.positiveInputs])
  have hr := Real.log_le_log (PathSample.baseRtt_pos (extractHyper θ) hij) hg
  have ht := (PathSample.baseRtt_pos (extractHyper θ) hij).trans_le hg
  rw [baseRtt,dite_eq_right hij,PathSample.logNorm,Real.log_exp,hk] at hr
  rw [hk] at hd
  rw [Real.log_div ht.ne' hp.ne']
  dsimp only [projected,PathSample.xiNet,extractHyper,extractHyperCoord,id_eq] at hr hd ⊢
  linarith only [hd,mul_le_mul_of_nonneg_left hr hγ]

private def normalLeg (width : ℝ) :=
  if gate ≤ 0 then 0 else
    let x := pop.drop.intercept + 1 + z
    let y := Real.log (gate/pop.rtt.median)
    let g := dropDirection x y
    let tail := komatsuCdfHi ((x+g*y) / Real.sqrt (dropVariance g))
    fpLinkSwFactor1 width * (tail+tail)

omit support in
private theorem normalLeg_nonneg {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ normalLeg gate z w := by
  unfold normalLeg
  split
  · exact le_rfl
  exact mul_nonneg (fpLinkSwFactor1_nonneg hw)
    (add_nonneg (komatsuCdfHi_nonneg _) (komatsuCdfHi_nonneg _))

private theorem highDrop_normal (hij : i ≠ j) {a b : ℝ} (hab : a ≤ b) :
    (∫⁻ θ : Θ, if highDrop i j gate z a b θ then 1 else 0 ∂hyperMeasure) ≤
      ENNReal.ofReal (normalLeg gate z (b-a)) := by
  have hm : MeasurableSet {θ : Θ | highDrop i j gate z a b θ} :=
    highDrop_meas i j gate z measurable_id measurable_const measurable_const
  have heq : (∫⁻ θ : Θ, if highDrop i j gate z a b θ then 1 else 0 ∂hyperMeasure) =
      hyperMeasure {θ : Θ | highDrop i j gate z a b θ} := by
    rw [← setLIntegral_one,← lintegral_indicator hm]
    rfl
  rw [heq]
  unfold normalLeg
  split
  · next h =>
    have hn : {θ : Θ | highDrop i j gate z a b θ} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      exact fun θ ht => h.not_gt ((PathSample.baseRtt_pos (extractHyper θ) hij).trans_le ht.1)
    rw [hn,measure_empty]
    exact zero_le
  let x := pop.drop.intercept + 1 + z
  let y := Real.log (gate/pop.rtt.median)
  let g := dropDirection x y
  let h (e : H) := hit_le (R := R) i j e (pairOf i j hij) g hab (x+g*y)
  have hn := komatsuCdfHi_nonneg ((x+g*y)/Real.sqrt (dropVariance g))
  dsimp only
  rw [ENNReal.ofReal_mul (fpLinkSwFactor1_nonneg (sub_nonneg.mpr hab)),ENNReal.ofReal_add hn hn,
    mul_add]
  refine (measure_mono ?_).trans ((measure_union_le ..).trans (add_le_add (h i) (h j)))
  rintro θ ⟨hg,m,hl,hu,hd⟩
  have hs (e : H) := project_drop (R := R) i j e g gate z hij (direction_nonneg _ _) m θ
  rcases le_total (PathSample.xiNet (extractHyper θ) i) (PathSample.xiNet (extractHyper θ) j)
      with he|he
  · exact .inr ⟨m,hl,hu,hs j (max_eq_right he) hg hd⟩
  exact .inl ⟨m,hl,hu,hs i (max_eq_left he) hg hd⟩

end Projection

variable [support : TimingSupport pop] (dep : Deployment H R)
section Averaging

private theorem frame_duration_le (p : U) (n : ℕ) :
    (unifiedWorld dep p).source.capture (n+1) - (unifiedWorld dep p).source.capture n ≤
      E / dep.rate := by
  have hu := (unifiedWorld_capture_sub_bounds dep p (Nat.le_succ n)).2
  rwa [Nat.cast_add_one,add_sub_cancel_left,mul_one_div] at hu

/-- Each source frame occupies a disjoint interval. Only the last
one can extend past the end of the observation horizon. -/
private theorem accrued_le_integral (p : U) (T : Time) (f : ℕ → ℝ≥0∞) (g : Time → ℝ≥0∞)
    (hf : ∀ n, ∀ s ∈ Set.Ioc ((unifiedWorld dep p).source.capture n)
      ((unifiedWorld dep p).source.capture (n+1)), f n ≤ g s) :
    (unifiedWorld dep p).accruedFrames f T ≤ ∫⁻ s in Set.Ioc 0 (T+E/dep.rate), g s := by
  let t := (unifiedWorld dep p).source.capture
  let I (n : ℕ) := if t n < T then Set.Ioc (t n) (t (n+1)) else ∅
  have hmem {s n} (h : s ∈ I n) : t n < T ∧ s ∈ Set.Ioc (t n) (t (n+1)) := by
    unfold I at h
    split at h
    · exact ⟨by assumption,h⟩
    exact False.elim h
  have hm (n) : MeasurableSet (I n) := by
    unfold I
    split
    · exact measurableSet_Ioc
    exact MeasurableSet.empty
  have ht : Monotone t := (unifiedWorld dep p).source.capture_strictMono.monotone
  have hd : Pairwise fun n m => Disjoint (I n) (I m) := by
    intro n m h
    refine Set.disjoint_left.mpr fun s hn hm => ?_
    have hn' := (hmem hn).2
    have hm' := (hmem hm).2
    rcases lt_or_gt_of_ne h with hlt|hgt
    · exact (not_lt_of_ge (hn'.2.trans (ht hlt))) hm'.1
    exact (not_lt_of_ge (hm'.2.trans (ht hgt))) hn'.1
  refine le_trans ?_ (lintegral_mono_set (s := ⋃ n, I n) (f := g) ?_)
  · rw [lintegral_iUnion hm hd]
    refine tsum_le_tsum fun n => ?_
    by_cases hn : t n < T
    · change (if t n < T then f n * ENNReal.ofReal (t (n+1) - t n) else 0) ≤ _
      rw [ite_eq_left hn,show I n = Set.Ioc (t n) (t (n+1)) from ite_eq_left hn, ← Real.volume_Ioc, ← setLIntegral_const]
      exact setLIntegral_mono' measurableSet_Ioc (hf n)
    exact le_trans (le_of_eq (ite_eq_right hn)) zero_le
  intro s hs
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hs
  obtain ⟨hc,hl,hu⟩ := hmem hn
  have hp : 0 ≤ t n := (unifiedWorld_capture_zero dep p).symm.le.trans (ht (Nat.zero_le n))
  have hstep : t (n+1) - t n ≤ E / dep.rate := frame_duration_le dep p n
  exact ⟨hp.trans_lt hl,by linarith only [hu,hstep,hc]⟩

/-- Uniform bounds at deterministic times transfer to the actual
random source intervals. The boundary costs at most one sample period
in expectation, so the limit has no clock stretch factor. -/
theorem charge_of_trueTime {f : UnifiedSpace H R → ℕ → ℝ≥0∞} {x : ℝ} (hx : 0 ≤ x)
    (hf : ∀ n, Measurable fun p => f p n)
    (g : UnifiedSpace H R → Time → ℝ≥0∞) (hg : Measurable (Function.uncurry g))
    (hcost : ∀ s, (∫⁻ p, g p s ∂unifiedMeasure) ≤ ENNReal.ofReal x)
    (h : ∀ p n, ∀ s ∈ Set.Ioc ((unifiedWorld dep p).source.capture n)
      ((unifiedWorld dep p).source.capture (n+1)), f p n ≤ g p s) :
    Charge dep f x := by
  refine ⟨hx,hf,le_trans ?_ (longRun_ofReal_linear_add_const_le x (x*(E/dep.rate)))⟩
  refine limsup_le_limsup (Eventually.of_forall fun T => ENNReal.div_le_div_right ?_ _)
  refine le_trans (lintegral_mono (fun p => accrued_le_integral dep p T _ _ (h p))) ?_
  rw [lintegral_lintegral_swap (f := g) hg.aemeasurable]
  refine le_trans (lintegral_mono hcost) ?_
  rw [setLIntegral_const,Real.volume_Ioc,sub_zero,← ENNReal.ofReal_mul hx,mul_add]

end Averaging

section Window
variable (i j : H) (gate z l u : ℝ)

def legCharge (p : U) (n : ℕ) : ℝ≥0∞ :=
  let t := (unifiedWorld dep p).source.capture n
  if highDrop i j gate z (t-l) (t+u) p.1 then 1 else 0

private theorem legCharge_rate (hij : i ≠ j) (hw : 0 ≤ l + E/dep.rate + u)
    {β : ℝ} (hβ : 0 ≤ β) :
    Charge dep (legCharge dep i j gate z l u)
      (min (legRisk gate z (l + E/dep.rate + u) β) (normalLeg gate z (l + E/dep.rate + u))) := by
  let g (θ : Θ) (s : Time) : ℝ≥0∞ :=
    if highDrop i j gate z (s-E/dep.rate-l) (s+u) θ then 1 else 0
  refine charge_of_trueTime dep (le_min (legRisk_nonneg _ _ hw _)
    (normalLeg_nonneg _ _ hw)) ?_ (fun p => g p.1) ?_ ?_ ?_
  · intro n
    have hc := (unifiedWorld_measurableWorld dep).capture n
    exact Measurable.ite (highDrop_meas i j gate z measurable_fst
      (hc.sub_const l) (hc.add_const u)) measurable_const measurable_const
  · exact Measurable.ite (highDrop_meas i j gate z (measurable_fst.comp measurable_fst)
      ((measurable_snd.sub_const _).sub_const _) (measurable_snd.add_const _))
        measurable_const measurable_const
  · intro s
    have hm : Measurable fun θ => g θ s :=
      Measurable.ite (highDrop_meas i j gate z measurable_id measurable_const measurable_const)
        measurable_const measurable_const
    rw [lintegral_unified_fst hm,
      show l + E/dep.rate + u = s+u - (s-E/dep.rate-l) by ring]
    have hab : s-E/dep.rate-l ≤ s+u := by linarith only [hw]
    rw [ENNReal.ofReal_min]
    exact le_min (highDrop_bound i j gate z hij hab hβ) (highDrop_normal i j gate z hij hab)
  intro p n s hs
  dsimp only [legCharge,g]
  split
  · next h =>
    rw [ite_eq_left (highDrop_mono i j gate z p.1
      (by linarith only [hs.2,frame_duration_le dep p n]) (add_le_add_left hs.1.le u) h)]
  exact zero_le

omit support in
private theorem dropWindowRisk_eq (w β : ℝ) :
    dropWindowRisk Real.pi gate w z β =
      min 1 (legRisk gate z w β + legRisk gate z w β) := by
  dsimp only [dropWindowRisk]
  rw [regimeCountMoments_real,admittedNetExpUpper_real]
  unfold legRisk fpLinkSwFactor1
  rw [sq,show (sAdd s1 s1 : ℝ) = 2 by change (1:ℝ) + 1 = 2; norm_num]
  rfl

omit support in
private theorem dropNormalRisk_eq (w : ℝ) :
    dropNormalRisk Real.pi gate w z =
      min 1 (normalLeg gate z w + normalLeg gate z w) := by
  dsimp only [dropNormalRisk,normalLeg]
  simp only [show (AlgScalar.le gate s0 = true) ↔ gate ≤ 0 from
    ⟨of_decide_eq_true,decide_eq_true⟩]
  split
  · change (0 : ℝ) = min 1 (0 + 0)
    norm_num
  rw [regimeCountMoments_real,normalCdfUpper_real]
  rfl

omit pop support in
private theorem combine_legs (m n : ℝ) :
    sMin (min 1 (m+m)) (min 1 (n+n)) = min 1 (min m n + min m n) := by
  change min _ _ = _
  rcases le_total m n with h | h
  · rw [min_eq_left h,min_eq_left (min_le_min le_rfl (add_le_add h h))]
  rw [min_eq_right h,min_eq_right (min_le_min le_rfl (add_le_add h h))]

omit pop support in
private theorem tail_mono_negative {a b : ℝ} (h : a ≤ b) (hb : b < 0) :
    komatsuCdfHi a ≤ komatsuCdfHi b := by
  have ha := h.trans_lt hb
  have hp := neg_pos.mpr hb
  have hq := neg_pos.mpr ha
  simp only [komatsuCdfHi,ite_eq_right ha.not_ge,ite_eq_right hb.not_ge,
    komatsuTail,ite_eq_left hp.le,ite_eq_left hq.le]
  have hs := pow_le_pow_left₀ hp.le (neg_le_neg h) 2
  have ht := Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hs zero_le_two))
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg _))
    (by positivity) (add_le_add (neg_le_neg h) (Real.sqrt_le_sqrt (add_le_add_left hs _)))

omit pop support in
private theorem half_le_cdf {x : ℝ} (hx : 0 ≤ x) : 1/2 ≤ komatsuCdfHi x := by
  have hr : Real.sqrt (2 / Real.pi) ≤ 1 :=
    (Real.sqrt_le_sqrt ((div_le_one Real.pi_pos).mpr Real.two_le_pi)).trans_eq Real.sqrt_one
  have hnum : Real.sqrt (2 / Real.pi) * Real.exp (-(x^2/2)) ≤ 1 :=
    (mul_le_mul hr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
      (Real.exp_pos _).le zero_le_one).trans_eq (one_mul _)
  have hroot : (2:ℝ) ≤ Real.sqrt (x^2 + 4) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith only [sq_nonneg x]
  rw [komatsuCdfHi,ite_eq_left hx]
  apply le_sub_comm.mp
  rw [div_le_iff₀ (by positivity)]
  linarith only [hx,hroot,hnum]

/-- Under the cutoff and covariance conditions, even after the
numerical Gaussian envelope and the probability cap, no nonnegative
projection γ gives a smaller two-leg allowance. The drop charge in
both network bounds also takes the minimum with the earlier moment. -/
theorem dropNormalRisk_le_projection {bound width z γ : ℝ} (hb : 0 < bound)
    (hw : 0 ≤ width) (hx : pop.drop.intercept + 1 + z < 0)
    (hc : 0 ≤ dropCovariance) (hγ : 0 ≤ γ) :
    let x := pop.drop.intercept + 1 + z
    let y := Real.log (bound/pop.rtt.median)
    let count := (regimeCountMoments pop.linkSwitchRate width).1
    dropNormalRisk Real.pi bound width z ≤
      min 1 (4 * count * normalCdfUpper Real.pi ((x+γ*y)/Real.sqrt (dropVariance γ))) := by
  let x := pop.drop.intercept + 1 + z
  let y := Real.log (bound/pop.rtt.median)
  let c (t : ℝ) := (x+t*y)/Real.sqrt (dropVariance t)
  let g := dropDirection x y
  let n := fpLinkSwFactor1 width
  have hn : 1 ≤ n := le_add_of_nonneg_right (mul_nonneg (scaleMoment_pos _ _).le hw)
  have hn' : 0 ≤ n := zero_le_one.trans hn
  dsimp only
  rw [dropNormalRisk_eq,normalLeg,ite_eq_right hb.not_ge,regimeCountMoments_real,normalCdfUpper_real]
  change min 1 (n*(komatsuCdfHi (c g)+komatsuCdfHi (c g)) +
    n*(komatsuCdfHi (c g)+komatsuCdfHi (c g))) ≤ min 1 (4*n*komatsuCdfHi (c γ))
  rw [show ∀ w : ℝ, n*(w+w)+n*(w+w) = 4*n*w from fun w => by ring]
  rcases lt_or_ge (c γ) 0 with ht | ht
  · have h : c g ≤ c γ := dropDirection_cutoff_le hx hc y hγ
    exact min_le_min le_rfl (mul_le_mul_of_nonneg_left (tail_mono_negative h ht) (by positivity))
  have h1 : 1 ≤ 4*n*komatsuCdfHi (c γ) := by
    linarith only [mul_le_mul_of_nonneg_left (half_le_cdf ht) hn',hn]
  exact le_min (min_le_left ..) ((min_le_left ..).trans h1)

end Window

variable (la : ℕ+) (c : Weights) (kn : TightKnobs ℝ)
  (hk : TightKnobsValid kn) (r : Fin R)
local notation "cfg" => AlgConfig.ofDeployment dep
local notation "tp" => tightParamsOfDeployment dep la c kn
local notation "A" => tightSyncAgeCap dep la c r kn
local notation "lag" => tightSpeakerHardLatencyCap dep r kn
local notation "L" => E * (-anchor dep la c kn r)
local notation "V" => E * (E * lag + A)

omit pop support in
include hk in
private theorem ends_nonneg : 0 ≤ -anchor dep la c kn r ∧ 0 ≤ E * lag + A := by
  have hf := tightParams_fenceAge_pos dep la c hk
  have hrt := tightParams_pongRttCap_pos dep la c hk
  have ha : 0 ≤ A := add_nonneg (mul_nonneg (Real.exp_pos _).le
    (add_nonneg (add_nonneg (add_nonneg (dep.speakerLead_pos r).le
      (div_nonneg (Nat.cast_nonneg _) dep.rate_pos.le)) hf.le) hrt.le)) hf.le
  have he := (Real.exp_pos maxClockLogRate).le
  have hspan : 0 ≤ span tp :=
    add_nonneg (add_nonneg hk.syncWin_pos.le hk.syncWin_pos.le) hf.le
  have hp := mul_nonneg he (div_nonneg he dep.rate_pos.le)
  unfold anchor
  exact ⟨by linarith only [hp,ha,hspan],
    add_nonneg (mul_nonneg he (tightSpeakerHardLatencyCap_pos dep r hk).le) ha⟩

omit pop support in
private theorem releaseWindow_eq (hr : dep.host r ≠ dep.sender) (d : ℝ) :
    releaseWindow cfg tp r d = L + E/dep.rate + (V+d) := by
  rw [releaseWindow,maxClockLogRateK_eq]
  change E * searchSpan cfg tp r + E / dep.rate + d = _
  rw [← search_eq dep la c kn r hr]
  ring

/-- The same underlying route must survive both cutoffs. A single
frame cannot cost more than one even if both directions are exposed. -/
def dropPaid (d cut z : ℝ) (p : U) (n : ℕ) : ℝ≥0∞ :=
  if dep.host r = dep.sender then 0 else min 1
    (legCharge dep dep.sender (dep.host r) (min d cut) z L (V+d) p n +
      legCharge dep (dep.host r) dep.sender (min d cut) z L (V+d) p n)

include hk in
theorem dropPaid_rate {d β : ℝ} (hd : 0 ≤ d) (cut z : ℝ) (hβ : 0 ≤ β) :
    Charge dep (dropPaid dep la c kn r d cut z)
      (dropShare cfg tp r Real.pi d cut z β) := by
  unfold dropPaid dropShare
  by_cases hr : dep.host r = dep.sender
  · rw [ite_eq_left (show (cfg).host r = (cfg).sender from hr)]
    simp only [ite_eq_left hr,show (s0 : ℝ) = 0 from rfl]
    simpa only [ENNReal.ofReal_zero] using (Charge.const (dep := dep) (le_refl (0 : ℝ)))
  rw [ite_eq_right (show (cfg).host r ≠ (cfg).sender from hr),
    show sMin d cut = min d cut from rfl]
  simp only [ite_eq_right hr,releaseWindow_eq dep la c kn r hr,
    dropWindowRisk_eq,dropNormalRisk_eq,combine_legs]
  obtain ⟨hl,hu⟩ := ends_nonneg dep la c kn hk r
  have he := (Real.exp_pos maxClockLogRate).le
  have hw : 0 ≤ L + E/dep.rate + (V+d) := add_nonneg
    (add_nonneg (mul_nonneg he hl) (div_nonneg he dep.rate_pos.le))
    (add_nonneg (mul_nonneg he hu) hd)
  simpa only [ENNReal.ofReal_one] using (Charge.const (dep := dep) zero_le_one).min
    ((legCharge_rate dep _ _ (min d cut) z _ _ (Ne.symm hr) hw hβ).add
      (legCharge_rate dep _ _ (min d cut) z _ _ hr hw hβ))

/-- Retain the original outage on precisely those frames where neither
direction needed the ordinary drop allowance. -/
def physicalResidual (d cut z : ℝ) (p : U) (n : ℕ) : ℝ≥0∞ :=
  admissionResidual dep la c kn r d cut (.retry z) p n - dropPaid dep la c kn r d cut z p n

section Rate
variable (δ cut z β : Fin R → ℝ)

def physicalShare (pairs : ℕ) :=
  ENNReal.ofReal (speakerMean fun j =>
    admissionShare cfg tp j Real.pi (δ j) (cut j) (.retry (z j)) pairs) +
  (ENNReal.ofReal (speakerMean fun j => dropShare cfg tp j Real.pi (δ j) (cut j) (z j) (β j)) +
    frameRate dep (fun j => physicalResidual dep la c kn j (δ j) (cut j) (z j)))

include hk in
/-- The ordinary loss charge is unconditional. The residual is a
joint event on the same frame, including late deliveries. -/
theorem attemptShare_le_physical (hR : 0 < R) (hd : ∀ j, 0 < δ j) (hβ : ∀ j, 0 ≤ β j)
    (pairs : ℕ) :
    attemptShare dep la c kn δ cut (fun j => .retry (z j)) pairs ≤
      physicalShare dep la c kn δ cut z β pairs := by
  have hb := Charge.mean hR fun j => dropPaid_rate dep la c kn hk j (hd j).le (cut j) (z j) (hβ j)
  refine add_le_add le_rfl (Charge.split_rate (g := fun ω n => (R : ℝ≥0∞)⁻¹ *
      ∑ j, physicalResidual dep la c kn j (δ j) (cut j) (z j) ω n)
    (y := fun ω n => (R : ℝ≥0∞)⁻¹ *
      ∑ j, admissionResidual dep la c kn j (δ j) (cut j) (.retry (z j)) ω n) hb ?_)
  intro ω n
  rw [← mul_add,← sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => le_add_tsub) zero_le

end Rate

section Witness
variable (p : UnifiedSpace H R)
local notation "W" => unifiedWorld dep p
local notation "rs" => Clock.read (World.clock (W) dep.sender)
local notation "rh" => Clock.read (World.clock (W) (dep.host r))

/-- Either the leg suffers a real outage or storm loss, waits beyond
its deadline before release, or arrives late after release. -/
def physicalObstacle (i j : H) (t : Time) (q : ℕ) (δ : ℝ) : Prop :=
  let x := lossInputsAt dep p i j t
  x.outage = true ∨ x.storm = true ∨
    δ < PathSample.released (extractHyper p.1) (extractDyn p.2) i j t - t ∨
    ∃ a, (W).network.deliver i j t q = some a ∧ δ < a-t

omit support in
private theorem highDrop_of_loss {i j : H} {a b gate z s : ℝ}
    (hg : baseRtt (extractHyper p.1) i j ≤ gate) (hl : a ≤ s) (hu : s ≤ b)
    (hd : Real.exp (-z) < PathSample.dropProbAt (extractHyper p.1) i j s) :
    highDrop i j gate z a b p.1 := by
  refine ⟨hg,_,regime_mono i j p.1 hl,regime_mono i j p.1 hu,?_⟩
  unfold PathSample.dropProbAt at hd
  have h := Real.exp_lt_exp.mp (hd.trans_le (sigmoid_le_exp _))
  have hm := sigmoid_mul_tanh_le_one
    (pop.dropModWidth * p.1 (.linkRegimeParam i j .dropModulation
      (linkRegime (extractHyper p.1) i j s)))
    (PathSample.linkGP (extractHyper p.1) i j .failureAndDrop s)
  linarith! only [h,hm]

private theorem physical_of_service {i j : H} {n q : ℕ} {t d gate z δ : ℝ}
    (hg : baseRtt (extractHyper p.1) i j ≤ gate)
    (hl : (W).source.capture n - L ≤ t) (hu : t ≤ (W).source.capture n + V)
    (hc : legCharge dep i j gate z L (V+d) p n < 1) (hδ : δ ≤ d)
    (ho : serviceObstacle dep p i j t q z δ) :
    physicalObstacle dep p i j t q δ := by
  rcases ho with hout|hs|⟨hx,hy⟩|hlate
  · exact .inl hout
  · exact .inr (.inl hs)
  · refine .inr (.inr (.inl ?_))
    let rel := PathSample.released (extractHyper p.1) (extractDyn p.2) i j t
    have ht : t ≤ rel := (le_add_of_nonneg_right
      (backlog_nonneg _ _)).trans (le_add_of_nonneg_right (backlog_nonneg _ _))
    by_contra! he
    have hb : rel - t ≤ δ := he
    have hh := highDrop_of_loss p (z := z) hg (hl.trans ht)
      (show rel ≤ (W).source.capture n + (V+d) by linarith only [hu,hb,hδ]) (hx.trans_lt hy)
    dsimp only [legCharge] at hc
    rw [ite_eq_left hh] at hc
    exact (lt_irrefl _ hc)
  exact .inr (.inr (.inr hlate))

private theorem clock_duration (i : H) {a b y : ℝ} (hy : 0 ≤ y)
    (hr : ((W).clock i).read b - ((W).clock i).read a ≤ y) : b-a ≤ E*y := by
  rcases le_total a b with hab|hab
  · have h := mul_le_mul_of_nonneg_left
      ((unifiedWorld_clock_sub_bounds dep p i hab).1.trans hr) (Real.exp_pos maxClockLogRate).le
    rwa [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul] at h
  exact (sub_nonpos.mpr hab).trans (mul_nonneg (Real.exp_pos _).le hy)

include hk in
private theorem send_bounds {n : ℕ} {t : Time}
    (hl : rs ((W).source.capture n) + anchor dep la c kn r ≤ rs t)
    (hu : rs t ≤ rs ((W).source.capture n) + E * lag + A) :
    (W).source.capture n - L ≤ t ∧ t ≤ (W).source.capture n + V := by
  obtain ⟨ha,hb⟩ := ends_nonneg dep la c kn hk r
  have hl' := clock_duration dep p dep.sender (a := t) (b := (W).source.capture n) ha
    (by linarith only [hl])
  have hu' := clock_duration dep p dep.sender (a := (W).source.capture n) (b := t) hb
    (by linarith only [hu])
  exact ⟨by linarith only [hl'],by linarith only [hu']⟩

include hk in
/-- A nonzero residual identifies a real attempted exchange. Ordinary
loss on either leg within budget cannot be its only cause. -/
theorem physicalResidual_witness {d cut z : ℝ} {n : ℕ} (hf : Fits tp d)
    (hp : physicalResidual dep la c kn r d cut z p n ≠ 0) :
    dep.host r ≠ dep.sender ∧ baseRtt (extractHyper p.1) dep.sender (dep.host r) ≤ min d cut ∧
    ∃ x, rs ((W).source.capture n) + anchor dep la c kn r ≤ x ∧
      x + attemptSpan tp d ≤ rs ((W).source.capture n) + E * lag + A ∧
      ∃ k t q, x < rs t ∧ rs t ≤ x + (tp).tick ∧
        sent dep la c kn p dep.sender (dep.host r) isPingMsg k t q ∧
        ¬extreme dep.sender (dep.host r) q (.retry z) p ∧
        (physicalObstacle dep p dep.sender (dep.host r) t q d ∨
          ∃ a, (W).network.deliver dep.sender (dep.host r) t q = some a ∧ a-t ≤ d ∧
          ∃ j b v, k < j ∧ a ≤ b ∧ rh b ≤ rh a + (tp).tick ∧
            firstReplyTimer (unifiedTightSolution dep la c kn) (W) la (dep.host r) k j a ∧
            sent dep la c kn p (dep.host r) dep.sender isPongMsg j b v ∧
            ¬extreme (dep.host r) dep.sender v (.retry z) p ∧
            physicalObstacle dep p (dep.host r) dep.sender b v (d-(a-t))) := by
  have hlt : dropPaid dep la c kn r d cut z p n <
      admissionResidual dep la c kn r d cut (.retry z) p n :=
    tsub_pos_iff_lt.mp (pos_iff_ne_zero.mpr hp)
  obtain ⟨hr,hg,x,hl,hu,k,t,q,ht,ht',hs,he,hw⟩ :=
    admissionResidual_retry_witness dep la c kn hk p r hf (ne_of_gt (zero_le.trans_lt hlt))
  have hpaid : dropPaid dep la c kn r d cut z p n < 1 := hlt.trans_le (by
    unfold admissionResidual filteredFailure remainingFailure
    split_ifs <;> first | exact le_rfl | exact zero_le)
  rw [dropPaid,ite_eq_right hr,min_lt_iff] at hpaid
  have hsum := hpaid.resolve_left (lt_irrefl _)
  refine ⟨hr,hg,x,hl,hu,k,t,q,ht,ht',hs,he,?_⟩
  rcases hw with ho|⟨a,ha,hd,j,b,v,hj,hab,hb,hfirst,hpong,hv,ho⟩
  · have ht'' := ht'.trans ((add_le_add_right (span_ge dep la c kn hk hf.nonneg) x).trans hu)
    obtain ⟨hl',hu'⟩ := send_bounds dep la c kn hk r p (hl.trans ht.le) ht''
    exact .inl (physical_of_service dep la c kn r p hg hl' hu'
      ((le_add_right le_rfl).trans_lt hsum) le_rfl ho)
  obtain ⟨hta,htb,hbu⟩ := reply_inside dep la c kn p r ht' ha hd hab hb
  obtain ⟨hl',hu'⟩ := send_bounds dep la c kn hk r p
    (hl.trans (ht.le.trans htb)) (hbu.trans hu)
  rw [baseRtt_symm] at hg
  exact .inr ⟨a,ha,hd,j,b,v,hj,hab,hb,hfirst,hpong,hv,
    physical_of_service dep la c kn r p hg hl' hu'
      ((le_add_left le_rfl).trans_lt hsum) (sub_le_self d (sub_nonneg.mpr hta)) ho⟩

end Witness
end Unisono.Solutions.Tight.Bellman.ProbeGrid
