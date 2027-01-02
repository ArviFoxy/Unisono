-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.ProbeAttempts
import Unisono.Solutions.Adaptive.UnifiedTightSyncDelay
import Unisono.Solutions.Adaptive.UnifiedIntensity
import Unisono.Solutions.Adaptive.UnifiedQueueModulation

/-!
# Ordinary drops and beacon waits at the sender's admission probes

The packet uniform is already bounded on the remaining attempts. A
drop then requires a high logit in some link regime seen by the time
of release. Charge all such regimes in one window per frame, retaining
the base RTT cutoff. Average in true time to allow capture, transmission
and release times to depend on the environment. The same Gaussian
projection bounds a large buffering wait at a beacon, including the
random period common to every regime of a directed link.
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

/-- Inputs for a link's private Gaussian innovations. They exclude
the network score, route draw and switching process. -/
def markInputs : Set (HyperCoord H R) :=
  {c | match c with
    | .linkRegimeParam _ _ _ _ | .linkBeaconAmpParam _ _ _ | .linkBeaconPerG _ _ => True
    | _ => False}

/-- A Gaussian innovation at a fixed regime. No independence is
required across regimes. In particular, a beacon period persists. -/
structure LinkMark (H : Type) (R : ℕ) where
  variance : ℝ≥0
  value : H → H → ℤ → HyperSpace H R → ℝ
  reads : ∀ i j m, Reads markInputs (value i j m)
  law : ∀ i j m, HasLaw (value i j m) (gaussianReal 0 variance) hyperMeasure

def regimeMark (idx : LinkDraw) (sd : ℝ) : LinkMark H R where
  variance := ⟨sd * sd,mul_self_nonneg _⟩
  value i j m θ := sd * θ (.linkRegimeParam i j idx m)
  reads i j m := by
    refine ⟨by fun_prop,fun θ θ' h => ?_⟩
    rw [h (.linkRegimeParam i j idx m) (by simp [markInputs])]
  law i j m := by
    simpa only [mul_one,sq] using! hasLaw_gaussian_const_mul
      (hasLaw_hyperCoord_fp (R := R) (.linkRegimeParam i j idx m)) sd

private def dropMark : LinkMark H R := regimeMark .drop pop.drop.sd

private def beaconMark : LinkMark H R where
  variance := ⟨pop.beaconLoad.sd * pop.beaconLoad.sd +
      pop.beaconPeriod.logSd * pop.beaconPeriod.logSd,
    add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)⟩
  value i j m θ := pop.beaconLoad.sd * θ (.linkBeaconAmpParam i j m) +
    pop.beaconPeriod.logSd * θ (.linkBeaconPerG i j)
  reads i j m := by
    refine ⟨by fun_prop,fun θ θ' h => ?_⟩
    rw [h (.linkBeaconAmpParam i j m) (by simp [markInputs]),
      h (.linkBeaconPerG i j) (by simp [markInputs])]
  law i j m := by
    let a := pop.beaconLoad.sd
    let b := pop.beaconPeriod.logSd
    have ha := hasLaw_gaussian_const_mul (hasLaw_hyperCoord_fp (R := R) (.linkBeaconAmpParam i j m)) a
    have hb := hasLaw_gaussian_const_mul (hasLaw_hyperCoord_fp (R := R) (.linkBeaconPerG i j)) b
    have h := hasLaw_gaussian_add_indep ha hb
      (((iIndepFun_hyperCoords_fp (H := H) (R := R)).indepFun
        (show HyperCoord.linkBeaconAmpParam i j m ≠ .linkBeaconPerG i j by simp)).comp
        (measurable_const_mul a) (measurable_const_mul b))
    simpa only [mul_one,sq] using! h

def highSignal (i j : H) (gate x slope : ℝ) (mark : LinkMark H R)
    (a b : Time) (θ : Θ) : Prop :=
  baseRtt (extractHyper θ) i j ≤ gate ∧ ∃ m : ℤ,
    linkRegime (extractHyper θ) i j a ≤ m ∧ m ≤ linkRegime (extractHyper θ) i j b ∧
    0 ≤ x + slope * PathSample.xiPairNet (extractHyper θ) i j + mark.value i j m θ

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

private theorem highSignal_mono (x slope : ℝ) (mark : LinkMark H R)
    {a b a' b' : Time} (θ : Θ) (ha : a' ≤ a) (hb : b ≤ b')
    (h : highSignal i j gate x slope mark a b θ) : highSignal i j gate x slope mark a' b' θ := by
  obtain ⟨hg,m,hl,hu,hm⟩ := h
  exact ⟨hg,m,(regime_mono i j θ ha).trans hl,hu.trans (regime_mono i j θ hb),hm⟩

private theorem highSignal_meas (x slope : ℝ) (mark : LinkMark H R)
    {Ω : Type} [MeasurableSpace Ω] {θ : Ω → HyperSpace H R}
    {a b : Ω → Time} (hθ : Measurable θ) (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet {v | highSignal i j gate x slope mark (a v) (b v) (θ v)} := by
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
  simp only [highSignal,Set.ofPred_and,Set.ofPred_exists]
  refine (measurableSet_le ((measurable_baseRtt_hyper i j).comp hθ) measurable_const).inter
    (.iUnion fun m => (measurableSet_le (hreg a ha) measurable_const).inter
      ((measurableSet_le measurable_const (hreg b hb)).inter (measurableSet_le measurable_const ?_)))
  exact (((hxi.comp hθ).const_mul _).const_add _).add
    ((mark.reads i j m).meas.comp hθ)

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
  dsimp only [dropDirection,projectedDirection]
  simp only [show ∀ a b : ℝ, AlgScalar.lt a b = true ↔ a < b from
    fun _ _ => ⟨of_decide_eq_true,decide_eq_true⟩]
  rfl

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

variable (i j k : H) (route : {s : Sym2 H // ¬ s.IsDiag}) (γ slope : ℝ)
  (mark : LinkMark H R) (hp : 0 < (mark.variance : ℝ))

local notation "varP" => projectedVariance slope (mark.variance : ℝ)

/-- The score for a specified endpoint is Gaussian. Selecting the
endpoint with higher load comes later, by a union bound. -/
private def projected (m : ℤ) (θ : Θ) : ℝ :=
  let r := γ*pop.rtt.slope
  let w := r - slope
  (w*pop.sharedNetwork * θ .xiGlobalNet + r*pop.routeRtt * θ (.xiPairRoute route) +
    γ*pop.rtt.logSd * θ (.pairBaseRttG route)) +
  (w*pop.privateNetwork * θ (.xiHostNet k) + (-1) * mark.value i j m θ)

omit support [DecidableEq H] in
include hp in
private theorem projection_law (m : ℤ) :
    HasLaw (fun θ : Θ => projected i j k route γ slope mark m θ / Real.sqrt (varP γ))
      (gaussianReal 0 1) hyperMeasure := by
  let r := γ*pop.rtt.slope
  let w := r - slope
  let s := Real.sqrt (varP γ)
  let A := w*pop.sharedNetwork
  let B := r*pop.routeRtt
  let C := γ*pop.rtt.logSd
  let F := w*pop.privateNetwork
  have h₁ := sharedRoute_law (R := R) route A B C
  have h₂ := hasLaw_gaussian_const_mul (hasLaw_hyperCoord_fp (R := R) (.xiHostNet k)) F
  have h₃ := hasLaw_gaussian_const_mul (mark.law i j m) (-1)
  have hf := (Reads.coord (R := R) (.xiHostNet k)).comp (measurable_const_mul F)
  have hg := (mark.reads i j m).comp (measurable_const_mul (-1 : ℝ))
  have he := hasLaw_gaussian_add_indep h₂ h₃ (hf.indep hg (by simp [markInputs]))
  have hglobal : Reads {.xiGlobalNet,.xiPairRoute route,.pairBaseRttG route}
      (fun θ : Θ => A * θ .xiGlobalNet + B * θ (.xiPairRoute route) +
        C * θ (.pairBaseRttG route)) := by
    refine ⟨by fun_prop,fun θ θ' h => ?_⟩
    rw [h .xiGlobalNet (by simp),h (.xiPairRoute route) (by simp),
      h (.pairBaseRttG route) (by simp)]
  have hlocal := (hf.pair hg).comp (measurable_fst.add measurable_snd)
  have h := hasLaw_gaussian_const_mul
    (hasLaw_gaussian_add_indep h₁ he (hglobal.indep hlocal (by simp [markInputs]))) s⁻¹
  have hv : varP γ = A^2+B^2+C^2+(F^2*1+(-1)^2*(mark.variance : ℝ)) := by
    change w*w*(pop.sharedNetwork*pop.sharedNetwork+pop.privateNetwork*pop.privateNetwork) +
      (mark.variance : ℝ) + (B*B + C*C) = _
    unfold A F
    ring
  have hpos : 0 < varP γ := by rw [hv]; positivity
  have hn : s⁻¹^2 * (A^2+B^2+C^2+(F^2*1+(-1)^2*(mark.variance : ℝ))) = 1 := by
    rw [← hv,inv_pow,Real.sq_sqrt hpos.le,inv_mul_cancel₀ hpos.ne']
  convert h using 1
  · funext θ
    rw [div_eq_inv_mul]
    rfl
  · congr 1
    exact NNReal.eq hn.symm

private def hit (a b x : ℝ) : Set Θ :=
  {θ | ∃ m, linkWindowRegime i j a θ ≤ m ∧ m ≤ linkWindowRegime i j b θ ∧
    projected i j k route γ slope mark m θ ≤ x}

omit support [DecidableEq H] in
include hp in
private theorem hit_le {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    hyperMeasure (hit i j k route γ slope mark a b x) ≤
      ENNReal.ofReal (fpLinkSwFactor1 (b-a)) *
        ENNReal.ofReal (komatsuCdfHi (x / Real.sqrt (varP γ))) := by
  refine linkWindow_hit_le i j hab (projected i j k route γ slope mark) ?_ ?_ x ?_
  · intro m
    have := (mark.reads i j m).meas
    unfold projected
    fun_prop
  · intro m θ θ' h
    have he := (mark.reads i j m).agree θ θ' fun c hc =>
      h c (by rintro rfl; simp [markInputs] at hc) (by rintro rfl; simp [markInputs] at hc)
    dsimp only [projected]
    rw [h .xiGlobalNet (by simp) (by simp),h (.xiPairRoute route) (by simp) (by simp),
      h (.pairBaseRttG route) (by simp) (by simp),h (.xiHostNet k) (by simp) (by simp),he]
  intro m
  have h := (projection_law i j k route γ slope mark hp m).measure_eq
    (p := fun t => t ≤ x/Real.sqrt (varP γ)) measurableSet_Iic
  refine le_trans (measure_mono ?_) (h.le.trans (gaussianReal_Iic_le_komatsuCdfHi _))
  exact fun _ hθ => div_le_div_of_nonneg_right hθ (Real.sqrt_nonneg _)

variable (gate x : ℝ)

private theorem project_high (hij : i ≠ j) (hγ : 0 ≤ γ) (m : ℤ) (θ : Θ)
    (hk : PathSample.xiPairNet (extractHyper θ) i j = PathSample.xiNet (extractHyper θ) k)
    (hg : baseRtt (extractHyper θ) i j ≤ gate)
    (hd : 0 ≤ x + slope * PathSample.xiPairNet (extractHyper θ) i j + mark.value i j m θ) :
    projected i j k (pairOf i j hij) γ slope mark m θ ≤ x + γ * Real.log (gate/pop.rtt.median) := by
  have hpos := support.positive pop.rtt.median (by simp [WorldPrior.positiveInputs])
  have hr := Real.log_le_log (PathSample.baseRtt_pos (extractHyper θ) hij) hg
  have ht := (PathSample.baseRtt_pos (extractHyper θ) hij).trans_le hg
  rw [baseRtt,dite_eq_right hij,PathSample.logNorm,Real.log_exp,hk] at hr
  rw [hk] at hd
  rw [Real.log_div ht.ne' hpos.ne']
  dsimp only [projected,PathSample.xiNet,extractHyper,extractHyperCoord,id_eq] at hr hd ⊢
  linarith only [hd,mul_le_mul_of_nonneg_left hr hγ]

private def normalLeg (noise width : ℝ) :=
  if gate ≤ 0 then 0 else
    let y := Real.log (gate/pop.rtt.median)
    let g := projectedDirection slope noise x y
    let tail := komatsuCdfHi ((x+g*y) / Real.sqrt (projectedVariance slope noise g))
    fpLinkSwFactor1 width * (tail+tail)

omit support in
private theorem normalLeg_nonneg (noise : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ normalLeg slope gate x noise w := by
  unfold normalLeg
  split
  · exact le_rfl
  exact mul_nonneg (fpLinkSwFactor1_nonneg hw)
    (add_nonneg (komatsuCdfHi_nonneg _) (komatsuCdfHi_nonneg _))

include hp in
private theorem highSignal_normal (hij : i ≠ j) {a b : ℝ} (hab : a ≤ b) :
    (∫⁻ θ : Θ, if highSignal i j gate x slope mark a b θ then 1 else 0 ∂hyperMeasure) ≤
      ENNReal.ofReal (normalLeg slope gate x mark.variance (b-a)) := by
  have hm : MeasurableSet {θ : Θ | highSignal i j gate x slope mark a b θ} :=
    highSignal_meas i j gate x slope mark measurable_id measurable_const measurable_const
  have heq : (∫⁻ θ : Θ, if highSignal i j gate x slope mark a b θ then 1 else 0 ∂hyperMeasure) =
      hyperMeasure {θ : Θ | highSignal i j gate x slope mark a b θ} := by
    rw [← setLIntegral_one,← lintegral_indicator hm]
    rfl
  rw [heq]
  unfold normalLeg
  split
  · next h =>
    have hn : {θ : Θ | highSignal i j gate x slope mark a b θ} = ∅ := by
      exact Set.eq_empty_of_forall_notMem fun θ ht =>
        h.not_gt ((PathSample.baseRtt_pos (extractHyper θ) hij).trans_le ht.1)
    rw [hn,measure_empty]
    exact zero_le
  let y := Real.log (gate/pop.rtt.median)
  let g := projectedDirection slope (mark.variance : ℝ) x y
  have hg : 0 ≤ g := by
    dsimp only [g,projectedDirection]
    split
    · exact le_max_left ..
    exact le_rfl
  have h (e : H) := hit_le i j e (pairOf i j hij) g slope mark hp hab (x+g*y)
  have hn := komatsuCdfHi_nonneg ((x+g*y)/Real.sqrt (varP g))
  dsimp only
  rw [ENNReal.ofReal_mul (fpLinkSwFactor1_nonneg (sub_nonneg.mpr hab)),ENNReal.ofReal_add hn hn,
    mul_add]
  refine (measure_mono ?_).trans ((measure_union_le ..).trans (add_le_add (h i) (h j)))
  rintro θ ⟨hgate,m,hl,hu,hd⟩
  have hs (e : H) := project_high i j e g slope mark gate x hij hg m θ
  rcases le_total (PathSample.xiNet (extractHyper θ) i) (PathSample.xiNet (extractHyper θ) j)
      with he|he
  · exact .inr ⟨m,hl,hu,hs j (max_eq_right he) hgate hd⟩
  exact .inl ⟨m,hl,hu,hs i (max_eq_left he) hgate hd⟩

end Projection

variable [support : TimingSupport pop] (dep : Deployment H R)
section Averaging

theorem frame_duration_le (p : U) (n : ℕ) :
    (unifiedWorld dep p).source.capture (n+1) - (unifiedWorld dep p).source.capture n ≤
      E / dep.rate := by
  have hu := (unifiedWorld_capture_sub_bounds dep p (Nat.le_succ n)).2
  rwa [Nat.cast_add_one,add_sub_cancel_left,mul_one_div] at hu

/-- Each source frame occupies a disjoint interval. Only the last
one can extend past the end of the observation horizon. -/
theorem accrued_le_integral (p : U) (T : Time) (f : ℕ → ℝ≥0∞) (g : Time → ℝ≥0∞)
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
theorem rate_le_of_trueTime {f : UnifiedSpace H R → ℕ → ℝ≥0∞} {x : ℝ} (hx : 0 ≤ x)
    (g : UnifiedSpace H R → Time → ℝ≥0∞) (hg : Measurable (Function.uncurry g))
    (hcost : ∀ s, (∫⁻ p, g p s ∂unifiedMeasure) ≤ ENNReal.ofReal x)
    (h : ∀ p n, ∀ s ∈ Set.Ioc ((unifiedWorld dep p).source.capture n)
      ((unifiedWorld dep p).source.capture (n+1)), f p n ≤ g p s) :
    longRun (fun T => ∫⁻ p, (unifiedWorld dep p).accruedFrames (f p) T ∂unifiedMeasure) ≤
      ENNReal.ofReal x := by
  refine le_trans ?_ (longRun_ofReal_linear_add_const_le x (x*(E/dep.rate)))
  refine limsup_le_limsup (Eventually.of_forall fun T => ENNReal.div_le_div_right ?_ _)
  refine le_trans (lintegral_mono (fun p => accrued_le_integral dep p T _ _ (h p))) ?_
  rw [lintegral_lintegral_swap (f := g) hg.aemeasurable]
  refine le_trans (lintegral_mono hcost) ?_
  rw [setLIntegral_const,Real.volume_Ioc,sub_zero,← ENNReal.ofReal_mul hx,mul_add]

theorem charge_of_trueTime {f : UnifiedSpace H R → ℕ → ℝ≥0∞} {x : ℝ} (hx : 0 ≤ x)
    (hf : ∀ n, Measurable fun p => f p n)
    (g : UnifiedSpace H R → Time → ℝ≥0∞) (hg : Measurable (Function.uncurry g))
    (hcost : ∀ s, (∫⁻ p, g p s ∂unifiedMeasure) ≤ ENNReal.ofReal x)
    (h : ∀ p n, ∀ s ∈ Set.Ioc ((unifiedWorld dep p).source.capture n)
      ((unifiedWorld dep p).source.capture (n+1)), f p n ≤ g p s) :
    Charge dep f x :=
  ⟨hx,hf,rate_le_of_trueTime dep hx g hg hcost h⟩

end Averaging

section Window
variable (i j : H) (gate z l u : ℝ)

/-- Passage from a deterministic window estimate to a moving capture
window. Capture may depend on the same world as the link marks. -/
private theorem signal_rate (x slope : ℝ) (mark : LinkMark H R)
    (hw : 0 ≤ l + E/dep.rate + u) (price : ℝ → ℝ)
    (hn : 0 ≤ price (l + E/dep.rate + u))
    (hc : ∀ {a b : Time}, a ≤ b →
      (∫⁻ θ : Θ, if highSignal i j gate x slope mark a b θ then 1 else 0 ∂hyperMeasure) ≤
        ENNReal.ofReal (price (b-a))) :
    Charge dep (fun p n =>
      let t := (unifiedWorld dep p).source.capture n
      if highSignal i j gate x slope mark (t-l) (t+u) p.1 then 1 else 0)
      (price (l + E/dep.rate + u)) := by
  let g (θ : Θ) (s : Time) : ℝ≥0∞ :=
    if highSignal i j gate x slope mark (s-E/dep.rate-l) (s+u) θ then 1 else 0
  refine charge_of_trueTime dep hn ?_ (fun p => g p.1) ?_ ?_ ?_
  · intro n
    have hc := (unifiedWorld_measurableWorld dep).capture n
    exact Measurable.ite (highSignal_meas i j gate x slope mark measurable_fst
      (hc.sub_const l) (hc.add_const u)) measurable_const measurable_const
  · exact Measurable.ite (highSignal_meas i j gate x slope mark (measurable_fst.comp measurable_fst)
      ((measurable_snd.sub_const _).sub_const _) (measurable_snd.add_const _))
        measurable_const measurable_const
  · intro s
    have hm : Measurable fun θ => g θ s :=
      Measurable.ite (highSignal_meas i j gate x slope mark measurable_id measurable_const measurable_const)
        measurable_const measurable_const
    rw [lintegral_unified_fst hm,
      show l + E/dep.rate + u = s+u - (s-E/dep.rate-l) by ring]
    have hab : s-E/dep.rate-l ≤ s+u := by linarith only [hw]
    exact hc hab
  intro p n s hs
  dsimp only [g]
  split
  · next h =>
    rw [ite_eq_left (highSignal_mono i j gate x slope mark p.1
      (by linarith only [hs.2,frame_duration_le dep p n]) (add_le_add_left hs.1.le u) h)]
  exact zero_le

def legCharge (p : U) (n : ℕ) : ℝ≥0∞ :=
  let t := (unifiedWorld dep p).source.capture n
  if highDrop i j gate z (t-l) (t+u) p.1 then 1 else 0

private theorem legCharge_rate (hij : i ≠ j) (hw : 0 ≤ l + E/dep.rate + u)
    {β : ℝ} (hβ : 0 ≤ β) :
    Charge dep (legCharge dep i j gate z l u)
      (min (legRisk gate z (l + E/dep.rate + u) β)
        (normalLeg pop.drop.slope gate (pop.drop.intercept+1+z) (pop.drop.sd*pop.drop.sd)
          (l + E/dep.rate + u))) := by
  let x := pop.drop.intercept + 1 + z
  have h := support.positive pop.drop.sd (by simp [WorldPrior.positiveInputs])
  refine signal_rate dep i j gate l u x pop.drop.slope dropMark hw
    (fun w => min (legRisk gate z w β) (normalLeg pop.drop.slope gate x (pop.drop.sd*pop.drop.sd) w))
    (le_min (legRisk_nonneg _ _ hw _) (normalLeg_nonneg _ _ _ _ hw)) ?_
  intro a b hab
  rw [ENNReal.ofReal_min]
  exact le_min (highDrop_bound i j gate z hij hab hβ)
    (highSignal_normal i j pop.drop.slope dropMark (mul_pos h h) gate x hij hab)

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
private theorem projectedRisk_eq (w slope noise x : ℝ) :
    projectedRisk Real.pi gate w slope noise x =
      min 1 (normalLeg slope gate x noise w + normalLeg slope gate x noise w) := by
  dsimp only [projectedRisk,normalLeg]
  simp only [show (AlgScalar.le gate s0 = true) ↔ gate ≤ 0 from
    ⟨of_decide_eq_true,decide_eq_true⟩]
  split
  · change (0 : ℝ) = min 1 (0 + 0)
    norm_num
  rw [regimeCountMoments_real,normalCdfUpper_real]
  rfl

omit support in
private theorem dropNormalRisk_eq (w : ℝ) :
    let leg := normalLeg pop.drop.slope gate (pop.drop.intercept + 1 + z) (pop.drop.sd*pop.drop.sd) w
    dropNormalRisk Real.pi gate w z = min 1 (leg + leg) :=
  projectedRisk_eq gate w _ _ _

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
local notation "L" => E * span tp
local notation "V" => E * kn.syncWin

omit pop support [DecidableEq H] in
include hk in
theorem span_nonneg : 0 ≤ span tp :=
  add_nonneg (add_nonneg hk.syncWin_pos.le (div_nonneg hk.syncWin_pos.le (add_nonneg zero_le_one zero_le_one)))
    (tightParams_fenceAge_pos dep la c hk).le

omit pop support [DecidableEq H] in
theorem releaseWindow_eq (d : ℝ) :
    releaseWindow cfg tp d = L + E/dep.rate + (V+d) := by
  rw [releaseWindow,maxClockLogRateK_eq]
  change E * (span tp + kn.syncWin) + E / dep.rate + d = _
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
  simp only [ite_eq_right hr,releaseWindow_eq dep la c kn,
    dropWindowRisk_eq,dropNormalRisk_eq,combine_legs]
  have hl := span_nonneg dep la c kn hk
  have hu := hk.syncWin_pos.le
  have he := (Real.exp_pos maxClockLogRate).le
  have hw : 0 ≤ L + E/dep.rate + (V+d) := add_nonneg
    (add_nonneg (mul_nonneg he hl) (div_nonneg he dep.rate_pos.le))
    (add_nonneg (mul_nonneg he hu) hd)
  simpa only [ENNReal.ofReal_one] using (Charge.const (dep := dep) zero_le_one).min
    ((legCharge_rate dep _ _ (min d cut) z _ _ (Ne.symm hr) hw hβ).add
      (legCharge_rate dep _ _ (min d cut) z _ _ hr hw hβ))

/-- The log of the envelope from replacing the buffering sigmoid
by its exponential, minus the log of the allowance. -/
def beaconOffset (y : ℝ) : ℝ :=
  pop.beaconLoad.intercept + Real.log pop.beaconCap +
    (Real.log pop.beaconPeriod.median - Real.log y)

/-- At least one regime in the window can cause an excessive beacon
wait. The peak covers every phase, even at adaptive release times. -/
def highBeacon (i j : H) (gate y a b : ℝ) (θ : Θ) : Prop :=
  baseRtt (extractHyper θ) i j ≤ gate ∧ ∃ m : ℤ,
    linkRegime (extractHyper θ) i j a ≤ m ∧ m ≤ linkRegime (extractHyper θ) i j b ∧
    0 ≤ beaconOffset y + pop.beaconLoad.slope * PathSample.xiPairNet (extractHyper θ) i j +
      (pop.beaconLoad.sd * θ (.linkBeaconAmpParam i j m) +
        pop.beaconPeriod.logSd * θ (.linkBeaconPerG i j))

def beaconLeg (i j : H) (gate d y : ℝ) (p : U) (n : ℕ) : ℝ≥0∞ :=
  let t := (unifiedWorld dep p).source.capture n
  if highBeacon i j gate y (t-L) (t+(V+d)) p.1 then 1 else 0

def beaconPaid (gate d y : ℝ) (p : U) (n : ℕ) : ℝ≥0∞ :=
  if dep.host r = dep.sender then 0 else min 1
    (beaconLeg dep la c kn dep.sender (dep.host r) gate d y p n +
      beaconLeg dep la c kn (dep.host r) dep.sender gate d y p n)

def beaconAllowance (gate d y : ℝ) : ℝ :=
  if dep.host r = dep.sender then 0 else
    beaconRisk Real.pi gate (releaseWindow cfg tp d) y

def signalLeg (i j : H) (gate d x slope : ℝ) (mark : LinkMark H R)
    (p : U) (n : ℕ) : ℝ≥0∞ :=
  let t := (unifiedWorld dep p).source.capture n
  if highSignal i j gate x slope mark (t-L) (t+(V+d)) p.1 then 1 else 0

include hk in
/-- One Gaussian mark in either direction at any regime of the capture
window. The route and the mark may share the same network field. -/
private theorem signalPair_rate (gate : ℝ) {d : ℝ} (hd : 0 ≤ d) (x slope : ℝ)
    (mark : LinkMark H R) (hp : 0 < (mark.variance : ℝ)) :
    Charge dep (fun p n => if dep.host r = dep.sender then 0 else min 1
        (signalLeg dep la c kn dep.sender (dep.host r) gate d x slope mark p n +
          signalLeg dep la c kn (dep.host r) dep.sender gate d x slope mark p n))
      (if dep.host r = dep.sender then 0 else
        projectedRisk Real.pi gate (releaseWindow cfg tp d) slope mark.variance x) := by
  by_cases hr : dep.host r = dep.sender
  · simp only [ite_eq_left hr]
    simpa only [ENNReal.ofReal_zero] using (Charge.const (dep := dep) (le_refl (0 : ℝ)))
  have he := (Real.exp_pos maxClockLogRate).le
  have hw : 0 ≤ L + E/dep.rate + (V+d) := add_nonneg
    (add_nonneg (mul_nonneg he (span_nonneg dep la c kn hk)) (div_nonneg he dep.rate_pos.le))
    (add_nonneg (mul_nonneg he hk.syncWin_pos.le) hd)
  let price := normalLeg slope gate x mark.variance
  have leg (i j : H) (hij : i ≠ j) :
      Charge dep (signalLeg dep la c kn i j gate d x slope mark) (price (L + E/dep.rate + (V+d))) :=
    signal_rate dep i j gate L (V+d) x slope mark hw price
      (normalLeg_nonneg _ _ _ _ hw)
      (fun hab => highSignal_normal i j _ mark hp gate x hij hab)
  simp only [ite_eq_right hr,releaseWindow_eq dep la c kn,projectedRisk_eq]
  simpa only [ENNReal.ofReal_one] using! (Charge.const (dep := dep) zero_le_one).min
    ((leg _ _ (Ne.symm hr)).add (leg _ _ hr))

include hk in
/-- Full-prior charge for both directions. The regime count applies
only once per window, regardless of the number of probe packets. -/
theorem beaconPaid_rate (gate : ℝ) {d : ℝ} (hd : 0 ≤ d) (y : ℝ) :
    Charge dep (beaconPaid dep la c kn r gate d y)
      (beaconAllowance dep la c kn r gate d y) := by
  refine signalPair_rate dep la c kn hk r gate hd (beaconOffset y) pop.beaconLoad.slope beaconMark ?_
  have h := support.positive pop.beaconLoad.sd (by simp [WorldPrior.positiveInputs])
  exact add_pos_of_pos_of_nonneg (mul_pos h h) (mul_self_nonneg _)

/-- A large beacon wait implies the static Gaussian test for the
active regime. No assumption about the phase at the send is needed. -/
theorem highBeacon_of_wait (i j : H) (p : U) {a b s gate y : ℝ} (hy : 0 < y)
    (hg : baseRtt (extractHyper p.1) i j ≤ gate) (hl : a ≤ s) (hu : s ≤ b)
    (hw : y < PathSample.beaconWait (extractHyper p.1) (extractDyn p.2) i j s) :
    highBeacon i j gate y a b p.1 := by
  let m := linkRegime (extractHyper p.1) i j s
  let l := pop.beaconLoad.intercept + pop.beaconLoad.slope *
    PathSample.xiPairNet (extractHyper p.1) i j + pop.beaconLoad.sd * p.1 (.linkBeaconAmpParam i j m)
  let t := Real.log pop.beaconPeriod.median + pop.beaconPeriod.logSd * p.1 (.linkBeaconPerG i j)
  have hc := support.beacon
  have h : y < pop.beaconCap * Real.exp l * Real.exp t := by
    refine hw.trans_le ?_
    unfold PathSample.beaconWait
    refine (mul_le_of_le_one_right (mul_nonneg (mul_nonneg hc.le (sigmoid_pos _).le)
      (PathSample.logNorm_pos _ _ _).le) (sub_le_self _ (Int.fract_nonneg _))).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sigmoid_le_exp l) hc.le)
      (Real.exp_pos t).le
  have hx := Real.log_lt_log hy h
  rw [Real.log_mul (mul_pos hc (Real.exp_pos l)).ne' (Real.exp_pos t).ne',
    Real.log_mul hc.ne' (Real.exp_pos l).ne',Real.log_exp,Real.log_exp] at hx
  refine ⟨hg,m,regime_mono i j p.1 hl,regime_mono i j p.1 hu,?_⟩
  dsimp only [beaconOffset,l,t] at hx ⊢
  linarith only [hx]


def failureOffset (h : ℝ) : ℝ :=
  pop.failure.intercept + (|pop.linkFailureMod| + |pop.channelFailureMod|) - h

def failureLeg (i j : H) (gate d : ℝ) (ceiling : Option ℝ) (p : U) (n : ℕ) : ℝ≥0∞ :=
  match ceiling with
  | none => 0
  | some h => signalLeg dep la c kn i j gate d (failureOffset h) pop.failure.slope
      (regimeMark .failure pop.failure.sd) p n

def failurePaid (gate d : ℝ) (ceiling : Option ℝ) (p : U) (n : ℕ) : ℝ≥0∞ :=
  if dep.host r = dep.sender then 0 else min 1
    (failureLeg dep la c kn dep.sender (dep.host r) gate d ceiling p n +
      failureLeg dep la c kn (dep.host r) dep.sender gate d ceiling p n)

def failureAllowance (gate d : ℝ) (ceiling : Option ℝ) : ℝ :=
  if dep.host r = dep.sender then 0 else failureRisk Real.pi gate (releaseWindow cfg tp d) ceiling

include hk in
theorem failurePaid_rate (gate : ℝ) {d : ℝ} (hd : 0 ≤ d) (ceiling : Option ℝ) :
    Charge dep (failurePaid dep la c kn r gate d ceiling)
      (failureAllowance dep la c kn r gate d ceiling) := by
  cases ceiling with
  | none =>
    unfold failurePaid
    simp only [failureLeg,add_zero,min_eq_right zero_le,ite_self,
      failureAllowance,failureRisk,show (s0 : ℝ) = 0 from rfl]
    simpa only [ENNReal.ofReal_zero] using (Charge.const (dep := dep) (le_refl (0 : ℝ)))
  | some h =>
    refine signalPair_rate dep la c kn hk r gate hd (failureOffset h) pop.failure.slope
      (regimeMark .failure pop.failure.sd) ?_
    have hσ := support.positive pop.failure.sd (by simp [WorldPrior.positiveInputs])
    exact mul_pos hσ hσ

omit pop support in
private theorem failure_logit_le (a b x y : ℝ) :
    a * Real.tanh x + b * Real.tanh y ≤ |a| + |b| := by
  have aux (c t : ℝ) : c * Real.tanh t ≤ |c| :=
    (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_of_le_one_right (abs_nonneg _) (abs_tanh_le_one t)))
  exact add_le_add (aux a x) (aux b y)

/-- The logit ceiling only needs to hold on a leg for which both storm
backlogs are zero. This implication works at an adaptive send time. -/
theorem failure_le_ceiling (i j : H) (p : U) (ct : Time) {s gate d : ℝ} {n : ℕ}
    (ceiling : Option ℝ) (hg : baseRtt (extractHyper p.1) i j ≤ gate)
    (hl : (unifiedWorld dep p).source.capture n - L ≤ s)
    (hu : s ≤ (unifiedWorld dep p).source.capture n + (V+d))
    (hp : failureLeg dep la c kn i j gate d ceiling p n < 1) :
    PathSample.macFailProb (extractHyper p.1) i j s ct 0 0 ≤ noRetryFloor ceiling := by
  have hc : 0 < pop.failureCap :=
    (support.fractions pop.failureCap (by simp [WorldPrior.fractions])).1
  cases ceiling with
  | none =>
    exact mul_le_of_le_one_right hc.le (sigmoid_lt_one _).le
  | some h =>
    let θ := extractHyper p.1
    let m := linkRegime θ i j s
    have small : failureOffset h + pop.failure.slope * PathSample.xiPairNet θ i j +
        pop.failure.sd * p.1 (.linkRegimeParam i j .failure m) < 0 := by
      refine lt_of_not_ge fun hbad => hp.not_ge ?_
      change 1 ≤ signalLeg dep la c kn i j gate d (failureOffset h) pop.failure.slope
        (regimeMark .failure pop.failure.sd) p n
      rw [signalLeg,ite_eq_left ⟨hg,m,regime_mono i j p.1 hl,regime_mono i j p.1 hu,hbad⟩]
    have mono : Monotone sigmoid := fun a b hab =>
      inv_anti₀ (add_pos zero_lt_one (Real.exp_pos _))
        (add_le_add le_rfl (Real.exp_le_exp.mpr (neg_le_neg hab)))
    rw [noRetryFloor,sigmoidK_eq]
    refine mul_le_mul_of_nonneg_left (mono ?_) hc.le
    simp only [lt_self_iff_false,ite_false,add_zero,mul_zero]
    unfold failureOffset at small
    linarith! only [small, failure_logit_le pop.linkFailureMod pop.channelFailureMod
      (PathSample.linkGP θ i j .failureAndDrop s) (PathSample.chGP θ ct)]

/-- Retain the original outage on precisely those frames where neither
direction needed the ordinary drop allowance. -/
def physicalResidual (d cut z : ℝ) (k width : ℕ) (p : U) (n : ℕ) : ℝ≥0∞ :=
  admissionResidual dep la c kn r d cut (.repeated z k width) p n - dropPaid dep la c kn r d cut z p n

/-- Only exposed frames need the second packet test. The minimum
keeps the original allowance when the two risks overlap. -/
def screenedPaid (d cut z y : ℝ) (k width : ℕ) (p : U) (n : ℕ) : ℝ≥0∞ :=
  let exposed := dropPaid dep la c kn r d cut z p n
  min exposed (dropPaid dep la c kn r d cut y p n +
    extremeCharge dep la c kn r d (.repeated y k width) p n * exposed)

include hk in
theorem screenedPaid_rate [Fintype H] {d β y α : ℝ} (hd : 0 ≤ d) (cut z : ℝ)
    (hβ : 0 ≤ β) (hy : 0 ≤ y) (hα : 0 ≤ α) (k width : ℕ) :
    Charge dep (screenedPaid dep la c kn r d cut z y k width)
      (screenedDropShare cfg tp r Real.pi d cut z β y α k width) := by
  have exposed := dropPaid_rate dep la c kn hk r hd cut z hβ
  have rare := dropPaid_rate dep la c kn hk r hd cut y hα
  refine exposed.min (rare.add (extremeCharge_mul dep la c kn hk r
    (z := .repeated y k width) hd hy exposed ?_))
  intro ω ω' he hw
  funext n
  unfold dropPaid legCharge
  rw [hw,he]

/-- Use the stricter private test only on exposed frames. In either
case the remaining outage needs k+1 physical obstructions. -/
def screenedResidual (d cut z y : ℝ) (k width : ℕ) (p : U) (n : ℕ) : ℝ≥0∞ :=
  let active := if dropPaid dep la c kn r d cut z p n = 0 then z else y
  physicalResidual dep la c kn r d cut active k width p n

private theorem dropPaid_one {d cut z : ℝ} {p : U} {n : ℕ}
    (he : dropPaid dep la c kn r d cut z p n ≠ 0) :
    dropPaid dep la c kn r d cut z p n = 1 := by
  unfold dropPaid legCharge at *
  dsimp only at *
  split_ifs at * <;> simp_all only [add_zero,zero_add,min_self,min_eq_right zero_le,
    min_eq_left (le_add_right (le_refl (1 : ℝ≥0∞))), ne_eq,not_true_eq_false]

private theorem admission_le_one (d cut : ℝ) (z : MarkBudget ℝ) (p : U) (n : ℕ) :
    admissionResidual dep la c kn r d cut z p n ≤ 1 := by
  unfold admissionResidual filteredFailure remainingFailure
  split_ifs <;> first | exact le_rfl | exact zero_le

theorem screenedResidual_le_one (d cut z y : ℝ) (k width : ℕ) (p : U) (n : ℕ) :
    screenedResidual dep la c kn r d cut z y k width p n ≤ 1 :=
  le_trans tsub_le_self (admission_le_one dep la c kn r _ _ _ p n)

private theorem admission_screen (d cut z y : ℝ) (k width : ℕ) (p : U) (n : ℕ) :
    admissionResidual dep la c kn r d cut (.repeated z k width) p n ≤
      screenedPaid dep la c kn r d cut z y k width p n + screenedResidual dep la c kn r d cut z y k width p n := by
  unfold screenedResidual
  by_cases he : dropPaid dep la c kn r d cut z p n = 0
  · simp only [he,ite_true,physicalResidual,tsub_zero]
    exact le_add_left le_rfl
  rw [ite_eq_right he]
  have h := dropPaid_one dep la c kn r he
  unfold screenedPaid
  dsimp only
  rw [h,mul_one,← min_add_add_right]
  have hu := admission_le_one dep la c kn r d cut (.repeated z k width) p n
  refine le_min (le_add_right hu) ?_
  by_cases hp : extremeRun dep la c kn p r d (.repeated y k width) n
  · rw [extremeCharge,ite_eq_left hp]
    exact le_add_right (le_add_left hu)
  rw [extremeCharge,ite_eq_right hp,add_zero,physicalResidual]
  refine le_trans ?_ le_add_tsub
  unfold admissionResidual filteredFailure
  rw [ite_eq_right hp]
  split_ifs <;> first | exact le_rfl | exact zero_le

section Rate
variable (δ cut z β y α : Fin R → ℝ) (k width : Fin R → ℕ)

/-- Demanding more disjoint failures or a longer span can only reduce
the residual rate. The private charge is accounted for separately. -/
theorem physicalRate_antitone {l wider : Fin R → ℕ}
    (hkl : ∀ j, k j ≤ l j) (hw : ∀ j, width j ≤ wider j) :
    frameRate dep (fun j => screenedResidual dep la c kn j (δ j) (cut j) (z j) (y j) (l j) (wider j)) ≤
      frameRate dep (fun j => screenedResidual dep la c kn j (δ j) (cut j) (z j) (y j) (k j) (width j)) := by
  refine frameRate_mono dep fun j ω n => tsub_le_tsub_right ?_ _
  let a := if dropPaid dep la c kn j (δ j) (cut j) (z j) ω n = 0 then z j else y j
  change admissionResidual dep la c kn j (δ j) (cut j) (.repeated a (l j) (wider j)) ω n ≤
    admissionResidual dep la c kn j (δ j) (cut j) (.repeated a (k j) (width j)) ω n
  unfold admissionResidual filteredFailure
  split
  · by_cases he : extremeRun dep la c kn ω j (δ j) (.repeated a (k j) (width j)) n
    · have hl : extremeRun dep la c kn ω j (δ j) (.repeated a (l j) (wider j)) n := by
        obtain ⟨m,hm,h⟩ := he
        exact ⟨m,hm,windowBad_mono dep la c kn ω j n _ _ (hkl j) (hw j) h⟩
      rw [ite_eq_left hl]
      exact zero_le
    rw [ite_eq_right he]
    split <;> first | exact le_rfl | exact zero_le
  exact le_rfl

/-- Combine the propagation and private draw charges with a bound
on the remaining physical failures. -/
def withPhysicalRate (pairs : ℕ) (remaining : ℝ≥0∞) :=
  ENNReal.ofReal (speakerMean fun j =>
    admissionShare cfg tp j Real.pi (δ j) (cut j) (.repeated (z j) (k j) (width j)) pairs) +
  (ENNReal.ofReal (speakerMean fun j =>
      screenedDropShare cfg tp j Real.pi (δ j) (cut j) (z j) (β j) (y j) (α j) (k j) (width j)) +
    remaining)

def physicalShare (pairs : ℕ) :=
  withPhysicalRate dep la c kn δ cut z β y α k width pairs
    (frameRate dep (fun j => screenedResidual dep la c kn j (δ j) (cut j) (z j) (y j) (k j) (width j)))

include hk in
/-- The ordinary loss charge is unconditional. The residual is a
joint event on the same frame, including late deliveries. -/
theorem attemptShare_le_physical [Fintype H] (hR : 0 < R) (hd : ∀ j, 0 < δ j)
    (hβ : ∀ j, 0 ≤ β j) (hy : ∀ j, 0 ≤ y j) (hα : ∀ j, 0 ≤ α j) (pairs : ℕ) :
    attemptShare dep la c kn δ cut (fun j => .repeated (z j) (k j) (width j)) pairs ≤
      physicalShare dep la c kn δ cut z β y α k width pairs := by
  have hb := Charge.mean hR fun j =>
    screenedPaid_rate dep la c kn hk j (hd j).le (cut j) (z j) (hβ j) (hy j) (hα j) (k j) (width j)
  refine add_le_add le_rfl (Charge.split_rate (g := fun ω n => (R : ℝ≥0∞)⁻¹ *
      ∑ j, screenedResidual dep la c kn j (δ j) (cut j) (z j) (y j) (k j) (width j) ω n)
    (y := fun ω n => (R : ℝ≥0∞)⁻¹ *
      ∑ j, admissionResidual dep la c kn j (δ j) (cut j) (.repeated (z j) (k j) (width j)) ω n) hb ?_)
  intro ω n
  rw [← mul_add,← sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
    admission_screen dep la c kn j (δ j) (cut j) (z j) (y j) (k j) (width j) ω n) zero_le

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

theorem clock_duration (i : H) {a b y : ℝ} (hy : 0 ≤ y)
    (hr : ((W).clock i).read b - ((W).clock i).read a ≤ y) : b-a ≤ E*y := by
  rcases le_total a b with hab|hab
  · have h := mul_le_mul_of_nonneg_left
      ((unifiedWorld_clock_sub_bounds dep p i hab).1.trans hr) (Real.exp_pos maxClockLogRate).le
    rwa [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul] at h
  exact (sub_nonpos.mpr hab).trans (mul_nonneg (Real.exp_pos _).le hy)

include hk in
theorem send_bounds {n : ℕ} {t : Time}
    (hl : searchLeft dep la c kn r .admission (rs ((W).source.capture n)) ≤ rs t)
    (hu : rs t ≤ searchRight dep la c kn r .admission (rs ((W).source.capture n))) :
    (W).source.capture n - L ≤ t ∧ t ≤ (W).source.capture n + V := by
  have ha : rs ((W).source.capture n) - span tp ≤ rs t := (le_max_right ..).trans hl
  have hb : rs t ≤ rs ((W).source.capture n) + kn.syncWin := hu.trans (min_le_right ..)
  have hl' := clock_duration dep p dep.sender (a := t) (b := (W).source.capture n)
    (span_nonneg dep la c kn hk) (by linarith only [ha])
  have hu' := clock_duration dep p dep.sender (a := (W).source.capture n) (b := t)
    hk.syncWin_pos.le (by linarith only [hb])
  exact ⟨by linarith only [hl'],by linarith only [hu']⟩

/-- A bounded exchange with a physical obstacle after ordinary
drops have been accounted for. -/
def physicalAttempt (d z x : ℝ) (mac : Option ℝ := none) : Prop :=
  ∃ k t q, x < rs t ∧ rs t ≤ x + (tp).tick ∧
    sent dep la c kn p dep.sender (dep.host r) isPingMsg k t q ∧
    ¬extreme dep.sender (dep.host r) q (.screen z mac) p ∧
    (physicalObstacle dep p dep.sender (dep.host r) t q d ∨
      ∃ a, (W).network.deliver dep.sender (dep.host r) t q = some a ∧ a-t ≤ d ∧
      ∃ j b v, k < j ∧ a ≤ b ∧ rh b ≤ rh a + (tp).tick ∧
        firstReplyTimer (unifiedTightSolution dep la c kn) (W) la (dep.host r) k j a ∧
        sent dep la c kn p (dep.host r) dep.sender isPongMsg j b v ∧
        ¬extreme (dep.host r) dep.sender v (.screen z mac) p ∧
        physicalObstacle dep p (dep.host r) dep.sender b v (d-(a-t)))

include hk in
theorem physical_of_retry {d cut z x : ℝ} {mac : Option ℝ} {n : ℕ} (hf : Fits tp d)
    (hr : dep.host r ≠ dep.sender) (hg : baseRtt (extractHyper p.1) dep.sender (dep.host r) ≤ min d cut)
    (hpaid : dropPaid dep la c kn r d cut z p n < 1)
    (hl : searchLeft dep la c kn r .admission (rs ((W).source.capture n)) ≤ x)
    (hu : x + attemptSpan tp d ≤ searchRight dep la c kn r .admission (rs ((W).source.capture n)))
    (h : retryObstacle dep la c kn p r d z x mac) :
    physicalAttempt dep la c kn r p d z x mac := by
  rw [dropPaid,ite_eq_right hr,min_lt_iff] at hpaid
  have hsum := hpaid.resolve_left (lt_irrefl _)
  obtain ⟨k,t,q,ht,ht',hs,he,hw⟩ := h
  refine ⟨k,t,q,ht,ht',hs,he,?_⟩
  rcases hw with ho|⟨a,ha,hd,j,b,v,hj,hab,hb,hfirst,hpong,hv,ho⟩
  · have ht'' := ht'.trans ((add_le_add_right (span_ge dep la c kn hk hf.nonneg) x).trans hu)
    obtain ⟨hl',hu'⟩ := send_bounds dep la c kn hk r p (hl.trans ht.le) ht''
    exact .inl (physical_of_service dep la c kn p hg hl' hu'
      ((le_add_right le_rfl).trans_lt hsum) le_rfl ho)
  obtain ⟨hta,htb,hbu⟩ := reply_inside dep la c kn p r ht' ha hd hab hb
  obtain ⟨hl',hu'⟩ := send_bounds dep la c kn hk r p
    (hl.trans (ht.le.trans htb)) (hbu.trans hu)
  rw [baseRtt_symm] at hg
  exact .inr ⟨a,ha,hd,j,b,v,hj,hab,hb,hfirst,hpong,hv,
    physical_of_service dep la c kn p hg hl' hu'
      ((le_add_left le_rfl).trans_lt hsum) (sub_le_self d (sub_nonneg.mpr hta)) ho⟩

include hk in
/-- A nonzero residual identifies at least k+1 disjoint attempts in
one open probe interval. Each has a physical obstacle on a real ping or its first
eligible reply, even after paying for private draws and ordinary drops. -/
theorem physicalResidual_witness {d cut z : ℝ} {n k width : ℕ} (hf : Fits tp d)
    (hp : physicalResidual dep la c kn r d cut z k width p n ≠ 0) :
    dep.host r ≠ dep.sender ∧ baseRtt (extractHyper p.1) dep.sender (dep.host r) ≤ min d cut ∧
    failedCell dep la c kn p r .admission n d k width (fun x => physicalAttempt dep la c kn r p d z x) := by
  have hlt : dropPaid dep la c kn r d cut z p n <
      admissionResidual dep la c kn r d cut (.repeated z k width) p n :=
    tsub_pos_iff_lt.mp (pos_iff_ne_zero.mpr hp)
  obtain ⟨hr,hg,hcell⟩ :=
    admissionResidual_retry_witness dep la c kn hk p r hf (ne_of_gt (zero_le.trans_lt hlt))
  have hpaid : dropPaid dep la c kn r d cut z p n < 1 := hlt.trans_le (by
    unfold admissionResidual filteredFailure remainingFailure
    split_ifs <;> first | exact le_rfl | exact zero_le)
  refine ⟨hr,hg,failedCell_map dep la c kn p r hcell ?_⟩
  exact fun _ hl hu h => physical_of_retry dep la c kn hk r p hf hr hg hpaid hl hu h

/-- Which busy queues are paid directly, leaving the other causes
for the physical failure test. This choice is internal to the proof. -/
inductive ProbeScreen where
  | outage
  | mac
  | fifo
  | hosts
  | storms
  deriving DecidableEq

def ProbeScreen.stalls : ProbeScreen → Bool
  | .outage => false
  | _ => true

def ProbeScreen.fifoPaid : ProbeScreen → Bool
  | .fifo | .hosts | .storms => true
  | _ => false

def ProbeScreen.hostsPaid : ProbeScreen → Bool
  | .hosts | .storms => true
  | _ => false

/-- A physical obstruction at s, with no reference to the controller's
chosen send time or packet index. For storm loss, s is the departure
from the host. The shared medium is sampled at the corresponding
sender reference time, just as in lossInputsAt. For a slow packet,
s is the time of transmission. With FIFO exposure paid, a late release
requires a late host. A timely host passing through an empty FIFO has
zero link wait, and its MAC queue must also be clear at release.
With both host queues paid, any nonnegative deadline missed by a
delivered packet was already missed on arrival at the kernel.
With storms paid, either the reference time is too late, or
the storm queues are empty when a late packet samples them. -/
def obstructionAt (i j : H) (z δ : ℝ) (s : Time) (screen : ProbeScreen := .outage)
    (mac : Option ℝ := none) : Prop :=
  let θ := extractHyper p.1
  let ω := extractDyn p.2
  let ct := s + PathSample.baseSplit θ ω i dep.sender * PathSample.baseRtt θ i dep.sender
  let rel := PathSample.released θ ω i j s
  let lv := PathSample.leaves θ ω i s
  if screen = .storms then
    δ < ct - s ∨ 0 < Processes.backlog (PathSample.outage θ ω i j) s ∨
      (lv = s ∧ rel = s ∧ Processes.backlog (PathSample.macHolPaused θ ω i j) s = 0 ∧
        Processes.backlog (PathSample.mediumStorm θ ω i) s = 0 ∧
        Processes.backlog (PathSample.channelStorm θ ω) ct = 0 ∧
        ∃ q a, ¬extreme i j q (.screen z mac) p ∧ (W).network.deliver i j s q = some a ∧ δ < a-s ∧
          δ < PathSample.reaches θ ω dep i j s q - s)
  else
    0 < Processes.backlog (PathSample.outage θ ω i j) s ∨
      ((0 < Processes.backlog (PathSample.mediumStorm θ ω i) s ∨
        0 < Processes.backlog (PathSample.channelStorm θ ω) ct) ∧
        0 < Processes.backlog (PathSample.stormLoss θ ω i j) s) ∨
      (δ < rel - s ∧ (screen.fifoPaid = true → δ < lv - s) ∧ (screen = .hosts → δ < 0)) ∨
      (rel - s ≤ δ ∧ ((screen.stalls = true → Processes.backlog (PathSample.macHolPaused θ ω i j) rel = 0) ∧
          (screen.fifoPaid = true → rel = lv)) ∧
        ∃ q a, ¬extreme i j q (.screen z mac) p ∧ (W).network.deliver i j s q = some a ∧ δ < a-s ∧
          (screen = .hosts → rel = s ∧ δ < PathSample.reaches θ ω dep i j s q - s))

/-- Look for one obstruction in either direction. The forward share
is a free parameter of the analysis and can depend on the route. -/
def routeObstacle (z d forward : ℝ) (s : Time) (screen : ProbeScreen := .outage)
    (mac : Option ℝ := none) : Prop :=
  obstructionAt dep p dep.sender (dep.host r) z forward s screen mac ∨
    obstructionAt dep p (dep.host r) dep.sender z (d-forward) s screen mac

/-- On the complete screen the sending host and link FIFO are
clear at transmission. The departure and release checks then share
the send deadline. Partial screens retain their separate bounds. -/
def ProbeScreen.departureEnd (screen : ProbeScreen) (send other : ℝ) : ℝ :=
  if screen = .storms then send else other

/-- The sending host needs an empty queue at transmission and the
receiving host at the delivery deadline. The two windows can differ
because a reply uses the time left after the actual ping delay. -/
def queuesClear (i j : H) (x y endFifo sendEnd receiveStart : ℝ) (screen : ProbeScreen) : Prop :=
  (∀ u, x < rs u → rs u ≤ screen.departureEnd sendEnd y → screen.stalls = true →
    Processes.backlog (PathSample.macHolPaused (extractHyper p.1) (extractDyn p.2) i j) u = 0) ∧
  (∀ u, x < rs u → rs u ≤ screen.departureEnd sendEnd endFifo → screen.fifoPaid = true →
    Processes.backlog (PathSample.linkPaused (extractHyper p.1) (extractDyn p.2) i j) u = 0) ∧
  ((∀ u, x < rs u → rs u ≤ sendEnd → screen.hostsPaid = true →
    Processes.backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) i) u = 0) ∧
   (∀ u, receiveStart < rs u → rs u ≤ y → screen.hostsPaid = true →
    Processes.backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) j) u = 0)) ∧
  (∀ u, x < rs u → rs u ≤ sendEnd → screen = .storms →
    Processes.backlog (PathSample.mediumStorm (extractHyper p.1) (extractDyn p.2) i) u = 0) ∧
  (∀ u, x < rs u → rs u ≤ y → screen = .storms →
    Processes.backlog (PathSample.channelStorm (extractHyper p.1) (extractDyn p.2)) u = 0)

/-- FIFO order makes a pause harmless if the receiver has drained its
queue by the deadline, even when the packet arrived during the pause. -/
private theorem late_at_kernel {i j : H} {t a δ : ℝ} {q : ℕ}
    (ha : (W).network.deliver i j t q = some a) (hlate : δ < a-t)
    (hc : Processes.backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) j) (t+δ) = 0) :
    δ < PathSample.reaches (extractHyper p.1) (extractDyn p.2) dep i j t q - t := by
  by_contra! h
  have he : PathSample.observed (extractHyper p.1) (extractDyn p.2) dep i j t q ≤
      t + δ + Processes.backlog (PathSample.hostPaused (extractHyper p.1) (extractDyn p.2) j) (t+δ) :=
    Processes.handledAt_mono (switchedCox_tame ..) (switchedCox_monotone ..)
      (sub_le_iff_le_add'.mp h)
  rw [hc,add_zero] at he
  change PathSample.delivery (extractHyper p.1) (extractDyn p.2) dep i j t q = some a at ha
  unfold PathSample.delivery at ha
  split at ha
  · contradiction
  rw [Option.some.injEq] at ha
  exact hlate.not_ge (sub_le_iff_le_add'.mpr (ha.ge.trans he))

/-- If propagation reaches the reference point in time, both storm
checks are inside the slot. A loss then needs an outage. Any surviving
late delivery is late at the kernel with all these queues empty. -/
private theorem point_after_storms {mac : Option ℝ} {i j : H} {t x y f d δ z m l : ℝ} {q : ℕ}
    (ho : physicalObstacle dep p i j t q d) (he : ¬extreme i j q (.screen z mac) p)
    (hd : 0 ≤ d) (hδ : δ ≤ d) (hl : x < rs t)
    (hsend : rs t ≤ m) (hend : l < rs (t+d))
    (hu : ∀ s, t ≤ s → s-t ≤ d → rs s ≤ y)
    (hc : queuesClear dep p i j x y f m l .storms) :
    obstructionAt dep p i j z δ t .storms mac := by
  let θ := extractHyper p.1
  let ω := extractDyn p.2
  let ct := t + PathSample.baseSplit θ ω i dep.sender * PathSample.baseRtt θ i dep.sender
  have hlv : PathSample.leaves θ ω i t = t :=
    add_eq_left.mpr (hc.2.2.1.1 t hl hsend rfl)
  have hrel : PathSample.released θ ω i j t = t := by
    rw [PathSample.released,hlv]
    exact add_eq_left.mpr (hc.2.1 t hl hsend rfl)
  have htct : t ≤ ct := le_add_of_nonneg_right (mul_nonneg
    (PathSample.baseSplit_pos θ ω i dep.sender).le (PathSample.baseRtt_nonneg θ i dep.sender))
  by_cases hct : δ < ct - t
  · exact .inl hct
  have hm := hc.2.2.2.1 t hl hsend rfl
  have hch := hc.2.2.2.2 ct (hl.trans_le (((W).clock dep.sender).strictMono.monotone htct))
    (hu ct htct ((le_of_not_gt hct).trans hδ)) rfl
  rcases ho with hout|hs|hr|⟨a,ha,hlate⟩
  · refine .inr (.inl ?_)
    rw [← hrel]
    exact of_decide_eq_true hout
  · have hbad : (0 < Processes.backlog (PathSample.mediumStorm θ ω i) (PathSample.leaves θ ω i t) ∨
        0 < Processes.backlog (PathSample.channelStorm θ ω) (PathSample.channelTime θ ω dep i t)) ∧
        0 < Processes.backlog (PathSample.stormLoss θ ω i j) (PathSample.leaves θ ω i t) :=
      of_decide_eq_true hs
    have hv : PathSample.channelTime θ ω dep i t = ct := by
      rw [PathSample.channelTime,hlv]
    rw [hlv,hv,hm,hch] at hbad
    exact ((lt_irrefl (0 : ℝ)) (hbad.1.elim id id)).elim
  · change d < PathSample.released θ ω i j t - t at hr
    rw [hrel,sub_self] at hr
    exact (hr.not_ge hd).elim
  refine .inr (.inr ⟨hlv,hrel,hc.1 t hl hsend rfl,hm,hch,q,a,he,ha,hδ.trans_lt hlate,?_⟩)
  exact hδ.trans_lt (late_at_kernel dep p ha hlate
    (hc.2.2.1.2 _ hend (hu _ (le_add_of_nonneg_right hd) (add_sub_cancel_left ..).le) rfl))

private theorem point_of_obstacle {mac : Option ℝ} {i j : H} {t x y f d δ z m l : ℝ} {q : ℕ} {screen : ProbeScreen}
    (ho : physicalObstacle dep p i j t q d) (he : ¬extreme i j q (.screen z mac) p)
    (hd : 0 ≤ d) (hδ : δ ≤ d) (hl : x < rs t)
    (hsend : rs t ≤ m) (hend : l < rs (t+d))
    (hu : ∀ s, t ≤ s → s-t ≤ d → rs s ≤ y)
    (huF : ∀ s, t ≤ s → s-t ≤ d → rs s ≤ f) (hc : queuesClear dep p i j x y f m l screen) :
    ∃ s, x < rs s ∧ rs s ≤ y ∧ obstructionAt dep p i j z δ s screen mac := by
  let lv := PathSample.leaves (extractHyper p.1) (extractDyn p.2) i t
  let rel := PathSample.released (extractHyper p.1) (extractDyn p.2) i j t
  have ht := hu t le_rfl (by rw [sub_self]; exact hd)
  by_cases hs : screen = .storms
  · subst screen
    exact ⟨t,hl,ht,point_after_storms dep p ho he hd hδ hl hsend hend hu hc⟩
  simp only [queuesClear,ProbeScreen.departureEnd,ite_eq_right hs] at hc
  simp only [obstructionAt,ite_eq_right hs]
  have hlv : t ≤ lv := le_add_of_nonneg_right (backlog_nonneg _ _)
  have hrel : lv ≤ rel := le_add_of_nonneg_right (backlog_nonneg _ _)
  have h₁ := hl.trans_le (((W).clock dep.sender).strictMono.monotone hlv)
  have prompt (hs : screen = .hosts) : lv = t := by
    change t + _ = t
    rw [hc.2.2.1.1 t hl hsend (congrArg ProbeScreen.hostsPaid hs),add_zero]
  have free (htime : lv - t ≤ δ) (hs : screen.fifoPaid = true) : rel = lv := by
    have hb := hc.2.1 lv h₁ (huF lv hlv (htime.trans hδ)) hs
    change lv + _ = lv
    rw [hb,add_zero]
  by_cases hr : δ < rel - t
  · have late (hs : screen.fifoPaid = true) : δ < lv - t := by
      by_contra! h
      exact hr.not_ge (by rw [free h hs]; exact h)
    refine ⟨t,hl,ht,.inr (.inr (.inl ⟨hr,late,fun hs => ?_⟩))⟩
    have h := late (congrArg ProbeScreen.fifoPaid hs)
    rwa [prompt hs,sub_self] at h
  have h₂ := h₁.trans_le (((W).clock dep.sender).strictMono.monotone hrel)
  have h₃ := hu rel (hlv.trans hrel) ((le_of_not_gt hr).trans hδ)
  rcases ho with hout|hs|hr'|⟨a,ha,hlate⟩
  · exact ⟨rel,h₂,h₃,.inl (of_decide_eq_true hout)⟩
  · exact ⟨lv,h₁,(((W).clock dep.sender).strictMono.monotone hrel).trans h₃,
      .inr (.inl (of_decide_eq_true hs))⟩
  · exact (hr (hδ.trans_lt hr')).elim
  have noFifo := free ((sub_le_sub_right hrel _).trans (le_of_not_gt hr))
  refine ⟨t,hl,ht,.inr (.inr (.inr ⟨le_of_not_gt hr,⟨hc.1 rel h₂ h₃,noFifo⟩,
    q,a,he,ha,hδ.trans_lt hlate,fun hs =>
      ⟨(noFifo (congrArg ProbeScreen.fifoPaid hs)).trans (prompt hs),?_⟩⟩))⟩
  exact hδ.trans_lt (late_at_kernel dep p ha hlate (hc.2.2.1.2 _ hend
    (hu _ (le_add_of_nonneg_right hd) (add_sub_cancel_left ..).le) (congrArg ProbeScreen.hostsPaid hs)))

private theorem slot_end {x t s d : ℝ} (hu : rs t ≤ x + (tp).tick)
    (ht : t ≤ s) (hs : s-t ≤ d + E*(tp).tick) :
    rs s ≤ x + attemptSpan tp d := by
  have hb := (unifiedWorld_clock_sub_bounds dep p dep.sender ht).2.trans
    (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le)
  change rs s ≤ x + ((tp).tick + (roundTrip tp d + (tp).tick))
  rw [rtt_eq]
  linarith only [hu,hb]

/-- The ping used a-t of the round trip. The responder waits b-a,
so the reply deadline is at least d seconds after sending the ping. -/
private theorem reply_deadline_after {t x a b d : ℝ} (hl : x < rs t)
    (hab : a ≤ b) (hd : 0 ≤ d) :
    x + replyDeadlineStart d < rs (b + (d - (a-t))) := by
  have htime : d ≤ b + (d - (a-t)) - t := by linarith only [hab]
  have ht := (unifiedWorld_clock_sub_bounds dep p dep.sender
    (sub_nonneg.mp (hd.trans htime))).1
  have h := (mul_le_mul_of_nonneg_left htime (Real.exp_pos _).le).trans ht
  rw [replyDeadlineStart,maxClockLogRateK_eq]
  change x + D * d < _
  linarith only [hl,h]

include hk in
theorem obstacle_of_attempt {mac : Option ℝ} {d z x forward : ℝ} {screen : ProbeScreen} (hf : Fits tp d)
    (hforward : forward ≤ d) (h : physicalAttempt dep la c kn r p d z x mac)
    (hc : queuesClear dep p dep.sender (dep.host r) x (x + attemptSpan tp d) (x + replyLag tp d)
      (x + (tp).tick) x screen)
    (hc' : queuesClear dep p (dep.host r) dep.sender x (x + attemptSpan tp d) (x + attemptSpan tp d)
      (x + attemptSpan tp d) (x + replyDeadlineStart d) screen) :
    ∃ s, x < rs s ∧ rs s ≤ x + attemptSpan tp d ∧ routeObstacle dep r p z d forward s screen mac := by
  obtain ⟨_,t,q,hl,hu,_,he,ho⟩ := h
  have ht := tightParams_tick_pos dep la c hk.syncUpdatePeriod_pos
  have hu' (s) (hs : t ≤ s) (hd : s-t ≤ d) : rs s ≤ x + attemptSpan tp d :=
    slot_end dep la c kn p hu hs (hd.trans (le_add_of_nonneg_right
      (mul_nonneg (Real.exp_pos _).le ht.le)))
  have ping (s) (hs : t ≤ s) (hd : s-t ≤ d) : rs s ≤ x + replyLag tp d := by
    have hb := (unifiedWorld_clock_sub_bounds dep p dep.sender hs).2.trans
      (mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le)
    rw [replyLag,maxClockLogRateK_eq]
    change rs s ≤ x + (E*d + (tp).tick)
    linarith only [hu,hb]
  have first {v : ℝ} (hn : 0 ≤ v) (hv : v ≤ d) (hsplit : forward ≤ v)
      (ho : physicalObstacle dep p dep.sender (dep.host r) t q v) :
      ∃ s, x < rs s ∧ rs s ≤ x + attemptSpan tp d ∧ routeObstacle dep r p z d forward s screen mac := by
    have hend := hl.trans_le (((W).clock dep.sender).strictMono.monotone
      (show t ≤ t + v from le_add_of_nonneg_right hn))
    obtain ⟨s,hs,hy,hw⟩ := point_of_obstacle dep p ho he hn hsplit hl hu hend
      (fun s h hu => hu' s h (hu.trans hv)) (fun s h hu => ping s h (hu.trans hv)) hc
    exact ⟨s,hs,hy,.inl hw⟩
  rcases ho with h|⟨a,ha,hd,_,b,v,_,hab,hb,_,_,hv,hr⟩
  · exact first hf.nonneg le_rfl hforward h
  obtain ⟨hta,htb,hbu⟩ := reply_inside dep la c kn p r hu ha hd hab hb
  by_cases h : forward < a-t
  · have hreach := (W).network.reach_mem _ _ _ _ _ ha
    have hpos := sub_pos.mpr (hreach.1.trans_le hreach.2)
    exact first (le_max_left ..) (max_le hf.nonneg hforward) (le_max_right ..)
      (.inr (.inr (.inr ⟨a,ha,max_lt hpos h⟩)))
  have hwait := clock_duration dep p (dep.host r) ht.le (sub_le_iff_le_add'.mpr hb)
  have hres := sub_le_sub_left (le_of_not_gt h) d
  have reply (s) (hbs : b ≤ s) (hstep : s-b ≤ d-(a-t)) : rs s ≤ x + attemptSpan tp d :=
    slot_end dep la c kn p hu (hta.trans (hab.trans hbs)) (by linarith only [hwait,hstep])
  obtain ⟨s,hs,hy,hw⟩ := point_of_obstacle dep p hr hv (sub_nonneg.mpr hd) hres
    (hl.trans_le htb) hbu (reply_deadline_after dep p hl hab hf.nonneg) reply reply hc'
  exact ⟨s,hs,hy,.inr hw⟩

include hk in
/-- The residual in both comparisons requires a probe interval with more than
k disjoint intervals hit by the physical process. The conclusion
does not use any sender or receiver decision. -/
theorem physicalResidual_cell {d cut z : ℝ} {n k width : ℕ} (hf : Fits tp d)
    (hp : physicalResidual dep la c kn r d cut z k width p n ≠ 0) {forward : ℝ} (hforward : forward ≤ d) :
    failedCell dep la c kn p r .admission n d k width fun x =>
      ∃ s, x < rs s ∧ rs s ≤ x + attemptSpan tp d ∧ routeObstacle dep r p z d forward s := by
  obtain ⟨_,_,hc⟩ := physicalResidual_witness dep la c kn hk r p hf hp
  refine failedCell_map dep la c kn p r hc ?_
  exact fun _ _ _ h => obstacle_of_attempt dep la c kn hk r p hf hforward h
    (by simp [queuesClear,ProbeScreen.stalls,ProbeScreen.fifoPaid,ProbeScreen.hostsPaid])
    (by simp [queuesClear,ProbeScreen.stalls,ProbeScreen.fifoPaid,ProbeScreen.hostsPaid])

/-- A test on the world path. Only the clocks, capture times, route
and physical packet fields are read. No policy, sent log or actual
packet index is needed. Every split of the delivery budget between
the legs must admit a probe interval with enough disjoint obstructions. -/
def obstructed (d cut z : ℝ) (k width n : ℕ) : Prop :=
  dep.host r ≠ dep.sender ∧ baseRtt (extractHyper p.1) dep.sender (dep.host r) ≤ min d cut ∧
    ∀ forward ≤ d, failedCell dep la c kn p r .admission n d k width fun x =>
      ∃ s, x < rs s ∧ rs s ≤ x + attemptSpan tp d ∧ routeObstacle dep r p z d forward s

include hk in
theorem physicalResidual_obstructed {d cut z : ℝ} {n k width : ℕ} (hf : Fits tp d)
    (hp : physicalResidual dep la c kn r d cut z k width p n ≠ 0) :
    obstructed dep la c kn r p d cut z k width n := by
  obtain ⟨hr,hg,_⟩ := physicalResidual_witness dep la c kn hk r p hf hp
  exact ⟨hr,hg,fun _ h => physicalResidual_cell dep la c kn hk r p hf hp h⟩

private theorem obstructionAt_mono {i j : H} {y z δ : ℝ} {s : Time} (hy : y ≤ z)
    (h : obstructionAt dep p i j y δ s) : obstructionAt dep p i j z δ s := by
  rcases h with h|h|h|⟨hrel,hc,q,a,hq,ha,ht⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  refine .inr (.inr (.inr ⟨hrel,hc,q,a,fun e => hq ?_,ha,ht⟩))
  have he := Real.exp_le_exp.mpr (neg_le_neg hy)
  have hm : macCut (.retry z) ≤ macCut (.retry y) :=
    max_le_max he (le_refl (min 1 (macExhaustionK pop.failureCap)))
  exact e.imp (fun h => h.trans_le hm) (fun h =>
    h.imp (fun h => h.trans_le he) (fun h => h.imp (hy.trans_lt ·) (hy.trans_lt ·)))

include hk in
/-- A stricter second packet test leaves the original world event
unchanged as an upper bound, including the bound on late deliveries. -/
theorem screenedResidual_obstructed {d cut z y : ℝ} {n k width : ℕ}
    (hf : Fits tp d) (hy : y ≤ z) (hp : screenedResidual dep la c kn r d cut z y k width p n ≠ 0) :
    obstructed dep la c kn r p d cut z k width n := by
  let a := if dropPaid dep la c kn r d cut z p n = 0 then z else y
  have ha : a ≤ z := by
    unfold a
    split <;> first | exact le_rfl | exact hy
  obtain ⟨hr,hg,h⟩ := physicalResidual_obstructed dep la c kn hk r p (z := a) hf hp
  refine ⟨hr,hg,fun u hu => failedCell_map dep la c kn p r (h u hu) ?_⟩
  rintro x _ _ ⟨s,hl,hu,ho⟩
  exact ⟨s,hl,hu,ho.imp (obstructionAt_mono dep p ha) (obstructionAt_mono dep p ha)⟩

include hk in
/-- The second threshold changes only the explicit private and drop
allowances in the comparison using this world event. Its rate is open. -/
theorem physicalRate_le_obstructed (δ cut z y : Fin R → ℝ) (k width : Fin R → ℕ)
    (hf : ∀ j, Fits tp (δ j)) (hy : ∀ j, y j ≤ z j) :
    frameRate dep (fun j => screenedResidual dep la c kn j (δ j) (cut j) (z j) (y j) (k j) (width j)) ≤
      frameRate dep (fun j ω n =>
        if obstructed dep la c kn j ω (δ j) (cut j) (z j) (k j) (width j) n then 1 else 0) := by
  refine frameRate_mono dep fun j ω n => ?_
  by_cases he : screenedResidual dep la c kn j (δ j) (cut j) (z j) (y j) (k j) (width j) ω n = 0
  · rw [he]; exact zero_le
  rw [ite_eq_left (screenedResidual_obstructed dep la c kn hk j ω (hf j) (hy j) he)]
  exact screenedResidual_le_one dep la c kn j _ _ _ _ _ _ ω n

omit [DecidableEq H] pop support in
private theorem spaced_ends {w : ℝ} {xs : Finset ℝ}
    (hs : ∀ x ∈ xs, ∀ y ∈ xs, x < y → x + w ≤ y) {k : ℕ} (hk : k < xs.card) :
    ∃ x ∈ xs, ∃ y ∈ xs, x + k*w ≤ y := by
  induction k generalizing xs with
  | zero =>
    obtain ⟨x,hx⟩ := card_pos.mp hk
    exact ⟨x,hx,x,hx,by rw [Nat.cast_zero,zero_mul,add_zero]⟩
  | succ k ih =>
    have hn := card_pos.mp (show 0 < xs.card by omega)
    let x := xs.min' hn
    have hx := min'_mem xs hn
    have h' : k < (xs.erase x).card := by
      rw [card_erase_of_mem hx]
      omega
    obtain ⟨a,ha,b,hb,hab⟩ := ih
      (fun a ha b hb => hs a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)) h'
    have ha' := mem_of_mem_erase ha
    have hxa := hs x hx a ha' (lt_of_le_of_ne (min'_le xs a ha') (mem_erase.mp ha).1.symm)
    refine ⟨x,hx,b,mem_of_mem_erase hb,?_⟩
    rw [Nat.cast_succ]
    linarith only [hxa,hab]

include hk in
/-- The first and last physical obstructions are more than
max(k, width) − 1 attempt lengths apart at the fastest clock rate
when at least one of these parameters is positive. Both are in
the same probe interval and inside the frame's release window. -/
theorem obstructed_span {d cut z : ℝ} {n k width : ℕ} (hf : Fits tp d)
    (hp : obstructed dep la c kn r p d cut z k width n) (hk' : 0 < max k width)
    {forward : ℝ} (hforward : forward ≤ d) :
    ∃ a b, (W).source.capture n - L ≤ a ∧ b ≤ (W).source.capture n + V ∧
      obstructionSpan tp d (max k width) < b-a ∧ b-a ≤ E * probeWindow tp ∧
      routeObstacle dep r p z d forward a ∧ routeObstacle dep r p z d forward b := by
  obtain ⟨l,xs,hl,hu,hn,hw,hs,hp'⟩ := hp.2.2 forward hforward
  have ends : ∃ x ∈ xs, ∃ y ∈ xs, x + (max k width : ℕ) * attemptSpan tp d ≤ y := by
    rcases le_total k width with h|h
    · rw [max_eq_right h]; exact hw
    rw [max_eq_left h]; exact spaced_ends hs hn
  obtain ⟨x,hx,y,hy,hxy⟩ := ends
  obtain ⟨hxl,hxu,a,hxa,hax,ha⟩ := hp' x hx
  obtain ⟨hyl,hyu,b,hyb,hby,hb⟩ := hp' y hy
  have hlow := hxl.trans hxa.le
  have hhigh := hby.trans hyu.le
  have hgap : (↑(max k width-1) : ℝ) * attemptSpan tp d < rs b - rs a := by
    rw [Nat.cast_sub hk',Nat.cast_one]
    linarith only [hxy,hax,hyb]
  have ht := tightParams_tick_pos dep la c hk.syncUpdatePeriod_pos
  have hw := ht.trans_le (span_ge dep la c kn hk hf.nonneg)
  have hr : rs a ≤ rs b :=
    sub_nonneg.mp ((mul_nonneg (Nat.cast_nonneg _) hw.le).trans hgap.le)
  have hab : a ≤ b := ((W).clock dep.sender).strictMono.le_iff_le.mp hr
  obtain ⟨ha',_⟩ := send_bounds dep la c kn hk r p (hl.trans hlow)
    (hr.trans (hhigh.trans hu))
  obtain ⟨_,hb'⟩ := send_bounds dep la c kn hk r p ((hl.trans hlow).trans hr)
    (hhigh.trans hu)
  have ht' : rs b - rs a ≤ probeWindow tp := by linarith only [hlow,hhigh]
  refine ⟨a,b,ha',hb',?_,clock_duration dep p dep.sender
    ((sub_nonneg.mpr hr).trans ht') ht',ha,hb⟩
  have hclock := (unifiedWorld_clock_sub_bounds dep p dep.sender hab).2
  have h := mul_lt_mul_of_pos_left (hgap.trans_le hclock) (Real.exp_pos (-maxClockLogRate))
  rw [← mul_assoc D E,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul] at h
  rw [obstructionSpan,maxClockLogRateK_eq]
  exact h

end Witness
end Unisono.Solutions.Tight.Bellman.ProbeGrid
