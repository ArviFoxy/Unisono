-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.ProbeAttempts
import Unisono.Solutions.Adaptive.UnifiedTightSyncDelay
import Unisono.Solutions.Adaptive.UnifiedIntensity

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
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel Unisono.Spec.Streaming
open Unisono.Spec.Processes (pausedPath_monotone)
open Unisono.Spec.UnifiedWorld.PathSample (baseRtt linkRegime)
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.Unified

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
    Charge dep (legCharge dep i j gate z l u) (legRisk gate z (l + E/dep.rate + u) β) := by
  let g (θ : Θ) (s : Time) : ℝ≥0∞ :=
    if highDrop i j gate z (s-E/dep.rate-l) (s+u) θ then 1 else 0
  refine charge_of_trueTime dep (legRisk_nonneg _ _ hw _) ?_ (fun p => g p.1) ?_ ?_ ?_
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
    exact highDrop_bound i j gate z hij (by linarith only [hw]) hβ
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
  simp only [ite_eq_right hr,releaseWindow_eq dep la c kn r hr,dropWindowRisk_eq]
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
