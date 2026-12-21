-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Solutions.Adaptive.UnifiedTightErasure
public import Unisono.Solutions.Adaptive.UnifiedTightMac
import Unisono.Solutions.Adaptive.UnifiedMeasurable
public import Unisono.Spec.Models.ProofPriorReal

open scoped Unisono.Spec.ProofPrior

/-!
# Cost of stopping repair accounting

Bound the background part of the loss exposure at every possible
handover, before testing whether the controller sends the original.
Keep only the additional risk from outages and storms on the actual
issued originals. No independence of admission and loss is required.
-/
@[expose] public noncomputable section

namespace Unisono.Solutions.Tight.Exposure
open MeasureTheory Finset Filter
open scoped ENNReal Classical
open Unisono.Spec Unisono.Spec.UnifiedWorld Unisono.Spec.UnifiedWorld.PathSample
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedTightPhysicalKernel
open Unisono.Solutions.Adaptive.Unified

set_option linter.concreteInstances false
section Population
variable [population : WorldPrior ℝ] [support : TimingSupport population]

/-- Background risk at a possible handover, averaged over the entire population. -/
def background : ℝ≥0∞ :=
  ENNReal.ofReal (densityLossCaps Real.pi).1 + ENNReal.ofReal (densityLossCaps Real.pi).2

section Block

variable {H : Type} {R : ℕ} [DecidableEq H] (dep : Deployment H R)
  (r : Fin R) (b : ℕ)

private def release (p : UnifiedSpace H R) : Time :=
  released (extractHyper p.1) (extractDyn p.2) dep.sender (dep.host r)
    ((unifiedWorld dep p).source.handed b)

private def channel (p : UnifiedSpace H R) : Time :=
  channelTime (extractHyper p.1) (extractDyn p.2) dep dep.sender
    ((unifiedWorld dep p).source.handed b)

/-- The release clock observes pauses. These independent coordinates
affect loss only after choosing the release and channel times. -/
private def lossCoordinate : HyperCoord H R → Prop
  | .linkRegimeParam _ _ k _ =>
    k = LinkDraw.drop ∨ k = LinkDraw.failure ∨ k = LinkDraw.dropModulation
  | .linkModGP _ _ k => k = LinkGP.failureAndDrop
  | .chModGP => True
  | _ => False

private theorem release_off {key : HyperCoord H R} (hk : lossCoordinate key)
    (θ θ' : HyperSpace H R) (ω : DynSpace H R)
    (he : ∀ c ≠ key, θ c = θ' c) :
    release dep r b (θ,ω) = release dep r b (θ',ω) ∧
    channel dep b (θ,ω) = channel dep b (θ',ω) := by
  have h (c : HyperCoord H R) (hc : ¬lossCoordinate c) :
      extractHyper θ c = extractHyper θ' c :=
    congrArg (extractHyperCoord c) (he c (fun eq => hc (eq.symm ▸ hk)))
  have hc : devLogRateAt (extractHyper θ) (extractDyn ω) dep none =
      devLogRateAt (extractHyper θ') (extractDyn ω) dep none := by
    funext t
    simp (disch := norm_num [lossCoordinate]) only [devLogRateAt, rawHostLogRateAt, ownDevLogRateAt,
      hostSkewScale, hostWanderAmp, hostWanderTime, devSkewScale, devWanderAmp, devWanderTime, h]
  have hp : capturePrePause (extractHyper θ) (extractDyn ω) dep b =
      capturePrePause (extractHyper θ') (extractDyn ω) dep b := by
    have hr : hostRegime (extractHyper θ) (devHost dep none) =
        hostRegime (extractHyper θ') (devHost dep none) := by
      funext t
      simp (disch := norm_num [lossCoordinate]) only [hostRegime, hostSwRate, h]
    have hj (n : ℕ) (t : Time) : devCbJitter (extractHyper θ) (extractDyn ω) dep none n t =
        devCbJitter (extractHyper θ') (extractDyn ω) dep none n t := by
      unfold devCbJitter
      dsimp only
      rw [hr]
      simp (disch := norm_num [lossCoordinate]) only [xiOs, devGP, h]
    simp only [capturePrePause, captureAt, devTimeOf, hc, hj]
  have hh : hostPaused (extractHyper θ) (extractDyn ω) dep.sender =
      hostPaused (extractHyper θ') (extractDyn ω) dep.sender := by
    unfold hostPaused hostPauseMean₁ hostPauseMean₂
    simp (disch := norm_num [lossCoordinate]) only [hostSwRate, hostBlockLoad, hostPauseWeight, xiNet, xiOs, hostGP, h]
  have hl : linkPaused (extractHyper θ) (extractDyn ω) dep.sender (dep.host r) =
      linkPaused (extractHyper θ') (extractDyn ω) dep.sender (dep.host r) := by
    unfold linkPaused linkPauseMean₁ linkPauseMean₂
    simp (disch := norm_num [lossCoordinate, LinkDraw.pauseLoad, LinkDraw.pauseModulation,
        LinkDraw.outageLoad, LinkDraw.outageModulation, LinkDraw.pauseFirst, LinkDraw.pauseSecond,
        LinkDraw.pauseMix, LinkDraw.count, LinkDraw.drop, LinkDraw.failure, LinkDraw.dropModulation,
        LinkGP.pause, LinkGP.outage, LinkGP.failureAndDrop, LinkGP.count]) only [linkSwRate, linkBlockLoad,
      linkPauseWeight, xiPairNet, xiNet, linkGP, h]
  have hand : (unifiedWorld dep (θ,ω)).source.handed b = (unifiedWorld dep (θ',ω)).source.handed b := by
    change Processes.handledAt (hostPaused (extractHyper θ) (extractDyn ω) dep.sender)
      (capturePrePause (extractHyper θ) (extractDyn ω) dep b) = _
    rw [hh, hp]
    rfl
  constructor
  · simp only [release, released, leaves, hand, hh, hl]
  · simp [channel, channelTime, leaves, hand, hh, baseSplit, baseRtt]

private theorem release_times :
    ReleaseTimes dep.sender (dep.host r) (release dep r b) (channel dep b) := by
  have hm := measurable_id.prodMk ((unifiedWorld_measurableWorld dep).handed b)
  refine ⟨(measurable_released _ _).comp hm, (measurable_channelTime dep _).comp hm,
    fun k h m θ θ' ω he => (release_off dep r b
      (key := .linkRegimeParam dep.sender (dep.host r) k m) h θ θ' ω he).1,
    fun θ θ' ω he => (release_off dep r b
      (key := .linkModGP dep.sender (dep.host r) LinkGP.failureAndDrop) rfl θ θ' ω he).1,
    fun θ θ' ω he => (release_off dep r b (key := .chModGP) trivial θ θ' ω he).1,
    fun θ θ' ω he => (release_off dep r b (key := .chModGP) trivial θ θ' ω he).2⟩

def packet (p : UnifiedSpace H R) :=
  lossInputsAt dep p dep.sender (dep.host r) ((unifiedWorld dep p).source.handed b)

/-- Integrate over both endpoint impairments and the active regime
marks, at the actual release time. Only the extra disruption term is
left on the path. -/
private theorem block_envelope :
    ∃ f : UnifiedSpace H R → ℝ≥0∞, Measurable f ∧
      (∫⁻ p, f p ∂unifiedMeasure) ≤ background ∧
      ∀ p, ENNReal.ofReal (packet dep r b p).risk ≤
        f p + ENNReal.ofReal (packet dep r b p).disruption := by
  let i := dep.sender
  let j := dep.host r
  have ht := release_times dep r b
  obtain ⟨d,md,hd,bd⟩ := drop_envelope ht
  obtain ⟨a,ma,ha,ba⟩ := mac_envelope ht
  refine ⟨fun p => ENNReal.ofReal (d p) + ENNReal.ofReal (a p),
    md.ennreal_ofReal.add ma.ennreal_ofReal, ?_, ?_⟩
  · rw [lintegral_add_left md.ennreal_ofReal, background]
    exact add_le_add bd ba
  intro p
  let x := packet dep r b p
  have hd' : x.drop ≤ d p := hd p
  have ha' : x.quietMac ≤ a p := ha p
  have hp : 0 ≤ x.drop := (inputs_valid dep p i j _).2.1
  have hc := support.fractions population.failureCap (by simp [WorldPrior.fractions])
  have hq : 0 ≤ x.quietMac := pow_nonneg (mul_nonneg hc.1.le (sigmoid_pos _).le) _
  have hex : x.risk - (x.quietMac + (1 - x.quietMac) * x.drop) ≤ x.disruption :=
    le_max_right _ _
  have he : x.risk ≤ d p + a p + x.disruption := by
    linarith only [hd',ha',hex,mul_nonneg hp hq]
  refine (ENNReal.ofReal_le_ofReal he).trans ?_
  exact ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le le_rfl)

theorem packet_unit (p : UnifiedSpace H R) :
    ENNReal.ofReal (packet dep r b p).risk ≤ 1 := by
  let x := packet dep r b p
  obtain ⟨hm,hd⟩ : x.mac ∈ Set.Icc (0:ℝ) 1 ∧ x.drop ∈ Set.Icc (0:ℝ) 1 :=
    inputs_valid dep p dep.sender (dep.host r) _
  apply ENNReal.ofReal_le_one.mpr
  unfold LossInputs.risk
  split
  · exact le_rfl
  change x.mac + (1-x.mac)*x.drop ≤ 1
  linarith only [mul_le_mul_of_nonneg_left hd.2 (sub_nonneg.mpr hm.2)]

end Block

variable {H : Type} {R : ℕ} [DecidableEq H] (dep : Deployment H R)
  (admit : Fin R → ℕ → UnifiedSpace H R → Bool) (r : Fin R) (T : Time)

/-- Charge only admitted originals for remote speakers. The selector
can depend on the environment and the whole history. -/
def chargeAt (cost : LossInputs ℝ → ℝ) (b : ℕ) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  if dep.host r = dep.sender then 0 else
    if admit r b p then ENNReal.ofReal (cost (packet dep r b p)) else 0

def chargeFrames (cost : LossInputs ℝ → ℝ) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  (AlgConfig.ofDeployment dep).capBlock *
    ∑ b ∈ handoversBefore dep p T, chargeAt dep admit r cost b p

def charge (cost : LossInputs ℝ → ℝ) : ℝ≥0∞ :=
  (R : ℝ≥0∞)⁻¹ * ∑ r, ∫⁻ p, chargeFrames dep admit r T cost p ∂unifiedMeasure

private theorem range_bound (p : UnifiedSpace H R) :
    handoversBefore dep p T ⊆
      range (⌈dep.rate * Real.exp maxClockLogRate * T⌉₊ / (AlgConfig.ofDeployment dep).capBlock) := by
  have h := handoverFrames_le dep T p
  rw [handoversBefore,card_range,mul_comm] at h
  exact range_mono ((Nat.le_div_iff_mul_le (le_max_left 1 _)).mpr h)

private theorem remote_bound :
    (∫⁻ p, chargeFrames dep admit r T LossInputs.risk p ∂unifiedMeasure) ≤
      background * (⌈dep.rate * Real.exp maxClockLogRate * T⌉₊ : ℝ≥0∞) +
      ∫⁻ p, chargeFrames dep admit r T LossInputs.disruption p ∂unifiedMeasure := by
  let B := (AlgConfig.ofDeployment dep).capBlock
  let N := ⌈dep.rate * Real.exp maxClockLogRate * T⌉₊
  choose f hm hb hx using block_envelope dep r
  have h (p : UnifiedSpace H R) : chargeFrames dep admit r T LossInputs.risk p ≤
      (B : ℝ≥0∞) * (∑ b ∈ range (N/B), f b p) + chargeFrames dep admit r T LossInputs.disruption p := by
    unfold chargeFrames
    rw [← mul_add]
    apply mul_le_mul_right
    refine le_trans ?_ (add_le_add
      (sum_le_sum_of_subset (f := fun b => f b p) (range_bound dep T p)) le_rfl)
    rw [← sum_add_distrib]
    refine sum_le_sum fun b _ => ?_
    unfold chargeAt
    split_ifs <;> first | exact zero_le | exact hx b p
  refine (lintegral_mono (μ := unifiedMeasure) h).trans ?_
  have hs : Measurable fun p => ∑ b ∈ range (N/B), f b p := by
    exact Finset.measurable_sum _ fun b _ => hm b
  have hsum : Measurable fun p => (B : ℝ≥0∞) * ∑ b ∈ range (N/B), f b p :=
    measurable_const.mul hs
  rw [lintegral_add_left hsum, lintegral_const_mul _ hs,
    lintegral_finsetSum _ (fun b _ => hm b)]
  refine add_le_add ((mul_le_mul_right (sum_le_sum fun b _ => hb b) _).trans ?_) le_rfl
  rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul, mul_comm]
  exact mul_le_mul_right (Nat.cast_le.mpr (Nat.mul_div_le N B)) _

/-- Only remote speakers can lose their original on the wire. -/
def backgroundShare : ℝ≥0∞ :=
  (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, if dep.host r = dep.sender then 0 else background

omit support in
private theorem backgroundShare_ne_top : backgroundShare dep ≠ ⊤ := by
  by_cases h : R = 0
  · subst R
    simp [backgroundShare]
  unfold backgroundShare
  apply ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by exact_mod_cast h))
  apply ENNReal.sum_ne_top.mpr
  intro r _
  split
  · exact ENNReal.zero_ne_top
  · exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩

theorem prefix_le :
    charge dep admit T LossInputs.risk ≤
      backgroundShare dep * (⌈dep.rate * Real.exp maxClockLogRate * T⌉₊ : ℝ≥0∞) +
        charge dep admit T LossInputs.disruption := by
  rw [charge, charge, backgroundShare, mul_assoc, ← mul_add,
    sum_mul, ← sum_add_distrib]
  refine mul_le_mul_right (sum_le_sum fun r _ => ?_) _
  by_cases h : dep.host r = dep.sender
  · simp [chargeFrames, chargeAt, h]
  · rw [ite_eq_right h]
    exact remote_bound dep admit r T

omit population support [DecidableEq H] in
theorem captureRate_le :
    (longRun fun t => (⌈dep.rate * Real.exp maxClockLogRate * t⌉₊ : ℝ≥0∞)) ≤
      ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate) := by
  let a := dep.rate * Real.exp maxClockLogRate
  have ha : 0 ≤ a := (mul_pos dep.rate_pos (Real.exp_pos _)).le
  let f := fun t : Time => (⌈a * t⌉₊ : ℝ≥0∞)
  have hf : Monotone f := fun _ _ h => Nat.cast_le.mpr (Nat.ceil_mono (mul_le_mul_of_nonneg_left h ha))
  refine longRun_le_of_nat_bound hf
    (C := ENNReal.ofReal a + 1) (by finiteness) fun n => ?_
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hnn := mul_nonneg ha (add_nonneg hn zero_le_one)
  have hb := ENNReal.ofReal_le_ofReal (Nat.ceil_lt_add_one hnn).le
  rw [ENNReal.ofReal_natCast,ENNReal.ofReal_add hnn zero_le_one,ENNReal.ofReal_mul ha,
    ENNReal.ofReal_add hn zero_le_one,ENNReal.ofReal_one,ENNReal.ofReal_natCast,
    mul_add (ENNReal.ofReal a),mul_one,add_assoc] at hb
  exact hb

/-- This replaces the all-frames allowance for losses with a physical
background term and the incremental disruption rate. The minimum
retains the capture limit even for large disruption rates. -/
def releaseRate : ℝ≥0∞ :=
  let C := ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate)
  min C (backgroundShare dep * C + longRun (fun t => charge dep admit t LossInputs.disruption))

private theorem charge_le_capture :
    charge dep admit T LossInputs.risk ≤ (⌈dep.rate * Real.exp maxClockLogRate * T⌉₊ : ℕ) := by
  let N := ⌈dep.rate * Real.exp maxClockLogRate * T⌉₊
  have h (r : Fin R) (p : UnifiedSpace H R) :
      chargeFrames dep admit r T LossInputs.risk p ≤ N := by
    unfold chargeFrames
    refine le_trans ?_ (Nat.cast_le.mpr (handoverFrames_le dep T p))
    rw [Nat.cast_mul]
    refine mul_le_mul_right ?_ _
    have hb (b : ℕ) : chargeAt dep admit r LossInputs.risk b p ≤ 1 := by
      unfold chargeAt
      split_ifs <;> first | exact zero_le | exact packet_unit dep r b p
    simpa using sum_le_sum (s := handoversBefore dep p T) (fun b _ => hb b)
  have hr (r : Fin R) : (∫⁻ p, chargeFrames dep admit r T LossInputs.risk p ∂unifiedMeasure) ≤ N :=
    (lintegral_mono (h r)).trans_eq (by rw [lintegral_const,measure_univ,mul_one])
  refine (mul_le_mul_right (sum_le_sum fun r _ => hr r) _).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
  exact (mul_le_mul_left (ENNReal.inv_mul_le_one _) _).trans (one_mul _).le

/-- The background charge is paid on every possible remote handover.
Only the additional disruption charge retains the admission decision. -/
theorem release_le : longRun (fun t => charge dep admit t LossInputs.risk) ≤ releaseRate dep admit := by
  let frames := fun t : Time => (⌈dep.rate * Real.exp maxClockLogRate * t⌉₊ : ℝ≥0∞)
  refine le_min (le_trans ?_ (captureRate_le dep)) ?_
  · exact limsup_le_limsup (Eventually.of_forall fun t =>
      ENNReal.div_le_div_right (charge_le_capture dep admit t) _)
  refine le_trans ?_ ((longRun_add_le (fun t => backgroundShare dep * frames t)
    (fun t => charge dep admit t LossInputs.disruption)).trans (add_le_add ?_ le_rfl))
  · exact limsup_le_limsup (Eventually.of_forall fun t =>
      ENNReal.div_le_div_right (prefix_le dep admit t) _)
  exact (longRun_const_mul_le (backgroundShare_ne_top dep) _).trans
    (mul_le_mul_right (captureRate_le dep) _)

end Population

variable {H : Type} {R : ℕ} [DecidableEq H] [Fintype H] (dep : Deployment H R)
  (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)

def originals (r : Fin R) (b : ℕ) (p : UnifiedSpace H R) :=
  (originalIndex dep la c hk p r b).isSome

def rateCap := releaseRate dep (originals dep la c hk)

theorem rateCap_le : rateCap dep la c hk ≤ ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate) :=
  min_le_left _ _

theorem rate_le : longRun (Erasure.exposure dep la c hk) ≤ rateCap dep la c hk :=
  release_le dep (originals dep la c hk)

end Unisono.Solutions.Tight.Exposure
