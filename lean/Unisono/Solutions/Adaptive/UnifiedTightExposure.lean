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

theorem backgroundLossCaps_real :
    (backgroundLossCaps : ℝ × ℝ) = (fpDropProbCap, fpMacExhaustCap) := by
  unfold backgroundLossCaps fpDropProbCap fpMacExhaustCap
  norm_num +instances [macExhaustionK, retrySteps, quietExponent, quietVariance,
    responseVariance, networkVariance, retryEnvelope, scalarPower, squared, ProofPrior.law, proofPrior,
    s0, s1, sMul, sAdd, sDiv, sQ, sExp, AlgScalar.mul, AlgScalar.add, AlgScalar.div,
    AlgScalar.one, AlgScalar.ofFrac, AlgScalar.ofNat, AlgScalar.abs, AlgScalar.sqrt, WorldScalar.exp]

private theorem prior_exp_bounds :
    Real.exp (-167 / 25) ≤ 1 / 796 ∧ Real.exp (-29 / 120) ≤ 1 / (12733 / 10000) := by
  have hd : (796 : ℝ) ≤ Real.exp (167 / 25) := by
    rw [show (167 : ℝ) / 25 = (8 : ℕ) * (167 / 200 : ℝ) by norm_num, Real.exp_natCast_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity)
      (Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 167 / 200 by norm_num) 8) 8)
    norm_num [sum_range_succ, Nat.factorial]
  have hm : (12733 : ℝ) / 10000 ≤ Real.exp (29 / 120) := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 5)
    norm_num [sum_range_succ, Nat.factorial]
  rw [neg_div, neg_div, Real.exp_neg, Real.exp_neg, one_div, one_div]
  exact ⟨inv_anti₀ (by norm_num) hd, inv_anti₀ (by norm_num) hm⟩

theorem backgroundLossCaps_lt :
    (backgroundLossCaps : ℝ × ℝ).1 + (backgroundLossCaps : ℝ × ℝ).2 < 0.01252 := by
  rw [backgroundLossCaps_real]
  unfold fpDropProbCap fpMacExhaustCap
  obtain ⟨hd, hm⟩ := prior_exp_bounds
  norm_num at hd hm ⊢
  refine lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left hd (by norm_num))
    (mul_le_mul_of_nonneg_left hm (by norm_num))) ?_
  norm_num

theorem densityLossCaps_drop : (densityLossCaps Real.pi).1 = fpDropProbCap :=
  congrArg Prod.fst backgroundLossCaps_real

private theorem normalizer_le : (5.165 : ℝ) ≤ Real.sqrt (2 * Real.pi * (17/4)) :=
  Real.le_sqrt_of_sq_le (by linarith only [Real.pi_gt_d2])

/-- The tilted density removes at least two fifths of the earlier
exhaustion allowance, uniformly over release times covered by the proof. -/
theorem mac_reduction :
    (densityLossCaps Real.pi).2 ≤ 3/5 * fpMacExhaustCap := by
  rw [densityLossCaps_mac]
  have h := div_le_div_of_nonneg_left (Real.exp_pos (-29/120)).le (by norm_num) normalizer_le
  unfold fpMacExhaustCap
  norm_num at h ⊢
  linarith only [h, Real.exp_pos (-(29/120))]

def background : ℝ≥0∞ :=
  ENNReal.ofReal (densityLossCaps Real.pi).1 + ENNReal.ofReal (densityLossCaps Real.pi).2

/-- Rounded physical probability bound. The rate uses the exact expression. -/
theorem background_lt : background < ENNReal.ofReal 0.00843 := by
  obtain ⟨hd, hm⟩ := prior_exp_bounds
  have h := div_le_div₀ (by norm_num) hm (by norm_num) normalizer_le
  rw [background, densityLossCaps_drop, densityLossCaps_mac,
    ← ENNReal.ofReal_add fpDropProbCap_nonneg (by positivity),
    ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  unfold fpDropProbCap
  norm_num at h hd ⊢
  linarith only [hd, h]

section Block

variable {H : Type} {R : ℕ} [DecidableEq H] (dep : Deployment H R)
  (r : Fin R) (b : ℕ)

private def release (p : UnifiedSpace H R) : Time :=
  released (extractHyper p.1) (extractDyn p.2) dep.sender (dep.host r)
    ((unifiedWorld dep p).source.handed b)

/-- Handover uses the device clock, callback and sender queues. Release
also uses the link pause process, whose parameters have indices 0 to 6.
Neither sees the drop mark (26) or the MAC failure mark (28). -/
private theorem release_off {k : Fin 30} (hk : k = 26 ∨ k = 28)
    (m : ℤ) (θ θ' : HyperSpace H R) (ω : DynSpace H R)
    (he : ∀ c ≠ .linkRegimeParam dep.sender (dep.host r) k m, θ c = θ' c) :
    release dep r b (θ,ω) = release dep r b (θ',ω) := by
  have h (c : HyperCoord H R) (hc : c ≠ .linkRegimeParam dep.sender (dep.host r) k m) :
      extractHyper θ c = extractHyper θ' c := congrArg (extractHyperCoord c) (he c hc)
  have hc : devLogRateAt (extractHyper θ) (extractDyn ω) dep none =
      devLogRateAt (extractHyper θ') (extractDyn ω) dep none := by
    funext t
    simp (disch := simp) only [devLogRateAt, rawHostLogRateAt, ownDevLogRateAt,
      hostSkewScale, hostWanderAmp, hostWanderTime, devSkewScale, devWanderAmp, devWanderTime, h]
  have hp : capturePrePause (extractHyper θ) (extractDyn ω) dep b =
      capturePrePause (extractHyper θ') (extractDyn ω) dep b := by
    have hr : hostRegime (extractHyper θ) (devHost dep none) =
        hostRegime (extractHyper θ') (devHost dep none) := by
      funext t
      simp (disch := simp) only [hostRegime, hostSwRate, h]
    have hj (n : ℕ) (t : Time) : devCbJitter (extractHyper θ) (extractDyn ω) dep none n t =
        devCbJitter (extractHyper θ') (extractDyn ω) dep none n t := by
      unfold devCbJitter
      dsimp only
      rw [hr]
      simp (disch := simp) only [xiOs, devGP, h]
    simp only [capturePrePause, captureAt, devTimeOf, hc, hj]
  have hh : hostPaused (extractHyper θ) (extractDyn ω) dep.sender =
      hostPaused (extractHyper θ') (extractDyn ω) dep.sender := by
    unfold hostPaused hostPauseMean₁ hostPauseMean₂
    simp (disch := simp) only [hostSwRate, hostBlockLoad, hostPauseWeight, xiNet, xiOs, hostGP, h]
  have hl : linkPaused (extractHyper θ) (extractDyn ω) dep.sender (dep.host r) =
      linkPaused (extractHyper θ') (extractDyn ω) dep.sender (dep.host r) := by
    unfold linkPaused linkPauseMean₁ linkPauseMean₂
    simp (disch := rcases hk with rfl | rfl <;> norm_num [LinkDraw.pauseLoad, LinkDraw.pauseModulation,
        LinkDraw.outageLoad, LinkDraw.outageModulation, LinkDraw.pauseFirst, LinkDraw.pauseSecond,
        LinkDraw.pauseMix, LinkDraw.count]) only [linkSwRate, linkBlockLoad,
      linkPauseWeight, xiPairNet, xiNet, linkGP, h]
  change released (extractHyper θ) (extractDyn ω) _ _
    (Processes.handledAt (hostPaused (extractHyper θ) (extractDyn ω) dep.sender)
      (capturePrePause (extractHyper θ) (extractDyn ω) dep b)) = _
  simp only [released, leaves, hh, hp, hl]
  rfl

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
  let ct (p : UnifiedSpace H R) := channelTime (extractHyper p.1) (extractDyn p.2) dep i
    ((unifiedWorld dep p).source.handed b)
  have hm : Measurable (release dep r b) :=
    (measurable_released i j).comp (measurable_id.prodMk ((unifiedWorld_measurableWorld dep).handed b))
  obtain ⟨d,md,hd,_,bd⟩ := unified_dropProb_envelope i j hm (release_off dep r b (Or.inl rfl))
  obtain ⟨a,ma,ha,ba⟩ :=
    mac_envelope (ct := ct) i j hm (release_off dep r b (Or.inr rfl))
  refine ⟨fun p => ENNReal.ofReal (d p) + ENNReal.ofReal (a p),
    md.ennreal_ofReal.add ma.ennreal_ofReal, ?_, ?_⟩
  · rw [lintegral_add_left md.ennreal_ofReal, background, densityLossCaps_drop]
    exact add_le_add bd ba
  intro p
  let x := packet dep r b p
  have hd' : x.drop ≤ d p := hd p
  have ha' : x.quietMac ≤ a p := ha p
  have hp : 0 ≤ x.drop := (inputs_valid dep p i j _).2.1
  have hq : 0 ≤ x.quietMac := pow_nonneg
    (mul_nonneg (show (0 : ℝ) ≤ 3 / 5 by norm_num) (sigmoid_pos _).le) 5
  have hex : x.risk - (x.quietMac + (1 - x.quietMac) * x.drop) ≤ x.disruption :=
    le_max_right _ _
  have he : x.risk ≤ d p + a p + x.disruption := by
    linarith only [hd',ha',hex,mul_nonneg hp hq]
  refine (ENNReal.ofReal_le_ofReal he).trans ?_
  exact ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le le_rfl)

end Block

variable {H : Type} {R : ℕ} [DecidableEq H] [Fintype H]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
  (hk : TightKnobsValid kn) (r : Fin R) (T : Time)

/-- This part keeps the real admission mask, including the actual
message and frame budgets. The background envelope may remove it. -/
def disruptionAt (b : ℕ) (p : UnifiedSpace H R) : ℝ≥0∞ :=
  if dep.host r = dep.sender then 0 else
    if (originalIndex dep la c hk p r b).isSome then
      ENNReal.ofReal (packet dep r b p).disruption
    else 0

def disruptionFrames (p : UnifiedSpace H R) : ℝ≥0∞ :=
  (AlgConfig.ofDeployment dep).capBlock *
    ∑ b ∈ handoversBefore dep p T, disruptionAt dep la c hk r b p

def disruption : ℝ≥0∞ :=
  (R : ℝ≥0∞)⁻¹ * ∑ r, ∫⁻ p, disruptionFrames dep la c hk r T p ∂unifiedMeasure

omit [Fintype H] in
private theorem range_bound (p : UnifiedSpace H R) :
    handoversBefore dep p T ⊆
      range (⌈dep.rate * Real.exp maxClockLogRate * T⌉₊ / (AlgConfig.ofDeployment dep).capBlock) := by
  have h := handoverFrames_le dep T p
  rw [handoversBefore,card_range,mul_comm] at h
  exact range_mono ((Nat.le_div_iff_mul_le (le_max_left 1 _)).mpr h)

private theorem remote_bound :
    (∫⁻ p, riskFrames dep la c hk r T p ∂unifiedMeasure) ≤
      background * (⌈dep.rate * Real.exp maxClockLogRate * T⌉₊ : ℝ≥0∞) +
      ∫⁻ p, disruptionFrames dep la c hk r T p ∂unifiedMeasure := by
  let B := (AlgConfig.ofDeployment dep).capBlock
  let N := ⌈dep.rate * Real.exp maxClockLogRate * T⌉₊
  choose f hm hb hx using block_envelope dep r
  have h (p : UnifiedSpace H R) : riskFrames dep la c hk r T p ≤
      (B : ℝ≥0∞) * (∑ b ∈ range (N/B), f b p) + disruptionFrames dep la c hk r T p := by
    unfold riskFrames disruptionFrames
    rw [← mul_add]
    apply mul_le_mul_right
    refine le_trans ?_ (add_le_add
      (sum_le_sum_of_subset (f := fun b => f b p) (range_bound dep T p)) le_rfl)
    rw [← sum_add_distrib]
    refine sum_le_sum fun b _ => ?_
    unfold originalRisk disruptionAt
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

omit [Fintype H] in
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
  · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top background_lt.le

theorem prefix_le :
    Erasure.exposure dep la c hk T ≤
      backgroundShare dep * (⌈dep.rate * Real.exp maxClockLogRate * T⌉₊ : ℝ≥0∞) +
        disruption dep la c hk T := by
  rw [Erasure.exposure, disruption, backgroundShare, mul_assoc, ← mul_add,
    sum_mul, ← sum_add_distrib]
  refine mul_le_mul_right (sum_le_sum fun r _ => ?_) _
  by_cases h : dep.host r = dep.sender
  · simp [riskFrames, originalRisk, h]
  · rw [ite_eq_right h]
    exact remote_bound dep la c hk r T

omit [Fintype H] [DecidableEq H] in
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
def rateCap : ℝ≥0∞ :=
  let C := ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate)
  min C (backgroundShare dep * C + longRun (disruption dep la c hk))

theorem rateCap_le : rateCap dep la c hk ≤ ENNReal.ofReal (dep.rate * Real.exp maxClockLogRate) :=
  min_le_left _ _

theorem rate_le : longRun (Erasure.exposure dep la c hk) ≤ rateCap dep la c hk := by
  let frames := fun t : Time => (⌈dep.rate * Real.exp maxClockLogRate * t⌉₊ : ℝ≥0∞)
  refine le_min (le_trans ?_ (captureRate_le dep)) ?_
  · exact limsup_le_limsup (Eventually.of_forall fun t =>
      ENNReal.div_le_div_right (Erasure.exposure_le_capture dep la c hk t) _)
  refine le_trans ?_ ((longRun_add_le (fun t => backgroundShare dep * frames t)
    (disruption dep la c hk)).trans (add_le_add ?_ le_rfl))
  · exact limsup_le_limsup (Eventually.of_forall fun t =>
      ENNReal.div_le_div_right (prefix_le dep la c hk t) _)
  exact (longRun_const_mul_le (backgroundShare_ne_top dep) _).trans
    (mul_le_mul_right (captureRate_le dep) _)

end Unisono.Solutions.Tight.Exposure
