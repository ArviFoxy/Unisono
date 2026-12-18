/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedTightRisk

/-!
# Delivery by the sender's deadline

For every issued remote original, integrate the first timely copy or
rank completion, whether the original was lost, late or on time. Only
the two fresh packet uniforms are integrated at a send. Earlier sends,
including any recovery before the original was selected, stay fixed.
-/
@[expose] public noncomputable section

namespace Unisono.Solutions.Tight
open MeasureTheory Finset Filter
open scoped ENNReal Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedTightPhysicalKernel
open Unisono.Solutions.Adaptive.UnifiedTightDemandKernel

variable {H : Type} {R : ℕ} [DecidableEq H] [Fintype H]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
  (hk : TightKnobsValid kn) (r : Fin R)

section Send
variable (b : ℕ) (T : Time) (j q : ℕ)

private def serviceEvent (p : UnifiedSpace H R) : ℝ≥0∞ :=
  if originalSelected dep la c hk r b j T p ∧ firstRepair dep la c hk r b p q then 1 else 0

private theorem measurable_serviceEvent :
    Measurable (serviceEvent dep la c hk r b T j q) :=
  Measurable.ite ((measurable_originalSelected dep la c hk r b j T).inter
    (measurable_firstRepair dep la c hk r b q)) measurable_const measurable_const

/-- Scalar credit at an individual send, shared with the native audit. -/
def packetCredit (p : UnifiedSpace H R) : ℝ≥0∞ :=
  ENNReal.ofReal (serviceCredit j q (decide (pivotal dep la c hk r b q p))
    (decide (packetTimely dep la c hk r b q p)) (fun _ => timelyMass dep la c hk r b q p))

private def serviceMass (p : UnifiedSpace H R) : ℝ≥0∞ :=
  if originalSelected dep la c hk r b j T p then packetCredit dep la c hk r b j q p else 0

private theorem refreshed_service (hj : j ≤ q) (p : UnifiedSpace H R) (u v : ℝ) :
    let s := sendInstant dep la c r q kn p
    let x := lossInputsAt dep p dep.sender (dep.host r) s
    serviceEvent dep la c hk r b T j q (redrawPacket p dep.sender (dep.host r) q u v) =
      if originalSelected dep la c hk r b j T p ∧ pivotal dep la c hk r b q p then
        if (x.sample u v).isSome then 0
        else if retryOnTime dep la c hk r b q p s u then 1 else 0
      else 0 := by
  intro s x
  obtain ⟨hsel,hp⟩ := refreshed_selection dep la c hk r b T j q p hj u v
  rw [serviceEvent, ← hsel]
  by_cases h : originalSelected dep la c hk r b j T p
  · have he := refreshed_first dep la c hk r b q p u v (hp h)
    dsimp only at he
    simp only [h,true_and,he]
    change (if pivotal dep la c hk r b q p ∧ ¬(x.sample u v).isSome ∧
      retryOnTime dep la c hk r b q p s u then 1 else 0) = _
    by_cases hpv : pivotal dep la c hk r b q p <;> cases (x.sample u v).isSome <;> simp [hpv]
  simp [h]

private theorem serviceMass_eq :
    serviceMass dep la c hk r b T j q =
    let f := serviceEvent dep la c hk r b T j q
    if q < j then f else averageCoordinate (.pktMacU dep.sender (dep.host r) q)
      (averageCoordinate (.pktDropU dep.sender (dep.host r) q) f) := by
  funext p
  by_cases hj : q < j
  · simp only [hj,↓reduceIte,serviceEvent,firstRepair_iff,serviceMass,packetCredit,
      serviceCredit,decide_eq_true_eq,show (s0 : ℝ) = 0 from rfl,show (s1 : ℝ) = 1 from rfl]
    split_ifs <;> simp_all
  simp only [hj,↓reduceIte]
  change _ = ∫⁻ u, ∫⁻ v, serviceEvent dep la c hk r b T j q
    (redrawPacket p dep.sender (dep.host r) q u v) ∂unitUniform ∂unitUniform
  have he := refreshed_service dep la c hk r b T j q (le_of_not_gt hj) p
  dsimp only at he
  simp_rw [he]
  by_cases hs : originalSelected dep la c hk r b j T p
  · by_cases hp : pivotal dep la c hk r b q p
    · simp only [serviceMass,hs,hp,true_and,↓reduceIte,packetCredit,serviceCredit,
        decide_eq_true_eq,hj]
      exact (timelyMass_eq dep la c hk r b q p).symm
    simp [serviceMass,hs,hp,packetCredit,serviceCredit,show (s0 : ℝ) = 0 from rfl]
  simp [serviceMass,hs]

private theorem measurable_serviceMass :
    Measurable (serviceMass dep la c hk r b T j q) := by
  rw [serviceMass_eq]
  dsimp only
  split
  · exact measurable_serviceEvent ..
  exact measurable_avg _ (measurable_avg _ (measurable_serviceEvent ..))

private theorem lintegral_serviceEvent :
    ∫⁻ p, serviceEvent dep la c hk r b T j q p ∂unifiedMeasure =
      ∫⁻ p, serviceMass dep la c hk r b T j q p ∂unifiedMeasure := by
  rw [serviceMass_eq]
  dsimp only
  split
  · rfl
  rw [lintegral_avg _ (measurable_avg _ (measurable_serviceEvent ..)),
    lintegral_avg _ (measurable_serviceEvent ..)]

end Send

variable (T : Time)

section Block

/-- Remote blocks with a systematic send in the actual handover batch. -/
def remoteIssued (p : UnifiedSpace H R) (b : ℕ) : Bool :=
  decide (dep.host r ≠ dep.sender) && (originalIndex dep la c hk p r b).isSome

def servedFrames (p : UnifiedSpace H R) : ℕ :=
  (AlgConfig.ofDeployment dep).capBlock * ∑ b ∈ handoversBefore dep p T,
    (remoteIssued dep la c hk r p b &&
      (wireRepair dep la c kn p r b (physicalPrice dep la c hk p r b)).isSome).toNat

/-- Sum of the credits in a single run. There is no pointwise cap
of one per block, since a failed attempt can have positive mass. -/
def averagedServiceFrames (p : UnifiedSpace H R) : ℝ≥0∞ :=
  (AlgConfig.ofDeployment dep).capBlock * ∑ b ∈ handoversBefore dep p T,
    if dep.host r = dep.sender then 0 else
      (originalIndex dep la c hk p r b).elim 0 fun j => ∑' q, packetCredit dep la c hk r b j q p

private theorem servedFrames_eq (p : UnifiedSpace H R) :
    (servedFrames dep la c hk r T p : ℝ≥0∞) =
    (AlgConfig.ofDeployment dep).capBlock *
      ∑' b, ∑' j, ∑' q, serviceEvent dep la c hk r b T j q p := by
  simp only [servedFrames, Nat.cast_mul, Nat.cast_sum]
  rw [sum_handed dep T (fun b p => ((remoteIssued dep la c hk r p b &&
    (wireRepair dep la c kn p r b (physicalPrice dep la c hk p r b)).isSome).toNat : ℝ≥0∞))]
  refine congrArg (_ * ·) (tsum_congr fun b => ?_)
  by_cases hr : dep.host r = dep.sender
  · simp [serviceEvent,originalSelected,remoteIssued,hr]
  cases h : originalIndex dep la c hk p r b with
  | none => simp [serviceEvent,originalSelected,remoteIssued,h]
  | some j =>
    rw [tsum_eq_single j (fun l hl => by simp [serviceEvent,originalSelected,h,Ne.symm hl])]
    by_cases hb : (unifiedWorld dep p).source.handed b < T
    · have hs : originalSelected dep la c hk r b j T p := ⟨hr,hb,h⟩
      rw [ite_eq_left ((mem_handoversBefore dep p T b).mpr hb)]
      simp only [serviceEvent,hs,true_and,first_sum]
      cases (wireRepair dep la c kn p r b (physicalPrice dep la c hk p r b)).isSome <;>
        simp [remoteIssued,hr,h]
    rw [ite_eq_right (mt (mem_handoversBefore dep p T b).mp hb)]
    simp [serviceEvent,originalSelected,hb]

private theorem averagedServiceFrames_eq (p : UnifiedSpace H R) :
    averagedServiceFrames dep la c hk r T p =
    (AlgConfig.ofDeployment dep).capBlock *
      ∑' b, ∑' j, ∑' q, serviceMass dep la c hk r b T j q p := by
  unfold averagedServiceFrames
  rw [sum_handed dep T (fun b p => if dep.host r = dep.sender then 0 else
    (originalIndex dep la c hk p r b).elim 0 fun j => ∑' q, packetCredit dep la c hk r b j q p)]
  refine congrArg (_ * ·) (tsum_congr fun b => ?_)
  by_cases hr : dep.host r = dep.sender
  · simp [serviceMass,originalSelected,hr]
  cases h : originalIndex dep la c hk p r b with
  | none => simp [serviceMass,originalSelected,h]
  | some j =>
    rw [tsum_eq_single j (fun l hl => by simp [serviceMass,originalSelected,h,Ne.symm hl])]
    by_cases hb : (unifiedWorld dep p).source.handed b < T
    · have hs : originalSelected dep la c hk r b j T p := ⟨hr,hb,h⟩
      rw [ite_eq_left ((mem_handoversBefore dep p T b).mpr hb)]
      simp [serviceMass,hs,hr]
    rw [ite_eq_right (mt (mem_handoversBefore dep p T b).mp hb)]
    simp [serviceMass,originalSelected,hb]

theorem measurable_servedFrames :
    Measurable fun p => (servedFrames dep la c hk r T p : ℝ≥0∞) := by
  simp_rw [servedFrames_eq]
  exact measurable_const.mul (.tsum fun _ => .tsum fun _ =>
    .tsum fun _ => measurable_serviceEvent ..)

theorem measurable_averagedServiceFrames :
    Measurable (averagedServiceFrames dep la c hk r T) := by
  rw [show averagedServiceFrames dep la c hk r T = _ from
    funext (averagedServiceFrames_eq dep la c hk r T)]
  exact measurable_const.mul (.tsum fun _ => .tsum fun _ =>
    .tsum fun _ => measurable_serviceMass ..)

/-- The full-prior mean of the shared scalar calculation is exactly
the number of issued frames whose block is recoverable by its deadline,
in expectation. This includes the original packet at ordinal zero. -/
theorem lintegral_servedFrames :
    ∫⁻ p, (servedFrames dep la c hk r T p : ℝ≥0∞) ∂unifiedMeasure =
      ∫⁻ p, averagedServiceFrames dep la c hk r T p ∂unifiedMeasure := by
  simp only [servedFrames_eq, averagedServiceFrames_eq]
  exact frame_integrals _ (fun b => measurable_serviceEvent dep la c hk r b T)
    (fun b => measurable_serviceMass dep la c hk r b T)
    (fun b => lintegral_serviceEvent dep la c hk r b T)

end Block

section Playback
variable (p : UnifiedSpace H R)

/-- Debit every issued remote original. Local and unissued blocks
are charged only on a late receipt. Keep the signed difference between
the actual requests and one block per late handover. -/
def serviceDebit : ℝ :=
  let B := handoversBefore dep p T
  let price := handoverPrice dep la c hk p r B
  let ready := receiptReady dep la c kn p r
  ((AlgConfig.ofDeployment dep).capBlock : ℝ) * ((∑ b ∈ B,
    (remoteIssued dep la c hk r p b || senderLate price ready b).toNat : ℕ) : ℝ) +
    speakerAdjustment dep la c hk p r B (range (Nat.find (unifiedWorld_output_exists dep p T r)))

private theorem late_add_served_le (B : Finset ℕ) :
    let late := senderLate (handoverPrice dep la c hk p r B) (receiptReady dep la c kn p r)
    let sent := remoteIssued dep la c hk r p
    (∑ b ∈ B, (late b).toNat) + (∑ b ∈ B, (sent b &&
      (wireRepair dep la c kn p r b (physicalPrice dep la c hk p r b)).isSome).toNat) ≤
      ∑ b ∈ B, (sent b || late b).toNat := by
  intro late sent
  rw [← sum_add_distrib]
  refine sum_le_sum fun b hb => ?_
  cases hs : sent b
  · simp
  cases hw : (wireRepair dep la c kn p r b (physicalPrice dep la c hk p r b)).isSome
  · simpa using Bool.toNat_le (late b)
  have he : handoverPrice dep la c hk p r B b = some (physicalPrice dep la c hk p r b) :=
    ite_eq_left hb
  have h := wireRepair_ready dep la c p r hk hw
  simp [late,senderLate,he,h]

/-- The signed adjustment cannot make the debit negative. A realized
credit is subtracted only when the receiver really has the block. -/
theorem scheduled_add_served_le :
    ((∑ k ∈ range (Nat.find (unifiedWorld_output_exists dep p T r)),
      scheduledMaximum dep la c hk p r k : ℕ) : ℝ) + (servedFrames dep la c hk r T p : ℝ) ≤
        serviceDebit dep la c hk r T p := by
  let B := handoversBefore dep p T
  rw [scheduled_sum dep la c hk p r B,add_right_comm,servedFrames,Nat.cast_mul,← mul_add,
    ← Nat.cast_add]
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (late_add_served_le dep la c hk r p B)) (Nat.cast_nonneg _)) _

private theorem served_le :
    servedFrames dep la c hk r T p ≤
      (AlgConfig.ofDeployment dep).capBlock * ⌈dep.rate * Real.exp maxClockLogRate * T⌉₊ := by
  refine Nat.mul_le_mul_left _ (le_trans ?_ (handovers_card_le dep T p))
  simpa only [sum_const, smul_eq_mul, mul_one] using
    (sum_le_sum fun b (_ : b ∈ handoversBefore dep p T) =>
      Bool.toNat_le (remoteIssued dep la c hk r p b &&
        (wireRepair dep la c kn p r b (physicalPrice dep la c hk p r b)).isSome))

end Playback

section Prior

/-- Subtract the expected timely service from the expected debit.
The first integral retains endpoint counts and other playback causes. -/
def serviceCharge : ℝ≥0∞ :=
  (∫⁻ p, roomMean (fun r p => ENNReal.ofReal (serviceDebit dep la c hk r T p)) p ∂unifiedMeasure) -
  (∫⁻ p, roomMean (fun r p => averagedServiceFrames dep la c hk r T p) p ∂unifiedMeasure)

theorem playback_le_serviceCharge :
    (∫⁻ p, (unifiedWorld dep p).accruedOutputs
      (fun r k => scheduledMaximum dep la c hk p r k) T ∂unifiedMeasure) ≤
    serviceCharge dep la c hk T := by
  have he : (∫⁻ p, roomMean (fun r p => ↑(servedFrames dep la c hk r T p)) p ∂unifiedMeasure) =
      ∫⁻ p, roomMean (fun r p => averagedServiceFrames dep la c hk r T p) p ∂unifiedMeasure := by
    rw [lintegral_mean (fun r => measurable_servedFrames dep la c hk r T),
        lintegral_mean (fun r => measurable_averagedServiceFrames dep la c hk r T)]
    simp_rw [lintegral_servedFrames]
  rw [serviceCharge, ← he]
  apply ENNReal.le_sub_of_add_le_right (roomMean_finite (fun r p => served_le dep la c hk r T p))
  refine (le_lintegral_add _ _).trans (lintegral_mono fun p => ?_)
  rw [World.accruedOutputs_eq_sum _ _ (unifiedWorld_output_exists dep p T),
    roomMean, ← mul_add, ← sum_add_distrib]
  refine mul_le_mul_right (sum_le_sum fun r _ => ?_) _
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (scheduled_add_served_le dep la c hk r T p))
  rw [← Nat.cast_add, ENNReal.ofReal_natCast, Nat.cast_add, Nat.cast_sum]

/-- Missed frames per speaker per second under the full UnifiedWorld
law. No performance or independence hypotheses. The right side still
depends on the controller's prices, prefix rank and request process. -/
theorem unifiedTightSolution_longRun_missed_service :
    tightOutputRate dep la c kn (fun _ _ f k => missedAt f k) ≤ longRun (serviceCharge dep la c hk) := by
  refine (unifiedTightSolution_longRun_missed_scheduled dep la c hk).trans ?_
  unfold inputRate longRun
  exact limsup_le_limsup (Eventually.of_forall fun t =>
    ENNReal.div_le_div_right (playback_le_serviceCharge dep la c hk t) _)

end Prior
end Unisono.Solutions.Tight
