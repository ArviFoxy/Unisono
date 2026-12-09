/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.AlgorithmRefAge
public import Unisono.Solutions.Adaptive.DeliveryAgeTail
public import Unisono.Solutions.Regimes
public import Unisono.Solutions.Adaptive.AlgorithmEmission

/-!
# Six-Regime Reference-Age Moment Certificates and Handover-to-`refAgeFrameDomReal` Bridge

Provides concrete exponential-tail and `L¹`/`L²`/`L⁴`/rare-event Cauchy–Schwarz certificates
across all six deployments of `Unisono.Solutions.Regimes` (`wiredLan`, `wifi`, `hybridWiredWifi`,
`mixedSpeakerWifi`, `asymmetricLan`, `clusteredWifi`) and both speakers `r : Fin 2`, together with
a direct pathwise bridge from `AlgorithmRefAge.algo_refAge_le_of_delivered` to
`DeliveryAgeTail.refAgeFrameDomReal`:

* **Section 1 — Explicit 6-Regime `refAgeFrameDomReal` Exponential-Tail & Moment Certificates:**
  - Reusable sub-exponential regime witnesses (`RegimeRefAgeWitness`) and direct instantiations
    of `AlgorithmRefAge.streaming_refAgeFrameDomReal_moments_det` across all six deployments (plus
    `streaming_refAgeFrameDomReal_moments_clusteredLinkPause_det` for `clusteredWifi` upgraded with
    geometric cluster link pauses `clusteredWifiLinkPauseBurst`).
* **Section 2 — Bridge from `AudioArrivedBefore` / `stepHanded` to `refAgeFrameDomReal`:**
  - Clean emission predicate `HandoverEmitsAudio`, delivery-to-`AudioArrivedBefore` lift
    (`audioArrivedBefore_of_handoverEmitsAudio`), unified sample-level (`algo_refAge_le_refAgeDom`)
    and frame-level (`algo_refAge_le_refAgeFrameDomReal`) reference-age bounds with explicit
    `((p.fecK - 1) : ℝ) * capBlockSpanHi m` FEC slack, and direct sample-latency composition
    (`algo_sampleLatency_le_refAgeFrameDomReal`).
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Regimes
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost
open scoped ENNReal NNReal

/-! ## Section 1 — Explicit 6-Regime `refAgeFrameDomReal` Exponential-Tail & Moment Certificates -/

section DirectMomentInstantiations

/-- Any `DurationLaw` with both phase rates at least `2 * θ` (`θ > 0`) satisfies
`SubExpLaw d.law θ 2`. -/
theorem durationLaw_subExp_two {d : DurationLaw} {θ : ℝ} (hθ : 0 < θ)
    (h1 : 2 * θ ≤ d.rate₁) (h2 : 2 * θ ≤ d.rate₂) : SubExpLaw d.law θ 2 := by
  refine (d.subExp hθ (by linarith) (by linarith)).mono_M ?_
  unfold DurationLaw.mgf
  have h1' : d.rate₁ / (d.rate₁ - θ) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h2' : d.rate₂ / (d.rate₂ - θ) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  nlinarith [d.weight_nonneg, d.weight_le_one]

/-- Reusable witness bundling all `MemberSubExp`, `MemberStable`, storm, channel-storm,
`JitterSubExp`, and capture-device jitter hypotheses of `streaming_refAgeFrameDomReal_moments_det`
for a concrete `RegimeLayout`. -/
structure RegimeRefAgeWitness (reg : RegimeLayout) (θ M θj Mj θd Md : ℝ) : Prop where
  subExp : MemberSubExp (mkRegimeMember reg) θ M
  stable : MemberStable (mkRegimeMember reg) θ M
  stormSub : SubExpLaw ((mkRegimeMember reg).stormLaw reg.told.sender) θ M
  stormStab : (mkRegimeMember reg).stormRate reg.told.sender * (M - 1) ≤ θ
  chanSub : SubExpLaw (mkRegimeMember reg).channelStormLaw θ M
  chanStab : (mkRegimeMember reg).channelStormRate * (M - 1) ≤ θ
  jitter : JitterSubExp (mkRegimeMember reg) θj Mj
  dev : SubExpLaw ((mkRegimeMember reg).deviceJitterLaw none) θd Md
  /-- The capture buffer holds a block for the time a handover can be late. -/
  buffer : capBlockSpanHi reg.told + quietJitterBound reg.told θd Md
    ≤ ((reg.told.captureBuffer - 1 : ℕ) : ℝ) * capBlockSpanLo reg.told

/-- **The capture buffer of every deployment is large enough**: one capture block lasts about
`10.7 ms`, the allowance for a late handover is below `1 ms`, and the buffer holds `16`
blocks. -/
theorem regime_captureBuffer (reg : RegimeLayout) :
    capBlockSpanHi reg.told + quietJitterBound reg.told 10000 2
      ≤ ((reg.told.captureBuffer - 1 : ℕ) : ℝ) * capBlockSpanLo reg.told := by
  have hLo : capBlockSpanLo reg.told
      = Real.exp (-(1 / 20000 : ℝ)) * (((512 : ℕ) : ℝ) / 48000) := rfl
  have hHi : capBlockSpanHi reg.told
      = Real.exp (1 / 20000 : ℝ) * (((512 : ℕ) : ℝ) / 48000) := rfl
  have hN : ((reg.told.captureBuffer - 1 : ℕ) : ℝ) = 15 := by
    have h16 : reg.told.captureBuffer = 16 := rfl
    rw [h16]; norm_num
  have hE : 0 < Real.exp (1 / 20000 : ℝ) := Real.exp_pos _
  have hneg : Real.exp (-(1 / 20000 : ℝ)) = (Real.exp (1 / 20000 : ℝ))⁻¹ := Real.exp_neg _
  have hlow : (19999 / 20000 : ℝ) ≤ (Real.exp (1 / 20000 : ℝ))⁻¹ := by
    rw [← hneg]; linarith [Real.add_one_le_exp (-(1 / 20000 : ℝ))]
  have hup : Real.exp (1 / 20000 : ℝ) ≤ 20000 / 19999 := by
    have h := mul_le_mul_of_nonneg_left hlow hE.le
    rw [mul_inv_cancel₀ hE.ne'] at h
    linarith
  have hq := quietJitterBound_le reg.told (θd := 10000) (Md := 2) (by norm_num) (by norm_num)
    (by rw [hLo, hneg]; push_cast; linarith)
  rw [hHi, hLo, hN, hneg]
  push_cast
  linarith

private theorem mkRegimeRefAgeWitness (reg : RegimeLayout) {θ θj : ℝ} (hθ : 0 < θ) (hθj : 0 < θj)
    (hh : ∀ h, 2 * θ ≤ (reg.host h).pause.rate₁ ∧ 2 * θ ≤ (reg.host h).pause.rate₂
      ∧ (reg.host h).pauseRate ≤ θ ∧ 2 * θj ≤ (reg.host h).txJitter.rate₁
      ∧ 2 * θj ≤ (reg.host h).txJitter.rate₂ ∧ 2 * θj ≤ (reg.host h).rxJitter.rate₁
      ∧ 2 * θj ≤ (reg.host h).rxJitter.rate₂)
    (hl : ∀ i j, 2 * θ ≤ (reg.link i j).pause.rate₁ ∧ 2 * θ ≤ (reg.link i j).pause.rate₂
      ∧ (reg.link i j).pauseRate ≤ θ ∧ 2 * θ ≤ (reg.link i j).outage.rate₁
      ∧ 2 * θ ≤ (reg.link i j).outage.rate₂ ∧ (reg.link i j).outageRate ≤ θ
      ∧ 2 * θj ≤ (reg.link i j).jitter.rate₁ ∧ 2 * θj ≤ (reg.link i j).jitter.rate₂
      ∧ 2 * θj ≤ (reg.link i j).packetJitter.rate₁ ∧ 2 * θj ≤ (reg.link i j).packetJitter.rate₂)
    (hs : 2 * θ ≤ (reg.host 0).storm.rate₁ ∧ 2 * θ ≤ (reg.host 0).storm.rate₂
      ∧ (reg.host 0).stormRate ≤ θ ∧ 2 * θ ≤ reg.channelStorm.rate₁
      ∧ 2 * θ ≤ reg.channelStorm.rate₂ ∧ reg.channelStormRate ≤ θ) :
    RegimeRefAgeWitness reg θ 2 θj 2 10000 2 where
  subExp := ⟨fun h => durationLaw_subExp_two hθ (hh h).1 (hh h).2.1,
    fun i j => durationLaw_subExp_two hθ (hl i j).1 (hl i j).2.1,
    fun i j => durationLaw_subExp_two hθ (hl i j).2.2.2.1 (hl i j).2.2.2.2.1⟩
  stable := ⟨fun h => by change (reg.host h).pauseRate * (2 - 1) ≤ θ; linarith [(hh h).2.2.1],
    fun i j => by change (reg.link i j).pauseRate * (2 - 1) ≤ θ; linarith [(hl i j).2.2.1],
    fun i j => by change (reg.link i j).outageRate * (2 - 1) ≤ θ; linarith [(hl i j).2.2.2.2.2.1]⟩
  stormSub := durationLaw_subExp_two hθ hs.1 hs.2.1
  stormStab := by change (reg.host 0).stormRate * (2 - 1) ≤ θ; linarith [hs.2.2.1]
  chanSub := durationLaw_subExp_two hθ hs.2.2.2.1 hs.2.2.2.2.1
  chanStab := by change reg.channelStormRate * (2 - 1) ≤ θ; linarith [hs.2.2.2.2.2]
  jitter := ⟨fun h => durationLaw_subExp_two hθj (hh h).2.2.2.1 (hh h).2.2.2.2.1,
    fun h => durationLaw_subExp_two hθj (hh h).2.2.2.2.2.1 (hh h).2.2.2.2.2.2,
    fun i j => durationLaw_subExp_two hθj (hl i j).2.2.2.2.2.2.1 (hl i j).2.2.2.2.2.2.2.1,
    fun i j => durationLaw_subExp_two hθj (hl i j).2.2.2.2.2.2.2.2.1 (hl i j).2.2.2.2.2.2.2.2.2⟩
  dev := durationLaw_subExp_two (by norm_num) (by norm_num [requestJitter, DurationLaw.exponential])
    (by norm_num [requestJitter, DurationLaw.exponential])
  buffer := regime_captureBuffer reg

/-- Instantiate `streaming_refAgeFrameDomReal_moments_det` directly from a `RegimeRefAgeWitness`. -/
theorem RegimeRefAgeWitness.refAgeFrameDomReal_moments_det {reg : RegimeLayout}
    {θ M θj Mj θd Md : ℝ} (W : RegimeRefAgeWitness reg θ M θj Mj θd Md)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw (Fin 3) 2}
    (hD : Prior reg.told (mkRegimeMember reg) P D) (maxGridLat : ℝ) (lookahead : ℕ+)
    (r : Fin 2) {Q : ℕ → ℕ} (hQ_mono : ∀ b, Q b < Q (b + 1)) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ n : ℕ, ExpTailMomentBounds P (fun ω =>
      refAgeFrameDomReal reg.told (mkRegimeMember reg) maxGridLat lookahead r Q n (D ω)) C α :=
  streaming_refAgeFrameDomReal_moments_det hD W.subExp W.stable W.stormSub W.stormStab
    W.chanSub W.chanStab W.jitter W.dev maxGridLat lookahead r hQ_mono W.buffer

/-- Instantiate `streaming_refAgeDom_moments_det` directly from a `RegimeRefAgeWitness`. -/
theorem RegimeRefAgeWitness.refAgeDom_moments_det {reg : RegimeLayout}
    {θ M θj Mj θd Md : ℝ} (W : RegimeRefAgeWitness reg θ M θj Mj θd Md)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw (Fin 3) 2}
    (hD : Prior reg.told (mkRegimeMember reg) P D) (r : Fin 2)
    {Q : ℕ → ℕ} (hQ_mono : ∀ b, Q b < Q (b + 1)) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ k : ℕ,
      ExpTailMomentBounds P (fun ω => refAgeDom reg.told (mkRegimeMember reg) r Q k (D ω)) C α :=
  streaming_refAgeDom_moments_det hD W.subExp W.stable W.stormSub W.stormStab
    W.chanSub W.chanStab W.jitter W.dev r hQ_mono W.buffer

/-- Sub-exponential reference-age witness for `wiredLan`. -/
theorem wiredLan_refAgeWitness : RegimeRefAgeWitness wiredLan 5 2 2500 2 10000 2 := by
  refine mkRegimeRefAgeWitness wiredLan (by norm_num) (by norm_num) ?_ ?_ ?_
  · intro h; fin_cases h <;> norm_num [wiredLan, rtWiredHost, DurationLaw.exponential]
  · intro i j; fin_cases i <;> fin_cases j <;>
      norm_num [wiredLan, RegimeLayout.link, pairSelect, wiredLink, loopbackLink,
        DurationLaw.exponential]
  · norm_num [wiredLan, rtWiredHost, shortStorm, DurationLaw.exponential]

/-- Sub-exponential reference-age witness for `asymmetricLan`. -/
theorem asymmetricLan_refAgeWitness : RegimeRefAgeWitness asymmetricLan 5 2 500 2 10000 2 := by
  refine mkRegimeRefAgeWitness asymmetricLan (by norm_num) (by norm_num) ?_ ?_ ?_
  · intro h; fin_cases h <;> norm_num [asymmetricLan, rtWiredHost, DurationLaw.exponential]
  · intro i j; fin_cases i <;> fin_cases j <;>
      norm_num [asymmetricLan, RegimeLayout.link, pairSelect, asymLink, wiredLink, loopbackLink,
        DurationLaw.exponential]
  · norm_num [asymmetricLan, rtWiredHost, shortStorm, DurationLaw.exponential]

/-- Sub-exponential reference-age witness for `wifi`. -/
theorem wifi_refAgeWitness : RegimeRefAgeWitness wifi (10 / 3) 2 250 2 10000 2 := by
  refine mkRegimeRefAgeWitness wifi (by norm_num) (by norm_num) ?_ ?_ ?_
  · intro h; fin_cases h <;> norm_num [wifi, laptopWifiHost, rtWifiHost, DurationLaw.exponential]
  · intro i j; fin_cases i <;> fin_cases j <;>
      norm_num [wifi, RegimeLayout.link, pairSelect, wifiLink, wifiPeerLink, loopbackLink,
        DurationLaw.exponential]
  · norm_num [wifi, laptopWifiHost, rtWifiHost, shortStorm, DurationLaw.exponential]

/-- Sub-exponential reference-age witness for `hybridWiredWifi`. -/
theorem hybridWiredWifi_refAgeWitness :
    RegimeRefAgeWitness hybridWiredWifi (10 / 3) 2 250 2 10000 2 := by
  refine mkRegimeRefAgeWitness hybridWiredWifi (by norm_num) (by norm_num) ?_ ?_ ?_
  · intro h; fin_cases h <;>
      norm_num [hybridWiredWifi, laptopWifiHost, rtWifiHost, rtWiredHost, DurationLaw.exponential]
  · intro i j; fin_cases i <;> fin_cases j <;>
      norm_num [hybridWiredWifi, RegimeLayout.link, pairSelect, wifiLink, wiredLink, loopbackLink,
        DurationLaw.exponential]
  · norm_num [hybridWiredWifi, laptopWifiHost, rtWifiHost, shortStorm, DurationLaw.exponential]

/-- Sub-exponential reference-age witness for `mixedSpeakerWifi`. -/
theorem mixedSpeakerWifi_refAgeWitness :
    RegimeRefAgeWitness mixedSpeakerWifi (10 / 3) 2 250 2 10000 2 := by
  refine mkRegimeRefAgeWitness mixedSpeakerWifi (by norm_num) (by norm_num) ?_ ?_ ?_
  · intro h; fin_cases h <;>
      norm_num [mixedSpeakerWifi, rtWifiHost, rtWiredHost, DurationLaw.exponential]
  · intro i j; fin_cases i <;> fin_cases j <;>
      norm_num [mixedSpeakerWifi, RegimeLayout.link, pairSelect, wiredLink, wifiLink, wifiPeerLink,
        loopbackLink, DurationLaw.exponential]
  · norm_num [mixedSpeakerWifi, rtWiredHost, shortStorm, DurationLaw.exponential]

/-- Sub-exponential reference-age witness for `clusteredWifi`. -/
theorem clusteredWifi_refAgeWitness :
    RegimeRefAgeWitness clusteredWifi (1 / 2) 2 250 2 10000 2 := by
  refine mkRegimeRefAgeWitness clusteredWifi (by norm_num) (by norm_num) ?_ ?_ ?_
  · intro h; fin_cases h <;>
      norm_num [clusteredWifi, laptopWifiHost, rtWifiHost, DurationLaw.exponential]
  · intro i j; fin_cases i <;> fin_cases j <;>
      norm_num [clusteredWifi, RegimeLayout.link, pairSelect, clusteredWifiLink,
        clusteredWifiPeerLink, wifiLink, clusteredOutage, loopbackLink, DurationLaw.exponential]
  · norm_num [clusteredWifi, laptopWifiHost, rtWifiHost, clusteredStorm, clusteredChannelStorm]

/-- Concrete geometric cluster-burst link-pause law for `clusteredWifi`: geometric clusters
(`stopProb = 1 / 2`, mean 2 sub-pauses) of `Exp(40)` sub-pauses (mean `25 ms` each, cluster mean
`50 ms`, matching `wifiLink.pause` mean `1 / 20 s` and onset rate `1 / 5 s⁻¹`). -/
def clusteredWifiLinkPauseBurst : ClusteredBurstLaw :=
  clusteredBurstLaw_of_exp (1 / 2) 40 (by norm_num) (by norm_num) (by norm_num)

/-- Sub-exponential MGF of `clusteredWifiLinkPauseBurst`: exact `20 / (20 - θ)` for `0 < θ < 20`. -/
theorem clusteredWifiLinkPauseBurst_subExp {θ : ℝ} (hθ : 0 < θ) (h20 : θ < 20) :
    SubExpLaw clusteredWifiLinkPauseBurst.measure θ (20 / (20 - θ)) := by
  have h := subExpLaw_clusteredBurst_exp clusteredWifiLinkPauseBurst rfl (by norm_num) hθ
    (by dsimp [clusteredWifiLinkPauseBurst, clusteredBurstLaw_of_exp]; linarith)
  refine h.mono_M (le_of_eq ?_)
  dsimp [clusteredWifiLinkPauseBurst, clusteredBurstLaw_of_exp]; norm_num

/-- Link-pause load bound `< 1` for `clusteredWifi` upgraded with `clusteredWifiLinkPauseBurst` at
onset rate `1 / 5 s⁻¹` (`load = 1 / 100 < 1`). -/
theorem clusteredWifiLinkPauseBurst_load_lt_one (_ _ : Fin 3) :
    (1 / 5 : ℝ) * ((∫ x, x ∂clusteredWifiLinkPauseBurst.subLaw)
      / clusteredWifiLinkPauseBurst.stopProb) < 1 := by
  have hmean : ∫ x, x ∂clusteredWifiLinkPauseBurst.subLaw = 1 / 40 := by
    have h := (DurationLaw.exponential 40 (by norm_num)).integral_eq
    have heq : (DurationLaw.exponential 40 (by norm_num)).law = expMeasure 40 := by
      simp [DurationLaw.law, DurationLaw.exponential, hyperExp2Law]
    rw [heq] at h; dsimp [clusteredWifiLinkPauseBurst, clusteredBurstLaw_of_exp]
    rw [h]; norm_num [DurationLaw.mean, DurationLaw.exponential]
  rw [hmean]; dsimp [clusteredWifiLinkPauseBurst, clusteredBurstLaw_of_exp]; norm_num

/-- `clusteredWifi` member upgraded with geometric cluster link pauses via
`Member.withClusteredLinkPause`. -/
def clusteredWifiMemberWithClusteredLinkPause : Member clusteredWifi.told :=
  (mkRegimeMember clusteredWifi).withClusteredLinkPause
    (fun _ _ => 1 / 5) (fun _ _ => by norm_num)
    (fun _ _ => clusteredWifiLinkPauseBurst) clusteredWifiLinkPauseBurst_load_lt_one

/-- Direct `streaming_refAgeFrameDomReal_moments_det` instantiation for `wiredLan` (`r : Fin 2`). -/
theorem wiredLan_refAgeFrameDomReal_moments_det {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2} (hD : Prior wiredLan.told (mkRegimeMember wiredLan) P D)
    (maxGridLat : ℝ) (lookahead : ℕ+) (r : Fin 2) {Q : ℕ → ℕ} (hQ : ∀ b, Q b < Q (b + 1)) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ n : ℕ, ExpTailMomentBounds P (fun ω =>
      refAgeFrameDomReal wiredLan.told (mkRegimeMember wiredLan) maxGridLat lookahead r Q n (D ω))
      C α := wiredLan_refAgeWitness.refAgeFrameDomReal_moments_det hD maxGridLat lookahead r hQ

/-- Direct `streaming_refAgeFrameDomReal_moments_det` instantiation for `wifi` (`r : Fin 2`). -/
theorem wifi_refAgeFrameDomReal_moments_det {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw (Fin 3) 2} (hD : Prior wifi.told (mkRegimeMember wifi) P D)
    (maxGridLat : ℝ) (lookahead : ℕ+) (r : Fin 2) {Q : ℕ → ℕ} (hQ : ∀ b, Q b < Q (b + 1)) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ n : ℕ, ExpTailMomentBounds P (fun ω =>
      refAgeFrameDomReal wifi.told (mkRegimeMember wifi) maxGridLat lookahead r Q n (D ω)) C α :=
  wifi_refAgeWitness.refAgeFrameDomReal_moments_det hD maxGridLat lookahead r hQ

/-- Direct `streaming_refAgeFrameDomReal_moments_det` instantiation for `hybridWiredWifi`. -/
theorem hybridWiredWifi_refAgeFrameDomReal_moments_det {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {D : Ω → Draw (Fin 3) 2}
    (hD : Prior hybridWiredWifi.told (mkRegimeMember hybridWiredWifi) P D)
    (maxGridLat : ℝ) (lookahead : ℕ+) (r : Fin 2) {Q : ℕ → ℕ} (hQ : ∀ b, Q b < Q (b + 1)) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ n : ℕ, ExpTailMomentBounds P (fun ω =>
      refAgeFrameDomReal hybridWiredWifi.told (mkRegimeMember hybridWiredWifi) maxGridLat lookahead
        r Q n (D ω)) C α :=
  hybridWiredWifi_refAgeWitness.refAgeFrameDomReal_moments_det hD maxGridLat lookahead r hQ

/-- Direct `streaming_refAgeFrameDomReal_moments_det` instantiation for `mixedSpeakerWifi`. -/
theorem mixedSpeakerWifi_refAgeFrameDomReal_moments_det {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {D : Ω → Draw (Fin 3) 2}
    (hD : Prior mixedSpeakerWifi.told (mkRegimeMember mixedSpeakerWifi) P D)
    (maxGridLat : ℝ) (lookahead : ℕ+) (r : Fin 2) {Q : ℕ → ℕ} (hQ : ∀ b, Q b < Q (b + 1)) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ n : ℕ, ExpTailMomentBounds P (fun ω =>
      refAgeFrameDomReal mixedSpeakerWifi.told (mkRegimeMember mixedSpeakerWifi) maxGridLat
        lookahead r Q n (D ω)) C α :=
  mixedSpeakerWifi_refAgeWitness.refAgeFrameDomReal_moments_det hD maxGridLat lookahead r hQ

/-- Direct `streaming_refAgeFrameDomReal_moments_det` instantiation for `asymmetricLan`. -/
theorem asymmetricLan_refAgeFrameDomReal_moments_det {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {D : Ω → Draw (Fin 3) 2}
    (hD : Prior asymmetricLan.told (mkRegimeMember asymmetricLan) P D)
    (maxGridLat : ℝ) (lookahead : ℕ+) (r : Fin 2) {Q : ℕ → ℕ} (hQ : ∀ b, Q b < Q (b + 1)) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ n : ℕ, ExpTailMomentBounds P (fun ω =>
      refAgeFrameDomReal asymmetricLan.told (mkRegimeMember asymmetricLan) maxGridLat lookahead r
        Q n (D ω)) C α :=
  asymmetricLan_refAgeWitness.refAgeFrameDomReal_moments_det hD maxGridLat lookahead r hQ

/-- Direct `streaming_refAgeFrameDomReal_moments_det` instantiation for `clusteredWifi`. -/
theorem clusteredWifi_refAgeFrameDomReal_moments_det {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {D : Ω → Draw (Fin 3) 2}
    (hD : Prior clusteredWifi.told (mkRegimeMember clusteredWifi) P D)
    (maxGridLat : ℝ) (lookahead : ℕ+) (r : Fin 2) {Q : ℕ → ℕ} (hQ : ∀ b, Q b < Q (b + 1)) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ n : ℕ, ExpTailMomentBounds P (fun ω =>
      refAgeFrameDomReal clusteredWifi.told (mkRegimeMember clusteredWifi) maxGridLat lookahead r
        Q n (D ω)) C α :=
  clusteredWifi_refAgeWitness.refAgeFrameDomReal_moments_det hD maxGridLat lookahead r hQ

/-- Direct `streaming_refAgeFrameDomReal_moments_clusteredLinkPause_det` instantiation for
`clusteredWifi` upgraded with `clusteredWifiLinkPauseBurst` (`r : Fin 2`). -/
theorem clusteredWifi_clusteredLinkPause_refAgeFrameDomReal_moments_det {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw (Fin 3) 2}
    (hD : Prior clusteredWifi.told clusteredWifiMemberWithClusteredLinkPause P D)
    (maxGridLat : ℝ) (lookahead : ℕ+) (r : Fin 2) {Q : ℕ → ℕ} (hQ : ∀ b, Q b < Q (b + 1)) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ n : ℕ, ExpTailMomentBounds P (fun ω =>
      refAgeFrameDomReal clusteredWifi.told clusteredWifiMemberWithClusteredLinkPause maxGridLat
        lookahead r Q n (D ω)) C α :=
  streaming_refAgeFrameDomReal_moments_clusteredLinkPause_det
    (fun _ _ => 1 / 5) (fun _ _ => by norm_num) (fun _ _ => clusteredWifiLinkPauseBurst)
    clusteredWifiLinkPauseBurst_load_lt_one hD clusteredWifi_refAgeWitness.subExp
    clusteredWifi_refAgeWitness.stable clusteredWifi_refAgeWitness.stormSub
    clusteredWifi_refAgeWitness.stormStab clusteredWifi_refAgeWitness.chanSub
    clusteredWifi_refAgeWitness.chanStab
    (fun _ _ => (clusteredWifiLinkPauseBurst_subExp (by norm_num) (by norm_num)).mono_M
      (by norm_num))
    (fun _ _ => by norm_num) clusteredWifi_refAgeWitness.jitter clusteredWifi_refAgeWitness.dev
    maxGridLat lookahead r hQ clusteredWifi_refAgeWitness.buffer

end DirectMomentInstantiations


/-! ## Section 2 — Bridge from `AudioArrivedBefore` / `stepHanded` to `refAgeFrameDomReal` -/

section HandoverToRefAgeBridge

variable {H : Type} {R : ℕ}

/-- Explicit sender-emission predicate for capture block `b_cap` toward destination `dst` at
network send index `q_idx`: at some execution step `n_h` occurring at `w.source.handed b_cap`, the
sender emits a `Msg.audio b_cap ...` packet to `dst` as message index `q_idx`. -/
def HandoverEmitsAudio [DecidableEq H] [Fintype H] (m : Told H R) (la : ℕ+)
    (c : Weights) (u adaptTime : ℝ) (w : World H R) (dst : H) (b_cap q_idx : ℕ) : Prop :=
  let σ := adaptiveCodedSolutionOfTold m la c u adaptTime
  ∃ n_h l first cr tl fr inf cs,
    σ.eventTime w la n_h = w.source.handed b_cap
      ∧ (sendsAt σ w la n_h m.sender)[l]?
          = some (dst, Msg.audio b_cap first cr tl fr inf, cs)
      ∧ (σ.states w la n_h).sentCount m.sender dst
          + countTo (sendsAt σ w la n_h m.sender) l dst = q_idx

/-- Shifting the frame index by `k` capture blocks shifts `frameUpperBlock` by exactly `k`. -/
theorem frameUpperBlock_add_mul_capBlock (m : Told H R) (maxGridLat : ℝ) (n k : ℕ) :
    frameUpperBlock m maxGridLat (n + k * m.devBlockSize none)
      = frameUpperBlock m maxGridLat n + k := by
  unfold frameUpperBlock
  rw [show n + k * m.devBlockSize none + Nat.ceil (max 0 ((maxGridLat + 1) * m.rate))
      = (n + Nat.ceil (max 0 ((maxGridLat + 1) * m.rate))) + k * m.devBlockSize none by omega,
    Nat.add_mul_div_right _ _ (m.devBlockSize_pos none)]
  omega

/-- **Delivery-to-`AudioArrivedBefore` lift (`audioArrivedBefore_of_handoverEmitsAudio`):**
on a regular shaped `Builds` world, whenever block `b_cap` is emitted at handover with message
index `q_idx` and `d.deliveryAtM` delivers it strictly before `(w.speaker r).asked b_out` at step
`s`, `AudioArrivedBefore` holds at `(w.host r, s, b_cap)`. -/
theorem audioArrivedBefore_of_handoverEmitsAudio [DecidableEq H] [Fintype H]
    {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}
    (hB : Builds m f d w) (hd : d.Regular f) (hs : d.Shaped f)
    (la : ℕ+) (c : Weights) (u adaptTime : ℝ) {r : Fin R} {s b_out b_cap q_idx : ℕ} {t_deliv : Time}
    (hEmit : HandoverEmitsAudio m la c u adaptTime w (w.host r) b_cap q_idx)
    (hE : earliest (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la s).toState.key w)
      ((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la s).toState.due
      = some (.asked r b_out))
    (hdeliv : d.deliveryAtM f m.sender (m.host r) (d.handedAtM f b_cap) q_idx = some t_deliv)
    (hlt : t_deliv < (w.speaker r).asked b_out) :
    AudioArrivedBefore (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
      (w.host r) s b_cap := by
  set σ := adaptiveCodedSolutionOfTold m la c u adaptTime
  obtain ⟨n_h, l, first, cr, tl, fr, inf, cs, htime, hsend, hq⟩ := hEmit
  have hhost : w.host r = m.host r := congrFun hB.toDevices.host_eq r
  have htimes := builds_times_eq_AtM hB hd hs
  have hnet : w.network.deliver m.sender (w.host r) (σ.eventTime w la n_h)
      ((σ.states w la n_h).sentCount m.sender (w.host r)
        + countTo (sendsAt σ w la n_h m.sender) l (w.host r)) = some t_deliv := by
    rw [htime, hq, hB.deliver, hhost, htimes.2.2.1 b_cap, ← deliveryAtM_eq_of_regular_shaped hd hs]
    exact hdeliv
  obtain ⟨msg, hmem, harr, horig, hdst, hcont⟩ := inFlight_of_sendsAt σ w la hsend hnet
  have hts : σ.eventTime w la s = (w.speaker r).asked b_out := by
    unfold CodedSolution.eventTime; rw [hE]; rfl
  have htafter : σ.eventTime w la n_h < t_deliv := w.network.after _ _ _ _ _ hnet
  have hns : n_h + 1 ≤ s := by
    by_contra hge
    linarith [CodedSolution.eventTime_mono σ w la (by omega : s ≤ n_h)]
  obtain ⟨br, hview⟩ := coded_inFlight_delivered_before_asked_mem_views σ w la hns hmem hE
    (harr.symm ▸ hlt)
  refine ⟨_, hdst ▸ hview, msg.origin, first, cr, tl, fr, inf,
    cs.authorize ((σ.states w la (n_h + 1)).held m.sender), br,
    (w.clock msg.destination).read msg.reached, ?_⟩
  simp only [hcont, hdst]

/-- **Per-block reference-age bound from `capBlockDelivAtM`**
(`algo_refAge_le_of_capBlockDelivAtM`): unifies local (`w.host r = m.sender`) and remote
(`w.host r ≠ m.sender`) speakers, connecting `capBlockDelivAtM` to `algo_refAge_le_of_delivered`. -/
theorem algo_refAge_le_of_capBlockDelivAtM [DecidableEq H] [Fintype H]
    {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}
    (hB : Builds m f d w) (hd : d.Regular f) (hs : d.Shaped f)
    (la : ℕ+) (c : Weights) (u adaptTime : ℝ) {r : Fin R} {Q : ℕ → ℕ}
    {s b_out b_cap k ref : ℕ} {refRead tgt t_deliv : ℝ}
    (hEmit : w.host r ≠ m.sender → capBlockKeptM m f b_cap d →
      HandoverEmitsAudio m la c u adaptTime w (w.host r) b_cap (Q b_cap))
    (hE : earliest (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la s).toState.key w)
      ((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la s).toState.due
      = some (.asked r b_out))
    (hcap : (hostStateAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
      (w.host r) s).capRef = some (ref, refRead, tgt))
    (hdeliv : capBlockDelivAtM m f r Q b_cap d = some t_deliv)
    (hlt : t_deliv < (w.speaker r).asked b_out) :
    let p := paramsOfTold m la c u adaptTime
    (b_cap - ((p.fecK : ℕ) - 1)) * m.devBlockSize none ≤ ref
      ∧ (w.speaker r).out k - w.source.capture ref
          ≤ ((w.speaker r).out k - w.source.capture (b_cap * m.devBlockSize none))
            + (((p.fecK : ℕ) - 1 : ℕ) : ℝ) * capBlockSpanHi m := by
  have hhost : w.host r = m.host r := congrFun hB.toDevices.host_eq r
  have htimes := builds_times_eq_AtM hB hd hs
  have hdeliv_arg : (w.host r = m.sender
        ∧ b_cap < ((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la s).handedNext)
      ∨ (w.host r ≠ m.sender
        ∧ AudioArrivedBefore (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
            (w.host r) s b_cap) := by
    by_cases hloc : w.host r = m.sender
    · left; refine ⟨hloc, coded_handed_lt_of_time_lt _ w la hE ?_⟩
      unfold capBlockDelivAtM at hdeliv; rw [ite_eq_left (hhost.symm.trans hloc)] at hdeliv
      rw [htimes.2.2.1 b_cap, Option.some.inj hdeliv]; exact hlt
    · unfold capBlockDelivAtM at hdeliv
      rw [ite_eq_right (fun h => hloc (hhost.trans h))] at hdeliv
      by_cases hk : capBlockKeptM m f b_cap d
      · rw [ite_eq_left hk] at hdeliv
        exact Or.inr ⟨hloc, audioArrivedBefore_of_handoverEmitsAudio hB hd hs la c u adaptTime
          (hEmit hloc hk) hE hdeliv hlt⟩
      · rw [ite_eq_right hk] at hdeliv
        exact absurd hdeliv (by simp)
  have hcb : (ToldConfig.ofTold m).capBlock = m.devBlockSize none :=
    Nat.max_eq_right (m.devBlockSize_pos none)
  simpa only [hcb] using
    algo_refAge_le_of_delivered hB.toDevices hd la c u adaptTime (k := k) hdeliv_arg hcap

/-- **Sample-level bridge to `DeliveryAgeTail.refAgeDom` (`algo_refAge_le_refAgeDom`):**
bounds `(w.speaker r).out k - w.source.capture ref` by `refAgeDom m f r Q k d` plus the explicit
FEC slack `((p.fecK - 1) : ℝ) * capBlockSpanHi m`. -/
theorem algo_refAge_le_refAgeDom [DecidableEq H] [Fintype H]
    {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}
    (hB : Builds m f d w) (hd : d.Regular f) (hs : d.Shaped f)
    (la : ℕ+) (c : Weights) (u adaptTime : ℝ) {r : Fin R} {Q : ℕ → ℕ}
    {s b_out k ref : ℕ} {refRead tgt : ℝ}
    (hEmit : ∀ b_cap, w.host r ≠ m.sender → capBlockKeptM m f b_cap d →
      HandoverEmitsAudio m la c u adaptTime w (w.host r) b_cap (Q b_cap))
    (hk : k ∈ (w.speaker r).block b_out)
    (hE : earliest (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la s).toState.key w)
      ((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la s).toState.due
      = some (.asked r b_out))
    (hcap : (hostStateAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
      (w.host r) s).capRef = some (ref, refRead, tgt)) :
    let p := paramsOfTold m la c u adaptTime
    (w.speaker r).out k - w.source.capture ref
      ≤ refAgeDom m f r Q k d + (((p.fecK : ℕ) - 1 : ℕ) : ℝ) * capBlockSpanHi m := by
  intro p
  have htimes := builds_times_eq_AtM hB hd hs
  have hgap := out_sub_asked_le_spkAskGap hB.toDevices hs hk
  have hbase :
      (w.speaker r).out k - w.source.capture ref ≤ max 0 (d.outAtM f r k - d.captureAtM f 0) := by
    rw [← htimes.2.1 r k, ← htimes.1 0]
    exact (sub_le_sub_left (w.source.capture_strictMono.monotone (Nat.zero_le ref)) _).trans
      (le_max_right _ _)
  have hslack : 0 ≤ (((p.fecK : ℕ) - 1 : ℕ) : ℝ) * capBlockSpanHi m :=
    mul_nonneg (Nat.cast_nonneg _) (capBlockSpanHi_pos m).le
  rw [← sub_le_iff_le_add]; refine le_ciInf fun b => ?_; unfold refAgeCand
  cases hcd : capBlockDelivAtM m f r Q b d with
  | none => linarith
  | some t_deliv =>
    dsimp only; split_ifs with hlt
    · have hbd := (algo_refAge_le_of_capBlockDelivAtM hB hd hs la c u adaptTime (k := k)
        (hEmit b) hE hcap hcd (by rw [← htimes.2.1 r k] at hlt; linarith)).2
      rw [← htimes.2.1 r k, ← htimes.1 (b * m.devBlockSize none)]
      linarith [le_max_right 0 ((w.speaker r).out k - w.source.capture (b * m.devBlockSize none))]
    · linarith

private theorem sendAll_askedNext [DecidableEq H] {Msg : Type} (w : World H R) (h : H) (t : Time)
    (held : Finset ℕ) (sends : List (H × Msg × CodedSend)) (st : CodedState H R Msg) :
    (st.sendAll w h t held sends).askedNext = st.askedNext := by
  induction sends generalizing st with
  | nil => rfl
  | cons s ss ih => exact ih _

private theorem handle_askedNext [DecidableEq H] {Msg : Type} (σ : CodedSolution H R Msg)
    (w : World H R) (la : ℕ+) (st : CodedState H R Msg) (h : H) (t : Time)
    (obs : Observation H R (Msg × CodedSend)) :
    (st.handle σ w la h t obs).askedNext = st.askedNext := by
  unfold CodedState.handle
  exact sendAll_askedNext w h t _ _ _

private theorem asked_step_unique [DecidableEq H] {Msg : Type} (σ : CodedSolution H R Msg)
    (w : World H R) (la : ℕ+) {r : Fin R} {b s₁ s₂ : ℕ}
    (h1 : earliest ((σ.states w la s₁).toState.key w) (σ.states w la s₁).toState.due
      = some (.asked r b))
    (h2 : earliest ((σ.states w la s₂).toState.key w) (σ.states w la s₂).toState.due
      = some (.asked r b)) :
    s₁ = s₂ := by
  have hmono : ∀ a c, a ≤ c → (σ.states w la a).askedNext r ≤ (σ.states w la c).askedNext r := by
    intro a c hac; induction hac with
    | refl => exact le_rfl
    | @step j _ ih =>
      refine ih.trans ?_
      change (σ.states w la j).askedNext r ≤ ((σ.states w la j).step σ w la).askedNext r
      unfold CodedState.step; cases he : earliest _ _ with
      | none => exact le_rfl
      | some du => cases du with
        | handed _ => dsimp only; rw [handle_askedNext]
        | asked r' b' =>
            dsimp only
            by_cases hr : r' = r
            · rcases hr with rfl; simp only [Function.update_self]
              have hme := (earliest_spec _ _ _ he).1
              have : (σ.states w la j).askedNext r' = b' := by
                simp only [State.due, List.mem_append, List.mem_cons, List.mem_map,
                  List.mem_finRange] at hme
                rcases hme with (((h | ⟨r'', -, hr''⟩) | ⟨_, -, hc⟩) | ⟨_, -, hc⟩)
                · cases h
                · obtain ⟨rfl, rfl⟩ := Due.asked.inj hr''; rfl
                · cases hc
                · cases hc
              omega
            · simp only [Function.update_of_ne (Ne.symm hr), le_rfl]
        | arrival q =>
            dsimp only; cases (σ.states w la j).inFlight[q]? with
            | none => exact le_rfl
            | some _ => dsimp only; rw [handle_askedNext]
        | timer q =>
            dsimp only; cases (σ.states w la j).timers[q]? with
            | none => exact le_rfl
            | some _ => dsimp only; rw [handle_askedNext]
  have hnot_lt : ∀ m₁ m₂, m₁ < m₂ →
      earliest ((σ.states w la m₁).toState.key w) (σ.states w la m₁).toState.due
        = some (.asked r b) →
      earliest ((σ.states w la m₂).toState.key w) (σ.states w la m₂).toState.due
        = some (.asked r b) →
      False := fun m₁ m₂ hlt he1 he2 => by
    have hsucc : (σ.states w la (m₁ + 1)).askedNext r = b + 1 := by
      change ((σ.states w la m₁).step σ w la).askedNext r = b + 1
      unfold CodedState.step; rw [he1]; simp only [Function.update_self]
    have hm := (earliest_spec _ _ _ he2).1
    simp only [State.due, List.mem_append, List.mem_cons, List.mem_map, List.mem_finRange] at hm
    have heq2 : (σ.states w la m₂).askedNext r = b := by
      rcases hm with (((h | ⟨r', -, hr'⟩) | ⟨_, -, hc⟩) | ⟨_, -, hc⟩)
      · cases h
      · obtain ⟨rfl, rfl⟩ := Due.asked.inj hr'; rfl
      · cases hc
      · cases hc
    have := hmono (m₁ + 1) m₂ (Nat.succ_le_of_lt hlt); omega
  rcases lt_trichotomy s₁ s₂ with h | h | h
  · exact absurd (hnot_lt s₁ s₂ h h1 h2) id
  · exact h
  · exact absurd (hnot_lt s₂ s₁ h h2 h1) id

/-- **Frame-level bridge to `DeliveryAgeTail.refAgeFrameDomReal`**
(`algo_refAge_le_refAgeFrameDomReal`): for any played sample `k` covering source frame `n`
`p.maxLat ≤ maxGridLat`, bounds `(w.speaker r).out k - w.source.capture ref` pathwise by the
`k`-independent dominator `refAgeFrameDomReal` at frame `n + (p.fecK - 1) * bs` plus the explicit
FEC slack `((p.fecK - 1) : ℝ) * capBlockSpanHi m`. -/
theorem algo_refAge_le_refAgeFrameDomReal [DecidableEq H] [Fintype H]
    {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}
    (hB : Builds m f d w) (hd : d.Regular f) (hs : d.Shaped f)
    (la : ℕ+) (c : Weights) (u adaptTime maxGridLat : ℝ) {r : Fin R} {Q : ℕ → ℕ}
    {k n s b_out ref : ℕ} {refRead tgt : ℝ}
    (hmaxLat : (paramsOfTold m la c u adaptTime).maxLat ≤ maxGridLat)
    (hEmit : ∀ b_cap, w.host r ≠ m.sender → capBlockKeptM m f b_cap d →
      HandoverEmitsAudio m la c u adaptTime w (w.host r) b_cap (Q b_cap))
    (hcov : Covers ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r) k n)
    (hk : k ∈ (w.speaker r).block b_out)
    (hE : earliest (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la s).toState.key w)
      ((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la s).toState.due
      = some (.asked r b_out))
    (hcap : (hostStateAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
      (w.host r) s).capRef = some (ref, refRead, tgt))
    (hfin : forwardDeliveryLag m f r Q
      (frameUpperBlock m maxGridLat (n + ((paramsOfTold m la c u adaptTime).fecK - 1)
        * m.devBlockSize none)) d ≠ ⊤) :
    let p := paramsOfTold m la c u adaptTime
    (w.speaker r).out k - w.source.capture ref
      ≤ refAgeFrameDomReal m f maxGridLat la r Q
          (n + ((p.fecK : ℕ) - 1) * m.devBlockSize none) d
        + (((p.fecK : ℕ) - 1 : ℕ) : ℝ) * capBlockSpanHi m := by
  intro p
  set σ := adaptiveCodedSolutionOfTold m la c u adaptTime
  set bs := m.devBlockSize none; have hbs : 1 ≤ bs := m.devBlockSize_pos none
  obtain ⟨x, y, hx, -, -, hy2, hxn, hny⟩ := hcov
  obtain ⟨b', s', hk', -, hE', ref', refRead', tgt', hcap', hlo, hhi⟩ :=
    adaptiveCodedSolution_played_frame_age_bounded (ToldConfig.ofTold m) p w la hx
  have hb_eq : b' = b_out := by
    have h1 := List.mem_range'.1 hk'
    have h2 := List.mem_range'.1 hk
    rcases lt_trichotomy b' b_out with hlt | heq | hgt
    · have := (w.speaker r).first_strictMono.monotone (show b' + 1 ≤ b_out by omega); omega
    · exact heq
    · have := (w.speaker r).first_strictMono.monotone (show b_out + 1 ≤ b' by omega); omega
  subst hb_eq
  have hs_eq : s' = s := asked_step_unique σ w la hE' hE
  subst hs_eq
  have href_eq : ref' = ref := congrArg Prod.fst (Option.some.inj (hcap'.symm.trans hcap))
  subst href_eq
  set C_lat := Nat.ceil (max 0 ((maxGridLat + 1) * m.rate))
  set b_n := frameUpperBlock m maxGridLat n
  set b₀ := frameUpperBlock m maxGridLat (n + ((p.fecK : ℕ) - 1) * bs)
  have hb₀_eq : b₀ = b_n + ((p.fecK : ℕ) - 1) := frameUpperBlock_add_mul_capBlock m maxGridLat n _
  have href_lt_bn : ref' < b_n * bs := by
    have h1 : (ref' : ℝ) ≤ (n : ℝ) + (C_lat : ℝ) := by
      have hlat : (p.maxLat + 1) * m.rate ≤ (maxGridLat + 1) * m.rate :=
        mul_le_mul_of_nonneg_right (by linarith) m.rate_pos.le
      have hrt : (ToldConfig.ofTold m).rate = m.rate := rfl
      rw [hrt] at hlo
      have : (ref' : ℝ) ≤ (n : ℝ) + (maxGridLat + 1) * m.rate := by linarith
      exact this.trans (add_le_add le_rfl ((le_max_right 0 _).trans (Nat.le_ceil _)))
    have h2 : ref' ≤ n + C_lat := by exact_mod_cast h1
    have hdm : ((n + C_lat) / bs) * bs + (n + C_lat) % bs = n + C_lat := by
      simpa only [Nat.mul_comm] using Nat.div_add_mod (n + C_lat) bs
    have hmod := Nat.mod_lt (n + C_lat) hbs
    dsimp only [b_n, frameUpperBlock, C_lat, bs] at *
    rw [Nat.add_mul, one_mul]; omega
  have hn_le_ref : n ≤ ref' + bs + la.val + 2 := by
    have hcb : (ToldConfig.ofTold m).capBlock = bs := Nat.max_eq_right hbs
    have hla : p.lookahead = la := rfl
    rw [hcb, hla] at hhi
    have h1 : (n : ℝ) < ((ref' + bs + la.val + 2 : ℕ) : ℝ) := by push_cast; linarith
    exact le_of_lt (by exact_mod_cast h1)
  have hidx_le : (b_n + 1) * bs - 1 - ref' ≤ C_lat + 3 * bs + la.val + 2 := by
    have hbn_le : b_n * bs ≤ n + C_lat + bs := by
      dsimp only [b_n, frameUpperBlock, C_lat, bs]; rw [Nat.add_mul, one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
    rw [Nat.add_mul, one_mul] at *; omega
  have htimes := builds_times_eq_AtM hB hd hs
  have hgap := out_sub_asked_le_spkAskGap hB.toDevices hs hk
  have hcap_diff : d.captureAtM f ((b₀ + 1) * bs - 1) - w.source.capture ref'
      ≤ ((C_lat + 3 * bs + la.val + 2 : ℕ) : ℝ) * (Real.exp m.clockTolerance / m.rate)
        + (((p.fecK : ℕ) - 1 : ℕ) : ℝ) * capBlockSpanHi m := by
    rw [htimes.1 ref', Draw.captureAtM_eq hd, Draw.captureAtM_eq hd]
    have hle_idx : ref' ≤ (b₀ + 1) * bs - 1 := by rw [hb₀_eq, Nat.add_mul, Nat.add_mul]; omega
    have hdiff_nat :
        (b₀ + 1) * bs - 1 - ref' ≤ (C_lat + 3 * bs + la.val + 2) + ((p.fecK : ℕ) - 1) * bs := by
      rw [hb₀_eq, Nat.add_mul, Nat.add_mul, one_mul] at *; omega
    have hdiff_r : (((b₀ + 1) * bs - 1 - ref' : ℕ) : ℝ)
        ≤ ((C_lat + 3 * bs + la.val + 2 : ℕ) : ℝ) + (((p.fecK : ℕ) - 1 : ℕ) : ℝ) * (bs : ℝ) := by
      have h1 : (((b₀ + 1) * bs - 1 - ref' : ℕ) : ℝ)
          ≤ (((C_lat + 3 * bs + la.val + 2) + ((p.fecK : ℕ) - 1) * bs : ℕ) : ℝ) := by
        exact_mod_cast hdiff_nat
      simpa only [Nat.cast_add, Nat.cast_mul] using h1
    refine (captureAt_sub_bounds hd hs hle_idx).2.trans ((mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hdiff_r m.rate_pos.le) (Real.exp_pos _).le).trans_eq ?_)
    unfold capBlockSpanHi; dsimp only [bs]; ring
  have hlag_ge : ENNReal.ofReal ((w.speaker r).out k - w.source.capture ref'
        - frameAgeSlack m maxGridLat la r - (((p.fecK : ℕ) - 1 : ℕ) : ℝ) * capBlockSpanHi m)
      ≤ forwardDeliveryLag m f r Q b₀ d := by
    unfold forwardDeliveryLag; refine le_iInf fun ⟨b, hb_ge⟩ => ?_
    cases hcd : capBlockDelivAtM m f r Q b d with
    | none => exact le_top
    | some t_deliv =>
      dsimp only
      have hge_ask : (w.speaker r).asked b' ≤ t_deliv := by
        by_contra hlt_d; push Not at hlt_d
        have href_ge := (algo_refAge_le_of_capBlockDelivAtM hB hd hs la c u adaptTime (k := k)
          (hEmit b) hE hcap hcd hlt_d).1
        have := (Nat.mul_le_mul_right bs
          (show b_n ≤ b - ((p.fecK : ℕ) - 1) by omega)).trans href_ge
        omega
      refine ENNReal.ofReal_le_ofReal ?_
      have hfs : frameAgeSlack m maxGridLat la r
          = spkAskGap m r + ((C_lat + 3 * bs + la.val + 2 : ℕ) : ℝ)
            * (Real.exp m.clockTolerance / m.rate) := rfl
      linarith
  have hreal : (w.speaker r).out k - w.source.capture ref' - frameAgeSlack m maxGridLat la r
        - (((p.fecK : ℕ) - 1 : ℕ) : ℝ) * capBlockSpanHi m
      ≤ (forwardDeliveryLag m f r Q b₀ d).toReal := by
    have htr := ENNReal.toReal_mono hfin hlag_ge
    rw [ENNReal.toReal_ofReal'] at htr
    exact (le_max_left _ 0).trans htr
  unfold refAgeFrameDomReal; dsimp only [b₀] at hreal; linarith

/-- **Zero-FEC-slack specialization of `algo_refAge_le_refAgeFrameDomReal`** when `p.fecK = 1`. -/
theorem algo_refAge_le_refAgeFrameDomReal_fecOne [DecidableEq H] [Fintype H]
    {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}
    (hB : Builds m f d w) (hd : d.Regular f) (hs : d.Shaped f)
    (la : ℕ+) (c : Weights) (u adaptTime maxGridLat : ℝ) {r : Fin R} {Q : ℕ → ℕ}
    {k n s b_out ref : ℕ} {refRead tgt : ℝ}
    (hfec : ((paramsOfTold m la c u adaptTime).fecK : ℕ) = 1)
    (hmaxLat : (paramsOfTold m la c u adaptTime).maxLat ≤ maxGridLat)
    (hEmit : ∀ b_cap, w.host r ≠ m.sender → capBlockKeptM m f b_cap d →
      HandoverEmitsAudio m la c u adaptTime w (w.host r) b_cap (Q b_cap))
    (hcov : Covers ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r) k n)
    (hk : k ∈ (w.speaker r).block b_out)
    (hE : earliest (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la s).toState.key w)
      ((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la s).toState.due
      = some (.asked r b_out))
    (hcap : (hostStateAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
      (w.host r) s).capRef = some (ref, refRead, tgt))
    (hfin : forwardDeliveryLag m f r Q (frameUpperBlock m maxGridLat n) d ≠ ⊤) :
    (w.speaker r).out k - w.source.capture ref ≤ refAgeFrameDomReal m f maxGridLat la r Q n d := by
  simpa only [hfec, Nat.sub_self, zero_mul, add_zero, Nat.cast_zero] using
    algo_refAge_le_refAgeFrameDomReal hB hd hs la c u adaptTime maxGridLat hmaxLat hEmit hcov hk
      hE hcap (by simpa only [hfec, Nat.sub_self, zero_mul, add_zero] using hfin)

/-- **Direct sample-latency composition (`algo_sampleLatency_le_refAgeFrameDomReal`):**
combines `adaptiveCodedSolution_sampleLatency_age_le` with `algo_refAge_le_refAgeFrameDomReal` so
every played sample `k` covering source frame `n` has sample latency bounded pathwise by the
`k`-independent dominator `refAgeFrameDomReal` plus explicit FEC and `maxLat` constants. -/
theorem algo_sampleLatency_le_refAgeFrameDomReal [DecidableEq H] [Fintype H]
    {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}
    (hB : Builds m f d w) (hd : d.Regular f) (hs : d.Shaped f)
    (la : ℕ+) (c : Weights) (u adaptTime maxGridLat : ℝ) {r : Fin R} {Q : ℕ → ℕ}
    {k n : ℕ} {x : ℝ}
    (hmaxLat : (paramsOfTold m la c u adaptTime).maxLat ≤ maxGridLat)
    (hEmit : ∀ b_cap, w.host r ≠ m.sender → capBlockKeptM m f b_cap d →
      HandoverEmitsAudio m la c u adaptTime w (w.host r) b_cap (Q b_cap))
    (hcov : Covers ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r) k n)
    (hx : (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some x)
    (hfin : forwardDeliveryLag m f r Q
      (frameUpperBlock m maxGridLat (n + ((paramsOfTold m la c u adaptTime).fecK - 1)
        * m.devBlockSize none)) d ≠ ⊤) :
    let p := paramsOfTold m la c u adaptTime
    0 ≤ (w.speaker r).out k - w.captured x
      ∧ (w.speaker r).out k - w.captured x
          ≤ refAgeFrameDomReal m f maxGridLat la r Q
              (n + ((p.fecK : ℕ) - 1) * m.devBlockSize none) d
            + (((p.fecK : ℕ) - 1 : ℕ) : ℝ) * capBlockSpanHi m
            + (p.maxLat + 1) * Real.exp m.clockTolerance := by
  intro p
  obtain ⟨hnn, b_out, s, ref, refRead, tgt, hk, -, hE, hcap, hlat⟩ :=
    adaptiveCodedSolution_sampleLatency_age_le hB.toDevices hd la c u adaptTime hx
  have href := algo_refAge_le_refAgeFrameDomReal hB hd hs la c u adaptTime maxGridLat hmaxLat
    hEmit hcov hk hE hcap hfin
  exact ⟨hnn, by linarith⟩

end HandoverToRefAgeBridge

end Unisono.Solutions.Adaptive
