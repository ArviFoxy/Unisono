/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Regimes

/-!
# Extended realistic deployments: low-latency wired LAN, non-RT speakers, and asymmetric Wi-Fi

Adds three realistic deployments complementing the six base deployments of
`Unisono.Solutions.Regimes`:

* **`lowLatencyWiredMember` (`lowLatencyWiredTold`):** a calibrated low-latency wired LAN
  deployment with small `128`-frame capture blocks (`2.67 ms`), `2 ms` and `4 ms` speaker leads,
  a `20 ms` target latency, a `1000`-message/s link budget, and two-phase wired link pauses
  (`9/10` mean `2 ms`, `1/10` mean `5 ms`, median `~1.4 ms`, p99.9 `~25 ms`), exercising small-block
  low-latency wired operation outside the `512`-frame `mkRegimeTold` defaults.
* **`stockSpeakerWifi`:** an all-Wi-Fi deployment where **every** host—both the sender and both
  speaker hosts—runs without real-time priority (`laptopWifiHost`: a scheduling pause every 10 s
  of mean 20 ms instead of 1/300 s of mean 2.5 ms), exercising receiver-side scheduling pauses and
  playback xruns on consumer speaker hardware.
* **`asymmetricWifiMember`:** a directionally asymmetric Wi-Fi `StreamingWorld.Member` whose
  downlink paths (`0 → 1`, `0 → 2`, `1 → 2`) carry heavier jitter (`4 ms` link and per-packet),
  loss (`2%`), pauses (`50 ms` every 5 s), outages (`150 ms` every 20 s), and storm bursts (`40 ms`
  every 2 s) than the reverse uplink paths (`1 ms` jitter, `0.5%` loss, `25 ms` pauses every 10 s,
  `100 ms` outages every 40 s, `25 ms` storm bursts every 4 s), proving that `StreamingWorld`
  supports genuine directional link asymmetry without modifying the specification.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Regimes

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2

/-! ## Non-RT stock-speaker Wi-Fi deployment -/

/-- **All hosts on Wi-Fi without real-time speaker priority** (`stockSpeakerWifi`): as `wifi`,
except that both speaker hosts also use `laptopWifiHost` (a scheduling pause every 10 s of mean
20 ms) rather than `rtWifiHost` (every 300 s of mean 2.5 ms). -/
def stockSpeakerWifi : RegimeLayout :=
  { wifi with
    host := fun _ => laptopWifiHost (1 / 10) shortStorm (by norm_num)
      (by norm_num [shortStorm, DurationLaw.mean, DurationLaw.exponential]) }

/-- A random world of `stockSpeakerWifi` exists. -/
theorem stockSpeakerWifi_exists_holds :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (world : Ω → World (Fin 3) 2),
      Holds stockSpeakerWifi.told (mkRegimeMember stockSpeakerWifi) P world :=
  stockSpeakerWifi.exists_holds

/-- The five-process cells of `stockSpeakerWifi` are stable. -/
theorem stockSpeakerWifi_cells_stable (s : Fin 2) :
    CellsStable stockSpeakerWifi (stockSpeakerWifi.told.host s) := by
  refine cellsStable_hosts ?_ ?_ s <;> apply cellsStable_of_lt <;>
    norm_num [cellRates, cellDurations, stockSpeakerWifi, wifi, wifiLink, laptopWifiHost,
      rtWifiHost, shortStorm, RegimeLayout.link, pairSelect, Fin.sum_univ_five,
      DurationLaw.mean, DurationLaw.exponential]

/-- The six-process cells (including the shared radio channel) of `stockSpeakerWifi` are stable. -/
theorem stockSpeakerWifi_cells6_stable (s : Fin 2) :
    CellsStable6 stockSpeakerWifi (stockSpeakerWifi.told.host s) := by
  refine cellsStable6_hosts ?_ ?_ s <;> apply cellsStable6_of_lt <;>
    norm_num [cellRates6, cellDurations6, stockSpeakerWifi, wifi, wifiLink, laptopWifiHost,
      rtWifiHost, shortStorm, RegimeLayout.link, pairSelect, Fin.sum_univ_six,
      DurationLaw.mean, DurationLaw.exponential]

/-- In `stockSpeakerWifi`, every speaker host has scheduling pause rate `1/10` (30× higher than
`rtWifiHost`'s `1/300`) and mean pause `1/50 s` (20 ms, 8× longer than `rtWifiHost`'s 2.5 ms). -/
theorem stockSpeakerWifi_nonRt_speakers (s : Fin 2) :
    (mkRegimeMember stockSpeakerWifi).hostPauseRate (stockSpeakerWifi.told.host s) = 1 / 10
      ∧ ∫ x, x ∂((mkRegimeMember stockSpeakerWifi).hostPauseLength
          (stockSpeakerWifi.told.host s)) = 1 / 50 := by
  fin_cases s <;> constructor
  · rfl
  · simp [mkRegimeMember, stockSpeakerWifi, laptopWifiHost, DurationLaw.integral_eq,
      DurationLaw.mean, DurationLaw.exponential]
  · rfl
  · simp [mkRegimeMember, stockSpeakerWifi, laptopWifiHost, DurationLaw.integral_eq,
      DurationLaw.mean, DurationLaw.exponential]

/-! ## Directionally asymmetric Wi-Fi deployment -/

/-- **Heavy Wi-Fi downlink class** (`wifiDownlink`): 8 ms least RTT, 4 ms link and per-packet
jitter, 50 ms pause every 5 s, 150 ms outage every 20 s, 2% packet loss, 40 ms storm burst loss
every 2 s during storms. -/
def wifiDownlink : LinkClass :=
  { wifiLink with
    jitter := .exponential 250 (by norm_num),
    packetJitter := .exponential 250 (by norm_num),
    loss := 1 / 50,
    loss_nonneg := by norm_num,
    loss_lt_one := by norm_num }

/-- **Light Wi-Fi uplink class** (`wifiUplink`): 8 ms least RTT, 1 ms link and per-packet jitter,
25 ms pause every 10 s, 100 ms outage every 40 s, 0.5% packet loss, 25 ms storm burst loss every
4 s during storms. -/
def wifiUplink : LinkClass :=
  { roundTrip := 1 / 125, shape := 3, jitterRate := 20,
    jitter := .exponential 1000 (by norm_num), packetJitter := .exponential 1000 (by norm_num),
    pauseRate := 1 / 10, pause := .exponential 40 (by norm_num),
    outageRate := 1 / 40, outage := .exponential 10 (by norm_num), loss := 1 / 200,
    stormLossRate := 1 / 4, stormLoss := .exponential 40 (by norm_num),
    roundTrip_pos := by norm_num, shape_pos := by norm_num, jitterRate_pos := by norm_num,
    pauseRate_nonneg := by norm_num, outageRate_nonneg := by norm_num,
    pauseLoad_lt_one := by norm_num [DurationLaw.mean, DurationLaw.exponential],
    outageLoad_lt_one := by norm_num [DurationLaw.mean, DurationLaw.exponential],
    loss_nonneg := by norm_num, loss_lt_one := by norm_num, stormLossRate_nonneg := by norm_num,
    stormLossLoad_lt_one := by norm_num [DurationLaw.mean, DurationLaw.exponential] }

/-- **Heavy Wi-Fi peer downlink class** (`wifiPeerDownlink`): as `wifiDownlink` with 12 ms RTT. -/
def wifiPeerDownlink : LinkClass :=
  { wifiDownlink with roundTrip := 3 / 250, roundTrip_pos := by norm_num }

/-- **Light Wi-Fi peer uplink class** (`wifiPeerUplink`): as `wifiUplink` with 12 ms RTT. -/
def wifiPeerUplink : LinkClass :=
  { wifiUplink with roundTrip := 3 / 250, roundTrip_pos := by norm_num }

/-- Directed link class selector for `asymmetricWifiMember`: forward (`i < j`) uses the heavier
downlink class while reverse (`j < i`) uses the lighter uplink class, preserving symmetric
`roundTrip` and `shape`. -/
def asymWifiLink (i j : Fin 3) : LinkClass :=
  if i = j then loopbackLink
  else if i = 0 then wifiDownlink
  else if j = 0 then wifiUplink
  else if i = 1 then wifiPeerDownlink
  else wifiPeerUplink

theorem asymWifiLink_roundTrip_symm (i j : Fin 3) :
    (asymWifiLink i j).roundTrip = (asymWifiLink j i).roundTrip := by
  fin_cases i <;> fin_cases j <;>
    simp [asymWifiLink, wifiDownlink, wifiUplink, wifiPeerDownlink, wifiPeerUplink, wifiLink]

theorem asymWifiLink_shape_eq (i j : Fin 3) :
    (asymWifiLink i j).shape = (wifi.link i j).shape := by
  fin_cases i <;> fin_cases j <;>
    simp [asymWifiLink, wifi, RegimeLayout.link, pairSelect, wifiDownlink, wifiUplink,
      wifiPeerDownlink, wifiPeerUplink, wifiLink, wifiPeerLink, loopbackLink]

/-- **Directionally asymmetric Wi-Fi member (`asymmetricWifiMember`):** same hosts, storms, and
`Told` specification as `wifi`, but with genuinely asymmetric forward (`0 → 1`, `0 → 2`, `1 → 2`)
vs reverse (`1 → 0`, `2 → 0`, `2 → 1`) jitter, packet jitter, pause, outage, loss, and storm-loss
laws. -/
def asymmetricWifiMember : Member wifi.told :=
  { mkRegimeMember wifi with
    roundTrip := fun i j => (asymWifiLink i j).roundTrip
    roundTrip_pos := fun i j => (asymWifiLink i j).roundTrip_pos
    roundTrip_symm := asymWifiLink_roundTrip_symm
    pktJitterLaw := fun i j => (asymWifiLink i j).packetJitter.law
    pktJitterLaw_prob := fun i j => (asymWifiLink i j).packetJitter.prob
    pktJitterLaw_nonneg := fun i j => (asymWifiLink i j).packetJitter.nonneg
    pktJitterLaw_mean := fun i j => (asymWifiLink i j).packetJitter.integrable
    pktJitterLaw_near_zero := fun i j _ hε => (asymWifiLink i j).packetJitter.Iio_pos hε
    jitterRate := fun i j => (asymWifiLink i j).jitterRate
    jitterRate_pos := fun i j => (asymWifiLink i j).jitterRate_pos
    jitterLaw := fun i j => (asymWifiLink i j).jitter.law
    jitterLaw_prob := fun i j => (asymWifiLink i j).jitter.prob
    jitterLaw_nonneg := fun i j => (asymWifiLink i j).jitter.nonneg
    jitterLaw_mean := fun i j => (asymWifiLink i j).jitter.integrable
    jitterLaw_near_zero := fun i j _ hε => (asymWifiLink i j).jitter.Iio_pos hε
    linkPauseRate := fun i j => (asymWifiLink i j).pauseRate
    linkPauseRate_nonneg := fun i j => (asymWifiLink i j).pauseRate_nonneg
    linkPauseLength := fun i j => (asymWifiLink i j).pause.law
    linkPauseLength_prob := fun i j => (asymWifiLink i j).pause.prob
    linkPauseLength_pos := fun i j => (asymWifiLink i j).pause.pos
    linkPauseLength_mean := fun i j => (asymWifiLink i j).pause.integrable
    linkLoad_lt_one := fun i j => by
      rw [DurationLaw.integral_eq]; exact (asymWifiLink i j).pauseLoad_lt_one
    outageRate := fun i j => (asymWifiLink i j).outageRate
    outageRate_nonneg := fun i j => (asymWifiLink i j).outageRate_nonneg
    outageLength := fun i j => (asymWifiLink i j).outage.law
    outageLength_prob := fun i j => (asymWifiLink i j).outage.prob
    outageLength_pos := fun i j => (asymWifiLink i j).outage.pos
    outageLength_mean := fun i j => (asymWifiLink i j).outage.integrable
    outageLoad_lt_one := fun i j => by
      rw [DurationLaw.integral_eq]; exact (asymWifiLink i j).outageLoad_lt_one
    lossProbability := fun i j => (asymWifiLink i j).loss
    lossProbability_nonneg := fun i j => (asymWifiLink i j).loss_nonneg
    lossProbability_lt_one := fun i j => (asymWifiLink i j).loss_lt_one
    stormLossRate := fun i j => (asymWifiLink i j).stormLossRate
    stormLossRate_nonneg := fun i j => (asymWifiLink i j).stormLossRate_nonneg
    stormLossLaw := fun i j => (asymWifiLink i j).stormLoss.law
    stormLossLaw_prob := fun i j => (asymWifiLink i j).stormLoss.prob
    stormLossLaw_pos := fun i j => (asymWifiLink i j).stormLoss.pos
    stormLossLaw_mean := fun i j => (asymWifiLink i j).stormLoss.integrable
    stormLossLoad_lt_one := fun i j => by
      rw [DurationLaw.integral_eq]; exact (asymWifiLink i j).stormLossLoad_lt_one }

/-- A random world of `asymmetricWifiMember` exists. -/
theorem asymmetricWifi_exists_holds :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (world : Ω → World (Fin 3) 2),
      Holds wifi.told asymmetricWifiMember P world :=
  StreamingWorld.exists_holds wifi.told asymmetricWifiMember (mkRegimeTold_covers _ _ _)

/-- Explicit directional asymmetry witness for `asymmetricWifiMember`: on `0 → 1` vs `1 → 0`,
downlink link jitter mean (`4 ms`), packet jitter mean (`4 ms`), and loss (`2%`) strictly exceed
uplink link jitter mean (`1 ms`), packet jitter mean (`1 ms`), and loss (`0.5%`). -/
theorem asymmetricWifi_directional_asymmetry :
    (∫ x, x ∂(asymmetricWifiMember.jitterLaw 0 1) = 1 / 250)
      ∧ (∫ x, x ∂(asymmetricWifiMember.jitterLaw 1 0) = 1 / 1000)
      ∧ (∫ x, x ∂(asymmetricWifiMember.pktJitterLaw 0 1) = 1 / 250)
      ∧ (∫ x, x ∂(asymmetricWifiMember.pktJitterLaw 1 0) = 1 / 1000)
      ∧ asymmetricWifiMember.lossProbability 0 1 = 1 / 50
      ∧ asymmetricWifiMember.lossProbability 1 0 = 1 / 200
      ∧ asymmetricWifiMember.outageRate 0 1 = 1 / 20
      ∧ asymmetricWifiMember.outageRate 1 0 = 1 / 40 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [asymmetricWifiMember, asymWifiLink, wifiDownlink, DurationLaw.integral_eq,
      DurationLaw.mean, DurationLaw.exponential]
  · simp [asymmetricWifiMember, asymWifiLink, wifiUplink, DurationLaw.integral_eq,
      DurationLaw.mean, DurationLaw.exponential]
  · simp [asymmetricWifiMember, asymWifiLink, wifiDownlink, DurationLaw.integral_eq,
      DurationLaw.mean, DurationLaw.exponential]
  · simp [asymmetricWifiMember, asymWifiLink, wifiUplink, DurationLaw.integral_eq,
      DurationLaw.mean, DurationLaw.exponential]
  · simp [asymmetricWifiMember, asymWifiLink, wifiDownlink]
  · simp [asymmetricWifiMember, asymWifiLink, wifiUplink]
  · simp [asymmetricWifiMember, asymWifiLink, wifiDownlink, wifiLink]
  · simp [asymmetricWifiMember, asymWifiLink, wifiUplink]

/-- Exponential moments for every directed link law of `asymmetricWifiMember`. -/
theorem asymmetricWifi_link_subExp (i j : Fin 3) :
    SubExpLaw (asymmetricWifiMember.jitterLaw i j) (asymWifiLink i j).jitter.tilt
        ((asymWifiLink i j).jitter.mgf (asymWifiLink i j).jitter.tilt)
      ∧ SubExpLaw (asymmetricWifiMember.pktJitterLaw i j) (asymWifiLink i j).packetJitter.tilt
          ((asymWifiLink i j).packetJitter.mgf (asymWifiLink i j).packetJitter.tilt)
      ∧ SubExpLaw (asymmetricWifiMember.linkPauseLength i j) (asymWifiLink i j).pause.tilt
          ((asymWifiLink i j).pause.mgf (asymWifiLink i j).pause.tilt)
      ∧ SubExpLaw (asymmetricWifiMember.outageLength i j) (asymWifiLink i j).outage.tilt
          ((asymWifiLink i j).outage.mgf (asymWifiLink i j).outage.tilt)
      ∧ SubExpLaw (asymmetricWifiMember.stormLossLaw i j) (asymWifiLink i j).stormLoss.tilt
          ((asymWifiLink i j).stormLoss.mgf (asymWifiLink i j).stormLoss.tilt) :=
  ⟨(asymWifiLink i j).jitter.subExp_tilt, (asymWifiLink i j).packetJitter.subExp_tilt,
    (asymWifiLink i j).pause.subExp_tilt, (asymWifiLink i j).outage.subExp_tilt,
    (asymWifiLink i j).stormLoss.subExp_tilt⟩

/-! ## Calibrated low-latency wired LAN deployment -/

/-- **Low-latency wired pause law** (`lowLatencyWiredPause`): `9/10` short `2 ms` pauses
(`rate₁ = 500`) and `1/10` `5 ms` pauses (`rate₂ = 200`), giving mean `2.3 ms`, median `~1.4 ms`,
and p99.9 `~25 ms`. -/
def lowLatencyWiredPause : DurationLaw :=
  ⟨9 / 10, 500, 200, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **Low-latency wired link class** (`lowLatencyWiredLinkClass`): 1 ms least RTT (`shape = 20`),
`200 µs` link and per-packet jitter, `lowLatencyWiredPause` every `10 s`, rare `10 ms` outage every
`1000 s`, `10⁻⁶` packet loss, no storms. -/
def lowLatencyWiredLinkClass : LinkClass :=
  { wiredLink with
    pauseRate := 1 / 10,
    pause := lowLatencyWiredPause,
    outageRate := 1 / 1000,
    outage := .exponential 100 (by norm_num),
    pauseRate_nonneg := by norm_num,
    pauseLoad_lt_one := by norm_num [lowLatencyWiredPause, DurationLaw.mean],
    outageRate_nonneg := by norm_num,
    outageLoad_lt_one := by norm_num [DurationLaw.mean, DurationLaw.exponential] }

/-- Link selector for `lowLatencyWiredMember`. -/
def lowLatencyWiredLink (i j : Fin 3) : LinkClass :=
  if i = j then loopbackLink else lowLatencyWiredLinkClass

theorem lowLatencyWiredLink_symm (i j : Fin 3) :
    lowLatencyWiredLink i j = lowLatencyWiredLink j i := by
  fin_cases i <;> fin_cases j <;> simp [lowLatencyWiredLink]

/-- **What the low-latency wired LAN deployment tells a solution (`lowLatencyWiredTold`):**
48 kHz, small `128`-frame (`2.67 ms`) capture blocks, `64`-frame playback blocks, `2 ms` and `4 ms`
speaker leads, `20 ms` target latency, `50 ppm` clock tolerance, and a `1000`-message/s,
`240000`-frame/s link budget. -/
def lowLatencyWiredTold : Told (Fin 3) 2 where
  rate := 48000
  rate_pos := by norm_num
  sender := 0
  host := ![1, 2]
  device := id
  device_idem := fun _ => rfl
  device_host := fun _ => rfl
  shape := 3
  shape_pos := by norm_num
  blockSize := 128
  blockSize_pos := by norm_num
  lead := 1 / 500
  lead_pos := by norm_num
  targetLatency := 1 / 50
  targetLatency_nonneg := by norm_num
  clockTolerance := 1 / 20000
  clockTolerance_nonneg := by norm_num
  messages := 1000
  frames := 240000
  pairShape := fun i j => (lowLatencyWiredLink i j).shape
  pairShape_pos := fun i j => (lowLatencyWiredLink i j).shape_pos
  pairShape_symm := fun i j => by rw [lowLatencyWiredLink_symm]
  devBlockSize := fun
    | none => 128
    | some _ => 64
  devBlockSize_pos := fun x => by cases x <;> norm_num
  speakerLead := ![1 / 500, 1 / 250]
  speakerLead_pos := fun r => by fin_cases r <;> norm_num
  reportQuantum := fun _ => 1 / 1000
  reportQuantum_nonneg := fun _ => by norm_num
  reportOutlierCap := 1 / 10
  reportOutlierCap_nonneg := by norm_num
  reportOutlierCap_lt_half := by norm_num
  driftBound := 1 / 10000000
  driftBound_nonneg := by norm_num
  reportTimeScale := fun _ => 1 / 20
  reportTimeScale_pos := fun _ => by norm_num
  captureBuffer := 32
  captureBuffer_pos := by norm_num

theorem lowLatencyWiredTold_covers (h : Fin 3) :
    h = lowLatencyWiredTold.sender ∨ ∃ r, lowLatencyWiredTold.host r = h := by
  fin_cases h
  · exact Or.inl rfl
  · exact Or.inr ⟨0, rfl⟩
  · exact Or.inr ⟨1, rfl⟩

/-- **Calibrated low-latency wired LAN member (`lowLatencyWiredMember`):** real-time wired hosts
(`rtWiredHost`) over `lowLatencyWiredLink`, paired with `lowLatencyWiredTold` (`128`-frame capture
blocks, `20 ms` target latency, `1000` msg/s budget). -/
def lowLatencyWiredMember : Member lowLatencyWiredTold where
  roundTrip i j := (lowLatencyWiredLink i j).roundTrip
  roundTrip_pos i j := (lowLatencyWiredLink i j).roundTrip_pos
  roundTrip_symm i j := by rw [lowLatencyWiredLink_symm]
  txJitterRate _ := rtWiredHost.txJitterRate
  txJitterRate_nonneg _ := rtWiredHost.txJitterRate_nonneg
  txJitterLaw _ := rtWiredHost.txJitter.law
  txJitterLaw_prob _ := rtWiredHost.txJitter.prob
  txJitterLaw_nonneg _ := rtWiredHost.txJitter.nonneg
  txJitterLaw_mean _ := rtWiredHost.txJitter.integrable
  txJitterLaw_near_zero _ _ hε := rtWiredHost.txJitter.Iio_pos hε
  rxJitterRate _ := rtWiredHost.rxJitterRate
  rxJitterRate_nonneg _ := rtWiredHost.rxJitterRate_nonneg
  rxJitterLaw _ := rtWiredHost.rxJitter.law
  rxJitterLaw_prob _ := rtWiredHost.rxJitter.prob
  rxJitterLaw_nonneg _ := rtWiredHost.rxJitter.nonneg
  rxJitterLaw_mean _ := rtWiredHost.rxJitter.integrable
  rxJitterLaw_near_zero _ _ hε := rtWiredHost.rxJitter.Iio_pos hε
  pktJitterLaw i j := (lowLatencyWiredLink i j).packetJitter.law
  pktJitterLaw_prob i j := (lowLatencyWiredLink i j).packetJitter.prob
  pktJitterLaw_nonneg i j := (lowLatencyWiredLink i j).packetJitter.nonneg
  pktJitterLaw_mean i j := (lowLatencyWiredLink i j).packetJitter.integrable
  pktJitterLaw_near_zero i j _ hε := (lowLatencyWiredLink i j).packetJitter.Iio_pos hε
  jitterRate i j := (lowLatencyWiredLink i j).jitterRate
  jitterRate_pos i j := (lowLatencyWiredLink i j).jitterRate_pos
  jitterLaw i j := (lowLatencyWiredLink i j).jitter.law
  jitterLaw_prob i j := (lowLatencyWiredLink i j).jitter.prob
  jitterLaw_nonneg i j := (lowLatencyWiredLink i j).jitter.nonneg
  jitterLaw_mean i j := (lowLatencyWiredLink i j).jitter.integrable
  jitterLaw_near_zero i j _ hε := (lowLatencyWiredLink i j).jitter.Iio_pos hε
  linkPauseRate i j := (lowLatencyWiredLink i j).pauseRate
  linkPauseRate_nonneg i j := (lowLatencyWiredLink i j).pauseRate_nonneg
  linkPauseLength i j := (lowLatencyWiredLink i j).pause.law
  linkPauseLength_prob i j := (lowLatencyWiredLink i j).pause.prob
  linkPauseLength_pos i j := (lowLatencyWiredLink i j).pause.pos
  linkPauseLength_mean i j := (lowLatencyWiredLink i j).pause.integrable
  linkLoad_lt_one i j := by
    rw [DurationLaw.integral_eq]; exact (lowLatencyWiredLink i j).pauseLoad_lt_one
  outageRate i j := (lowLatencyWiredLink i j).outageRate
  outageRate_nonneg i j := (lowLatencyWiredLink i j).outageRate_nonneg
  outageLength i j := (lowLatencyWiredLink i j).outage.law
  outageLength_prob i j := (lowLatencyWiredLink i j).outage.prob
  outageLength_pos i j := (lowLatencyWiredLink i j).outage.pos
  outageLength_mean i j := (lowLatencyWiredLink i j).outage.integrable
  outageLoad_lt_one i j := by
    rw [DurationLaw.integral_eq]; exact (lowLatencyWiredLink i j).outageLoad_lt_one
  lossProbability i j := (lowLatencyWiredLink i j).loss
  lossProbability_nonneg i j := (lowLatencyWiredLink i j).loss_nonneg
  lossProbability_lt_one i j := (lowLatencyWiredLink i j).loss_lt_one
  hostPauseRate _ := rtWiredHost.pauseRate
  hostPauseRate_nonneg _ := rtWiredHost.pauseRate_nonneg
  hostPauseLength _ := rtWiredHost.pause.law
  hostPauseLength_prob _ := rtWiredHost.pause.prob
  hostPauseLength_pos _ := rtWiredHost.pause.pos
  hostPauseLength_mean _ := rtWiredHost.pause.integrable
  hostLoad_lt_one _ := by rw [DurationLaw.integral_eq]; exact rtWiredHost.pauseLoad_lt_one
  deviceJitterLaw _ := requestJitter.law
  deviceJitterLaw_prob _ := requestJitter.prob
  deviceJitterLaw_nonneg _ := requestJitter.nonneg
  deviceJitterLaw_mean _ := requestJitter.integrable
  rateSpread := 3 / 100000
  rateSpread_nonneg := by norm_num
  scales := 2
  wanderSize _ _ := 1 / 100000
  wanderSize_nonneg _ _ := by norm_num
  wanderTime _ k := if k = 0 then 400 else 1000
  wanderTime_pos _ k := by split_ifs <;> norm_num
  deviceWanderSize _ _ := 1 / 100000
  deviceWanderSize_nonneg _ _ := by norm_num
  deviceWanderTime _ k := if k = 0 then 400 else 1000
  deviceWanderTime_pos _ k := by split_ifs <;> norm_num
  hostClock_within_tolerance _ := by
    norm_num [Finset.sum_range_succ, lowLatencyWiredTold]
  deviceClock_within_tolerance _ := by
    norm_num [Finset.sum_range_succ, lowLatencyWiredTold]
  hostDrift_le _ := by norm_num [Finset.sum_range_succ, lowLatencyWiredTold]
  deviceDrift_le _ := by norm_num [Finset.sum_range_succ, lowLatencyWiredTold]
  reportSize _ := 1 / 10000
  reportSize_nonneg _ := by norm_num
  reportTime _ := 1 / 100
  reportTime_pos _ := by norm_num
  reportTime_le _ := by norm_num [lowLatencyWiredTold]
  reportOutlierRate _ := 1 / 50
  reportOutlierRate_nonneg _ := by norm_num
  reportOutlierRate_le _ := by norm_num [lowLatencyWiredTold]
  reportOutlierLaw _ := outlierJumpLaw
  reportOutlierLaw_prob _ := outlierJumpLaw_prob
  offsetRange := 1000
  offsetRange_pos := by norm_num
  captureStart := 0
  speakerStart _ := 0
  stormRate _ := 0
  stormRate_nonneg _ := le_rfl
  stormLaw _ := shortStorm.law
  stormLaw_prob _ := shortStorm.prob
  stormLaw_pos _ := shortStorm.pos
  stormLaw_mean _ := shortStorm.integrable
  stormLoad_lt_one _ := by norm_num
  stormCoupling _ _ := 0
  stormCoupling_nonneg _ _ := le_rfl
  stormJitterFactor _ _ := 0
  stormJitterFactor_nonneg _ _ := le_rfl
  channelStormRate := 0
  channelStormRate_nonneg := le_rfl
  channelStormLaw := shortStorm.law
  channelStormLaw_prob := shortStorm.prob
  channelStormLaw_pos := shortStorm.pos
  channelStormLaw_mean := shortStorm.integrable
  channelStormLoad_lt_one := by norm_num
  channelCoupling _ _ := 0
  channelCoupling_nonneg _ _ := le_rfl
  channelJitterFactor _ _ := 0
  channelJitterFactor_nonneg _ _ := le_rfl
  stormLossRate _ _ := 0
  stormLossRate_nonneg _ _ := le_rfl
  stormLossLaw _ _ := shortStorm.law
  stormLossLaw_prob _ _ := shortStorm.prob
  stormLossLaw_pos _ _ := shortStorm.pos
  stormLossLaw_mean _ _ := shortStorm.integrable
  stormLossLoad_lt_one _ _ := by norm_num
  pauseReportBias _ := 0

/-- A random world of `lowLatencyWiredMember` exists. -/
theorem lowLatencyWired_exists_holds :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (world : Ω → World (Fin 3) 2),
      Holds lowLatencyWiredTold lowLatencyWiredMember P world :=
  StreamingWorld.exists_holds lowLatencyWiredTold lowLatencyWiredMember lowLatencyWiredTold_covers

/-- Explicit parameter witness for `lowLatencyWiredMember`: `128`-frame capture blocks,
`20 ms` target latency, `1000` msg/s link budget, and mean wired link pause `2.3 ms`. -/
theorem lowLatencyWired_params :
    lowLatencyWiredTold.blockSize = 128
      ∧ lowLatencyWiredTold.targetLatency = 1 / 50
      ∧ lowLatencyWiredTold.messages = 1000
      ∧ (∫ x, x ∂(lowLatencyWiredMember.linkPauseLength 0 1) = 23 / 10000) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp [lowLatencyWiredMember, lowLatencyWiredLink, lowLatencyWiredLinkClass,
    lowLatencyWiredPause, DurationLaw.integral_eq, DurationLaw.mean]
  norm_num

/-- Exponential moments for every link law of `lowLatencyWiredMember`. -/
theorem lowLatencyWired_link_subExp (i j : Fin 3) :
    SubExpLaw (lowLatencyWiredMember.jitterLaw i j) (lowLatencyWiredLink i j).jitter.tilt
        ((lowLatencyWiredLink i j).jitter.mgf (lowLatencyWiredLink i j).jitter.tilt)
      ∧ SubExpLaw (lowLatencyWiredMember.pktJitterLaw i j)
          (lowLatencyWiredLink i j).packetJitter.tilt
          ((lowLatencyWiredLink i j).packetJitter.mgf (lowLatencyWiredLink i j).packetJitter.tilt)
      ∧ SubExpLaw (lowLatencyWiredMember.linkPauseLength i j) (lowLatencyWiredLink i j).pause.tilt
          ((lowLatencyWiredLink i j).pause.mgf (lowLatencyWiredLink i j).pause.tilt)
      ∧ SubExpLaw (lowLatencyWiredMember.outageLength i j) (lowLatencyWiredLink i j).outage.tilt
          ((lowLatencyWiredLink i j).outage.mgf (lowLatencyWiredLink i j).outage.tilt) :=
  ⟨(lowLatencyWiredLink i j).jitter.subExp_tilt, (lowLatencyWiredLink i j).packetJitter.subExp_tilt,
    (lowLatencyWiredLink i j).pause.subExp_tilt, (lowLatencyWiredLink i j).outage.subExp_tilt⟩

end Unisono.Solutions.Regimes
