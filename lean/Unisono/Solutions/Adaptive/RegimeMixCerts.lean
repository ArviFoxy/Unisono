/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Regimes
public import Unisono.Solutions.Adaptive.EpochMixingBridge
public import Unisono.Solutions.Adaptive.CumulativeErmBorelCantelli

/-!
# Concrete Mixing-Decay & Cumulative ERM Certificates for All Six Deployments

Constructs explicit 10-component `LinkMixSpec` witnesses and uniform exponential decay-rate
certificates `HasDecayRate θ_min` (`0 < θ_min`) for every directed off-diagonal link `(i, j)`
(forward speaker links `0 → 1`, `0 → 2`, reverse report links `1 → 0`, `2 → 0`, and peer links
`1 ↔ 2`) across all six deployments of `Unisono.Solutions.Regimes`:

- `wiredLan`, `asymmetricLan`: `θ_min = 5 s⁻¹`
- `wifi`, `hybridWiredWifi`, `mixedSpeakerWifi`: `θ_min = 197 / 60 s⁻¹` (`≈ 3.283 s⁻¹`)
- `clusteredWifi`: `θ_min = 226 / 475 s⁻¹` (`≈ 0.476 s⁻¹`)

All cumulative ERM Borel–Cantelli and long-run `expectedCost` theorems are polymorphic in an
arbitrary grid `G : Fin (K + 1) → ℝ`, with zero `L_cum ⊥ δ` assumption and zero `ε_erm`.

## Structure
1. **Reusable Mixing Builders (Section 1):** `HasDecayRate.mono`, `DurationLaw` / `expMeasure` /
   `hyperExp2Law` episode builders, `HostMixCert`, `LinkMixCert`, and `RegimeMixCert`.
2. **Concrete Building Blocks & Six Certified Deployments (Section 2):** reusable host, link, and
   channel certificates and all six `RegimeMixCert` deployments + forward/reverse `LinkMixSpec`s.
3. **Generic `RegimeMixCert` Cumulative ERM & `expectedCost` Bridge (Section 3):** unconditionally
   discharges `herm_lim`, `hU_nn`, `hU_int`, and `hU_exp` from `StreamingWorld.Prior` for any grid.
4. **Direct Six-Regime Instantiations (Section 4):** polymorphic grid `ae_limsup`,
   `lintegral_limsup`, and `lintegral_limsup_const` theorems for all six deployments.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Unisono.Spec.StreamingWorld.RunMeasurable
open Unisono.Spec (World Time Weights)
open Unisono.Spec.StreamingWorld (Told Member Draw Prior
  measurable_draw_split measurable_draw_hostPaused measurable_draw_linkPaused
  measurable_draw_outage measurable_draw_mediumStorm measurable_draw_channelStorm
  measurable_draw_stormLoss measurable_draw_txJitterCount measurable_draw_txJitterLevel
  measurable_draw_jitterCount measurable_draw_jitterLevel measurable_draw_rxJitterCount
  measurable_draw_rxJitterLevel measurable_draw_pktJitter measurable_draw_dropped)
open Unisono.Solutions.Optimal.V2
open Unisono.Solutions.Regimes

/-! ## Section 1: Reusable Episode, Redraw, Host, Link & Regime Mixing Builders -/

section MixBuilders

theorem EpisodeMixSpec.HasDecayRate.mono {rate : ℝ} {μ : Measure ℝ}
    {spec : EpisodeMixSpec rate μ} {θ₁ θ₂ : ℝ}
    (h : spec.HasDecayRate θ₂) (hle : θ₁ ≤ θ₂) : spec.HasDecayRate θ₁ := by
  cases spec with | quiet _ => trivial | subExp _ _ _ _ => exact hle.trans h

theorem RedrawMixSpec.HasDecayRate.mono {rate : ℝ} {μ : Measure ℝ}
    {spec : RedrawMixSpec rate μ} {θ₁ θ₂ : ℝ}
    (h : spec.HasDecayRate θ₂) (hle : θ₁ ≤ θ₂) : spec.HasDecayRate θ₁ := by
  cases spec with | constant _ _ => trivial | active => exact hle.trans h

theorem LinkMixSpec.HasDecayRate.mono {H : Type} {R : ℕ} {m : Told H R} {f : Member m} {i j : H}
    {spec : LinkMixSpec m f i j} {θ₁ θ₂ : ℝ}
    (h : spec.HasDecayRate θ₂) (hle : θ₁ ≤ θ₂) : spec.HasDecayRate θ₁ :=
  ⟨h.hostI.mono hle, h.hostJ.mono hle, h.linkP.mono hle, h.outage.mono hle, h.medSt.mono hle,
    h.chanSt.mono hle, h.stLoss.mono hle, h.txJit.mono hle, h.ownJit.mono hle, h.rxJit.mono hle⟩

/-- Canonical Cramér decay rate of an episode process at `d.tilt = min d.rate₁ d.rate₂ / 2`. -/
def durationDecayRate (rate : ℝ) (d : DurationLaw) : ℝ := d.tilt - rate * (d.mgf d.tilt - 1)

/-- Quiet episode mixing specification (`rate = 0`), valid at any decay rate `θ`. -/
def episodeMixSpecOfQuiet {rate : ℝ} (μ : Measure ℝ) (hzero : rate = 0) :
    EpisodeMixSpec rate μ := .quiet hzero

theorem episodeMixSpecOfQuiet_hasDecayRate {rate : ℝ} (μ : Measure ℝ) (hzero : rate = 0) (θ : ℝ) :
    (episodeMixSpecOfQuiet μ hzero).HasDecayRate θ := trivial

/-- Episode mixing specification for a `DurationLaw` at any admissible tilt `0 < θ₀ < min r₁ r₂`. -/
def episodeMixSpecOfDuration {rate : ℝ} (d : DurationLaw) {θ₀ : ℝ}
    (hθ₀ : 0 < θ₀) (h₁ : θ₀ < d.rate₁) (h₂ : θ₀ < d.rate₂)
    (hstab : rate * (d.mgf θ₀ - 1) < θ₀) : EpisodeMixSpec rate d.law :=
  .subExp θ₀ (d.mgf θ₀) (d.subExp hθ₀ h₁ h₂) hstab

theorem episodeMixSpecOfDuration_hasDecayRate {rate : ℝ} (d : DurationLaw) {θ₀ θ : ℝ}
    (hθ₀ : 0 < θ₀) (h₁ : θ₀ < d.rate₁) (h₂ : θ₀ < d.rate₂)
    (hstab : rate * (d.mgf θ₀ - 1) < θ₀) (hθ : θ ≤ θ₀ - rate * (d.mgf θ₀ - 1)) :
    (episodeMixSpecOfDuration d hθ₀ h₁ h₂ hstab).HasDecayRate θ := hθ

/-- Episode mixing specification for a `DurationLaw` at its canonical tilt `d.tilt`: selects
`.quiet` when `rate = 0` and `.subExp d.tilt (d.mgf d.tilt)` otherwise. -/
def episodeMixSpecOfDurationTilt (rate : ℝ) (d : DurationLaw)
    (h : rate = 0 ∨ 0 < durationDecayRate rate d) : EpisodeMixSpec rate d.law :=
  if hz : rate = 0 then .quiet hz
  else .subExp d.tilt (d.mgf d.tilt) d.subExp_tilt (sub_pos.mp (h.resolve_left hz))

theorem episodeMixSpecOfDurationTilt_hasDecayRate {rate : ℝ} {d : DurationLaw} {θ : ℝ}
    (h : rate = 0 ∨ 0 < durationDecayRate rate d)
    (hθ : rate = 0 ∨ θ ≤ durationDecayRate rate d) :
    (episodeMixSpecOfDurationTilt rate d h).HasDecayRate θ := by
  unfold episodeMixSpecOfDurationTilt; split_ifs with hz
  · trivial
  · exact hθ.resolve_left hz

/-- Reusable episode mixing specification for an exponential duration law `expMeasure μ_rate` at
its canonical tilt `μ_rate / 2` (with Cramér stability `rate < μ_rate / 2`). -/
def episodeMixSpecOfExp {rate μ_rate : ℝ} (hμ : 0 < μ_rate) (hstab : rate < μ_rate / 2) :
    EpisodeMixSpec rate (expMeasure μ_rate) :=
  .subExp (μ_rate / 2) 2
    ((expMeasure_subExp hμ (half_pos hμ) (half_lt_self hμ)).mono_M (by
      have hne : μ_rate - μ_rate / 2 ≠ 0 := by linarith
      have heq : μ_rate / (μ_rate - μ_rate / 2) = 2 := by field_simp [hne]; ring
      rw [heq])) (by linarith)

theorem episodeMixSpecOfExp_hasDecayRate {rate μ_rate θ : ℝ} (hμ : 0 < μ_rate)
    (hstab : rate < μ_rate / 2) (hθ : θ ≤ μ_rate / 2 - rate) :
    (episodeMixSpecOfExp hμ hstab).HasDecayRate θ := by
  dsimp only [episodeMixSpecOfExp, EpisodeMixSpec.HasDecayRate]; linarith

/-- Reusable episode mixing specification for a two-phase hyper-exponential mixture
`hyperExp2Law p μ₁ μ₂` at tilt `θ₀ < min μ₁ μ₂`. -/
def episodeMixSpecOfHyperExp2 {rate p μ₁ μ₂ θ₀ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hθ₀ : 0 < θ₀) (h₁ : θ₀ < μ₁) (h₂ : θ₀ < μ₂)
    (hstab : rate * (p * (μ₁ / (μ₁ - θ₀)) + (1 - p) * (μ₂ / (μ₂ - θ₀)) - 1) < θ₀) :
    EpisodeMixSpec rate (hyperExp2Law p μ₁ μ₂) :=
  .subExp θ₀ (p * (μ₁ / (μ₁ - θ₀)) + (1 - p) * (μ₂ / (μ₂ - θ₀)))
    (hyperExp2Law_subExp hp0 hp1 hμ₁ hμ₂ hθ₀ h₁ h₂) hstab

theorem episodeMixSpecOfHyperExp2_hasDecayRate {rate p μ₁ μ₂ θ₀ θ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hθ₀ : 0 < θ₀) (h₁ : θ₀ < μ₁) (h₂ : θ₀ < μ₂)
    (hstab : rate * (p * (μ₁ / (μ₁ - θ₀)) + (1 - p) * (μ₂ / (μ₂ - θ₀)) - 1) < θ₀)
    (hθ : θ ≤ θ₀ - rate * (p * (μ₁ / (μ₁ - θ₀)) + (1 - p) * (μ₂ / (μ₂ - θ₀)) - 1)) :
    (episodeMixSpecOfHyperExp2 hp0 hp1 hμ₁ hμ₂ hθ₀ h₁ h₂ hstab).HasDecayRate θ :=
  hθ

/-- Reusable mixing-rate certificate for a `HostClass` at exponential decay rate `θ`. -/
structure HostMixCert (hc : HostClass) (θ : ℝ) where
  pause : EpisodeMixSpec hc.pauseRate hc.pause.law
  storm : EpisodeMixSpec hc.stormRate hc.storm.law
  txJit : RedrawMixSpec hc.txJitterRate hc.txJitter.law
  rxJit : RedrawMixSpec hc.rxJitterRate hc.rxJitter.law
  pause_decay : pause.HasDecayRate θ
  storm_decay : storm.HasDecayRate θ
  txJit_decay : txJit.HasDecayRate θ
  rxJit_decay : rxJit.HasDecayRate θ

def HostMixCert.mono {hc : HostClass} {θ₁ θ₂ : ℝ}
    (c : HostMixCert hc θ₂) (hle : θ₁ ≤ θ₂) : HostMixCert hc θ₁ :=
  ⟨c.pause, c.storm, c.txJit, c.rxJit, c.pause_decay.mono hle, c.storm_decay.mono hle,
    c.txJit_decay.mono hle, c.rxJit_decay.mono hle⟩

/-- Build a `HostMixCert` from canonical-tilt episode decay rates and active jitter redraws. -/
def HostMixCert.ofTilt (hc : HostClass) {θ : ℝ} (hθ : 0 < θ)
    (hpause : hc.pauseRate = 0 ∨ θ ≤ durationDecayRate hc.pauseRate hc.pause)
    (hstorm : hc.stormRate = 0 ∨ θ ≤ durationDecayRate hc.stormRate hc.storm)
    (htx : θ ≤ hc.txJitterRate) (hrx : θ ≤ hc.rxJitterRate) : HostMixCert hc θ :=
  ⟨episodeMixSpecOfDurationTilt hc.pauseRate hc.pause (hpause.imp id fun h => lt_of_lt_of_le hθ h),
    episodeMixSpecOfDurationTilt hc.stormRate hc.storm (hstorm.imp id fun h => lt_of_lt_of_le hθ h),
    .active, .active, episodeMixSpecOfDurationTilt_hasDecayRate _ hpause,
    episodeMixSpecOfDurationTilt_hasDecayRate _ hstorm, htx, hrx⟩

/-- Reusable mixing-rate certificate for a `LinkClass` at exponential decay rate `θ`. -/
structure LinkMixCert (lc : LinkClass) (θ : ℝ) where
  pause : EpisodeMixSpec lc.pauseRate lc.pause.law
  outage : EpisodeMixSpec lc.outageRate lc.outage.law
  stLoss : EpisodeMixSpec lc.stormLossRate lc.stormLoss.law
  ownJit : RedrawMixSpec lc.jitterRate lc.jitter.law
  pause_decay : pause.HasDecayRate θ
  outage_decay : outage.HasDecayRate θ
  stLoss_decay : stLoss.HasDecayRate θ
  ownJit_decay : ownJit.HasDecayRate θ

def LinkMixCert.mono {lc : LinkClass} {θ₁ θ₂ : ℝ}
    (c : LinkMixCert lc θ₂) (hle : θ₁ ≤ θ₂) : LinkMixCert lc θ₁ :=
  ⟨c.pause, c.outage, c.stLoss, c.ownJit, c.pause_decay.mono hle, c.outage_decay.mono hle,
    c.stLoss_decay.mono hle, c.ownJit_decay.mono hle⟩

/-- Build a `LinkMixCert` from canonical-tilt episode decay rates and active jitter redraws. -/
def LinkMixCert.ofTilt (lc : LinkClass) {θ : ℝ} (hθ : 0 < θ)
    (hpause : lc.pauseRate = 0 ∨ θ ≤ durationDecayRate lc.pauseRate lc.pause)
    (houtage : lc.outageRate = 0 ∨ θ ≤ durationDecayRate lc.outageRate lc.outage)
    (hstLoss : lc.stormLossRate = 0 ∨ θ ≤ durationDecayRate lc.stormLossRate lc.stormLoss)
    (hjit : θ ≤ lc.jitterRate) : LinkMixCert lc θ :=
  ⟨episodeMixSpecOfDurationTilt lc.pauseRate lc.pause (hpause.imp id fun h => lt_of_lt_of_le hθ h),
    episodeMixSpecOfDurationTilt lc.outageRate lc.outage
      (houtage.imp id fun h => lt_of_lt_of_le hθ h),
    episodeMixSpecOfDurationTilt lc.stormLossRate lc.stormLoss
      (hstLoss.imp id fun h => lt_of_lt_of_le hθ h),
    .active, episodeMixSpecOfDurationTilt_hasDecayRate _ hpause,
    episodeMixSpecOfDurationTilt_hasDecayRate _ houtage,
    episodeMixSpecOfDurationTilt_hasDecayRate _ hstLoss, hjit⟩

/-- Complete mixing-decay certificate for a `RegimeLayout` certifying every directed off-diagonal
link `(i, j)` (`i ≠ j`: forward speaker links `0 → 1`, `0 → 2`, reverse links `1 → 0`, `2 → 0`,
and peer links `1 ↔ 2`) at a uniform positive rate `θ_min > 0`. -/
structure RegimeMixCert (reg : RegimeLayout) where
  θ_min : ℝ
  θ_pos : 0 < θ_min
  linkSpec : ∀ (i j : Fin 3), i ≠ j → LinkMixSpec reg.told (mkRegimeMember reg) i j
  linkDecay : ∀ (i j : Fin 3) (hij : i ≠ j), (linkSpec i j hij).HasDecayRate θ_min

theorem regime_sender_ne_host (reg : RegimeLayout) (r : Fin 2) :
    reg.told.sender ≠ reg.told.host r := by
  dsimp only [RegimeLayout.told, mkRegimeTold]; fin_cases r <;> decide

/-- Forward speaker link `LinkMixSpec` (`0 → host r`) and decay rate from a `RegimeMixCert`. -/
def RegimeMixCert.speakerSpec {reg : RegimeLayout} (cert : RegimeMixCert reg) (r : Fin 2) :
    LinkMixSpec reg.told (mkRegimeMember reg) reg.told.sender (reg.told.host r) :=
  cert.linkSpec reg.told.sender (reg.told.host r) (regime_sender_ne_host reg r)
theorem RegimeMixCert.speakerDecay {reg : RegimeLayout} (cert : RegimeMixCert reg) (r : Fin 2) :
    (cert.speakerSpec r).HasDecayRate cert.θ_min :=
  cert.linkDecay reg.told.sender (reg.told.host r) (regime_sender_ne_host reg r)

/-- Reverse speaker-to-sender link `LinkMixSpec` (`host r → 0`) and decay rate. -/
def RegimeMixCert.reverseSpec {reg : RegimeLayout} (cert : RegimeMixCert reg) (r : Fin 2) :
    LinkMixSpec reg.told (mkRegimeMember reg) (reg.told.host r) reg.told.sender :=
  cert.linkSpec (reg.told.host r) reg.told.sender (regime_sender_ne_host reg r).symm
theorem RegimeMixCert.reverseDecay {reg : RegimeLayout} (cert : RegimeMixCert reg) (r : Fin 2) :
    (cert.reverseSpec r).HasDecayRate cert.θ_min :=
  cert.linkDecay (reg.told.host r) reg.told.sender (regime_sender_ne_host reg r).symm

/-- Data-level case split over `Fin 3` for assembling per-host certificates on `![h0, h1, h2]`. -/
def fin3Cases {P : Fin 3 → Type*} (p0 : P 0) (p1 : P 1) (p2 : P 2) : ∀ h : Fin 3, P h
  | ⟨0, _⟩ => p0
  | ⟨1, _⟩ => p1
  | ⟨2, _⟩ => p2

/-- Dispatch a `LinkMixCert` to any off-diagonal pair `(i, j)` of a `RegimeLayout`. -/
def regimeLinkMixCert (reg : RegimeLayout) {θ : ℝ}
    (h01 : LinkMixCert reg.link01 θ) (h02 : LinkMixCert reg.link02 θ)
    (h12 : LinkMixCert reg.link12 θ) (i j : Fin 3) (hij : i ≠ j) :
    LinkMixCert (reg.link i j) θ := by
  unfold RegimeLayout.link pairSelect; rw [ite_eq_right hij]
  split_ifs <;> assumption

/-- Assemble a full `RegimeMixCert reg` from per-host, per-link, and shared-channel certificates. -/
def RegimeMixCert.ofComponents (reg : RegimeLayout) {θ : ℝ} (hθ : 0 < θ)
    (hHost : ∀ h : Fin 3, HostMixCert (reg.host h) θ)
    (h01 : LinkMixCert reg.link01 θ) (h02 : LinkMixCert reg.link02 θ)
    (h12 : LinkMixCert reg.link12 θ)
    (chanSpec : EpisodeMixSpec reg.channelStormRate reg.channelStorm.law)
    (hChan : chanSpec.HasDecayRate θ) : RegimeMixCert reg where
  θ_min := θ
  θ_pos := hθ
  linkSpec := fun i j hij =>
    let lc := regimeLinkMixCert reg h01 h02 h12 i j hij
    ⟨(hHost i).pause, (hHost j).pause, lc.pause, lc.outage, (hHost i).storm,
      chanSpec, lc.stLoss, (hHost i).txJit, lc.ownJit, (hHost j).rxJit⟩
  linkDecay := fun i j hij =>
    let lc := regimeLinkMixCert reg h01 h02 h12 i j hij
    ⟨(hHost i).pause_decay, (hHost j).pause_decay, lc.pause_decay, lc.outage_decay,
      (hHost i).storm_decay, hChan, lc.stLoss_decay, (hHost i).txJit_decay,
      lc.ownJit_decay, (hHost j).rxJit_decay⟩

end MixBuilders

/-! ## Section 2: Concrete Building-Block & Six-Regime Mixing Certificates -/

section ConcreteRegimeCerts

/-! ### 2.1 Reusable host-class, link-class, and channel-storm mixing certificates -/

/-- `rtWiredHost` mixes at `θ = 5 s⁻¹` (quiet storms, pause decay `59999/300`, jitter `5`). -/
def rtWiredHostMixCert : HostMixCert rtWiredHost 5 :=
  HostMixCert.ofTilt rtWiredHost (by norm_num)
    (Or.inr (by norm_num [rtWiredHost, durationDecayRate, DurationLaw.tilt,
      DurationLaw.mgf, DurationLaw.exponential]))
    (Or.inl rfl) (by norm_num [rtWiredHost]) (by norm_num [rtWiredHost])

/-- `rtWifiHost (1/10) shortStorm` mixes at `θ = 49/10 s⁻¹` (`4.9 s⁻¹`). -/
def rtWifiHostShortMixCert {h₀ : 0 ≤ (1 / 10 : ℝ)} {h₁ : (1 / 10 : ℝ) * shortStorm.mean < 1} :
    HostMixCert (rtWifiHost (1 / 10) shortStorm h₀ h₁) (49 / 10) :=
  HostMixCert.ofTilt _ (by norm_num)
    (Or.inr (by norm_num [rtWifiHost, durationDecayRate, DurationLaw.tilt,
      DurationLaw.mgf, DurationLaw.exponential]))
    (Or.inr (by norm_num [rtWifiHost, shortStorm, durationDecayRate, DurationLaw.tilt,
      DurationLaw.mgf, DurationLaw.exponential]))
    (by norm_num [rtWifiHost]) (by norm_num [rtWifiHost])

/-- `laptopWifiHost (1/10) shortStorm` mixes at `θ = 49/10 s⁻¹` (`4.9 s⁻¹`). -/
def laptopWifiHostShortMixCert {h₀ : 0 ≤ (1 / 10 : ℝ)} {h₁ : (1 / 10 : ℝ) * shortStorm.mean < 1} :
    HostMixCert (laptopWifiHost (1 / 10) shortStorm h₀ h₁) (49 / 10) :=
  HostMixCert.ofTilt _ (by norm_num)
    (Or.inr (by norm_num [laptopWifiHost, rtWifiHost, durationDecayRate, DurationLaw.tilt,
      DurationLaw.mgf, DurationLaw.exponential]))
    (Or.inr (by norm_num [laptopWifiHost, rtWifiHost, shortStorm, durationDecayRate,
      DurationLaw.tilt, DurationLaw.mgf, DurationLaw.exponential]))
    (by norm_num [laptopWifiHost, rtWifiHost]) (by norm_num [laptopWifiHost, rtWifiHost])

/-- `laptopWifiHost (1/2) clusteredStorm` mixes at `θ = 461/490 s⁻¹` (`≈ 0.941 s⁻¹`). -/
def laptopWifiHostClusteredMixCert {h₀ : 0 ≤ (1 / 2 : ℝ)}
    {h₁ : (1 / 2 : ℝ) * clusteredStorm.mean < 1} :
    HostMixCert (laptopWifiHost (1 / 2) clusteredStorm h₀ h₁) (461 / 490) :=
  HostMixCert.ofTilt _ (by norm_num)
    (Or.inr (by norm_num [laptopWifiHost, rtWifiHost, durationDecayRate, DurationLaw.tilt,
      DurationLaw.mgf, DurationLaw.exponential]))
    (Or.inr (by norm_num [laptopWifiHost, rtWifiHost, clusteredStorm, durationDecayRate,
      DurationLaw.tilt, DurationLaw.mgf]))
    (by norm_num [laptopWifiHost, rtWifiHost]) (by norm_num [laptopWifiHost, rtWifiHost])

/-- `rtWifiHost (1/10) clusteredStorm` mixes at `θ = 2421/2450 s⁻¹` (`≈ 0.988 s⁻¹`). -/
def rtWifiHostClusteredMixCert {h₀ : 0 ≤ (1 / 10 : ℝ)}
    {h₁ : (1 / 10 : ℝ) * clusteredStorm.mean < 1} :
    HostMixCert (rtWifiHost (1 / 10) clusteredStorm h₀ h₁) (2421 / 2450) :=
  HostMixCert.ofTilt _ (by norm_num)
    (Or.inr (by norm_num [rtWifiHost, durationDecayRate, DurationLaw.tilt,
      DurationLaw.mgf, DurationLaw.exponential]))
    (Or.inr (by norm_num [rtWifiHost, clusteredStorm, durationDecayRate,
      DurationLaw.tilt, DurationLaw.mgf]))
    (by norm_num [rtWifiHost]) (by norm_num [rtWifiHost])

/-- `wiredLink` mixes at `θ = 10 s⁻¹` (quiet storm loss, pause/outage `≥ 24.9`, jitter `10`). -/
def wiredLinkMixCert : LinkMixCert wiredLink 10 :=
  LinkMixCert.ofTilt wiredLink (by norm_num)
    (Or.inr (by norm_num [wiredLink, durationDecayRate, DurationLaw.tilt,
      DurationLaw.mgf, DurationLaw.exponential]))
    (Or.inr (by norm_num [wiredLink, durationDecayRate, DurationLaw.tilt,
      DurationLaw.mgf, DurationLaw.exponential]))
    (Or.inl rfl) (by norm_num [wiredLink])

/-- `asymLink` mixes at `θ = 10 s⁻¹` (quiet storm loss, pause/outage `≥ 24.9`, jitter `10`). -/
def asymLinkMixCert : LinkMixCert asymLink 10 :=
  LinkMixCert.ofTilt asymLink (by norm_num)
    (Or.inr (by norm_num [asymLink, wiredLink, durationDecayRate, DurationLaw.tilt,
      DurationLaw.mgf, DurationLaw.exponential]))
    (Or.inr (by norm_num [asymLink, wiredLink, durationDecayRate, DurationLaw.tilt,
      DurationLaw.mgf, DurationLaw.exponential]))
    (Or.inl rfl) (by norm_num [asymLink, wiredLink])

/-- `wifiLink` mixes at `θ = 197/60 s⁻¹` (`≈ 3.283 s⁻¹`, bottlenecked by `Exp(20/3)` outages). -/
def wifiLinkMixCert : LinkMixCert wifiLink (197 / 60) :=
  LinkMixCert.ofTilt wifiLink (by norm_num)
    (Or.inr (by norm_num [wifiLink, durationDecayRate, DurationLaw.tilt,
      DurationLaw.mgf, DurationLaw.exponential]))
    (Or.inr (by norm_num [wifiLink, durationDecayRate, DurationLaw.tilt,
      DurationLaw.mgf, DurationLaw.exponential]))
    (Or.inr (by norm_num [wifiLink, durationDecayRate, DurationLaw.tilt,
      DurationLaw.mgf, DurationLaw.exponential]))
    (by norm_num [wifiLink])

/-- `wifiPeerLink` mixes at `θ = 197/60 s⁻¹` (identical mixing laws to `wifiLink`). -/
def wifiPeerLinkMixCert : LinkMixCert wifiPeerLink (197 / 60) :=
  LinkMixCert.ofTilt wifiPeerLink (by norm_num)
    (Or.inr (by norm_num [wifiPeerLink, wifiLink, durationDecayRate, DurationLaw.tilt,
      DurationLaw.mgf, DurationLaw.exponential]))
    (Or.inr (by norm_num [wifiPeerLink, wifiLink, durationDecayRate, DurationLaw.tilt,
      DurationLaw.mgf, DurationLaw.exponential]))
    (Or.inr (by norm_num [wifiPeerLink, wifiLink, durationDecayRate, DurationLaw.tilt,
      DurationLaw.mgf, DurationLaw.exponential]))
    (by norm_num [wifiPeerLink, wifiLink])

/-- `clusteredWifiLink` mixes at `θ = 1877/1900 s⁻¹` (`≈ 0.988 s⁻¹`, `clusteredOutage` cap). -/
def clusteredWifiLinkMixCert : LinkMixCert clusteredWifiLink (1877 / 1900) :=
  LinkMixCert.ofTilt clusteredWifiLink (by norm_num)
    (Or.inr (by norm_num [clusteredWifiLink, wifiLink, durationDecayRate, DurationLaw.tilt,
      DurationLaw.mgf, DurationLaw.exponential]))
    (Or.inr (by norm_num [clusteredWifiLink, wifiLink, clusteredOutage, durationDecayRate,
      DurationLaw.tilt, DurationLaw.mgf]))
    (Or.inr (by norm_num [clusteredWifiLink, durationDecayRate, DurationLaw.tilt,
      DurationLaw.mgf, DurationLaw.exponential]))
    (by norm_num [clusteredWifiLink, wifiLink])

/-- `clusteredWifiPeerLink` mixes at `θ = 1877/1900 s⁻¹` (identical mixing laws). -/
def clusteredWifiPeerLinkMixCert : LinkMixCert clusteredWifiPeerLink (1877 / 1900) :=
  LinkMixCert.ofTilt clusteredWifiPeerLink (by norm_num)
    (Or.inr (by norm_num [clusteredWifiPeerLink, clusteredWifiLink, wifiLink, durationDecayRate,
      DurationLaw.tilt, DurationLaw.mgf, DurationLaw.exponential]))
    (Or.inr (by norm_num [clusteredWifiPeerLink, clusteredWifiLink, wifiLink, clusteredOutage,
      durationDecayRate, DurationLaw.tilt, DurationLaw.mgf]))
    (Or.inr (by norm_num [clusteredWifiPeerLink, clusteredWifiLink, durationDecayRate,
      DurationLaw.tilt, DurationLaw.mgf, DurationLaw.exponential]))
    (by norm_num [clusteredWifiPeerLink, clusteredWifiLink, wifiLink])

/-- Shared-channel storm spec for `shortStorm` at rate `1/10`, decaying at `49/10 s⁻¹`. -/
def shortChannelMixSpec : EpisodeMixSpec (1 / 10) shortStorm.law :=
  episodeMixSpecOfDurationTilt (1 / 10) shortStorm
    (Or.inr (by norm_num [shortStorm, durationDecayRate, DurationLaw.tilt,
      DurationLaw.mgf, DurationLaw.exponential]))
theorem shortChannelMixSpec_hasDecayRate : shortChannelMixSpec.HasDecayRate (49 / 10) :=
  episodeMixSpecOfDurationTilt_hasDecayRate _
    (Or.inr (by norm_num [shortStorm, durationDecayRate, DurationLaw.tilt,
      DurationLaw.mgf, DurationLaw.exponential]))

/-- Shared-channel storm spec for `clusteredChannelStorm` at rate `1/10` (`226/475 s⁻¹`). -/
def clusteredChannelMixSpec : EpisodeMixSpec (1 / 10) clusteredChannelStorm.law :=
  episodeMixSpecOfDurationTilt (1 / 10) clusteredChannelStorm
    (Or.inr (by norm_num [clusteredChannelStorm, durationDecayRate, DurationLaw.tilt,
      DurationLaw.mgf]))
theorem clusteredChannelMixSpec_hasDecayRate : clusteredChannelMixSpec.HasDecayRate (226 / 475) :=
  episodeMixSpecOfDurationTilt_hasDecayRate _
    (Or.inr (by norm_num [clusteredChannelStorm, durationDecayRate, DurationLaw.tilt,
      DurationLaw.mgf]))

/-! ### 2.2 All six concrete deployment certificates (`RegimeMixCert`) -/

/-- Certified decay rate for `wiredLan`: `5 s⁻¹`. -/
def wiredLanDecayRate : ℝ := 5
theorem wiredLanDecayRate_pos : 0 < wiredLanDecayRate := by norm_num [wiredLanDecayRate]
def wiredLanMixCert : RegimeMixCert wiredLan :=
  RegimeMixCert.ofComponents wiredLan wiredLanDecayRate_pos
    (fun _ => rtWiredHostMixCert)
    (wiredLinkMixCert.mono (by norm_num [wiredLanDecayRate]))
    (wiredLinkMixCert.mono (by norm_num [wiredLanDecayRate]))
    (wiredLinkMixCert.mono (by norm_num [wiredLanDecayRate]))
    (episodeMixSpecOfQuiet _ rfl) (episodeMixSpecOfQuiet_hasDecayRate _ rfl _)
def wiredLanLinkMixSpec (r : Fin 2) :
    LinkMixSpec wiredLan.told (mkRegimeMember wiredLan) 0 (wiredLan.told.host r) :=
  wiredLanMixCert.speakerSpec r
theorem wiredLanLinkMixSpec_hasDecayRate (r : Fin 2) :
    (wiredLanLinkMixSpec r).HasDecayRate wiredLanDecayRate := wiredLanMixCert.speakerDecay r
def wiredLanReverseLinkMixSpec (r : Fin 2) :
    LinkMixSpec wiredLan.told (mkRegimeMember wiredLan) (wiredLan.told.host r) 0 :=
  wiredLanMixCert.reverseSpec r
theorem wiredLanReverseLinkMixSpec_hasDecayRate (r : Fin 2) :
    (wiredLanReverseLinkMixSpec r).HasDecayRate wiredLanDecayRate := wiredLanMixCert.reverseDecay r

/-- Certified decay rate for `wifi`: `197 / 60 s⁻¹` (`≈ 3.283 s⁻¹`). -/
def wifiDecayRate : ℝ := 197 / 60
theorem wifiDecayRate_pos : 0 < wifiDecayRate := by norm_num [wifiDecayRate]
def wifiMixCert : RegimeMixCert wifi :=
  RegimeMixCert.ofComponents wifi wifiDecayRate_pos
    (fin3Cases (laptopWifiHostShortMixCert.mono (by norm_num [wifiDecayRate]))
      (rtWifiHostShortMixCert.mono (by norm_num [wifiDecayRate]))
      (rtWifiHostShortMixCert.mono (by norm_num [wifiDecayRate])))
    wifiLinkMixCert wifiLinkMixCert wifiPeerLinkMixCert
    shortChannelMixSpec (shortChannelMixSpec_hasDecayRate.mono (by norm_num [wifiDecayRate]))
def wifiLinkMixSpec (r : Fin 2) :
    LinkMixSpec wifi.told (mkRegimeMember wifi) 0 (wifi.told.host r) :=
  wifiMixCert.speakerSpec r
theorem wifiLinkMixSpec_hasDecayRate (r : Fin 2) :
    (wifiLinkMixSpec r).HasDecayRate wifiDecayRate := wifiMixCert.speakerDecay r
def wifiReverseLinkMixSpec (r : Fin 2) :
    LinkMixSpec wifi.told (mkRegimeMember wifi) (wifi.told.host r) 0 :=
  wifiMixCert.reverseSpec r
theorem wifiReverseLinkMixSpec_hasDecayRate (r : Fin 2) :
    (wifiReverseLinkMixSpec r).HasDecayRate wifiDecayRate := wifiMixCert.reverseDecay r

/-- Certified decay rate for `hybridWiredWifi`: `197 / 60 s⁻¹` (`≈ 3.283 s⁻¹`). -/
def hybridWiredWifiDecayRate : ℝ := 197 / 60
theorem hybridWiredWifiDecayRate_pos : 0 < hybridWiredWifiDecayRate := by
  norm_num [hybridWiredWifiDecayRate]
def hybridWiredWifiMixCert : RegimeMixCert hybridWiredWifi :=
  RegimeMixCert.ofComponents hybridWiredWifi hybridWiredWifiDecayRate_pos
    (fin3Cases (laptopWifiHostShortMixCert.mono (by norm_num [hybridWiredWifiDecayRate]))
      (rtWiredHostMixCert.mono (by norm_num [hybridWiredWifiDecayRate]))
      (rtWiredHostMixCert.mono (by norm_num [hybridWiredWifiDecayRate])))
    wifiLinkMixCert wifiLinkMixCert
    (wiredLinkMixCert.mono (by norm_num [hybridWiredWifiDecayRate]))
    shortChannelMixSpec
    (shortChannelMixSpec_hasDecayRate.mono (by norm_num [hybridWiredWifiDecayRate]))
def hybridWiredWifiLinkMixSpec (r : Fin 2) :
    LinkMixSpec hybridWiredWifi.told (mkRegimeMember hybridWiredWifi) 0
      (hybridWiredWifi.told.host r) := hybridWiredWifiMixCert.speakerSpec r
theorem hybridWiredWifiLinkMixSpec_hasDecayRate (r : Fin 2) :
    (hybridWiredWifiLinkMixSpec r).HasDecayRate hybridWiredWifiDecayRate :=
  hybridWiredWifiMixCert.speakerDecay r
def hybridWiredWifiReverseLinkMixSpec (r : Fin 2) :
    LinkMixSpec hybridWiredWifi.told (mkRegimeMember hybridWiredWifi)
      (hybridWiredWifi.told.host r) 0 := hybridWiredWifiMixCert.reverseSpec r
theorem hybridWiredWifiReverseLinkMixSpec_hasDecayRate (r : Fin 2) :
    (hybridWiredWifiReverseLinkMixSpec r).HasDecayRate hybridWiredWifiDecayRate :=
  hybridWiredWifiMixCert.reverseDecay r

/-- Certified decay rate for `mixedSpeakerWifi`: `197 / 60 s⁻¹` (`≈ 3.283 s⁻¹`). -/
def mixedSpeakerWifiDecayRate : ℝ := 197 / 60
theorem mixedSpeakerWifiDecayRate_pos : 0 < mixedSpeakerWifiDecayRate := by
  norm_num [mixedSpeakerWifiDecayRate]
def mixedSpeakerWifiMixCert : RegimeMixCert mixedSpeakerWifi :=
  RegimeMixCert.ofComponents mixedSpeakerWifi mixedSpeakerWifiDecayRate_pos
    (fin3Cases (rtWiredHostMixCert.mono (by norm_num [mixedSpeakerWifiDecayRate]))
      (rtWiredHostMixCert.mono (by norm_num [mixedSpeakerWifiDecayRate]))
      (rtWifiHostShortMixCert.mono (by norm_num [mixedSpeakerWifiDecayRate])))
    (wiredLinkMixCert.mono (by norm_num [mixedSpeakerWifiDecayRate]))
    wifiLinkMixCert wifiPeerLinkMixCert shortChannelMixSpec
    (shortChannelMixSpec_hasDecayRate.mono (by norm_num [mixedSpeakerWifiDecayRate]))
def mixedSpeakerWifiLinkMixSpec (r : Fin 2) :
    LinkMixSpec mixedSpeakerWifi.told (mkRegimeMember mixedSpeakerWifi) 0
      (mixedSpeakerWifi.told.host r) := mixedSpeakerWifiMixCert.speakerSpec r
theorem mixedSpeakerWifiLinkMixSpec_hasDecayRate (r : Fin 2) :
    (mixedSpeakerWifiLinkMixSpec r).HasDecayRate mixedSpeakerWifiDecayRate :=
  mixedSpeakerWifiMixCert.speakerDecay r
def mixedSpeakerWifiReverseLinkMixSpec (r : Fin 2) :
    LinkMixSpec mixedSpeakerWifi.told (mkRegimeMember mixedSpeakerWifi)
      (mixedSpeakerWifi.told.host r) 0 := mixedSpeakerWifiMixCert.reverseSpec r
theorem mixedSpeakerWifiReverseLinkMixSpec_hasDecayRate (r : Fin 2) :
    (mixedSpeakerWifiReverseLinkMixSpec r).HasDecayRate mixedSpeakerWifiDecayRate :=
  mixedSpeakerWifiMixCert.reverseDecay r

/-- Certified decay rate for `asymmetricLan`: `5 s⁻¹`. -/
def asymmetricLanDecayRate : ℝ := 5
theorem asymmetricLanDecayRate_pos : 0 < asymmetricLanDecayRate := by
  norm_num [asymmetricLanDecayRate]
def asymmetricLanMixCert : RegimeMixCert asymmetricLan :=
  RegimeMixCert.ofComponents asymmetricLan asymmetricLanDecayRate_pos
    (fun _ => rtWiredHostMixCert)
    (asymLinkMixCert.mono (by norm_num [asymmetricLanDecayRate]))
    (asymLinkMixCert.mono (by norm_num [asymmetricLanDecayRate]))
    (wiredLinkMixCert.mono (by norm_num [asymmetricLanDecayRate]))
    (episodeMixSpecOfQuiet _ rfl) (episodeMixSpecOfQuiet_hasDecayRate _ rfl _)
def asymmetricLanLinkMixSpec (r : Fin 2) :
    LinkMixSpec asymmetricLan.told (mkRegimeMember asymmetricLan) 0 (asymmetricLan.told.host r) :=
  asymmetricLanMixCert.speakerSpec r
theorem asymmetricLanLinkMixSpec_hasDecayRate (r : Fin 2) :
    (asymmetricLanLinkMixSpec r).HasDecayRate asymmetricLanDecayRate :=
  asymmetricLanMixCert.speakerDecay r
def asymmetricLanReverseLinkMixSpec (r : Fin 2) :
    LinkMixSpec asymmetricLan.told (mkRegimeMember asymmetricLan) (asymmetricLan.told.host r) 0 :=
  asymmetricLanMixCert.reverseSpec r
theorem asymmetricLanReverseLinkMixSpec_hasDecayRate (r : Fin 2) :
    (asymmetricLanReverseLinkMixSpec r).HasDecayRate asymmetricLanDecayRate :=
  asymmetricLanMixCert.reverseDecay r

/-- Certified decay rate for `clusteredWifi`: `226 / 475 s⁻¹` (`≈ 0.476 s⁻¹`, bottlenecked by
two-phase `clusteredChannelStorm`). -/
def clusteredWifiDecayRate : ℝ := 226 / 475
theorem clusteredWifiDecayRate_pos : 0 < clusteredWifiDecayRate := by
  norm_num [clusteredWifiDecayRate]
def clusteredWifiMixCert : RegimeMixCert clusteredWifi :=
  RegimeMixCert.ofComponents clusteredWifi clusteredWifiDecayRate_pos
    (fin3Cases (laptopWifiHostClusteredMixCert.mono (by norm_num [clusteredWifiDecayRate]))
      (rtWifiHostClusteredMixCert.mono (by norm_num [clusteredWifiDecayRate]))
      (rtWifiHostClusteredMixCert.mono (by norm_num [clusteredWifiDecayRate])))
    (clusteredWifiLinkMixCert.mono (by norm_num [clusteredWifiDecayRate]))
    (clusteredWifiLinkMixCert.mono (by norm_num [clusteredWifiDecayRate]))
    (clusteredWifiPeerLinkMixCert.mono (by norm_num [clusteredWifiDecayRate]))
    clusteredChannelMixSpec clusteredChannelMixSpec_hasDecayRate
def clusteredWifiLinkMixSpec (r : Fin 2) :
    LinkMixSpec clusteredWifi.told (mkRegimeMember clusteredWifi) 0 (clusteredWifi.told.host r) :=
  clusteredWifiMixCert.speakerSpec r
theorem clusteredWifiLinkMixSpec_hasDecayRate (r : Fin 2) :
    (clusteredWifiLinkMixSpec r).HasDecayRate clusteredWifiDecayRate :=
  clusteredWifiMixCert.speakerDecay r
def clusteredWifiReverseLinkMixSpec (r : Fin 2) :
    LinkMixSpec clusteredWifi.told (mkRegimeMember clusteredWifi) (clusteredWifi.told.host r) 0 :=
  clusteredWifiMixCert.reverseSpec r
theorem clusteredWifiReverseLinkMixSpec_hasDecayRate (r : Fin 2) :
    (clusteredWifiReverseLinkMixSpec r).HasDecayRate clusteredWifiDecayRate :=
  clusteredWifiMixCert.reverseDecay r

end ConcreteRegimeCerts

/-! ## Section 3: Polymorphic `RegimeMixCert` Cumulative ERM & Long-Run `expectedCost` Bridge -/

section RegimeCumulativeBridge

private theorem reg_measurable_comp_prod {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {g : β × γ → δ} {f₁ : α → β} {f₂ : α → γ}
    (hg : Measurable g) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    Measurable fun a => g (f₁ a, f₂ a) :=
  hg.comp (hf₁.prodMk hf₂)

private theorem reg_measurable_valueAfter :
    Measurable fun p : (ℝ → ℝ) × ℝ => valueAfter p.1 p.2 := by
  refine Measurable.limsup fun n => ?_
  have h : Measurable fun p : (ℝ → ℝ) × ℚ => p.1 (p.2 : ℝ) :=
    measurable_from_prod_countable_left fun q => measurable_pi_apply (q : ℝ)
  have hr : Measurable (ratAfter n) :=
    (Measurable.of_discrete (f := fun k : ℤ => ((k : ℚ) + 1) / ((n : ℚ) + 1))).comp
      (Int.measurable_floor.comp (measurable_id.mul_const _))
  exact h.comp (measurable_fst.prodMk (hr.comp measurable_snd))

private theorem reg_measurable_evalRedrawnM_comp {α : Type*} [MeasurableSpace α]
    {c : α → Time → ℝ} {l : α → ℤ → ℝ} {t : α → Time}
    (hc : Measurable c) (hl : Measurable l) (ht : Measurable t) :
    Measurable fun a => evalRedrawnM (c a) (l a) (t a) := by
  have hev : Measurable fun q : (ℤ → ℝ) × ℤ => q.1 q.2 :=
    measurable_from_prod_countable_left fun z => measurable_pi_apply z
  have hva : Measurable fun a => valueAfter (c a) (t a) :=
    reg_measurable_comp_prod reg_measurable_valueAfter hc ht
  exact hev.comp (hl.prodMk (Int.measurable_floor.comp hva))

private theorem reg_measurable_trueCapDeliveryM_pair {H : Type} {R : ℕ} {m : Told H R}
    (f : Member m) (c_ch : ℝ) (i j : H) (s_blk s : Time) (q : ℕ) (L_cap : ℝ) :
    Measurable fun p : ℝ × Draw H R =>
      trueCapDeliveryM f p.1 c_ch p.2 i j s_blk s q L_cap := by
  classical
  have hbm : ∀ {g : ℝ × Draw H R → Time → ℝ} {t : ℝ × Draw H R → Time},
      Measurable g → Measurable t → Measurable fun p => backlogM (g p) (t p) := fun hg ht =>
    reg_measurable_comp_prod measurable_backlogM hg ht
  have p1 : ∀ {β : Type} [MeasurableSpace β] {g : Draw H R → H → β},
      Measurable g → ∀ k, Measurable fun p : ℝ × Draw H R => g p.2 k := fun hg k =>
    ((measurable_pi_apply k).comp hg).comp measurable_snd
  have p2 : ∀ {β : Type} [MeasurableSpace β] {g : Draw H R → H → H → β},
      Measurable g → Measurable fun p : ℝ × Draw H R => g p.2 i j := fun hg =>
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hg)).comp measurable_snd
  have p3 : ∀ {β : Type} [MeasurableSpace β] {g : Draw H R → H → H → ℕ → β},
      Measurable g → Measurable fun p : ℝ × Draw H R => g p.2 i j q := fun hg =>
    ((measurable_pi_apply q).comp ((measurable_pi_apply j).comp
      ((measurable_pi_apply i).comp hg))).comp measurable_snd
  let lv : ℝ × Draw H R → Time := fun p => s + backlogM (p.2.hostPaused i) s
  have hlv : Measurable lv :=
    measurable_const.add (hbm (p1 measurable_draw_hostPaused i) measurable_const)
  let rel : ℝ × Draw H R → Time := fun p => lv p + backlogM (p.2.linkPaused i j) (lv p)
  have hrel : Measurable rel := hlv.add (hbm (p2 measurable_draw_linkPaused) hlv)
  let sb : ℝ × Draw H R → ℝ := fun p => backlogM (p.2.mediumStorm i) (lv p)
  have hsb : Measurable sb := hbm (p1 measurable_draw_mediumStorm i) hlv
  let chb : ℝ × Draw H R → ℝ := fun p => backlogM p.2.channelStorm (lv p + c_ch)
  have hchb : Measurable chb := hbm (measurable_draw_channelStorm.comp measurable_snd)
    (hlv.add measurable_const)
  let jS : ℝ × Draw H R → ℝ := fun p =>
    1 + (if 0 < sb p then f.stormJitterFactor i j else 0)
      + (if 0 < chb p then f.channelJitterFactor i j else 0)
  have hjS : Measurable jS :=
    (measurable_const.add (Measurable.ite (measurableSet_lt measurable_const hsb)
      measurable_const measurable_const)).add
      (Measurable.ite (measurableSet_lt measurable_const hchb) measurable_const measurable_const)
  let arr : ℝ × Draw H R → Time := fun p =>
    rel p + f.stormCoupling i j * sb p + f.channelCoupling i j * chb p
      + evalRedrawnM (p.2.txJitterCount i) (p.2.txJitterLevel i) (lv p) + p.1
      + jS p * evalRedrawnM (p.2.jitterCount i j) (p.2.jitterLevel i j) (rel p)
      + p.2.pktJitter i j q
  have harr : Measurable arr :=
    ((((((hrel.add (hsb.const_mul _)).add (hchb.const_mul _)).add
      (reg_measurable_evalRedrawnM_comp (p1 measurable_draw_txJitterCount i)
        (p1 measurable_draw_txJitterLevel i) hlv)).add measurable_fst).add
      (hjS.mul (reg_measurable_evalRedrawnM_comp (p2 measurable_draw_jitterCount)
        (p2 measurable_draw_jitterLevel) hrel))).add (p3 measurable_draw_pktJitter))
  let rch : ℝ × Draw H R → Time := fun p =>
    arr p + evalRedrawnM (p.2.rxJitterCount j) (p.2.rxJitterLevel j) (arr p)
  have hrch : Measurable rch := harr.add (reg_measurable_evalRedrawnM_comp
    (p1 measurable_draw_rxJitterCount j) (p1 measurable_draw_rxJitterLevel j) harr)
  let obs : ℝ × Draw H R → Time := fun p => rch p + backlogM (p.2.hostPaused j) (rch p)
  have hobs : Measurable obs := hrch.add (hbm (p1 measurable_draw_hostPaused j) hrch)
  have hcond : MeasurableSet {p : ℝ × Draw H R |
      (0 < backlogM (p.2.outage i j) (rel p)
        ∨ (p.2.dropped i j q = true
          ∨ ((0 < sb p ∨ 0 < chb p) ∧ 0 < backlogM (p.2.stormLoss i j) (lv p))))
      ∨ s_blk + L_cap ≤ obs p} :=
    ((measurableSet_lt measurable_const (hbm (p2 measurable_draw_outage) hrel)).union
      ((measurableSet_eq_fun (p3 measurable_draw_dropped) measurable_const).union
        (((measurableSet_lt measurable_const hsb).union
          (measurableSet_lt measurable_const hchb)).inter
          (measurableSet_lt measurable_const (hbm (p2 measurable_draw_stormLoss) hlv))))).union
      (measurableSet_le measurable_const hobs)
  unfold trueCapDeliveryM
  exact Measurable.ite hcond measurable_const
    (Unisono.Spec.StreamingWorld.RunMeasurable.measurable_some.comp (hobs.sub measurable_const))

private theorem reg_integrable_and_integral_gridObjRef {H : Type} [DecidableEq H] [Countable H]
    {R K M_pkt : ℕ} {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    (pktOff : Fin R → Fin M_pkt → Time) {decode : (Fin M_pkt → Option ℝ) → Option ℝ}
    (hdec : Measurable decode) (L_cap : ℝ) (cw : Weights) (L_tgt : ℝ) {wTail : ℝ} (hw : 0 ≤ wTail)
    (G : Fin (K + 1) → ℝ) (m_ref : Fin (K + 1)) (j_ref : Fin R → Fin (K + 1)) :
    let D_cond := fun ω r x =>
      wTail * condStationaryBlockMissAt P D f (speakerSplitDelay f (D ω)) pktOff decode L_cap r x
    let D_stat := fun r x => wTail * stationaryBlockMissAt P D f pktOff decode L_cap r x
    Integrable (fun ω => gridObjRef cw L_tgt G (D_cond ω) m_ref j_ref) P
      ∧ ∫ ω, gridObjRef cw L_tgt G (D_cond ω) m_ref j_ref ∂P
          = gridObjRef cw L_tgt G D_stat m_ref j_ref := by
  have _ := hD.prob
  intro D_cond D_stat
  have hsp_ae : AEMeasurable (fun ω => speakerSplitDelay f (D ω)) P :=
    (measurable_pi_iff.mpr fun r => (((measurable_pi_apply (m.host r)).comp
      ((measurable_pi_apply m.sender).comp measurable_draw_split)).mul_const _)).comp_aemeasurable
      hD.aemeasurable
  have hcm : ∀ r x, Measurable fun c : Fin R → ℝ =>
      condStationaryBlockMissAt P D f c pktOff decode L_cap r x := fun r x => by
    let F : (Fin R → ℝ) × Draw H R → ℝ := fun q =>
      blockLateReal x (decode fun u =>
        trueCapDeliveryM f (q.1 r) (senderChannelOffset f) q.2
          m.sender (m.host r) 0 (pktOff r u) u.val L_cap)
    have hFm : Measurable F :=
      (measurable_blockLateReal x).comp (hdec.comp (measurable_pi_iff.mpr fun u =>
        reg_measurable_comp_prod
          (reg_measurable_trueCapDeliveryM_pair f (senderChannelOffset f) m.sender (m.host r)
            0 (pktOff r u) u.val L_cap)
          ((measurable_pi_apply r).comp measurable_fst) measurable_snd))
    have heq : (fun c : Fin R → ℝ => condStationaryBlockMissAt P D f c pktOff decode L_cap r x)
        = fun c => ∫ d, F (c, d) ∂(P.map D) := funext fun c =>
      (integral_map hD.aemeasurable
        (hFm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).symm
    rw [heq]; exact hFm.stronglyMeasurable.integral_prod_right'.measurable
  have hD_int : ∀ r, Integrable (fun ω => D_cond ω r (G (j_ref r))) P := fun r =>
    (integrable_const wTail).mono'
      ((measurable_const.mul (hcm r (G (j_ref r)))).comp_aemeasurable hsp_ae).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        have hI := condStationaryBlockMissAt_mem_Icc hD (speakerSplitDelay f (D ω)) pktOff
          hdec L_cap r (G (j_ref r))
        rw [Real.norm_of_nonneg (mul_nonneg hw hI.1)]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hI.2 hw)
  have href_eq : (fun ω => gridObjRef cw L_tgt G (D_cond ω) m_ref j_ref)
      = fun ω => gridObjRef cw L_tgt G (fun _ _ => 0) m_ref j_ref
          + (R : ℝ)⁻¹ * ∑ r : Fin R, D_cond ω r (G (j_ref r)) := by
    funext ω; unfold gridObjRef gridCost
    simp only [add_zero, Finset.sum_add_distrib, mul_add]
  refine ⟨?_, ?_⟩
  · rw [href_eq]
    exact (integrable_const _).add
      ((integrable_finsetSum Finset.univ fun r _ => hD_int r).const_mul _)
  · rw [href_eq, integral_add (integrable_const _)
        ((integrable_finsetSum Finset.univ fun r _ => hD_int r).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_finsetSum Finset.univ fun r _ => hD_int r]
    unfold gridObjRef gridCost
    simp only [add_zero, Finset.sum_add_distrib, mul_add]
    congr 2; refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [D_cond, D_stat]
    rw [integral_const_mul,
      integral_condStationaryBlockMissAt_eq_stationary hD pktOff hdec L_cap r _]

/-- Split-conditioned stationary block-miss penalty `wTail * P(miss | split)` on `reg`. -/
abbrev regimeCondMiss (reg : RegimeLayout) {M_pkt : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (D : Ω → Draw (Fin 3) 2) (st : CumulativeStream 2 M_pkt) (L_cap : Time)
    (pktOff : Fin 2 → Fin M_pkt → Time) (wTail : ℝ) (ω : Ω) (r : Fin 2) (x : ℝ) : ℝ :=
  let f := mkRegimeMember reg
  wTail * condStationaryBlockMissAt P D f (speakerSplitDelay f (D ω)) pktOff st.decode L_cap r x

/-- Unconditional stationary block-miss penalty `wTail * P(miss)` on `reg`. -/
abbrev regimeStatMiss (reg : RegimeLayout) {M_pkt : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (D : Ω → Draw (Fin 3) 2) (st : CumulativeStream 2 M_pkt) (L_cap : Time)
    (pktOff : Fin 2 → Fin M_pkt → Time) (wTail : ℝ) (r : Fin 2) (x : ℝ) : ℝ :=
  wTail * stationaryBlockMissAt P D (mkRegimeMember reg) pktOff st.decode L_cap r x

/-- Cumulative-ERM grid latency levels on deployment `reg` at epoch `e`. -/
abbrev regimeCumLevels (reg : RegimeLayout) {K M_pkt : ℕ} (st : CumulativeStream 2 M_pkt)
    (L_cap : Time) (N : ℕ → ℕ) (cw : Weights) (L_tgt wTail : ℝ) (G : Fin (K + 1) → ℝ)
    (d : Draw (Fin 3) 2) (e : ℕ) : Fin 2 → ℝ :=
  gridErmLevels cw L_tgt wTail G (realCumulativeEmpMiss (mkRegimeMember reg) st G d L_cap (N e))

/-- Asymptotic `limsup` of the cumulative-ERM coupled objective on deployment `reg`. -/
abbrev regimeCumLimsup (reg : RegimeLayout) {K M_pkt : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (D : Ω → Draw (Fin 3) 2) (st : CumulativeStream 2 M_pkt) (L_cap : Time)
    (pktOff : Fin 2 → Fin M_pkt → Time) (N : ℕ → ℕ) (cw : Weights) (L_tgt wTail : ℝ)
    (G : Fin (K + 1) → ℝ) (ω : Ω) : ℝ≥0∞ :=
  Filter.limsup (fun e : ℕ => ENNReal.ofReal (coupledObj 2 cw L_tgt
    (regimeCondMiss reg P D st L_cap pktOff wTail ω)
    (regimeCumLevels reg st L_cap N cw L_tgt wTail G (D ω) e))) atTop

section CertifiedGridTheorems

variable {reg : RegimeLayout} {K M_pkt : ℕ} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} {D : Ω → Draw (Fin 3) 2} {δ_blk L_cap : Time}
  {N : ℕ → ℕ} {N_0 : ℕ} {C_N wTail : ℝ}

/-- Almost-sure eventual zero-excess-risk bound for any certified deployment `reg` and grid `G`. -/
theorem RegimeMixCert.cumulative_grid_ae_eventually_le (cert : RegimeMixCert reg)
    (hD : Prior reg.told (mkRegimeMember reg) P D) (st : CumulativeStream 2 M_pkt)
    (pktOff : Fin 2 → Fin M_pkt → Time) (hreg : st.Regular δ_blk L_cap pktOff) (hN0 : 0 < N_0)
    (hN_lb : ∀ e, (e + 1) * N_0 ≤ N e) (hN_ub : ∀ e, (N e : ℝ) ≤ C_N * ((e : ℝ) + 2))
    (cw : Weights) (L_tgt : ℝ) (hw : 0 ≤ wTail) (G : Fin (K + 1) → ℝ)
    (m_ref : Fin (K + 1)) (j_ref : Fin 2 → Fin (K + 1)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ e : ℕ in atTop,
      coupledObj 2 cw L_tgt (regimeCondMiss reg P D st L_cap pktOff wTail ω)
        (regimeCumLevels reg st L_cap N cw L_tgt wTail G (D ω) e)
        ≤ gridObjRef cw L_tgt G (regimeCondMiss reg P D st L_cap pktOff wTail ω) m_ref j_ref
          + 2 * wTail * ε :=
  streaming_cumulative_grid_ae_eventually_le hD (by decide) cert.speakerSpec cert.θ_pos
    cert.speakerDecay st pktOff hreg hN0 hN_lb hN_ub cw L_tgt hw G m_ref j_ref hε

/-- Almost-sure `limsup` zero-excess-risk bound (`ε_erm = 0`) for any certified `reg` and `G`. -/
theorem RegimeMixCert.cumulative_grid_ae_limsup_le (cert : RegimeMixCert reg)
    (hD : Prior reg.told (mkRegimeMember reg) P D) (st : CumulativeStream 2 M_pkt)
    (pktOff : Fin 2 → Fin M_pkt → Time) (hreg : st.Regular δ_blk L_cap pktOff) (hN0 : 0 < N_0)
    (hN_lb : ∀ e, (e + 1) * N_0 ≤ N e) (hN_ub : ∀ e, (N e : ℝ) ≤ C_N * ((e : ℝ) + 2))
    (cw : Weights) (L_tgt : ℝ) (hw : 0 ≤ wTail) (G : Fin (K + 1) → ℝ)
    (m_ref : Fin (K + 1)) (j_ref : Fin 2 → Fin (K + 1)) :
    ∀ᵐ ω ∂P, regimeCumLimsup reg P D st L_cap pktOff N cw L_tgt wTail G ω ≤ ENNReal.ofReal
      (gridObjRef cw L_tgt G (regimeCondMiss reg P D st L_cap pktOff wTail ω) m_ref j_ref) :=
  streaming_cumulative_grid_ae_limsup_le hD (by decide) cert.speakerSpec cert.θ_pos
    cert.speakerDecay st pktOff hreg hN0 hN_lb hN_ub cw L_tgt hw G m_ref j_ref

/-- Constant-level a.s. `limsup` bound (`ε_erm = 0`, zero `c.sync * Δ²`) for any `reg` and `G`. -/
theorem RegimeMixCert.cumulative_grid_ae_limsup_const_le (cert : RegimeMixCert reg)
    (hD : Prior reg.told (mkRegimeMember reg) P D) (st : CumulativeStream 2 M_pkt)
    (pktOff : Fin 2 → Fin M_pkt → Time) (hreg : st.Regular δ_blk L_cap pktOff) (hN0 : 0 < N_0)
    (hN_lb : ∀ e, (e + 1) * N_0 ≤ N e) (hN_ub : ∀ e, (N e : ℝ) ≤ C_N * ((e : ℝ) + 2))
    (cw : Weights) (L_tgt : ℝ) (hw : 0 ≤ wTail) (G : Fin (K + 1) → ℝ) (j₀ : Fin (K + 1)) :
    ∀ᵐ ω ∂P, regimeCumLimsup reg P D st L_cap pktOff N cw L_tgt wTail G ω ≤ ENNReal.ofReal
      (coupledObj 2 cw L_tgt (regimeCondMiss reg P D st L_cap pktOff wTail ω) (fun _ => G j₀)) :=
  streaming_cumulative_grid_ae_limsup_const_le hD (by decide) cert.speakerSpec cert.θ_pos
    cert.speakerDecay st pktOff hreg hN0 hN_lb hN_ub cw L_tgt hw G j₀

/-- Integrated zero-excess-risk bound (`ε_erm = 0`) for any `reg` and nonnegative grid `G`. -/
theorem RegimeMixCert.cumulative_grid_lintegral_limsup_le (cert : RegimeMixCert reg)
    (hD : Prior reg.told (mkRegimeMember reg) P D) (st : CumulativeStream 2 M_pkt)
    (pktOff : Fin 2 → Fin M_pkt → Time) (hreg : st.Regular δ_blk L_cap pktOff) (hN0 : 0 < N_0)
    (hN_lb : ∀ e, (e + 1) * N_0 ≤ N e) (hN_ub : ∀ e, (N e : ℝ) ≤ C_N * ((e : ℝ) + 2))
    (cw : Weights) (L_tgt : ℝ) (hw : 0 ≤ wTail) {G : Fin (K + 1) → ℝ} (hG0 : ∀ j, 0 ≤ G j)
    (m_ref : Fin (K + 1)) (j_ref : Fin 2 → Fin (K + 1)) :
    ∫⁻ ω, regimeCumLimsup reg P D st L_cap pktOff N cw L_tgt wTail G ω ∂P ≤ ENNReal.ofReal
      (gridObjRef cw L_tgt G (regimeStatMiss reg P D st L_cap pktOff wTail) m_ref j_ref) :=
  streaming_cumulative_grid_lintegral_limsup_le hD (by decide) cert.speakerSpec cert.θ_pos
    cert.speakerDecay st pktOff hreg hN0 hN_lb hN_ub cw L_tgt hw hG0 m_ref j_ref

/-- Integrated zero-excess-risk bound at constant grid level `G j₀` for any `reg` and `G ≥ 0`. -/
theorem RegimeMixCert.cumulative_grid_lintegral_limsup_const_le (cert : RegimeMixCert reg)
    (hD : Prior reg.told (mkRegimeMember reg) P D) (st : CumulativeStream 2 M_pkt)
    (pktOff : Fin 2 → Fin M_pkt → Time) (hreg : st.Regular δ_blk L_cap pktOff) (hN0 : 0 < N_0)
    (hN_lb : ∀ e, (e + 1) * N_0 ≤ N e) (hN_ub : ∀ e, (N e : ℝ) ≤ C_N * ((e : ℝ) + 2))
    (cw : Weights) (L_tgt : ℝ) (hw : 0 ≤ wTail) {G : Fin (K + 1) → ℝ} (hG0 : ∀ j, 0 ≤ G j)
    (j₀ : Fin (K + 1)) :
    ∫⁻ ω, regimeCumLimsup reg P D st L_cap pktOff N cw L_tgt wTail G ω ∂P ≤ ENNReal.ofReal
      (coupledObj 2 cw L_tgt (regimeStatMiss reg P D st L_cap pktOff wTail) (fun _ => G j₀)) :=
  streaming_cumulative_grid_lintegral_limsup_const_le hD (by decide) cert.speakerSpec cert.θ_pos
    cert.speakerDecay st pktOff hreg hN0 hN_lb hN_ub cw L_tgt hw hG0 j₀

end CertifiedGridTheorems

/-- Execution, perturbation, output, and clock-shift hypotheses for plugging a certified
cumulative ERM run on `reg` into `expectedCost_le_of_cumulative_erm` (with zero `L_cum ⊥ δ`
independence assumption and zero `ε_erm`). -/
structure RegimeCostHyp (reg : RegimeLayout) {K M_pkt : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (D : Ω → Draw (Fin 3) 2) (st : CumulativeStream 2 M_pkt)
    (L_cap : Time) (pktOff : Fin 2 → Fin M_pkt → Time) (N : ℕ → ℕ)
    (c : Weights) (wTail : ℝ) (G : Fin (K + 1) → ℝ)
    (world : Ω → World (Fin 3) 2) (plays : Ω → Fin 2 → ℕ → Option ℝ)
    (W R_out S_sync_δ S_track_δ S_L T_L e_rate a_ep : ℝ) where
  tStart : Ω → Time
  δ : Ω → Fin 2 → ℝ
  η : Ω → Fin 2 → ℕ → ℝ
  o_ep : Ω → ℕ → ℝ
  L_det : Fin 2 → ℝ
  r_out_fn : Ω → ℝ
  S_lim : Ω → ℝ
  T_lim : Ω → ℝ
  hW : 0 < W
  he : 0 ≤ e_rate
  ha : 0 ≤ a_ep
  hS_sync_nn : 0 ≤ S_sync_δ
  hS_track_nn : 0 ≤ S_track_δ
  hSL_nn : 0 ≤ S_L
  hTL_nn : 0 ≤ T_L
  hfin : ∀ᵐ ω ∂P, (world ω).accruedCost (plays ω) c (tStart ω) ≠ ⊤
  hlat : ∀ᵐ ω ∂P, EpochLatencyWithin (world ω) (plays ω) (tStart ω) W
    (fun e r => regimeCumLevels reg st L_cap N c reg.told.targetLatency wTail G (D ω) e r + δ ω r)
    (η ω)
  hlev : ∀ ω e r,
    0 ≤ regimeCumLevels reg st L_cap N c reg.told.targetLatency wTail G (D ω) e r + δ ω r
  hη0 : ∀ ω r n, 0 ≤ η ω r n
  ho0 : ∀ ω e, 0 ≤ o_ep ω e
  htgt : ∀ ω n, tStart ω ≤ (world ω).source.capture n →
    (world ω).target n = reg.told.targetLatency
  hspan : ∀ᵐ ω ∂P, ∀ e : ℕ,
    alignedFrameSpan (world ω) (tStart ω + (e : ℝ) * W) W ≤ ENNReal.ofReal (W + a_ep)
  hpert : ∀ᵐ ω ∂P, ∃ B₁ : ℝ, ∀ M : ℕ,
    alignedFrameAccrued (world ω) (fun n => ENNReal.ofReal (framePerturb c
      (fun r => regimeCumLevels reg st L_cap N c reg.told.targetLatency wTail G (D ω)
        (epochOf (tStart ω) W ((world ω).source.capture n)) r + δ ω r)
      reg.told.targetLatency (η ω) n)) (tStart ω) (((M + 1 : ℕ) : ℝ) * W)
      ≤ ENNReal.ofReal (e_rate * (((M + 1 : ℕ) : ℝ) * W) + B₁)
  hout : ∀ᵐ ω ∂P, ∃ B₂ : ℝ, ∀ M : ℕ,
    alignedOutputAccrued (world ω) (plays ω) c (tStart ω) (((M + 1 : ℕ) : ℝ) * W)
      ≤ ENNReal.ofReal (W * (∑ e ∈ Finset.range (M + 1), o_ep ω e) + B₂)
  hout_lim : ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ M : ℕ in atTop,
    ((M + 1 : ℕ) : ℝ)⁻¹ * ∑ e ∈ Finset.range (M + 1),
      (o_ep ω e - (2 : ℝ)⁻¹ * ∑ r : Fin 2, regimeCondMiss reg P D st L_cap pktOff wTail ω r
        (regimeCumLevels reg st L_cap N c reg.told.targetLatency wTail G (D ω) e r))
      ≤ r_out_fn ω + ε
  hr_int : Integrable r_out_fn P
  hr_exp : ∫ ω, r_out_fn ω ∂P ≤ R_out
  hS_lim : ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ M : ℕ in atTop,
    ((M + 1 : ℕ) : ℝ)⁻¹ * ∑ e ∈ Finset.range (M + 1),
      syncCost c (fun r =>
        regimeCumLevels reg st L_cap N c reg.told.targetLatency wTail G (D ω) e r - L_det r)
      ≤ S_lim ω + ε
  hS_lim_int : Integrable S_lim P
  hS_lim_exp : ∫ ω, S_lim ω ∂P ≤ S_L
  hT_lim : ∀ᵐ ω ∂P, ∀ ε > 0, ∀ᶠ M : ℕ in atTop,
    ((M + 1 : ℕ) : ℝ)⁻¹ * ∑ e ∈ Finset.range (M + 1),
      trackShiftCost c (fun r =>
        regimeCumLevels reg st L_cap N c reg.told.targetLatency wTail G (D ω) e r - L_det r)
      ≤ T_lim ω + ε
  hT_lim_int : Integrable T_lim P
  hT_lim_exp : ∫ ω, T_lim ω ∂P ≤ T_L
  hδ_int : ∀ r, Integrable (fun ω => δ ω r) P
  hshift : Integrable (fun ω => shiftCost c (δ ω)) P
  hmean : ∀ r, ∫ ω, δ ω r ∂P = 0
  hS_sync : ∫ ω, syncCost c (δ ω) ∂P ≤ S_sync_δ
  hS_track : ∫ ω, trackShiftCost c (δ ω) ∂P ≤ S_track_δ

section CertifiedExpectedCost

variable {reg : RegimeLayout} {K M_pkt : ℕ} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} {D : Ω → Draw (Fin 3) 2} {δ_blk L_cap : Time}
  {N : ℕ → ℕ} {N_0 : ℕ} {C_N wTail : ℝ}
  {world : Ω → World (Fin 3) 2} {plays : Ω → Fin 2 → ℕ → Option ℝ}
  {W R_out S_sync_δ S_track_δ T_L e_rate a_ep : ℝ}

/-- **Master cumulative-ERM `expectedCost` theorem for any certified deployment `reg` and ANY
nonnegative grid `G : Fin (K + 1) → ℝ`**: discharges `herm_lim`, `hU_nn`, `hU_int`, and `hU_exp`
unconditionally from `StreamingWorld.Prior` (`ε_erm = 0`, zero `L_cum ⊥ δ`). -/
theorem RegimeMixCert.expectedCost_le_of_cumulative_erm (cert : RegimeMixCert reg)
    (hD : Prior reg.told (mkRegimeMember reg) P D) (st : CumulativeStream 2 M_pkt)
    (pktOff : Fin 2 → Fin M_pkt → Time) (hreg : st.Regular δ_blk L_cap pktOff) (hN0 : 0 < N_0)
    (hN_lb : ∀ e, (e + 1) * N_0 ≤ N e) (hN_ub : ∀ e, (N e : ℝ) ≤ C_N * ((e : ℝ) + 2))
    (c : Weights) (hw : 0 ≤ wTail) {G : Fin (K + 1) → ℝ} (hG0 : ∀ j, 0 ≤ G j)
    (m_ref : Fin (K + 1)) (j_ref : Fin 2 → Fin (K + 1)) {S_L : ℝ}
    (hyp : RegimeCostHyp reg P D st L_cap pktOff N c wTail G world plays
      W R_out S_sync_δ S_track_δ S_L T_L e_rate a_ep) :
    ∫⁻ ω, (world ω).cost (plays ω) c ∂P
      ≤ ENNReal.ofReal ((1 + a_ep / W)
        * (gridObjRef c reg.told.targetLatency G
            (regimeStatMiss reg P D st L_cap pktOff wTail) m_ref j_ref
          + R_out + (S_sync_δ + S_track_δ)
          + 2 * Real.sqrt (S_L * S_sync_δ) + 2 * Real.sqrt (T_L * S_track_δ)) + e_rate) := by
  have _ := hD.prob
  let D_cond := regimeCondMiss reg P D st L_cap pktOff wTail
  let L_cum := fun ω e => regimeCumLevels reg st L_cap N c reg.told.targetLatency wTail G (D ω) e
  have herm := cert.cumulative_grid_ae_limsup_le hD st pktOff hreg hN0 hN_lb hN_ub
    c reg.told.targetLatency hw G m_ref j_ref
  obtain ⟨hU_int, hU_eq⟩ := reg_integrable_and_integral_gridObjRef hD pktOff st.decode_measurable
    L_cap c reg.told.targetLatency hw G m_ref j_ref
  have hU_nn : ∀ᵐ ω ∂P, 0 ≤ gridObjRef c reg.told.targetLatency G (D_cond ω) m_ref j_ref :=
    ae_of_all _ fun ω => gridObjRef_nonneg c reg.told.targetLatency hG0 (D_true := D_cond ω)
      (fun r j => mul_nonneg hw (condStationaryBlockMissAt_mem_Icc hD
        (speakerSplitDelay (mkRegimeMember reg) (D ω)) pktOff st.decode_measurable L_cap r
        (G j)).1) m_ref j_ref
  exact Adaptive.expectedCost_le_of_cumulative_erm P (by decide) c reg.told.targetLatency hyp.hW
    hyp.tStart L_cum hyp.δ world plays hyp.η hyp.o_ep D_cond hyp.L_det
    (fun ω => gridObjRef c reg.told.targetLatency G (D_cond ω) m_ref j_ref)
    hyp.r_out_fn hyp.S_lim hyp.T_lim hyp.he hyp.ha hyp.hS_sync_nn hyp.hS_track_nn hyp.hSL_nn
    hyp.hTL_nn hyp.hfin hyp.hlat hyp.hlev hyp.hη0 hyp.ho0 hyp.htgt hyp.hspan hyp.hpert hyp.hout
    herm hU_nn hU_int hU_eq.le hyp.hout_lim hyp.hr_int hyp.hr_exp hyp.hS_lim hyp.hS_lim_int
    hyp.hS_lim_exp hyp.hT_lim hyp.hT_lim_int hyp.hT_lim_exp hyp.hδ_int hyp.hshift hyp.hmean
    hyp.hS_sync hyp.hS_track

/-- **Equalized-level cumulative-ERM `expectedCost` theorem for any certified deployment `reg`
and ANY nonnegative grid `G : Fin (K + 1) → ℝ`**: when levels are equalized across speakers,
`S_L = 0` and the reference matches `coupledObj D_stat (fun _ => G j₀)` with zero `c.sync * Δ²`
error, zero `ε_erm`, and zero `L_cum ⊥ δ` assumption. -/
theorem RegimeMixCert.expectedCost_le_of_cumulative_erm_const (cert : RegimeMixCert reg)
    (hD : Prior reg.told (mkRegimeMember reg) P D) (st : CumulativeStream 2 M_pkt)
    (pktOff : Fin 2 → Fin M_pkt → Time) (hreg : st.Regular δ_blk L_cap pktOff) (hN0 : 0 < N_0)
    (hN_lb : ∀ e, (e + 1) * N_0 ≤ N e) (hN_ub : ∀ e, (N e : ℝ) ≤ C_N * ((e : ℝ) + 2))
    (c : Weights) (hw : 0 ≤ wTail) {G : Fin (K + 1) → ℝ} (hG0 : ∀ j, 0 ≤ G j) (j₀ : Fin (K + 1))
    (hyp : RegimeCostHyp reg P D st L_cap pktOff N c wTail G world plays
      W R_out S_sync_δ S_track_δ 0 T_L e_rate a_ep)
    (L_det_scalar : ℝ) (hLdet : hyp.L_det = fun _ => L_det_scalar)
    (hconst : ∀ ω e r r',
      regimeCumLevels reg st L_cap N c reg.told.targetLatency wTail G (D ω) e r
      = regimeCumLevels reg st L_cap N c reg.told.targetLatency wTail G (D ω) e r') :
    ∫⁻ ω, (world ω).cost (plays ω) c ∂P
      ≤ ENNReal.ofReal ((1 + a_ep / W)
        * (coupledObj 2 c reg.told.targetLatency
            (regimeStatMiss reg P D st L_cap pktOff wTail) (fun _ => G j₀)
          + R_out + (S_sync_δ + S_track_δ) + 2 * Real.sqrt (T_L * S_track_δ)) + e_rate) := by
  have _ := hD.prob
  let D_cond := regimeCondMiss reg P D st L_cap pktOff wTail
  let L_cum := fun ω e => regimeCumLevels reg st L_cap N c reg.told.targetLatency wTail G (D ω) e
  have herm := cert.cumulative_grid_ae_limsup_const_le hD st pktOff hreg hN0 hN_lb hN_ub
    c reg.told.targetLatency hw G j₀
  obtain ⟨hU_int, hU_eq⟩ := reg_integrable_and_integral_gridObjRef hD pktOff st.decode_measurable
    L_cap c reg.told.targetLatency hw G j₀ (fun _ => j₀)
  simp only [gridObjRef_const_eq] at hU_int hU_eq
  have hU_nn : ∀ᵐ ω ∂P, 0 ≤ coupledObj 2 c reg.told.targetLatency (D_cond ω) (fun _ => G j₀) :=
    ae_of_all _ fun ω => by
      rw [← gridObjRef_const_eq]
      exact gridObjRef_nonneg c reg.told.targetLatency hG0 (D_true := D_cond ω)
        (fun r j => mul_nonneg hw (condStationaryBlockMissAt_mem_Icc hD
          (speakerSplitDelay (mkRegimeMember reg) (D ω)) pktOff st.decode_measurable L_cap r
          (G j)).1) j₀ (fun _ => j₀)
  have hT_lim := hyp.hT_lim
  rw [hLdet] at hT_lim
  exact Adaptive.expectedCost_le_of_cumulative_erm_const P (by decide) c reg.told.targetLatency
    hyp.hW hyp.tStart L_cum hyp.δ world plays hyp.η hyp.o_ep D_cond L_det_scalar
    (fun ω => coupledObj 2 c reg.told.targetLatency (D_cond ω) (fun _ => G j₀))
    hyp.r_out_fn hyp.T_lim hyp.he hyp.ha hyp.hS_sync_nn hyp.hS_track_nn hyp.hTL_nn hconst
    hyp.hfin hyp.hlat hyp.hlev hyp.hη0 hyp.ho0 hyp.htgt hyp.hspan hyp.hpert hyp.hout
    herm hU_nn hU_int hU_eq.le hyp.hout_lim hyp.hr_int hyp.hr_exp hT_lim hyp.hT_lim_int
    hyp.hT_lim_exp hyp.hδ_int hyp.hshift hyp.hmean hyp.hS_sync hyp.hS_track

end CertifiedExpectedCost

end RegimeCumulativeBridge

/-! ## Section 4: Direct Six-Regime Instantiations (Polymorphic in Any Grid `G`) -/

section SixRegimeInstantiations

variable {K M_pkt : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw (Fin 3) 2}
  {δ_blk L_cap : Time} {N : ℕ → ℕ} {N_0 : ℕ} {C_N wTail : ℝ}

/-! ### 4.1 `wiredLan` (`θ_min = 5 s⁻¹`) -/
theorem wiredLan_cumulative_grid_ae_limsup_le
    (hD : Prior wiredLan.told (mkRegimeMember wiredLan) P D) (st : CumulativeStream 2 M_pkt)
    (pktOff : Fin 2 → Fin M_pkt → Time) (hreg : st.Regular δ_blk L_cap pktOff) (hN0 : 0 < N_0)
    (hN_lb : ∀ e, (e + 1) * N_0 ≤ N e) (hN_ub : ∀ e, (N e : ℝ) ≤ C_N * ((e : ℝ) + 2))
    (cw : Weights) (L_tgt : ℝ) (hw : 0 ≤ wTail) (G : Fin (K + 1) → ℝ)
    (m_ref : Fin (K + 1)) (j_ref : Fin 2 → Fin (K + 1)) :
    ∀ᵐ ω ∂P, regimeCumLimsup wiredLan P D st L_cap pktOff N cw L_tgt wTail G ω ≤ ENNReal.ofReal
      (gridObjRef cw L_tgt G (regimeCondMiss wiredLan P D st L_cap pktOff wTail ω) m_ref j_ref) :=
  wiredLanMixCert.cumulative_grid_ae_limsup_le hD st pktOff hreg hN0 hN_lb hN_ub cw L_tgt hw G
    m_ref j_ref
theorem wiredLan_cumulative_grid_lintegral_limsup_le
    (hD : Prior wiredLan.told (mkRegimeMember wiredLan) P D) (st : CumulativeStream 2 M_pkt)
    (pktOff : Fin 2 → Fin M_pkt → Time) (hreg : st.Regular δ_blk L_cap pktOff) (hN0 : 0 < N_0)
    (hN_lb : ∀ e, (e + 1) * N_0 ≤ N e) (hN_ub : ∀ e, (N e : ℝ) ≤ C_N * ((e : ℝ) + 2))
    (cw : Weights) (L_tgt : ℝ) (hw : 0 ≤ wTail) {G : Fin (K + 1) → ℝ} (hG0 : ∀ j, 0 ≤ G j)
    (m_ref : Fin (K + 1)) (j_ref : Fin 2 → Fin (K + 1)) :
    ∫⁻ ω, regimeCumLimsup wiredLan P D st L_cap pktOff N cw L_tgt wTail G ω ∂P ≤ ENNReal.ofReal
      (gridObjRef cw L_tgt G (regimeStatMiss wiredLan P D st L_cap pktOff wTail) m_ref j_ref) :=
  wiredLanMixCert.cumulative_grid_lintegral_limsup_le hD st pktOff hreg hN0 hN_lb hN_ub cw L_tgt
    hw hG0 m_ref j_ref
theorem wiredLan_cumulative_grid_lintegral_limsup_const_le
    (hD : Prior wiredLan.told (mkRegimeMember wiredLan) P D) (st : CumulativeStream 2 M_pkt)
    (pktOff : Fin 2 → Fin M_pkt → Time) (hreg : st.Regular δ_blk L_cap pktOff) (hN0 : 0 < N_0)
    (hN_lb : ∀ e, (e + 1) * N_0 ≤ N e) (hN_ub : ∀ e, (N e : ℝ) ≤ C_N * ((e : ℝ) + 2))
    (cw : Weights) (L_tgt : ℝ) (hw : 0 ≤ wTail) {G : Fin (K + 1) → ℝ} (hG0 : ∀ j, 0 ≤ G j)
    (j₀ : Fin (K + 1)) :
    ∫⁻ ω, regimeCumLimsup wiredLan P D st L_cap pktOff N cw L_tgt wTail G ω ∂P ≤ ENNReal.ofReal
      (coupledObj 2 cw L_tgt (regimeStatMiss wiredLan P D st L_cap pktOff wTail) (fun _ => G j₀)) :=
  wiredLanMixCert.cumulative_grid_lintegral_limsup_const_le hD st pktOff hreg hN0 hN_lb hN_ub
    cw L_tgt hw hG0 j₀

/-! ### 4.2 `wifi` (`θ_min = 197 / 60 s⁻¹`) -/
theorem wifi_cumulative_grid_ae_limsup_le
    (hD : Prior wifi.told (mkRegimeMember wifi) P D) (st : CumulativeStream 2 M_pkt)
    (pktOff : Fin 2 → Fin M_pkt → Time) (hreg : st.Regular δ_blk L_cap pktOff) (hN0 : 0 < N_0)
    (hN_lb : ∀ e, (e + 1) * N_0 ≤ N e) (hN_ub : ∀ e, (N e : ℝ) ≤ C_N * ((e : ℝ) + 2))
    (cw : Weights) (L_tgt : ℝ) (hw : 0 ≤ wTail) (G : Fin (K + 1) → ℝ)
    (m_ref : Fin (K + 1)) (j_ref : Fin 2 → Fin (K + 1)) :
    ∀ᵐ ω ∂P, regimeCumLimsup wifi P D st L_cap pktOff N cw L_tgt wTail G ω ≤ ENNReal.ofReal
      (gridObjRef cw L_tgt G (regimeCondMiss wifi P D st L_cap pktOff wTail ω) m_ref j_ref) :=
  wifiMixCert.cumulative_grid_ae_limsup_le hD st pktOff hreg hN0 hN_lb hN_ub cw L_tgt hw G
    m_ref j_ref
theorem wifi_cumulative_grid_lintegral_limsup_le
    (hD : Prior wifi.told (mkRegimeMember wifi) P D) (st : CumulativeStream 2 M_pkt)
    (pktOff : Fin 2 → Fin M_pkt → Time) (hreg : st.Regular δ_blk L_cap pktOff) (hN0 : 0 < N_0)
    (hN_lb : ∀ e, (e + 1) * N_0 ≤ N e) (hN_ub : ∀ e, (N e : ℝ) ≤ C_N * ((e : ℝ) + 2))
    (cw : Weights) (L_tgt : ℝ) (hw : 0 ≤ wTail) {G : Fin (K + 1) → ℝ} (hG0 : ∀ j, 0 ≤ G j)
    (m_ref : Fin (K + 1)) (j_ref : Fin 2 → Fin (K + 1)) :
    ∫⁻ ω, regimeCumLimsup wifi P D st L_cap pktOff N cw L_tgt wTail G ω ∂P ≤ ENNReal.ofReal
      (gridObjRef cw L_tgt G (regimeStatMiss wifi P D st L_cap pktOff wTail) m_ref j_ref) :=
  wifiMixCert.cumulative_grid_lintegral_limsup_le hD st pktOff hreg hN0 hN_lb hN_ub cw L_tgt
    hw hG0 m_ref j_ref
theorem wifi_cumulative_grid_lintegral_limsup_const_le
    (hD : Prior wifi.told (mkRegimeMember wifi) P D) (st : CumulativeStream 2 M_pkt)
    (pktOff : Fin 2 → Fin M_pkt → Time) (hreg : st.Regular δ_blk L_cap pktOff) (hN0 : 0 < N_0)
    (hN_lb : ∀ e, (e + 1) * N_0 ≤ N e) (hN_ub : ∀ e, (N e : ℝ) ≤ C_N * ((e : ℝ) + 2))
    (cw : Weights) (L_tgt : ℝ) (hw : 0 ≤ wTail) {G : Fin (K + 1) → ℝ} (hG0 : ∀ j, 0 ≤ G j)
    (j₀ : Fin (K + 1)) :
    ∫⁻ ω, regimeCumLimsup wifi P D st L_cap pktOff N cw L_tgt wTail G ω ∂P ≤ ENNReal.ofReal
      (coupledObj 2 cw L_tgt (regimeStatMiss wifi P D st L_cap pktOff wTail) (fun _ => G j₀)) :=
  wifiMixCert.cumulative_grid_lintegral_limsup_const_le hD st pktOff hreg hN0 hN_lb hN_ub
    cw L_tgt hw hG0 j₀

/-! ### 4.3 `hybridWiredWifi` (`θ_min = 197 / 60 s⁻¹`) -/
theorem hybridWiredWifi_cumulative_grid_ae_limsup_le
    (hD : Prior hybridWiredWifi.told (mkRegimeMember hybridWiredWifi) P D)
    (st : CumulativeStream 2 M_pkt) (pktOff : Fin 2 → Fin M_pkt → Time)
    (hreg : st.Regular δ_blk L_cap pktOff) (hN0 : 0 < N_0)
    (hN_lb : ∀ e, (e + 1) * N_0 ≤ N e) (hN_ub : ∀ e, (N e : ℝ) ≤ C_N * ((e : ℝ) + 2))
    (cw : Weights) (L_tgt : ℝ) (hw : 0 ≤ wTail) (G : Fin (K + 1) → ℝ)
    (m_ref : Fin (K + 1)) (j_ref : Fin 2 → Fin (K + 1)) :
    ∀ᵐ ω ∂P, regimeCumLimsup hybridWiredWifi P D st L_cap pktOff N cw L_tgt wTail G ω
      ≤ ENNReal.ofReal (gridObjRef cw L_tgt G
        (regimeCondMiss hybridWiredWifi P D st L_cap pktOff wTail ω) m_ref j_ref) :=
  hybridWiredWifiMixCert.cumulative_grid_ae_limsup_le hD st pktOff hreg hN0 hN_lb hN_ub cw L_tgt
    hw G m_ref j_ref
theorem hybridWiredWifi_cumulative_grid_lintegral_limsup_le
    (hD : Prior hybridWiredWifi.told (mkRegimeMember hybridWiredWifi) P D)
    (st : CumulativeStream 2 M_pkt) (pktOff : Fin 2 → Fin M_pkt → Time)
    (hreg : st.Regular δ_blk L_cap pktOff) (hN0 : 0 < N_0)
    (hN_lb : ∀ e, (e + 1) * N_0 ≤ N e) (hN_ub : ∀ e, (N e : ℝ) ≤ C_N * ((e : ℝ) + 2))
    (cw : Weights) (L_tgt : ℝ) (hw : 0 ≤ wTail) {G : Fin (K + 1) → ℝ} (hG0 : ∀ j, 0 ≤ G j)
    (m_ref : Fin (K + 1)) (j_ref : Fin 2 → Fin (K + 1)) :
    ∫⁻ ω, regimeCumLimsup hybridWiredWifi P D st L_cap pktOff N cw L_tgt wTail G ω ∂P
      ≤ ENNReal.ofReal (gridObjRef cw L_tgt G
        (regimeStatMiss hybridWiredWifi P D st L_cap pktOff wTail) m_ref j_ref) :=
  hybridWiredWifiMixCert.cumulative_grid_lintegral_limsup_le hD st pktOff hreg hN0 hN_lb hN_ub
    cw L_tgt hw hG0 m_ref j_ref
theorem hybridWiredWifi_cumulative_grid_lintegral_limsup_const_le
    (hD : Prior hybridWiredWifi.told (mkRegimeMember hybridWiredWifi) P D)
    (st : CumulativeStream 2 M_pkt) (pktOff : Fin 2 → Fin M_pkt → Time)
    (hreg : st.Regular δ_blk L_cap pktOff) (hN0 : 0 < N_0)
    (hN_lb : ∀ e, (e + 1) * N_0 ≤ N e) (hN_ub : ∀ e, (N e : ℝ) ≤ C_N * ((e : ℝ) + 2))
    (cw : Weights) (L_tgt : ℝ) (hw : 0 ≤ wTail) {G : Fin (K + 1) → ℝ} (hG0 : ∀ j, 0 ≤ G j)
    (j₀ : Fin (K + 1)) :
    ∫⁻ ω, regimeCumLimsup hybridWiredWifi P D st L_cap pktOff N cw L_tgt wTail G ω ∂P
      ≤ ENNReal.ofReal (coupledObj 2 cw L_tgt
        (regimeStatMiss hybridWiredWifi P D st L_cap pktOff wTail) (fun _ => G j₀)) :=
  hybridWiredWifiMixCert.cumulative_grid_lintegral_limsup_const_le hD st pktOff hreg hN0 hN_lb
    hN_ub cw L_tgt hw hG0 j₀

/-! ### 4.4 `mixedSpeakerWifi` (`θ_min = 197 / 60 s⁻¹`) -/
theorem mixedSpeakerWifi_cumulative_grid_ae_limsup_le
    (hD : Prior mixedSpeakerWifi.told (mkRegimeMember mixedSpeakerWifi) P D)
    (st : CumulativeStream 2 M_pkt) (pktOff : Fin 2 → Fin M_pkt → Time)
    (hreg : st.Regular δ_blk L_cap pktOff) (hN0 : 0 < N_0)
    (hN_lb : ∀ e, (e + 1) * N_0 ≤ N e) (hN_ub : ∀ e, (N e : ℝ) ≤ C_N * ((e : ℝ) + 2))
    (cw : Weights) (L_tgt : ℝ) (hw : 0 ≤ wTail) (G : Fin (K + 1) → ℝ)
    (m_ref : Fin (K + 1)) (j_ref : Fin 2 → Fin (K + 1)) :
    ∀ᵐ ω ∂P, regimeCumLimsup mixedSpeakerWifi P D st L_cap pktOff N cw L_tgt wTail G ω
      ≤ ENNReal.ofReal (gridObjRef cw L_tgt G
        (regimeCondMiss mixedSpeakerWifi P D st L_cap pktOff wTail ω) m_ref j_ref) :=
  mixedSpeakerWifiMixCert.cumulative_grid_ae_limsup_le hD st pktOff hreg hN0 hN_lb hN_ub cw L_tgt
    hw G m_ref j_ref
theorem mixedSpeakerWifi_cumulative_grid_lintegral_limsup_le
    (hD : Prior mixedSpeakerWifi.told (mkRegimeMember mixedSpeakerWifi) P D)
    (st : CumulativeStream 2 M_pkt) (pktOff : Fin 2 → Fin M_pkt → Time)
    (hreg : st.Regular δ_blk L_cap pktOff) (hN0 : 0 < N_0)
    (hN_lb : ∀ e, (e + 1) * N_0 ≤ N e) (hN_ub : ∀ e, (N e : ℝ) ≤ C_N * ((e : ℝ) + 2))
    (cw : Weights) (L_tgt : ℝ) (hw : 0 ≤ wTail) {G : Fin (K + 1) → ℝ} (hG0 : ∀ j, 0 ≤ G j)
    (m_ref : Fin (K + 1)) (j_ref : Fin 2 → Fin (K + 1)) :
    ∫⁻ ω, regimeCumLimsup mixedSpeakerWifi P D st L_cap pktOff N cw L_tgt wTail G ω ∂P
      ≤ ENNReal.ofReal (gridObjRef cw L_tgt G
        (regimeStatMiss mixedSpeakerWifi P D st L_cap pktOff wTail) m_ref j_ref) :=
  mixedSpeakerWifiMixCert.cumulative_grid_lintegral_limsup_le hD st pktOff hreg hN0 hN_lb hN_ub
    cw L_tgt hw hG0 m_ref j_ref
theorem mixedSpeakerWifi_cumulative_grid_lintegral_limsup_const_le
    (hD : Prior mixedSpeakerWifi.told (mkRegimeMember mixedSpeakerWifi) P D)
    (st : CumulativeStream 2 M_pkt) (pktOff : Fin 2 → Fin M_pkt → Time)
    (hreg : st.Regular δ_blk L_cap pktOff) (hN0 : 0 < N_0)
    (hN_lb : ∀ e, (e + 1) * N_0 ≤ N e) (hN_ub : ∀ e, (N e : ℝ) ≤ C_N * ((e : ℝ) + 2))
    (cw : Weights) (L_tgt : ℝ) (hw : 0 ≤ wTail) {G : Fin (K + 1) → ℝ} (hG0 : ∀ j, 0 ≤ G j)
    (j₀ : Fin (K + 1)) :
    ∫⁻ ω, regimeCumLimsup mixedSpeakerWifi P D st L_cap pktOff N cw L_tgt wTail G ω ∂P
      ≤ ENNReal.ofReal (coupledObj 2 cw L_tgt
        (regimeStatMiss mixedSpeakerWifi P D st L_cap pktOff wTail) (fun _ => G j₀)) :=
  mixedSpeakerWifiMixCert.cumulative_grid_lintegral_limsup_const_le hD st pktOff hreg hN0 hN_lb
    hN_ub cw L_tgt hw hG0 j₀

/-! ### 4.5 `asymmetricLan` (`θ_min = 5 s⁻¹`) -/
theorem asymmetricLan_cumulative_grid_ae_limsup_le
    (hD : Prior asymmetricLan.told (mkRegimeMember asymmetricLan) P D)
    (st : CumulativeStream 2 M_pkt) (pktOff : Fin 2 → Fin M_pkt → Time)
    (hreg : st.Regular δ_blk L_cap pktOff) (hN0 : 0 < N_0)
    (hN_lb : ∀ e, (e + 1) * N_0 ≤ N e) (hN_ub : ∀ e, (N e : ℝ) ≤ C_N * ((e : ℝ) + 2))
    (cw : Weights) (L_tgt : ℝ) (hw : 0 ≤ wTail) (G : Fin (K + 1) → ℝ)
    (m_ref : Fin (K + 1)) (j_ref : Fin 2 → Fin (K + 1)) :
    ∀ᵐ ω ∂P, regimeCumLimsup asymmetricLan P D st L_cap pktOff N cw L_tgt wTail G ω
      ≤ ENNReal.ofReal (gridObjRef cw L_tgt G
        (regimeCondMiss asymmetricLan P D st L_cap pktOff wTail ω) m_ref j_ref) :=
  asymmetricLanMixCert.cumulative_grid_ae_limsup_le hD st pktOff hreg hN0 hN_lb hN_ub cw L_tgt hw
    G m_ref j_ref
theorem asymmetricLan_cumulative_grid_lintegral_limsup_le
    (hD : Prior asymmetricLan.told (mkRegimeMember asymmetricLan) P D)
    (st : CumulativeStream 2 M_pkt) (pktOff : Fin 2 → Fin M_pkt → Time)
    (hreg : st.Regular δ_blk L_cap pktOff) (hN0 : 0 < N_0)
    (hN_lb : ∀ e, (e + 1) * N_0 ≤ N e) (hN_ub : ∀ e, (N e : ℝ) ≤ C_N * ((e : ℝ) + 2))
    (cw : Weights) (L_tgt : ℝ) (hw : 0 ≤ wTail) {G : Fin (K + 1) → ℝ} (hG0 : ∀ j, 0 ≤ G j)
    (m_ref : Fin (K + 1)) (j_ref : Fin 2 → Fin (K + 1)) :
    ∫⁻ ω, regimeCumLimsup asymmetricLan P D st L_cap pktOff N cw L_tgt wTail G ω ∂P
      ≤ ENNReal.ofReal (gridObjRef cw L_tgt G
        (regimeStatMiss asymmetricLan P D st L_cap pktOff wTail) m_ref j_ref) :=
  asymmetricLanMixCert.cumulative_grid_lintegral_limsup_le hD st pktOff hreg hN0 hN_lb hN_ub cw
    L_tgt hw hG0 m_ref j_ref
theorem asymmetricLan_cumulative_grid_lintegral_limsup_const_le
    (hD : Prior asymmetricLan.told (mkRegimeMember asymmetricLan) P D)
    (st : CumulativeStream 2 M_pkt) (pktOff : Fin 2 → Fin M_pkt → Time)
    (hreg : st.Regular δ_blk L_cap pktOff) (hN0 : 0 < N_0)
    (hN_lb : ∀ e, (e + 1) * N_0 ≤ N e) (hN_ub : ∀ e, (N e : ℝ) ≤ C_N * ((e : ℝ) + 2))
    (cw : Weights) (L_tgt : ℝ) (hw : 0 ≤ wTail) {G : Fin (K + 1) → ℝ} (hG0 : ∀ j, 0 ≤ G j)
    (j₀ : Fin (K + 1)) :
    ∫⁻ ω, regimeCumLimsup asymmetricLan P D st L_cap pktOff N cw L_tgt wTail G ω ∂P
      ≤ ENNReal.ofReal (coupledObj 2 cw L_tgt
        (regimeStatMiss asymmetricLan P D st L_cap pktOff wTail) (fun _ => G j₀)) :=
  asymmetricLanMixCert.cumulative_grid_lintegral_limsup_const_le hD st pktOff hreg hN0 hN_lb hN_ub
    cw L_tgt hw hG0 j₀

/-! ### 4.6 `clusteredWifi` (`θ_min = 226 / 475 s⁻¹`) -/
theorem clusteredWifi_cumulative_grid_ae_limsup_le
    (hD : Prior clusteredWifi.told (mkRegimeMember clusteredWifi) P D)
    (st : CumulativeStream 2 M_pkt) (pktOff : Fin 2 → Fin M_pkt → Time)
    (hreg : st.Regular δ_blk L_cap pktOff) (hN0 : 0 < N_0)
    (hN_lb : ∀ e, (e + 1) * N_0 ≤ N e) (hN_ub : ∀ e, (N e : ℝ) ≤ C_N * ((e : ℝ) + 2))
    (cw : Weights) (L_tgt : ℝ) (hw : 0 ≤ wTail) (G : Fin (K + 1) → ℝ)
    (m_ref : Fin (K + 1)) (j_ref : Fin 2 → Fin (K + 1)) :
    ∀ᵐ ω ∂P, regimeCumLimsup clusteredWifi P D st L_cap pktOff N cw L_tgt wTail G ω
      ≤ ENNReal.ofReal (gridObjRef cw L_tgt G
        (regimeCondMiss clusteredWifi P D st L_cap pktOff wTail ω) m_ref j_ref) :=
  clusteredWifiMixCert.cumulative_grid_ae_limsup_le hD st pktOff hreg hN0 hN_lb hN_ub cw L_tgt hw
    G m_ref j_ref
theorem clusteredWifi_cumulative_grid_lintegral_limsup_le
    (hD : Prior clusteredWifi.told (mkRegimeMember clusteredWifi) P D)
    (st : CumulativeStream 2 M_pkt) (pktOff : Fin 2 → Fin M_pkt → Time)
    (hreg : st.Regular δ_blk L_cap pktOff) (hN0 : 0 < N_0)
    (hN_lb : ∀ e, (e + 1) * N_0 ≤ N e) (hN_ub : ∀ e, (N e : ℝ) ≤ C_N * ((e : ℝ) + 2))
    (cw : Weights) (L_tgt : ℝ) (hw : 0 ≤ wTail) {G : Fin (K + 1) → ℝ} (hG0 : ∀ j, 0 ≤ G j)
    (m_ref : Fin (K + 1)) (j_ref : Fin 2 → Fin (K + 1)) :
    ∫⁻ ω, regimeCumLimsup clusteredWifi P D st L_cap pktOff N cw L_tgt wTail G ω ∂P
      ≤ ENNReal.ofReal (gridObjRef cw L_tgt G
        (regimeStatMiss clusteredWifi P D st L_cap pktOff wTail) m_ref j_ref) :=
  clusteredWifiMixCert.cumulative_grid_lintegral_limsup_le hD st pktOff hreg hN0 hN_lb hN_ub cw
    L_tgt hw hG0 m_ref j_ref
theorem clusteredWifi_cumulative_grid_lintegral_limsup_const_le
    (hD : Prior clusteredWifi.told (mkRegimeMember clusteredWifi) P D)
    (st : CumulativeStream 2 M_pkt) (pktOff : Fin 2 → Fin M_pkt → Time)
    (hreg : st.Regular δ_blk L_cap pktOff) (hN0 : 0 < N_0)
    (hN_lb : ∀ e, (e + 1) * N_0 ≤ N e) (hN_ub : ∀ e, (N e : ℝ) ≤ C_N * ((e : ℝ) + 2))
    (cw : Weights) (L_tgt : ℝ) (hw : 0 ≤ wTail) {G : Fin (K + 1) → ℝ} (hG0 : ∀ j, 0 ≤ G j)
    (j₀ : Fin (K + 1)) :
    ∫⁻ ω, regimeCumLimsup clusteredWifi P D st L_cap pktOff N cw L_tgt wTail G ω ∂P
      ≤ ENNReal.ofReal (coupledObj 2 cw L_tgt
        (regimeStatMiss clusteredWifi P D st L_cap pktOff wTail) (fun _ => G j₀)) :=
  clusteredWifiMixCert.cumulative_grid_lintegral_limsup_const_le hD st pktOff hreg hN0 hN_lb hN_ub
    cw L_tgt hw hG0 j₀

end SixRegimeInstantiations

end Unisono.Solutions.Adaptive
