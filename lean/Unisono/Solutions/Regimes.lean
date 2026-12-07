/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.StreamingWorld
public import Unisono.Spec.Models.StreamingExists
public import Unisono.Solutions.Optimal.FastArqBounds

/-!
# [DEPRECATED] Six deployments of the streaming model

**DEPRECATED:** Hardcoded deployment scenarios are retired. All regimes (wired LAN, asymmetric
routed LAN, hybrid wired/Wi-Fi, mixed speakers, all-Wi-Fi, clustered Wi-Fi, and the full
continuum between them) are continuous hyperprior draws of the single unified model
`Unisono.Spec.Models.UnifiedWorld`. Reusable duration-law helpers (`hyperExp2Law`, `DurationLaw`,
`lowLatencyWeights`, `lipSyncWeights`) remain compiling for downstream migration.

Concrete members of `StreamingWorld` with three hosts: the sender `0` and two speaker hosts `1`
and `2`, one speaker each. The six layouts are a wired LAN (`wiredLan`), an all-Wi-Fi deployment
(`wifi`), a Wi-Fi sender feeding wired speakers on one switch (`hybridWiredWifi`), a wired sender
with one wired and one Wi-Fi speaker (`mixedSpeakerWifi`), a wired LAN that routes the sender's
traffic asymmetrically (`asymmetricLan`), and a Wi-Fi deployment with clustered storms and
outages (`clusteredWifi`). Storms, the model's bursts of contention on a wireless medium, make
delay, jitter and loss come in clusters at random times. Each host has storms of its own, which
affect what it sends, and all Wi-Fi hosts share one radio channel, whose storms affect all links
on it at once. `clusteredStorm`, `clusteredChannelStorm` and `clusteredOutage` make the long
episodes far likelier than exponential lengths of the same mean would.

* `hyperExp2Law`: a duration that is exponential with rate `μ₁` with probability `p` and with
  rate `μ₂` otherwise; its mass, support, mean and exponential moments (`SubExpLaw`).
* `lowLatencyWeights`, `lipSyncWeights`: the two weightings of the objectives.
* `mkRegimeTold`: what every deployment tells a solution: 48 kHz, capture blocks of 512 frames,
  playback blocks of 64 samples, playback requests 10 ms and 20 ms ahead, clocks within 50 ppm,
  a target latency of 50 ms.
* `DurationLaw`, `LinkClass`, `HostClass`, `RegimeLayout`, `mkRegimeMember`: a member built from
  one class of parameters per link and per host, and the parameters of the shared radio channel.
* `*_exists_holds`: a random world of each deployment exists; `*_cells6_stable`: the pauses of the
  hosts and links, the outages, the storms at the sender and the storms on the shared channel,
  which hold up the stream to each speaker, leave a margin in cells of `1/20 s`, in the form the
  cell witnesses of `FullCellsWitness` take (`*_cells_stable`: the same without the shared
  channel); `*_subExp`: the exponential moments of every law.
* `DurationLaw.episodes`: the parameters of a process of episodes in the form the closed-form loss
  bounds of `FastArqBounds` take (`TwoPhaseEpisodes`).

The speaker hosts play at real-time priority: a scheduling pause starts once every five minutes
on average and lasts `Exp(400)` (mean 2.5 ms). This assumes hosts set up for real-time audio (a
real-time kernel, the audio thread at real-time priority, deep idle states and frequency scaling
off); stock hosts pause far more often, and this rate favours the audio path. A sender on Wi-Fi
is a laptop or desktop without real-time priority: a pause every 10 s on average, lasting
`Exp(50)` (mean 20 ms). A wired sender plays at real-time priority. A playback request is handled
`Exp(20000)` late (mean 50 µs). A host's own storms delay and lose what that host sends, not what
it receives; the storms on the shared radio channel delay both directions of every link that
`channelCoupling` couples to it, and lose messages on every link with burst losses. In these
layouts the two are the same links, those between a Wi-Fi host and another host.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Regimes

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2

/-! ## Two-phase hyper-exponential durations -/

section Laws

private theorem expMeasure_Iic_of_nonneg {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    expMeasure r (Set.Iic x) = ENNReal.ofReal (1 - Real.exp (-(r * x))) := by
  rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iic]
  change ∫⁻ y in Set.Iic x, exponentialPDF r y = _
  rw [lintegral_exponentialPDF_eq_antiDeriv hr x, ite_eq_left hx]

private theorem expMeasure_Iic_zero {r : ℝ} (hr : 0 < r) : expMeasure r (Set.Iic 0) = 0 := by
  rw [expMeasure_Iic_of_nonneg hr le_rfl]
  simp

private theorem expMeasure_Iio_pos {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    0 < expMeasure r (Set.Iio ε) := by
  have hsub : Set.Iic (ε / 2) ⊆ Set.Iio ε := fun y hy => lt_of_le_of_lt hy (by linarith)
  have hpos : 0 < 1 - Real.exp (-(r * (ε / 2))) := by
    have hlt : Real.exp (-(r * (ε / 2))) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  calc (0 : ℝ≥0∞) < ENNReal.ofReal (1 - Real.exp (-(r * (ε / 2)))) := ENNReal.ofReal_pos.mpr hpos
    _ = expMeasure r (Set.Iic (ε / 2)) := (expMeasure_Iic_of_nonneg hr (by linarith)).symm
    _ ≤ expMeasure r (Set.Iio ε) := measure_mono hsub

private theorem expMeasure_ae_nonneg {r : ℝ} (hr : 0 < r) : ∀ᵐ x ∂(expMeasure r), 0 ≤ x := by
  rw [ae_iff]
  have hset : {x : ℝ | ¬ 0 ≤ x} = Set.Iio 0 := by ext x; simp
  rw [hset]
  exact measure_mono_null Set.Iio_subset_Iic_self (expMeasure_Iic_zero hr)

private theorem expMeasure_lintegral_ofReal {r : ℝ} (hr : 0 < r) :
    ∫⁻ x, ENNReal.ofReal x ∂(expMeasure r) = ENNReal.ofReal (1 / r) := by
  have hm1 : Measurable (gammaPDF 1 r) := (measurable_gammaPDFReal 1 r).ennreal_ofReal
  have hm2 : Measurable (gammaPDF 2 r) := (measurable_gammaPDFReal 2 r).ennreal_ofReal
  rw [expMeasure, gammaMeasure,
    lintegral_withDensity_eq_lintegral_mul _ hm1 ENNReal.measurable_ofReal]
  have hpt : ∀ x : ℝ, (gammaPDF 1 r * fun y => ENNReal.ofReal y) x
      = ENNReal.ofReal (1 / r) * gammaPDF 2 r x := fun x => by
    simp only [Pi.mul_apply]
    by_cases hx : 0 ≤ x
    · rw [gammaPDF_of_nonneg hx, gammaPDF_of_nonneg hx,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hG2 : Real.Gamma 2 = 1 := by
        rw [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
      simp only [Real.Gamma_one, hG2, div_one, sub_self, Real.rpow_zero, Real.rpow_one,
        show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_two]
      field_simp [hr.ne']
    · have hlt := lt_of_not_ge hx
      rw [gammaPDF_of_neg hlt, gammaPDF_of_neg hlt, zero_mul, mul_zero]
  simp_rw [hpt]
  rw [lintegral_const_mul _ hm2, lintegral_gammaPDF_eq_one (by norm_num) hr, mul_one]

private theorem expMeasure_integrable {r : ℝ} (hr : 0 < r) :
    Integrable (fun x : ℝ => x) (expMeasure r) := by
  refine ⟨aestronglyMeasurable_id, ?_⟩
  rw [HasFiniteIntegral]
  have heq : ∀ᵐ x ∂(expMeasure r), ‖x‖ₑ = ENNReal.ofReal x := by
    filter_upwards [expMeasure_ae_nonneg hr] with x hx
    rw [Real.eNorm_eq_ofReal hx]
  rw [lintegral_congr_ae heq, expMeasure_lintegral_ofReal hr]
  exact ENNReal.ofReal_lt_top

private theorem expMeasure_integral {r : ℝ} (hr : 0 < r) : ∫ x, x ∂(expMeasure r) = 1 / r := by
  have h := ofReal_integral_eq_lintegral_ofReal (expMeasure_integrable hr) (expMeasure_ae_nonneg hr)
  rw [expMeasure_lintegral_ofReal hr] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae (expMeasure_ae_nonneg hr))
    (by positivity)).mp h

/-- **Two-phase hyper-exponential durations** (`hyperExp2Law`): with probability `p` the
exponential law of rate `μ₁` (mean `1 / μ₁`), otherwise that of rate `μ₂`. -/
def hyperExp2Law (p μ₁ μ₂ : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • expMeasure μ₁ + ENNReal.ofReal (1 - p) • expMeasure μ₂

variable {p μ₁ μ₂ : ℝ}

/-- `hyperExp2Law p μ₁ μ₂` is a probability law for `0 ≤ p ≤ 1` and positive rates. -/
theorem hyperExp2Law_prob (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    IsProbabilityMeasure (hyperExp2Law p μ₁ μ₂) := by
  have := isProbabilityMeasure_expMeasure hμ₁
  have := isProbabilityMeasure_expMeasure hμ₂
  refine ⟨?_⟩
  simp only [hyperExp2Law, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hp0 (sub_nonneg.2 hp1), add_sub_cancel, ENNReal.ofReal_one]

/-- `hyperExp2Law p μ₁ μ₂` gives no mass to `(-∞, 0]`. -/
theorem hyperExp2Law_pos (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    hyperExp2Law p μ₁ μ₂ (Set.Iic 0) = 0 := by
  simp [hyperExp2Law, expMeasure_Iic_zero hμ₁, expMeasure_Iic_zero hμ₂]

/-- `hyperExp2Law p μ₁ μ₂` gives no mass to `(-∞, 0)`. -/
theorem hyperExp2Law_nonneg (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    hyperExp2Law p μ₁ μ₂ (Set.Iio 0) = 0 :=
  measure_mono_null Set.Iio_subset_Iic_self (hyperExp2Law_pos hμ₁ hμ₂)

/-- Durations under `hyperExp2Law p μ₁ μ₂` are integrable. -/
theorem hyperExp2Law_integrable (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    Integrable (fun x : ℝ => x) (hyperExp2Law p μ₁ μ₂) :=
  ((expMeasure_integrable hμ₁).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((expMeasure_integrable hμ₂).smul_measure ENNReal.ofReal_ne_top)

/-- The mean duration of `hyperExp2Law p μ₁ μ₂` is `p / μ₁ + (1 - p) / μ₂`. -/
theorem hyperExp2Law_mean (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    ∫ x, x ∂(hyperExp2Law p μ₁ μ₂) = p / μ₁ + (1 - p) / μ₂ := by
  rw [hyperExp2Law, integral_add_measure
      ((expMeasure_integrable hμ₁).smul_measure ENNReal.ofReal_ne_top)
      ((expMeasure_integrable hμ₂).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hp0,
    ENNReal.toReal_ofReal (sub_nonneg.2 hp1), expMeasure_integral hμ₁, expMeasure_integral hμ₂,
    smul_eq_mul, smul_eq_mul]
  ring

/-- **Exponential moments of `hyperExp2Law`** (`hyperExp2Law_subExp`): at every tilt
`0 < θ < min μ₁ μ₂`, `E exp (θ X) ≤ p μ₁ / (μ₁ - θ) + (1 - p) μ₂ / (μ₂ - θ)`. -/
theorem hyperExp2Law_subExp (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) {θ : ℝ}
    (hθ : 0 < θ) (hθ₁ : θ < μ₁) (hθ₂ : θ < μ₂) :
    SubExpLaw (hyperExp2Law p μ₁ μ₂) θ (p * (μ₁ / (μ₁ - θ)) + (1 - p) * (μ₂ / (μ₂ - θ))) := by
  have := hyperExp2Law_prob hp0 hp1 hμ₁ hμ₂
  have h₁ := expMeasure_subExp hμ₁ hθ hθ₁
  have h₂ := expMeasure_subExp hμ₂ hθ hθ₂
  refine SubExpLaw.of_lintegral_le (hyperExp2Law_nonneg hμ₁ hμ₂) hθ ?_
  rw [hyperExp2Law, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
  have hM1 : 0 ≤ μ₁ / (μ₁ - θ) := div_nonneg hμ₁.le (by linarith)
  have hM2 : 0 ≤ μ₂ / (μ₂ - θ) := div_nonneg hμ₂.le (by linarith)
  calc ENNReal.ofReal p * ∫⁻ x, ENNReal.ofReal (Real.exp (θ * x)) ∂(expMeasure μ₁)
        + ENNReal.ofReal (1 - p) * ∫⁻ x, ENNReal.ofReal (Real.exp (θ * x)) ∂(expMeasure μ₂)
      ≤ ENNReal.ofReal p * ENNReal.ofReal (μ₁ / (μ₁ - θ))
        + ENNReal.ofReal (1 - p) * ENNReal.ofReal (μ₂ / (μ₂ - θ)) :=
        add_le_add (mul_le_mul_right h₁.lintegral_exp_le _) (mul_le_mul_right h₂.lintegral_exp_le _)
    _ = ENNReal.ofReal (p * (μ₁ / (μ₁ - θ)) + (1 - p) * (μ₂ / (μ₂ - θ))) := by
        rw [← ENNReal.ofReal_mul hp0, ← ENNReal.ofReal_mul (sub_nonneg.2 hp1),
          ← ENNReal.ofReal_add (mul_nonneg hp0 hM1) (mul_nonneg (sub_nonneg.2 hp1) hM2)]

/-- `hyperExp2Law p μ₁ μ₂` gives positive mass to `(-∞, ε)` for every `ε > 0`. -/
theorem hyperExp2Law_Iio_pos (hp0 : 0 ≤ p) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) {ε : ℝ}
    (hε : 0 < ε) : 0 < hyperExp2Law p μ₁ μ₂ (Set.Iio ε) := by
  simp only [hyperExp2Law, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  rcases hp0.lt_or_eq with hp | rfl
  · exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.2 hp).ne'
      (expMeasure_Iio_pos hμ₁ hε).ne') le_self_add
  · simp only [ENNReal.ofReal_zero, zero_mul, zero_add, sub_zero, ENNReal.ofReal_one, one_mul]
    exact expMeasure_Iio_pos hμ₂ hε

end Laws

/-! ## The weights of the objectives -/

/-- **Low-latency weights** (`lowLatencyWeights`): synchronization `2.5 · 10⁸` per s² (`250` for a
variance of 1 ms² between the speakers), latency `1200` per s (`120` for 100 ms), no tracking,
roughness `100`, a missed sample `800`, a discontinuity `4000`. -/
def lowLatencyWeights : Weights :=
  { sync := 250000000, latency := 1200, tracking := 0, roughness := 100, missed := 800,
    discontinuities := 4000 }

/-- **Lip-sync weights** (`lipSyncWeights`): synchronization `2.5 · 10⁸` per s² (`250` for a
variance of 1 ms² between the speakers), no latency, tracking of the target latency `10⁵` per s²
(`1000` for an error of 100 ms), roughness `100`, a missed sample `800`, a discontinuity
`4000`. -/
def lipSyncWeights : Weights :=
  { sync := 250000000, latency := 0, tracking := 100000, roughness := 100, missed := 800,
    discontinuities := 4000 }

/-! ## What every deployment tells a solution -/

/-- **One value per pair of the three hosts** (`pairSelect`): `a01` on `{0, 1}`, `a02` on
`{0, 2}`, `a12` on `{1, 2}`, and `aloop` from a host to itself. -/
def pairSelect {α : Type*} (a01 a02 a12 aloop : α) (i j : Fin 3) : α :=
  if i = j then aloop
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then a01
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then a02
  else a12

/-- `pairSelect` does not depend on the order of the pair. -/
theorem pairSelect_symm {α : Type*} (a01 a02 a12 aloop : α) (i j : Fin 3) :
    pairSelect a01 a02 a12 aloop i j = pairSelect a01 a02 a12 aloop j i := by
  fin_cases i <;> fin_cases j <;> simp [pairSelect]

/-- **What every deployment tells a solution** (`mkRegimeTold`): three hosts, the sender `0` and
the speakers on hosts `1` and `2`; 48 kHz; capture blocks of 512 frames and playback blocks of
64 samples; playback requests `1/100 s` and `1/50 s` ahead; clocks within `1/20000` (50 ppm)
whose rates drift at most `10⁻⁷` per second; a target latency of `1/20 s`; at most 500 messages
and 240000 frames a second on a link, where the stream itself takes 48000 frames and, at one
capture block a message, about 94 messages; device timestamps quantised to 1 ms, with gross
outliers in at most `1/10` of the blocks and correlation times at most `1/20 s`; and the given
split shapes of the pairs. -/
def mkRegimeTold (pairShape : Fin 3 → Fin 3 → ℝ) (hpos : ∀ i j, 0 < pairShape i j)
    (hsymm : ∀ i j, pairShape i j = pairShape j i) : Told (Fin 3) 2 where
  rate := 48000
  rate_pos := by norm_num
  sender := 0
  host := ![1, 2]
  device := id
  device_idem := fun _ => rfl
  device_host := fun _ => rfl
  shape := 3
  shape_pos := by norm_num
  blockSize := 512
  blockSize_pos := by norm_num
  lead := 1 / 100
  lead_pos := by norm_num
  targetLatency := 1 / 20
  targetLatency_nonneg := by norm_num
  clockTolerance := 1 / 20000
  clockTolerance_nonneg := by norm_num
  messages := 500
  frames := 240000
  pairShape := pairShape
  pairShape_pos := hpos
  pairShape_symm := hsymm
  devBlockSize := fun
    | none => 512
    | some _ => 64
  devBlockSize_pos := fun x => by cases x <;> norm_num
  speakerLead := ![1 / 100, 1 / 50]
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
  captureBuffer := 16
  captureBuffer_pos := by norm_num

/-- Every host of a deployment is the sender or the host of a speaker. -/
theorem mkRegimeTold_covers (pairShape : Fin 3 → Fin 3 → ℝ) (hpos : ∀ i j, 0 < pairShape i j)
    (hsymm : ∀ i j, pairShape i j = pairShape j i) (h : Fin 3) :
    h = (mkRegimeTold pairShape hpos hsymm).sender
      ∨ ∃ r, (mkRegimeTold pairShape hpos hsymm).host r = h := by
  fin_cases h
  · exact Or.inl rfl
  · exact Or.inr ⟨0, rfl⟩
  · exact Or.inr ⟨1, rfl⟩

/-! ## Classes of durations, links and hosts -/

/-- **The parameters of a law of durations** (`DurationLaw`): the two-phase hyper-exponential law
`hyperExp2Law weight rate₁ rate₂`; `weight = 1` gives the exponential law of rate `rate₁`. -/
structure DurationLaw where
  /-- Probability of the first phase. -/
  weight : ℝ
  /-- Rate of the first phase, per second. -/
  rate₁ : ℝ
  /-- Rate of the second phase, per second. -/
  rate₂ : ℝ
  /-- `0 ≤ weight`. -/
  weight_nonneg : 0 ≤ weight
  /-- `weight ≤ 1`. -/
  weight_le_one : weight ≤ 1
  /-- `0 < rate₁`. -/
  rate₁_pos : 0 < rate₁
  /-- `0 < rate₂`. -/
  rate₂_pos : 0 < rate₂

namespace DurationLaw

/-- The law of the durations. -/
def law (d : DurationLaw) : Measure ℝ := hyperExp2Law d.weight d.rate₁ d.rate₂

/-- The mean duration, `weight / rate₁ + (1 - weight) / rate₂`. -/
def mean (d : DurationLaw) : ℝ := d.weight / d.rate₁ + (1 - d.weight) / d.rate₂

/-- The bound on `E exp (θ X)`, `weight rate₁ / (rate₁ - θ) + (1 - weight) rate₂ / (rate₂ - θ)`. -/
def mgf (d : DurationLaw) (θ : ℝ) : ℝ :=
  d.weight * (d.rate₁ / (d.rate₁ - θ)) + (1 - d.weight) * (d.rate₂ / (d.rate₂ - θ))

/-- The exponential law of rate `r` (mean `1 / r`). -/
def exponential (r : ℝ) (hr : 0 < r) : DurationLaw := ⟨1, r, r, zero_le_one, le_rfl, hr, hr⟩

/-- The law is a probability law. -/
theorem prob (d : DurationLaw) : IsProbabilityMeasure d.law :=
  hyperExp2Law_prob d.weight_nonneg d.weight_le_one d.rate₁_pos d.rate₂_pos

/-- No duration is `≤ 0`. -/
theorem pos (d : DurationLaw) : d.law (Set.Iic 0) = 0 := hyperExp2Law_pos d.rate₁_pos d.rate₂_pos

/-- No duration is `< 0`. -/
theorem nonneg (d : DurationLaw) : d.law (Set.Iio 0) = 0 :=
  hyperExp2Law_nonneg d.rate₁_pos d.rate₂_pos

/-- The durations are integrable. -/
theorem integrable (d : DurationLaw) : Integrable (fun x : ℝ => x) d.law :=
  hyperExp2Law_integrable d.rate₁_pos d.rate₂_pos

/-- The mean of the law is `d.mean`. -/
theorem integral_eq (d : DurationLaw) : ∫ x, x ∂d.law = d.mean :=
  hyperExp2Law_mean d.weight_nonneg d.weight_le_one d.rate₁_pos d.rate₂_pos

/-- Every interval `(-∞, ε)` with `ε > 0` has positive probability. -/
theorem Iio_pos (d : DurationLaw) {ε : ℝ} (hε : 0 < ε) : 0 < d.law (Set.Iio ε) :=
  hyperExp2Law_Iio_pos d.weight_nonneg d.rate₁_pos d.rate₂_pos hε

/-- **Exponential moments** (`DurationLaw.subExp`): at every tilt `0 < θ` below both rates,
`E exp (θ X) ≤ d.mgf θ`. -/
theorem subExp (d : DurationLaw) {θ : ℝ} (hθ : 0 < θ) (h₁ : θ < d.rate₁) (h₂ : θ < d.rate₂) :
    SubExpLaw d.law θ (d.mgf θ) :=
  hyperExp2Law_subExp d.weight_nonneg d.weight_le_one d.rate₁_pos d.rate₂_pos hθ h₁ h₂

end DurationLaw

/-- **The parameters of a class of links** (`LinkClass`), the same in both directions: the least
round trip and the Beta shape of its split, the link's own jitter and its per-packet jitter,
pauses, burst outages, single-packet loss, and losses during storms. -/
structure LinkClass where
  /-- Least round-trip time, in seconds. -/
  roundTrip : ℝ
  /-- Beta shape of the split of the round trip between the directions. -/
  shape : ℝ
  /-- Redraw rate of the link's own jitter, per second. -/
  jitterRate : ℝ
  /-- Law of the link's own jitter. -/
  jitter : DurationLaw
  /-- Law of the per-packet jitter. -/
  packetJitter : DurationLaw
  /-- Onset rate of pauses, per second. -/
  pauseRate : ℝ
  /-- Law of the length of a pause. -/
  pause : DurationLaw
  /-- Onset rate of burst outages, per second. -/
  outageRate : ℝ
  /-- Law of the length of an outage. -/
  outage : DurationLaw
  /-- Probability that a single packet is lost. -/
  loss : ℝ
  /-- Onset rate of the burst losses that a storm, at the sending host or on the shared radio
  channel, lets through, per second. -/
  stormLossRate : ℝ
  /-- Law of the length of such a burst loss. -/
  stormLoss : DurationLaw
  /-- `0 < roundTrip`. -/
  roundTrip_pos : 0 < roundTrip
  /-- `0 < shape`. -/
  shape_pos : 0 < shape
  /-- `0 < jitterRate`. -/
  jitterRate_pos : 0 < jitterRate
  /-- `0 ≤ pauseRate`. -/
  pauseRate_nonneg : 0 ≤ pauseRate
  /-- The pauses keep the link busy less than all the time. -/
  pauseLoad_lt_one : pauseRate * pause.mean < 1
  /-- `0 ≤ outageRate`. -/
  outageRate_nonneg : 0 ≤ outageRate
  /-- The outages keep the link down less than all the time. -/
  outageLoad_lt_one : outageRate * outage.mean < 1
  /-- `0 ≤ loss`. -/
  loss_nonneg : 0 ≤ loss
  /-- `loss < 1`. -/
  loss_lt_one : loss < 1
  /-- `0 ≤ stormLossRate`. -/
  stormLossRate_nonneg : 0 ≤ stormLossRate
  /-- The storm-gated losses last less than all the time. -/
  stormLossLoad_lt_one : stormLossRate * stormLoss.mean < 1

/-- **The parameters of a class of hosts** (`HostClass`): the jitter shared by everything the
host sends and receives, its scheduling pauses, and the storms on its wireless medium. -/
structure HostClass where
  /-- Redraw rate of the shared outgoing jitter, per second. -/
  txJitterRate : ℝ
  /-- Law of the shared outgoing jitter. -/
  txJitter : DurationLaw
  /-- Redraw rate of the shared incoming jitter, per second. -/
  rxJitterRate : ℝ
  /-- Law of the shared incoming jitter. -/
  rxJitter : DurationLaw
  /-- Onset rate of scheduling pauses, per second. -/
  pauseRate : ℝ
  /-- Law of the length of a scheduling pause. -/
  pause : DurationLaw
  /-- Onset rate of storms on the host's wireless medium, per second. -/
  stormRate : ℝ
  /-- Law of the length of a storm. -/
  storm : DurationLaw
  /-- `0 ≤ txJitterRate`. -/
  txJitterRate_nonneg : 0 ≤ txJitterRate
  /-- `0 ≤ rxJitterRate`. -/
  rxJitterRate_nonneg : 0 ≤ rxJitterRate
  /-- `0 ≤ pauseRate`. -/
  pauseRate_nonneg : 0 ≤ pauseRate
  /-- The pauses keep the host busy less than all the time. -/
  pauseLoad_lt_one : pauseRate * pause.mean < 1
  /-- `0 ≤ stormRate`. -/
  stormRate_nonneg : 0 ≤ stormRate
  /-- The storms last less than all the time. -/
  stormLoad_lt_one : stormRate * storm.mean < 1

/-- The link from a host to itself: a 100 µs loopback without pauses, outages or losses. -/
def loopbackLink : LinkClass where
  roundTrip := 1 / 10000
  shape := 20
  jitterRate := 1
  jitter := .exponential 100000 (by norm_num)
  packetJitter := .exponential 100000 (by norm_num)
  pauseRate := 0
  pause := .exponential 1000 (by norm_num)
  outageRate := 0
  outage := .exponential 1000 (by norm_num)
  loss := 0
  stormLossRate := 0
  stormLoss := .exponential 1000 (by norm_num)
  roundTrip_pos := by norm_num
  shape_pos := by norm_num
  jitterRate_pos := by norm_num
  pauseRate_nonneg := le_rfl
  pauseLoad_lt_one := by norm_num
  outageRate_nonneg := le_rfl
  outageLoad_lt_one := by norm_num
  loss_nonneg := le_rfl
  loss_lt_one := by norm_num
  stormLossRate_nonneg := le_rfl
  stormLossLoad_lt_one := by norm_num

/-- **The layout of a deployment** (`RegimeLayout`): the class of each link and host, the
coupling of each host's storms into the links it sends on, the storms on the radio channel that
the Wi-Fi hosts share and their coupling into each link, and the bias that a host's scheduling
pauses put into each device's timestamps. A storm on the shared channel lets through the burst
losses of every link that has them (`LinkClass.stormLossRate`), whatever its coupling. -/
structure RegimeLayout where
  /-- The link between the sender and speaker host `1`. -/
  link01 : LinkClass
  /-- The link between the sender and speaker host `2`. -/
  link02 : LinkClass
  /-- The link between the two speaker hosts. -/
  link12 : LinkClass
  /-- The class of each host. -/
  host : Fin 3 → HostClass
  /-- Delay per second of storm backlog at host `i` on the link from `i` to `j`. -/
  stormCoupling : Fin 3 → Fin 3 → ℝ
  /-- Extra factor on the link's own jitter during a storm at the sending host. -/
  stormJitterFactor : Fin 3 → Fin 3 → ℝ
  /-- Onset rate of the storms on the shared radio channel, per second. -/
  channelStormRate : ℝ
  /-- Law of the length of a storm on the shared radio channel. -/
  channelStorm : DurationLaw
  /-- Delay per second of the shared channel's storm backlog on the link from `i` to `j`. -/
  channelCoupling : Fin 3 → Fin 3 → ℝ
  /-- Extra factor on the link's own jitter during a storm on the shared channel, added to that of
  a storm at the sending host. -/
  channelJitterFactor : Fin 3 → Fin 3 → ℝ
  /-- Timestamp bias of each device per second of its host's pause backlog. -/
  pauseReportBias : Option (Fin 2) → ℝ
  /-- `0 ≤ stormCoupling`. -/
  stormCoupling_nonneg : ∀ i j, 0 ≤ stormCoupling i j
  /-- `0 ≤ stormJitterFactor`. -/
  stormJitterFactor_nonneg : ∀ i j, 0 ≤ stormJitterFactor i j
  /-- `0 ≤ channelStormRate`. -/
  channelStormRate_nonneg : 0 ≤ channelStormRate
  /-- The storms on the shared channel last less than all the time. -/
  channelStormLoad_lt_one : channelStormRate * channelStorm.mean < 1
  /-- `0 ≤ channelCoupling`. -/
  channelCoupling_nonneg : ∀ i j, 0 ≤ channelCoupling i j
  /-- `0 ≤ channelJitterFactor`. -/
  channelJitterFactor_nonneg : ∀ i j, 0 ≤ channelJitterFactor i j

namespace RegimeLayout

/-- The class of the link between hosts `i` and `j`. -/
def link (r : RegimeLayout) (i j : Fin 3) : LinkClass :=
  pairSelect r.link01 r.link02 r.link12 loopbackLink i j

/-- The class of a link does not depend on its direction. -/
theorem link_symm (r : RegimeLayout) (i j : Fin 3) : r.link i j = r.link j i :=
  pairSelect_symm _ _ _ _ i j

/-- What the deployment tells a solution: `mkRegimeTold` with the split shapes of its links. -/
def told (r : RegimeLayout) : Told (Fin 3) 2 :=
  mkRegimeTold (fun i j => (r.link i j).shape) (fun i j => (r.link i j).shape_pos)
    (fun i j => by rw [r.link_symm])

end RegimeLayout

/-- **Gross timestamp outliers** (`outlierJumpLaw`): a jump of `+2 s` or `-2 s`, each with
probability `1/2`. -/
def outlierJumpLaw : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac 2 + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-2)

/-- `outlierJumpLaw` is a probability law. -/
theorem outlierJumpLaw_prob : IsProbabilityMeasure outlierJumpLaw :=
  ⟨by simp [outlierJumpLaw, ENNReal.inv_two_add_inv_two]⟩

/-- The delay with which a device's request for a playback block is handled: `Exp(20000)`,
mean 50 µs. -/
def requestJitter : DurationLaw := .exponential 20000 (by norm_num)

/-- **The member of a layout** (`mkRegimeMember`): each link's and host's parameters from its
class and those of the shared radio channel from the layout; every clock with a mean rate within
`3 · 10⁻⁵` and two bands of wander of `10⁻⁵`, over 400 s and 1000 s; device timestamps with errors
of `10⁻⁴ s` over correlation times of `1/100 s` and gross outliers (`outlierJumpLaw`) in `1/50` of
the blocks; requests handled `requestJitter` late; offsets of the clocks within `±1000 s`. -/
def mkRegimeMember (r : RegimeLayout) : Member r.told where
  roundTrip i j := (r.link i j).roundTrip
  roundTrip_pos i j := (r.link i j).roundTrip_pos
  roundTrip_symm i j := by rw [r.link_symm]
  txJitterRate h := (r.host h).txJitterRate
  txJitterRate_nonneg h := (r.host h).txJitterRate_nonneg
  txJitterLaw h := (r.host h).txJitter.law
  txJitterLaw_prob h := (r.host h).txJitter.prob
  txJitterLaw_nonneg h := (r.host h).txJitter.nonneg
  txJitterLaw_mean h := (r.host h).txJitter.integrable
  txJitterLaw_near_zero h _ hε := (r.host h).txJitter.Iio_pos hε
  rxJitterRate h := (r.host h).rxJitterRate
  rxJitterRate_nonneg h := (r.host h).rxJitterRate_nonneg
  rxJitterLaw h := (r.host h).rxJitter.law
  rxJitterLaw_prob h := (r.host h).rxJitter.prob
  rxJitterLaw_nonneg h := (r.host h).rxJitter.nonneg
  rxJitterLaw_mean h := (r.host h).rxJitter.integrable
  rxJitterLaw_near_zero h _ hε := (r.host h).rxJitter.Iio_pos hε
  pktJitterLaw i j := (r.link i j).packetJitter.law
  pktJitterLaw_prob i j := (r.link i j).packetJitter.prob
  pktJitterLaw_nonneg i j := (r.link i j).packetJitter.nonneg
  pktJitterLaw_mean i j := (r.link i j).packetJitter.integrable
  pktJitterLaw_near_zero i j _ hε := (r.link i j).packetJitter.Iio_pos hε
  jitterRate i j := (r.link i j).jitterRate
  jitterRate_pos i j := (r.link i j).jitterRate_pos
  jitterLaw i j := (r.link i j).jitter.law
  jitterLaw_prob i j := (r.link i j).jitter.prob
  jitterLaw_nonneg i j := (r.link i j).jitter.nonneg
  jitterLaw_mean i j := (r.link i j).jitter.integrable
  jitterLaw_near_zero i j _ hε := (r.link i j).jitter.Iio_pos hε
  linkPauseRate i j := (r.link i j).pauseRate
  linkPauseRate_nonneg i j := (r.link i j).pauseRate_nonneg
  linkPauseLength i j := (r.link i j).pause.law
  linkPauseLength_prob i j := (r.link i j).pause.prob
  linkPauseLength_pos i j := (r.link i j).pause.pos
  linkPauseLength_mean i j := (r.link i j).pause.integrable
  linkLoad_lt_one i j := by rw [DurationLaw.integral_eq]; exact (r.link i j).pauseLoad_lt_one
  outageRate i j := (r.link i j).outageRate
  outageRate_nonneg i j := (r.link i j).outageRate_nonneg
  outageLength i j := (r.link i j).outage.law
  outageLength_prob i j := (r.link i j).outage.prob
  outageLength_pos i j := (r.link i j).outage.pos
  outageLength_mean i j := (r.link i j).outage.integrable
  outageLoad_lt_one i j := by rw [DurationLaw.integral_eq]; exact (r.link i j).outageLoad_lt_one
  lossProbability i j := (r.link i j).loss
  lossProbability_nonneg i j := (r.link i j).loss_nonneg
  lossProbability_lt_one i j := (r.link i j).loss_lt_one
  hostPauseRate h := (r.host h).pauseRate
  hostPauseRate_nonneg h := (r.host h).pauseRate_nonneg
  hostPauseLength h := (r.host h).pause.law
  hostPauseLength_prob h := (r.host h).pause.prob
  hostPauseLength_pos h := (r.host h).pause.pos
  hostPauseLength_mean h := (r.host h).pause.integrable
  hostLoad_lt_one h := by rw [DurationLaw.integral_eq]; exact (r.host h).pauseLoad_lt_one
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
    norm_num [Finset.sum_range_succ, RegimeLayout.told, mkRegimeTold]
  deviceClock_within_tolerance _ := by
    norm_num [Finset.sum_range_succ, RegimeLayout.told, mkRegimeTold]
  hostDrift_le _ := by norm_num [Finset.sum_range_succ, RegimeLayout.told, mkRegimeTold]
  deviceDrift_le _ := by norm_num [Finset.sum_range_succ, RegimeLayout.told, mkRegimeTold]
  reportSize _ := 1 / 10000
  reportSize_nonneg _ := by norm_num
  reportTime _ := 1 / 100
  reportTime_pos _ := by norm_num
  reportTime_le _ := by norm_num [RegimeLayout.told, mkRegimeTold]
  reportOutlierRate _ := 1 / 50
  reportOutlierRate_nonneg _ := by norm_num
  reportOutlierRate_le _ := by norm_num [RegimeLayout.told, mkRegimeTold]
  reportOutlierLaw _ := outlierJumpLaw
  reportOutlierLaw_prob _ := outlierJumpLaw_prob
  offsetRange := 1000
  offsetRange_pos := by norm_num
  captureStart := 0
  speakerStart _ := 0
  stormRate h := (r.host h).stormRate
  stormRate_nonneg h := (r.host h).stormRate_nonneg
  stormLaw h := (r.host h).storm.law
  stormLaw_prob h := (r.host h).storm.prob
  stormLaw_pos h := (r.host h).storm.pos
  stormLaw_mean h := (r.host h).storm.integrable
  stormLoad_lt_one h := by rw [DurationLaw.integral_eq]; exact (r.host h).stormLoad_lt_one
  stormCoupling := r.stormCoupling
  stormCoupling_nonneg := r.stormCoupling_nonneg
  stormJitterFactor := r.stormJitterFactor
  stormJitterFactor_nonneg := r.stormJitterFactor_nonneg
  channelStormRate := r.channelStormRate
  channelStormRate_nonneg := r.channelStormRate_nonneg
  channelStormLaw := r.channelStorm.law
  channelStormLaw_prob := r.channelStorm.prob
  channelStormLaw_pos := r.channelStorm.pos
  channelStormLaw_mean := r.channelStorm.integrable
  channelStormLoad_lt_one := by
    rw [DurationLaw.integral_eq]; exact r.channelStormLoad_lt_one
  channelCoupling := r.channelCoupling
  channelCoupling_nonneg := r.channelCoupling_nonneg
  channelJitterFactor := r.channelJitterFactor
  channelJitterFactor_nonneg := r.channelJitterFactor_nonneg
  stormLossRate i j := (r.link i j).stormLossRate
  stormLossRate_nonneg i j := (r.link i j).stormLossRate_nonneg
  stormLossLaw i j := (r.link i j).stormLoss.law
  stormLossLaw_prob i j := (r.link i j).stormLoss.prob
  stormLossLaw_pos i j := (r.link i j).stormLoss.pos
  stormLossLaw_mean i j := (r.link i j).stormLoss.integrable
  stormLossLoad_lt_one i j := by
    rw [DurationLaw.integral_eq]; exact (r.link i j).stormLossLoad_lt_one
  pauseReportBias := r.pauseReportBias

/-- A random world of every layout exists. -/
theorem RegimeLayout.exists_holds (r : RegimeLayout) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (world : Ω → World (Fin 3) 2),
      Holds r.told (mkRegimeMember r) P world :=
  StreamingWorld.exists_holds _ _ (mkRegimeTold_covers _ _ _)


namespace DurationLaw

/-- Half the smaller rate, a tilt at which the exponential moment is finite. -/
def tilt (d : DurationLaw) : ℝ := min d.rate₁ d.rate₂ / 2

/-- `0 < d.tilt`. -/
theorem tilt_pos (d : DurationLaw) : 0 < d.tilt := half_pos (lt_min d.rate₁_pos d.rate₂_pos)

/-- `E exp (d.tilt X) ≤ d.mgf d.tilt`. -/
theorem subExp_tilt (d : DurationLaw) : SubExpLaw d.law d.tilt (d.mgf d.tilt) := by
  have h := lt_min d.rate₁_pos d.rate₂_pos
  refine d.subExp d.tilt_pos ?_ ?_
  · exact lt_of_lt_of_le (half_lt_self h) (min_le_left _ _)
  · exact lt_of_lt_of_le (half_lt_self h) (min_le_right _ _)

end DurationLaw

/-! ## Links and hosts of the deployments -/

/-- **Storms of mean 100 ms** (`shortStorm`): exponential lengths of rate 10 per second. -/
def shortStorm : DurationLaw := .exponential 10 (by norm_num)

/-- **Clustered storm lengths** (`clusteredStorm`): `9/10` of the storms are short (mean 20 ms) and
`1/10` long (mean 500 ms); the mean is 68 ms and the standard deviation about 0.21 s, three times
the mean, where an exponential law's equals its mean. -/
def clusteredStorm : DurationLaw :=
  ⟨9 / 10, 50, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **Clustered outage lengths** (`clusteredOutage`): `4/5` of the outages are short (mean 50 ms)
and `1/5` long (mean 500 ms); the mean is 140 ms and the standard deviation about 0.29 s, twice
the mean. An outage lasts longer than 500 ms with probability about 0.074, against 0.036 for the
outages of `wifiLink`, whose mean is 150 ms. -/
def clusteredOutage : DurationLaw :=
  ⟨4 / 5, 20, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **Clustered lengths of the storms on a shared channel** (`clusteredChannelStorm`): `4/5` of
the storms are short (mean 100 ms) and `1/5` long (mean 1 s); the mean is 280 ms and the standard
deviation about 0.58 s, twice the mean. On a link with a burst loss every 250 ms during storms
(`clusteredWifiLink`), four start on average in a long storm and 0.4 in a short one. -/
def clusteredChannelStorm : DurationLaw :=
  ⟨4 / 5, 10, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **A wired link** (`wiredLink`): a least round trip of 1 ms split nearly evenly (Beta shape
`20`); its own jitter of mean 200 µs redrawn 10 times a second, and per-packet jitter of mean
200 µs; a pause every 10 s of mean 20 ms; a burst outage every 1000 s of mean 20 ms; one packet
in a million lost; no losses during storms. -/
def wiredLink : LinkClass :=
  { roundTrip := 1 / 1000, shape := 20, jitterRate := 10,
    jitter := .exponential 5000 (by norm_num), packetJitter := .exponential 5000 (by norm_num),
    pauseRate := 1 / 10, pause := .exponential 50 (by norm_num),
    outageRate := 1 / 1000, outage := .exponential 50 (by norm_num), loss := 1 / 1000000,
    stormLossRate := 0, stormLoss := .exponential 50 (by norm_num),
    roundTrip_pos := by norm_num, shape_pos := by norm_num, jitterRate_pos := by norm_num,
    pauseRate_nonneg := by norm_num, outageRate_nonneg := by norm_num,
    pauseLoad_lt_one := by norm_num [DurationLaw.mean, DurationLaw.exponential],
    outageLoad_lt_one := by norm_num [DurationLaw.mean, DurationLaw.exponential],
    loss_nonneg := by norm_num, loss_lt_one := by norm_num,
    stormLossRate_nonneg := le_rfl, stormLossLoad_lt_one := by norm_num }

/-- **A Wi-Fi link** (`wifiLink`): a least round trip of 8 ms split unevenly (Beta shape `3`); its
own jitter of mean 2 ms redrawn 20 times a second, and per-packet jitter of mean 2 ms; a pause
every 5 s of mean 50 ms; a burst outage every 20 s of mean 150 ms; one packet in a hundred lost;
during a storm, at the sending host or on the shared radio channel, a burst loss every 2 s of mean
40 ms. -/
def wifiLink : LinkClass :=
  { roundTrip := 1 / 125, shape := 3, jitterRate := 20,
    jitter := .exponential 500 (by norm_num), packetJitter := .exponential 500 (by norm_num),
    pauseRate := 1 / 5, pause := .exponential 20 (by norm_num),
    outageRate := 1 / 20, outage := .exponential (20 / 3) (by norm_num), loss := 1 / 100,
    stormLossRate := 1 / 2, stormLoss := .exponential 25 (by norm_num),
    roundTrip_pos := by norm_num, shape_pos := by norm_num, jitterRate_pos := by norm_num,
    pauseRate_nonneg := by norm_num, outageRate_nonneg := by norm_num,
    pauseLoad_lt_one := by norm_num [DurationLaw.mean, DurationLaw.exponential],
    outageLoad_lt_one := by norm_num [DurationLaw.mean, DurationLaw.exponential],
    loss_nonneg := by norm_num, loss_lt_one := by norm_num, stormLossRate_nonneg := by norm_num,
    stormLossLoad_lt_one := by norm_num [DurationLaw.mean, DurationLaw.exponential] }

/-- **A Wi-Fi link between two Wi-Fi hosts** (`wifiPeerLink`): as `wifiLink`, with a least round
trip of 12 ms. -/
def wifiPeerLink : LinkClass :=
  { wifiLink with roundTrip := 3 / 250, roundTrip_pos := by norm_num }

/-- **A long wired route** (`asymLink`): as `wiredLink`, with a least round trip of 9 ms split
unevenly (Beta shape `3`) and jitter of mean 1 ms, both its own and per packet. -/
def asymLink : LinkClass :=
  { wiredLink with
    roundTrip := 9 / 1000, shape := 3,
    jitter := .exponential 1000 (by norm_num), packetJitter := .exponential 1000 (by norm_num),
    roundTrip_pos := by norm_num, shape_pos := by norm_num }

/-- **A Wi-Fi link with clustered losses** (`clusteredWifiLink`): as `wifiLink`, with outages of
lengths `clusteredOutage` (mean 140 ms against 150 ms, as often, with more long ones), and, during
a storm at the sending host or on the shared radio channel, a burst loss every 250 ms of mean
25 ms. -/
def clusteredWifiLink : LinkClass :=
  { wifiLink with
    outage := clusteredOutage, stormLossRate := 4,
    stormLoss := .exponential 40 (by norm_num), stormLossRate_nonneg := by norm_num,
    outageLoad_lt_one := by norm_num [wifiLink, clusteredOutage, DurationLaw.mean],
    stormLossLoad_lt_one := by norm_num [DurationLaw.mean, DurationLaw.exponential] }

/-- **A Wi-Fi link with clustered losses between two Wi-Fi hosts** (`clusteredWifiPeerLink`): as
`clusteredWifiLink`, with a least round trip of 12 ms. -/
def clusteredWifiPeerLink : LinkClass :=
  { clusteredWifiLink with roundTrip := 3 / 250, roundTrip_pos := by norm_num }

/-- **A wired host at real-time priority** (`rtWiredHost`): jitter of mean 200 µs shared by what it
sends and, separately, by what it receives, each redrawn 5 times a second; a scheduling pause
every 300 s of mean 2.5 ms; no storms. -/
def rtWiredHost : HostClass :=
  { txJitterRate := 5, txJitter := .exponential 5000 (by norm_num), rxJitterRate := 5,
    rxJitter := .exponential 5000 (by norm_num), pauseRate := 1 / 300,
    pause := .exponential 400 (by norm_num), stormRate := 0, storm := shortStorm,
    txJitterRate_nonneg := by norm_num, rxJitterRate_nonneg := by norm_num,
    pauseRate_nonneg := by norm_num,
    pauseLoad_lt_one := by norm_num [DurationLaw.mean, DurationLaw.exponential],
    stormRate_nonneg := le_rfl, stormLoad_lt_one := by norm_num }

/-- **A Wi-Fi host at real-time priority** (`rtWifiHost`): jitter of mean 1 ms shared by what it
sends and, separately, by what it receives, each redrawn 20 times a second; a scheduling pause
every 300 s of mean 2.5 ms; storms on its medium starting `stormRate` times a second, of lengths
`storm`. -/
def rtWifiHost (stormRate : ℝ) (storm : DurationLaw) (h₀ : 0 ≤ stormRate)
    (h₁ : stormRate * storm.mean < 1) : HostClass :=
  { txJitterRate := 20, txJitter := .exponential 1000 (by norm_num), rxJitterRate := 20,
    rxJitter := .exponential 1000 (by norm_num), pauseRate := 1 / 300,
    pause := .exponential 400 (by norm_num), stormRate := stormRate, storm := storm,
    txJitterRate_nonneg := by norm_num, rxJitterRate_nonneg := by norm_num,
    pauseRate_nonneg := by norm_num,
    pauseLoad_lt_one := by norm_num [DurationLaw.mean, DurationLaw.exponential],
    stormRate_nonneg := h₀, stormLoad_lt_one := h₁ }

/-- **A laptop or desktop on Wi-Fi** (`laptopWifiHost`): as `rtWifiHost`, without real-time
priority: a scheduling pause every 10 s of mean 20 ms. -/
def laptopWifiHost (stormRate : ℝ) (storm : DurationLaw) (h₀ : 0 ≤ stormRate)
    (h₁ : stormRate * storm.mean < 1) : HostClass :=
  { rtWifiHost stormRate storm h₀ h₁ with
    pauseRate := 1 / 10, pause := .exponential 50 (by norm_num),
    pauseRate_nonneg := by norm_num,
    pauseLoad_lt_one := by norm_num [DurationLaw.mean, DurationLaw.exponential] }

/-- `c` on the links between two different hosts and `0` from a host to itself. -/
def offDiagonal (c : ℝ) (i j : Fin 3) : ℝ := if i = j then 0 else c

/-- `c` on the links from host `k` to the other hosts and `0` on all others. -/
def fromHost (k : Fin 3) (c : ℝ) (i j : Fin 3) : ℝ := if i = k ∧ j ≠ k then c else 0

/-- `c` on the links between host `k` and another host, in both directions, and `0` on all
others. -/
def incidentTo (k : Fin 3) (c : ℝ) (i j : Fin 3) : ℝ := if i ≠ j ∧ (i = k ∨ j = k) then c else 0

/-- `offDiagonal c` is nonnegative when `c` is. -/
theorem offDiagonal_nonneg {c : ℝ} (hc : 0 ≤ c) (i j : Fin 3) : 0 ≤ offDiagonal c i j := by
  unfold offDiagonal
  split_ifs
  exacts [le_rfl, hc]

/-- `fromHost k c` is nonnegative when `c` is. -/
theorem fromHost_nonneg {k : Fin 3} {c : ℝ} (hc : 0 ≤ c) (i j : Fin 3) :
    0 ≤ fromHost k c i j := by
  unfold fromHost
  split_ifs
  exacts [hc, le_rfl]

/-- `incidentTo k c` is nonnegative when `c` is. -/
theorem incidentTo_nonneg {k : Fin 3} {c : ℝ} (hc : 0 ≤ c) (i j : Fin 3) :
    0 ≤ incidentTo k c i j := by
  unfold incidentTo
  split_ifs
  exacts [hc, le_rfl]

/-! ## The six deployments -/

/-- **A wired LAN** (`wiredLan`): every host wired and at real-time priority, and no storms. Each
second of a host's remaining pause moves its device's timestamps by 1 ms. -/
def wiredLan : RegimeLayout :=
  { link01 := wiredLink, link02 := wiredLink, link12 := wiredLink, host := fun _ => rtWiredHost,
    stormCoupling := fun _ _ => 0, stormJitterFactor := fun _ _ => 0,
    channelStormRate := 0, channelStorm := shortStorm,
    channelCoupling := fun _ _ => 0, channelJitterFactor := fun _ _ => 0,
    pauseReportBias := fun _ => 1 / 1000, stormCoupling_nonneg := fun _ _ => le_rfl,
    stormJitterFactor_nonneg := fun _ _ => le_rfl, channelStormRate_nonneg := le_rfl,
    channelStormLoad_lt_one := by norm_num, channelCoupling_nonneg := fun _ _ => le_rfl,
    channelJitterFactor_nonneg := fun _ _ => le_rfl }

/-- **All hosts on Wi-Fi** (`wifi`): a laptop sender and two speaker hosts at real-time priority,
each with storms of mean 100 ms every 10 s, and storms of the same law and rate on the one radio
channel that all three share. A storm at a host delays what it sends by the storm's remaining time
and doubles its links' own jitter; a storm on the shared channel does so to every link between two
hosts. Each second of a host's remaining pause moves its device's timestamps by 10 ms. -/
def wifi : RegimeLayout :=
  { link01 := wifiLink, link02 := wifiLink, link12 := wifiPeerLink,
    host := ![laptopWifiHost (1 / 10) shortStorm (by norm_num)
        (by norm_num [shortStorm, DurationLaw.mean, DurationLaw.exponential]),
      rtWifiHost (1 / 10) shortStorm (by norm_num)
        (by norm_num [shortStorm, DurationLaw.mean, DurationLaw.exponential]),
      rtWifiHost (1 / 10) shortStorm (by norm_num)
        (by norm_num [shortStorm, DurationLaw.mean, DurationLaw.exponential])],
    stormCoupling := offDiagonal 1, stormJitterFactor := offDiagonal 1,
    channelStormRate := 1 / 10, channelStorm := shortStorm,
    channelCoupling := offDiagonal 1, channelJitterFactor := offDiagonal 1,
    pauseReportBias := fun _ => 1 / 100, stormCoupling_nonneg := offDiagonal_nonneg zero_le_one,
    stormJitterFactor_nonneg := offDiagonal_nonneg zero_le_one,
    channelStormRate_nonneg := by norm_num,
    channelStormLoad_lt_one := by norm_num [shortStorm, DurationLaw.mean, DurationLaw.exponential],
    channelCoupling_nonneg := offDiagonal_nonneg zero_le_one,
    channelJitterFactor_nonneg := offDiagonal_nonneg zero_le_one }

/-- **A Wi-Fi sender feeding wired speakers** (`hybridWiredWifi`): a laptop sender on Wi-Fi with
storms of mean 100 ms every 10 s; two wired speaker hosts at real-time priority, on one switch.
Storms of the same law and rate on the radio channel delay both directions of the laptop's links
by their remaining time, double their own jitter and let through their burst losses; the wired link
between the speakers is not on it. Each second of a host's remaining pause moves the laptop's
timestamps by 10 ms and the speakers' by 1 ms. -/
def hybridWiredWifi : RegimeLayout :=
  { link01 := wifiLink, link02 := wifiLink, link12 := wiredLink,
    host := ![laptopWifiHost (1 / 10) shortStorm (by norm_num)
        (by norm_num [shortStorm, DurationLaw.mean, DurationLaw.exponential]),
      rtWiredHost, rtWiredHost],
    stormCoupling := fromHost 0 1, stormJitterFactor := fromHost 0 1,
    channelStormRate := 1 / 10, channelStorm := shortStorm,
    channelCoupling := incidentTo 0 1, channelJitterFactor := incidentTo 0 1,
    pauseReportBias := fun x => if x = none then 1 / 100 else 1 / 1000,
    stormCoupling_nonneg := fromHost_nonneg zero_le_one,
    stormJitterFactor_nonneg := fromHost_nonneg zero_le_one,
    channelStormRate_nonneg := by norm_num,
    channelStormLoad_lt_one := by norm_num [shortStorm, DurationLaw.mean, DurationLaw.exponential],
    channelCoupling_nonneg := incidentTo_nonneg zero_le_one,
    channelJitterFactor_nonneg := incidentTo_nonneg zero_le_one }

/-- **A wired sender with one wired and one Wi-Fi speaker** (`mixedSpeakerWifi`): the sender and
speaker host `1` wired and at real-time priority; speaker host `2` on Wi-Fi at real-time
priority, with storms of mean 100 ms every 10 s, which delay and lose what host `2` sends (its
reports). Storms of the same law and rate on the radio channel delay both directions of host `2`'s
links by their remaining time, double their own jitter and let through their burst losses: they
hold up and lose the stream that speaker `2` receives as well as its reports. The wired link between
the sender and speaker host `1` is not on the channel. Each second of a host's remaining pause moves
the Wi-Fi speaker's timestamps by 10 ms and the other devices' by 1 ms. -/
def mixedSpeakerWifi : RegimeLayout :=
  { link01 := wiredLink, link02 := wifiLink, link12 := wifiPeerLink,
    host := ![rtWiredHost, rtWiredHost,
      rtWifiHost (1 / 10) shortStorm (by norm_num)
        (by norm_num [shortStorm, DurationLaw.mean, DurationLaw.exponential])],
    stormCoupling := fromHost 2 1, stormJitterFactor := fromHost 2 1,
    channelStormRate := 1 / 10, channelStorm := shortStorm,
    channelCoupling := incidentTo 2 1, channelJitterFactor := incidentTo 2 1,
    pauseReportBias := fun x => if x = some 1 then 1 / 100 else 1 / 1000,
    stormCoupling_nonneg := fromHost_nonneg zero_le_one,
    stormJitterFactor_nonneg := fromHost_nonneg zero_le_one,
    channelStormRate_nonneg := by norm_num,
    channelStormLoad_lt_one := by norm_num [shortStorm, DurationLaw.mean, DurationLaw.exponential],
    channelCoupling_nonneg := incidentTo_nonneg zero_le_one,
    channelJitterFactor_nonneg := incidentTo_nonneg zero_le_one }

/-- **An asymmetric wired LAN** (`asymmetricLan`): wired hosts at real-time priority whose
traffic with the sender takes a longer route (`asymLink`); no storms. Each second of a host's
remaining pause moves its device's timestamps by 1 ms. -/
def asymmetricLan : RegimeLayout :=
  { link01 := asymLink, link02 := asymLink, link12 := wiredLink, host := fun _ => rtWiredHost,
    stormCoupling := fun _ _ => 0, stormJitterFactor := fun _ _ => 0,
    channelStormRate := 0, channelStorm := shortStorm,
    channelCoupling := fun _ _ => 0, channelJitterFactor := fun _ _ => 0,
    pauseReportBias := fun _ => 1 / 1000, stormCoupling_nonneg := fun _ _ => le_rfl,
    stormJitterFactor_nonneg := fun _ _ => le_rfl, channelStormRate_nonneg := le_rfl,
    channelStormLoad_lt_one := by norm_num, channelCoupling_nonneg := fun _ _ => le_rfl,
    channelJitterFactor_nonneg := fun _ _ => le_rfl }

/-- **Wi-Fi with clustered storms and outages** (`clusteredWifi`): as `wifi`, but a host's storms
are of lengths `clusteredStorm` and start every 2 s at the laptop and every 10 s at the speaker
hosts, storms on the shared channel are of lengths `clusteredChannelStorm` and start every 10 s,
outages are of lengths `clusteredOutage`, and a storm triples its links' own jitter and lets
through a burst loss every 250 ms of mean 25 ms. A storm on the shared channel delays every message
by a fifth of its remaining time, 200 ms at the start of a storm of 1 s. Delays, losses and jitter
thus come in clusters at random times, with long episodes far likelier than under exponential laws
of the same mean. Each second of a host's remaining pause moves its device's timestamps by
-20 ms. -/
def clusteredWifi : RegimeLayout :=
  { link01 := clusteredWifiLink, link02 := clusteredWifiLink, link12 := clusteredWifiPeerLink,
    host := ![laptopWifiHost (1 / 2) clusteredStorm (by norm_num)
        (by norm_num [clusteredStorm, DurationLaw.mean]),
      rtWifiHost (1 / 10) clusteredStorm (by norm_num)
        (by norm_num [clusteredStorm, DurationLaw.mean]),
      rtWifiHost (1 / 10) clusteredStorm (by norm_num)
        (by norm_num [clusteredStorm, DurationLaw.mean])],
    stormCoupling := offDiagonal 1, stormJitterFactor := offDiagonal 2,
    channelStormRate := 1 / 10, channelStorm := clusteredChannelStorm,
    channelCoupling := offDiagonal (1 / 5), channelJitterFactor := offDiagonal 2,
    pauseReportBias := fun _ => -(1 / 50), stormCoupling_nonneg := offDiagonal_nonneg zero_le_one,
    stormJitterFactor_nonneg := offDiagonal_nonneg zero_le_two,
    channelStormRate_nonneg := by norm_num,
    channelStormLoad_lt_one := by norm_num [clusteredChannelStorm, DurationLaw.mean],
    channelCoupling_nonneg := offDiagonal_nonneg (by norm_num),
    channelJitterFactor_nonneg := offDiagonal_nonneg zero_le_two }

/-! ## A random world of each deployment exists -/

/-- A random world of `wiredLan` exists. -/
theorem wiredLan_exists_holds :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (world : Ω → World (Fin 3) 2),
      Holds wiredLan.told (mkRegimeMember wiredLan) P world :=
  wiredLan.exists_holds

/-- A random world of `wifi` exists. -/
theorem wifi_exists_holds :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (world : Ω → World (Fin 3) 2),
      Holds wifi.told (mkRegimeMember wifi) P world :=
  wifi.exists_holds

/-- A random world of `hybridWiredWifi` exists. -/
theorem hybridWiredWifi_exists_holds :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (world : Ω → World (Fin 3) 2),
      Holds hybridWiredWifi.told (mkRegimeMember hybridWiredWifi) P world :=
  hybridWiredWifi.exists_holds

/-- A random world of `mixedSpeakerWifi` exists. -/
theorem mixedSpeakerWifi_exists_holds :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (world : Ω → World (Fin 3) 2),
      Holds mixedSpeakerWifi.told (mkRegimeMember mixedSpeakerWifi) P world :=
  mixedSpeakerWifi.exists_holds

/-- A random world of `asymmetricLan` exists. -/
theorem asymmetricLan_exists_holds :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (world : Ω → World (Fin 3) 2),
      Holds asymmetricLan.told (mkRegimeMember asymmetricLan) P world :=
  asymmetricLan.exists_holds

/-- A random world of `clusteredWifi` exists. -/
theorem clusteredWifi_exists_holds :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (world : Ω → World (Fin 3) 2),
      Holds clusteredWifi.told (mkRegimeMember clusteredWifi) P world :=
  clusteredWifi.exists_holds

/-! ## The pause work that holds up a stream -/

/-- **The rates of the pause work that holds up the stream to host `h`** (`cellRates`): the onset
rates, per second, of the scheduling pauses of the sender (host `0`) and of host `h`, of the
pauses and of the burst outages of the link from the sender to `h`, and of the storms at the
sender. Storms on the shared radio channel hold up the stream too where `channelCoupling 0 h` is
positive; they are not among these five processes, but the sixth of `cellRates6`. -/
def cellRates (r : RegimeLayout) (h : Fin 3) : Fin 5 → ℝ :=
  ![(r.host 0).pauseRate, (r.host h).pauseRate, (r.link 0 h).pauseRate, (r.link 0 h).outageRate,
    (r.host 0).stormRate]

/-- The laws of the lengths of the five kinds of pause work of `cellRates`, in the same order. -/
def cellDurations (r : RegimeLayout) (h : Fin 3) : Fin 5 → DurationLaw :=
  ![(r.host 0).pause, (r.host h).pause, (r.link 0 h).pause, (r.link 0 h).outage,
    (r.host 0).storm]

/-- `cellRates` are the rates of the member's pause, outage and storm processes. -/
theorem cellRates_eq (r : RegimeLayout) (h : Fin 3) :
    cellRates r h = ![(mkRegimeMember r).hostPauseRate 0, (mkRegimeMember r).hostPauseRate h,
      (mkRegimeMember r).linkPauseRate 0 h, (mkRegimeMember r).outageRate 0 h,
      (mkRegimeMember r).stormRate 0] := by
  funext j
  fin_cases j <;> rfl

/-- The laws of `cellDurations` are the member's laws of the lengths of those processes. -/
theorem cellDurations_law (r : RegimeLayout) (h : Fin 3) :
    (fun j => (cellDurations r h j).law) = ![(mkRegimeMember r).hostPauseLength 0,
      (mkRegimeMember r).hostPauseLength h, (mkRegimeMember r).linkPauseLength 0 h,
      (mkRegimeMember r).outageLength 0 h, (mkRegimeMember r).stormLaw 0] := by
  funext j
  fin_cases j <;> rfl

/-- The laws of `cellDurations` have exponential moments at half their smaller rate. -/
theorem cellDurations_subExp (r : RegimeLayout) (h : Fin 3) (j : Fin 5) :
    SubExpLaw (cellDurations r h j).law (cellDurations r h j).tilt
      ((cellDurations r h j).mgf (cellDurations r h j).tilt) :=
  (cellDurations r h j).subExp_tilt

/-- **The cells of the stream to host `h` are stable** (`CellsStable`): let `L` be the work that
the five processes of `cellRates` bring per second, the sum over them of rate times mean length,
and `q₀ = ∏ j, exp (-rate j / 20)` the probability that none of them starts in a cell of
`1/20 s`. Then `L + 2 (1 - q₀) < 1`. With cells of width `W = 1/20 s`, this is the hypothesis of
`exists_pauseProcess_fullCells` with `strict = true`. -/
def CellsStable (r : RegimeLayout) (h : Fin 3) : Prop :=
  ∑ j, cellRates r h j * (∫ x, x ∂(cellDurations r h j).law)
    + 2 * (1 - ∏ j, Real.exp (-(cellRates r h j * (1 / 20)))) < 1

/-- `1 - ∏ j, exp (-rate j W) ≤ (∑ j, rate j) W`, from `1 - exp (-x) ≤ x`. -/
theorem one_sub_prod_exp_le {m : ℕ} (rate : Fin m → ℝ) (W : ℝ) :
    1 - ∏ j, Real.exp (-(rate j * W)) ≤ (∑ j, rate j) * W := by
  rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_mul]
  linarith [Real.add_one_le_exp (-((∑ j, rate j) * W))]

/-- **A rational check of stability** (`cellsStable_of_lt`): `CellsStable r h` holds when the work
`L` of the five processes per second, plus twice a twentieth of their total rate, is below `1`,
since `1 - exp (-x) ≤ x` bounds `1 - q₀` by a twentieth of the total rate. -/
theorem cellsStable_of_lt (r : RegimeLayout) (h : Fin 3)
    (hlt : ∑ j, cellRates r h j * (cellDurations r h j).mean
      + 2 * ((∑ j, cellRates r h j) * (1 / 20)) < 1) : CellsStable r h := by
  unfold CellsStable
  simp only [DurationLaw.integral_eq]
  linarith [one_sub_prod_exp_le (cellRates r h) (1 / 20)]

/-- Stability at the two speaker hosts is stability at the hosts of the speakers. -/
theorem cellsStable_hosts {r : RegimeLayout} (h₁ : CellsStable r 1) (h₂ : CellsStable r 2)
    (s : Fin 2) : CellsStable r (r.told.host s) := by
  fin_cases s
  exacts [h₁, h₂]

/-! ## Stability of the cells of each deployment -/

/-- The cells of the streams to both speaker hosts of `wiredLan` are stable: the work
`L ≈ 0.0020` per second and the rational bound `L + ∑ rates / 10 ≈ 0.013`. -/
theorem wiredLan_cells_stable (s : Fin 2) : CellsStable wiredLan (wiredLan.told.host s) := by
  refine cellsStable_hosts ?_ ?_ s <;> apply cellsStable_of_lt <;>
    norm_num [cellRates, cellDurations, wiredLan, wiredLink, rtWiredHost, RegimeLayout.link,
      pairSelect, Fin.sum_univ_five, DurationLaw.mean, DurationLaw.exponential]

/-- The cells of the streams to both speaker hosts of `wifi` are stable: `L ≈ 0.030` per second
and the rational bound `≈ 0.075`. -/
theorem wifi_cells_stable (s : Fin 2) : CellsStable wifi (wifi.told.host s) := by
  refine cellsStable_hosts ?_ ?_ s <;> apply cellsStable_of_lt <;>
    norm_num [cellRates, cellDurations, wifi, wifiLink, laptopWifiHost, rtWifiHost, shortStorm,
      RegimeLayout.link, pairSelect, Fin.sum_univ_five, DurationLaw.mean, DurationLaw.exponential]

/-- The cells of the streams to both speaker hosts of `hybridWiredWifi` are stable: `L ≈ 0.030`
per second and the rational bound `≈ 0.075`. -/
theorem hybridWiredWifi_cells_stable (s : Fin 2) :
    CellsStable hybridWiredWifi (hybridWiredWifi.told.host s) := by
  refine cellsStable_hosts ?_ ?_ s <;> apply cellsStable_of_lt <;>
    norm_num [cellRates, cellDurations, hybridWiredWifi, wifiLink, laptopWifiHost, rtWifiHost,
      rtWiredHost, shortStorm, RegimeLayout.link, pairSelect, Fin.sum_univ_five,
      DurationLaw.mean, DurationLaw.exponential]

/-- The cells of the streams to both speaker hosts of `mixedSpeakerWifi` are stable: `L ≈ 0.0020`
per second to the wired speaker, `≈ 0.018` to the Wi-Fi speaker, and the rational bound `≈ 0.043`
for the latter. -/
theorem mixedSpeakerWifi_cells_stable (s : Fin 2) :
    CellsStable mixedSpeakerWifi (mixedSpeakerWifi.told.host s) := by
  refine cellsStable_hosts ?_ ?_ s <;> apply cellsStable_of_lt <;>
    norm_num [cellRates, cellDurations, mixedSpeakerWifi, wiredLink, wifiLink, rtWiredHost,
      rtWifiHost, RegimeLayout.link, pairSelect, Fin.sum_univ_five, DurationLaw.mean,
      DurationLaw.exponential]

/-- The cells of the streams to both speaker hosts of `asymmetricLan` are stable: `L ≈ 0.0020` per
second and the rational bound `≈ 0.013`. -/
theorem asymmetricLan_cells_stable (s : Fin 2) :
    CellsStable asymmetricLan (asymmetricLan.told.host s) := by
  refine cellsStable_hosts ?_ ?_ s <;> apply cellsStable_of_lt <;>
    norm_num [cellRates, cellDurations, asymmetricLan, asymLink, wiredLink, rtWiredHost,
      RegimeLayout.link, pairSelect, Fin.sum_univ_five, DurationLaw.mean, DurationLaw.exponential]

/-- The cells of the streams to both speaker hosts of `clusteredWifi` are stable: `L ≈ 0.053` per
second and the rational bound `≈ 0.14`. -/
theorem clusteredWifi_cells_stable (s : Fin 2) :
    CellsStable clusteredWifi (clusteredWifi.told.host s) := by
  refine cellsStable_hosts ?_ ?_ s <;> apply cellsStable_of_lt <;>
    norm_num [cellRates, cellDurations, clusteredWifi, clusteredWifiLink, wifiLink, laptopWifiHost,
      rtWifiHost, clusteredStorm, clusteredOutage, RegimeLayout.link, pairSelect,
      Fin.sum_univ_five, DurationLaw.mean, DurationLaw.exponential]

/-! ## The six processes that hold up a stream, with the storms on the shared channel -/

/-- **The rates of all six kinds of pause work that hold up the stream to host `h`**
(`cellRates6`): those of `cellRates`, and as the sixth the onset rate of the storms on the shared
radio channel. Their work counts in full, an upper bound of the delay they cause, which is
`channelCoupling 0 h` times it and at most it in the six deployments. -/
def cellRates6 (r : RegimeLayout) (h : Fin 3) : Fin 6 → ℝ :=
  ![(r.host 0).pauseRate, (r.host h).pauseRate, (r.link 0 h).pauseRate, (r.link 0 h).outageRate,
    (r.host 0).stormRate, r.channelStormRate]

/-- The laws of the lengths of the six kinds of pause work of `cellRates6`, in the same order. -/
def cellDurations6 (r : RegimeLayout) (h : Fin 3) : Fin 6 → DurationLaw :=
  ![(r.host 0).pause, (r.host h).pause, (r.link 0 h).pause, (r.link 0 h).outage,
    (r.host 0).storm, r.channelStorm]

/-- The first five of `cellRates6` are `cellRates`. -/
theorem cellRates6_castSucc (r : RegimeLayout) (h : Fin 3) (j : Fin 5) :
    cellRates6 r h j.castSucc = cellRates r h j := by
  fin_cases j <;> rfl

/-- The first five of `cellDurations6` are `cellDurations`. -/
theorem cellDurations6_castSucc (r : RegimeLayout) (h : Fin 3) (j : Fin 5) :
    cellDurations6 r h j.castSucc = cellDurations r h j := by
  fin_cases j <;> rfl

/-- `cellRates6` are the rates of the member's pause, outage and storm processes. -/
theorem cellRates6_eq (r : RegimeLayout) (h : Fin 3) :
    cellRates6 r h = ![(mkRegimeMember r).hostPauseRate 0, (mkRegimeMember r).hostPauseRate h,
      (mkRegimeMember r).linkPauseRate 0 h, (mkRegimeMember r).outageRate 0 h,
      (mkRegimeMember r).stormRate 0, (mkRegimeMember r).channelStormRate] := by
  funext j
  fin_cases j <;> rfl

/-- The laws of `cellDurations6` are the member's laws of the lengths of those processes. -/
theorem cellDurations6_law (r : RegimeLayout) (h : Fin 3) :
    (fun j => (cellDurations6 r h j).law) = ![(mkRegimeMember r).hostPauseLength 0,
      (mkRegimeMember r).hostPauseLength h, (mkRegimeMember r).linkPauseLength 0 h,
      (mkRegimeMember r).outageLength 0 h, (mkRegimeMember r).stormLaw 0,
      (mkRegimeMember r).channelStormLaw] := by
  funext j
  fin_cases j <;> rfl

/-- The laws of `cellDurations6` have exponential moments at half their smaller rate. -/
theorem cellRates6_subExp (r : RegimeLayout) (h : Fin 3) (j : Fin 6) :
    SubExpLaw (cellDurations6 r h j).law (cellDurations6 r h j).tilt
      ((cellDurations6 r h j).mgf (cellDurations6 r h j).tilt) :=
  (cellDurations6 r h j).subExp_tilt

/-- The rates of `cellRates6` are nonnegative. -/
theorem cellRates6_nonneg (r : RegimeLayout) (h : Fin 3) (j : Fin 6) : 0 ≤ cellRates6 r h j := by
  fin_cases j
  exacts [(r.host 0).pauseRate_nonneg, (r.host h).pauseRate_nonneg,
    (r.link 0 h).pauseRate_nonneg, (r.link 0 h).outageRate_nonneg, (r.host 0).stormRate_nonneg,
    r.channelStormRate_nonneg]

/-- **The cells of the stream to host `h` are stable with all six processes** (`CellsStable6`):
`CellsStable` for `cellRates6`. With `L` the work that the six processes bring per second and `q₀`
the probability that none of them starts in a cell of `1/20 s`, `L + 2 (1 - q₀) < 1`. -/
def CellsStable6 (r : RegimeLayout) (h : Fin 3) : Prop :=
  ∑ j, cellRates6 r h j * (∫ x, x ∂(cellDurations6 r h j).law)
    + 2 * (1 - ∏ j, Real.exp (-(cellRates6 r h j * (1 / 20)))) < 1

/-- **The six processes bring less than a second of work per second** (`cellRates6_load_lt_one`),
where the cells are stable. -/
theorem cellRates6_load_lt_one {r : RegimeLayout} {h : Fin 3} (hst : CellsStable6 r h) :
    ∑ j, cellRates6 r h j * (cellDurations6 r h j).mean < 1 := by
  unfold CellsStable6 at hst
  simp only [DurationLaw.integral_eq] at hst
  have hprod : ∏ j, Real.exp (-(cellRates6 r h j * (1 / 20))) ≤ 1 := by
    rw [← Real.exp_sum, Real.exp_le_one_iff]
    exact Finset.sum_nonpos fun j _ =>
      neg_nonpos.2 (mul_nonneg (cellRates6_nonneg r h j) (by norm_num))
  linarith

/-- **A rational check of stability with all six processes** (`cellsStable6_of_lt`), as
`cellsStable_of_lt`. -/
theorem cellsStable6_of_lt (r : RegimeLayout) (h : Fin 3)
    (hlt : ∑ j, cellRates6 r h j * (cellDurations6 r h j).mean
      + 2 * ((∑ j, cellRates6 r h j) * (1 / 20)) < 1) : CellsStable6 r h := by
  unfold CellsStable6
  simp only [DurationLaw.integral_eq]
  linarith [one_sub_prod_exp_le (cellRates6 r h) (1 / 20)]

/-- Stability at the two speaker hosts is stability at the hosts of the speakers. -/
theorem cellsStable6_hosts {r : RegimeLayout} (h₁ : CellsStable6 r 1) (h₂ : CellsStable6 r 2)
    (s : Fin 2) : CellsStable6 r (r.told.host s) := by
  fin_cases s
  exacts [h₁, h₂]

/-- The cells of the streams to both speaker hosts of `wiredLan` are stable with all six
processes: `L ≈ 0.0020` per second and the rational bound `≈ 0.013`. -/
theorem wiredLan_cells6_stable (s : Fin 2) : CellsStable6 wiredLan (wiredLan.told.host s) := by
  refine cellsStable6_hosts ?_ ?_ s <;> apply cellsStable6_of_lt <;>
    norm_num [cellRates6, cellDurations6, wiredLan, wiredLink, rtWiredHost, shortStorm,
      RegimeLayout.link, pairSelect, Fin.sum_univ_six, DurationLaw.mean, DurationLaw.exponential]

/-- The cells of the streams to both speaker hosts of `wifi` are stable with all six processes:
`L ≈ 0.040` per second and the rational bound `≈ 0.095`. -/
theorem wifi_cells6_stable (s : Fin 2) : CellsStable6 wifi (wifi.told.host s) := by
  refine cellsStable6_hosts ?_ ?_ s <;> apply cellsStable6_of_lt <;>
    norm_num [cellRates6, cellDurations6, wifi, wifiLink, laptopWifiHost, rtWifiHost, shortStorm,
      RegimeLayout.link, pairSelect, Fin.sum_univ_six, DurationLaw.mean, DurationLaw.exponential]

/-- The cells of the streams to both speaker hosts of `hybridWiredWifi` are stable with all six
processes: `L ≈ 0.040` per second and the rational bound `≈ 0.095`. -/
theorem hybridWiredWifi_cells6_stable (s : Fin 2) :
    CellsStable6 hybridWiredWifi (hybridWiredWifi.told.host s) := by
  refine cellsStable6_hosts ?_ ?_ s <;> apply cellsStable6_of_lt <;>
    norm_num [cellRates6, cellDurations6, hybridWiredWifi, wifiLink, laptopWifiHost, rtWifiHost,
      rtWiredHost, shortStorm, RegimeLayout.link, pairSelect, Fin.sum_univ_six, DurationLaw.mean,
      DurationLaw.exponential]

/-- The cells of the streams to both speaker hosts of `mixedSpeakerWifi` are stable with all six
processes: `L ≈ 0.012` per second to the wired speaker, whose link the channel does not affect,
`≈ 0.028` to the Wi-Fi speaker, and the rational bound `≈ 0.063` for the latter. -/
theorem mixedSpeakerWifi_cells6_stable (s : Fin 2) :
    CellsStable6 mixedSpeakerWifi (mixedSpeakerWifi.told.host s) := by
  refine cellsStable6_hosts ?_ ?_ s <;> apply cellsStable6_of_lt <;>
    norm_num [cellRates6, cellDurations6, mixedSpeakerWifi, wiredLink, wifiLink, rtWiredHost,
      rtWifiHost, shortStorm, RegimeLayout.link, pairSelect, Fin.sum_univ_six, DurationLaw.mean,
      DurationLaw.exponential]

/-- The cells of the streams to both speaker hosts of `asymmetricLan` are stable with all six
processes: `L ≈ 0.0020` per second and the rational bound `≈ 0.013`. -/
theorem asymmetricLan_cells6_stable (s : Fin 2) :
    CellsStable6 asymmetricLan (asymmetricLan.told.host s) := by
  refine cellsStable6_hosts ?_ ?_ s <;> apply cellsStable6_of_lt <;>
    norm_num [cellRates6, cellDurations6, asymmetricLan, asymLink, wiredLink, rtWiredHost,
      shortStorm, RegimeLayout.link, pairSelect, Fin.sum_univ_six, DurationLaw.mean,
      DurationLaw.exponential]

/-- The cells of the streams to both speaker hosts of `clusteredWifi` are stable with all six
processes: `L ≈ 0.081` per second and the rational bound `≈ 0.18`. -/
theorem clusteredWifi_cells6_stable (s : Fin 2) :
    CellsStable6 clusteredWifi (clusteredWifi.told.host s) := by
  refine cellsStable6_hosts ?_ ?_ s <;> apply cellsStable6_of_lt <;>
    norm_num [cellRates6, cellDurations6, clusteredWifi, clusteredWifiLink, wifiLink,
      laptopWifiHost, rtWifiHost, clusteredStorm, clusteredChannelStorm, clusteredOutage,
      RegimeLayout.link, pairSelect, Fin.sum_univ_six, DurationLaw.mean, DurationLaw.exponential]

/-! ## Exponential moments of the laws of a member -/

namespace RegimeLayout

variable (r : RegimeLayout)

/-- The shared outgoing jitter of host `h` has exponential moments. -/
theorem txJitterLaw_subExp (h : Fin 3) : SubExpLaw ((mkRegimeMember r).txJitterLaw h)
    (r.host h).txJitter.tilt ((r.host h).txJitter.mgf (r.host h).txJitter.tilt) :=
  (r.host h).txJitter.subExp_tilt

/-- The shared incoming jitter of host `h` has exponential moments. -/
theorem rxJitterLaw_subExp (h : Fin 3) : SubExpLaw ((mkRegimeMember r).rxJitterLaw h)
    (r.host h).rxJitter.tilt ((r.host h).rxJitter.mgf (r.host h).rxJitter.tilt) :=
  (r.host h).rxJitter.subExp_tilt

/-- The per-packet jitter of the link from `i` to `j` has exponential moments. -/
theorem pktJitterLaw_subExp (i j : Fin 3) : SubExpLaw ((mkRegimeMember r).pktJitterLaw i j)
    (r.link i j).packetJitter.tilt ((r.link i j).packetJitter.mgf (r.link i j).packetJitter.tilt) :=
  (r.link i j).packetJitter.subExp_tilt

/-- The own jitter of the link from `i` to `j` has exponential moments. -/
theorem jitterLaw_subExp (i j : Fin 3) : SubExpLaw ((mkRegimeMember r).jitterLaw i j)
    (r.link i j).jitter.tilt ((r.link i j).jitter.mgf (r.link i j).jitter.tilt) :=
  (r.link i j).jitter.subExp_tilt

/-- The pauses of the link from `i` to `j` have exponential moments. -/
theorem linkPauseLength_subExp (i j : Fin 3) :
    SubExpLaw ((mkRegimeMember r).linkPauseLength i j) (r.link i j).pause.tilt
      ((r.link i j).pause.mgf (r.link i j).pause.tilt) :=
  (r.link i j).pause.subExp_tilt

/-- The burst outages of the link from `i` to `j` have exponential moments. -/
theorem outageLength_subExp (i j : Fin 3) :
    SubExpLaw ((mkRegimeMember r).outageLength i j) (r.link i j).outage.tilt
      ((r.link i j).outage.mgf (r.link i j).outage.tilt) :=
  (r.link i j).outage.subExp_tilt

/-- The scheduling pauses of host `h` have exponential moments. -/
theorem hostPauseLength_subExp (h : Fin 3) : SubExpLaw ((mkRegimeMember r).hostPauseLength h)
    (r.host h).pause.tilt ((r.host h).pause.mgf (r.host h).pause.tilt) :=
  (r.host h).pause.subExp_tilt

/-- The storms at host `h` have exponential moments. -/
theorem stormLaw_subExp (h : Fin 3) : SubExpLaw ((mkRegimeMember r).stormLaw h)
    (r.host h).storm.tilt ((r.host h).storm.mgf (r.host h).storm.tilt) :=
  (r.host h).storm.subExp_tilt

/-- The storms on the shared radio channel have exponential moments. -/
theorem channelStormLaw_subExp : SubExpLaw (mkRegimeMember r).channelStormLaw r.channelStorm.tilt
    (r.channelStorm.mgf r.channelStorm.tilt) :=
  r.channelStorm.subExp_tilt

/-- The storm-gated burst losses of the link from `i` to `j` have exponential moments. -/
theorem stormLossLaw_subExp (i j : Fin 3) :
    SubExpLaw ((mkRegimeMember r).stormLossLaw i j) (r.link i j).stormLoss.tilt
      ((r.link i j).stormLoss.mgf (r.link i j).stormLoss.tilt) :=
  (r.link i j).stormLoss.subExp_tilt

/-- The jitter of the handling of playback and capture requests has exponential moments. -/
theorem deviceJitterLaw_subExp (x : Option (Fin 2)) :
    SubExpLaw ((mkRegimeMember r).deviceJitterLaw x) requestJitter.tilt
      (requestJitter.mgf requestJitter.tilt) :=
  requestJitter.subExp_tilt

end RegimeLayout

/-! ## The loss processes of a deployment as episodes with two-phase lengths -/

namespace DurationLaw

/-- **A process of episodes of these lengths** (`DurationLaw.episodes`): `rate` onsets per second,
in the form that the closed-form loss bounds of `FastArqBounds` take; `tilt` and `span` are the
free parameters of those bounds (`TwoPhaseEpisodes`). -/
def episodes (d : DurationLaw) (rate tilt span : ℝ) : TwoPhaseEpisodes :=
  ⟨rate, d.weight, d.rate₁, d.rate₂, tilt, span⟩

/-- The lengths of the episodes have the law `d.law`. -/
theorem episodes_law (d : DurationLaw) (rate tilt span : ℝ) :
    (d.episodes rate tilt span).law = d.law := rfl

/-- The load of the episodes is `rate * d.mean`. -/
theorem episodes_load (d : DurationLaw) (rate tilt span : ℝ) :
    (d.episodes rate tilt span).load = rate * d.mean := rfl

/-- **Admissible parameters** (`DurationLaw.episodes_valid`): the closed-form bounds apply at every
exponent `tilt` that is above the onset rate and at most half of both rates of the lengths. -/
theorem episodes_valid (d : DurationLaw) {rate tilt span : ℝ} (hrate : 0 ≤ rate)
    (htilt : rate < tilt) (h₁ : 2 * tilt ≤ d.rate₁) (h₂ : 2 * tilt ≤ d.rate₂) (hspan : 0 ≤ span) :
    (d.episodes rate tilt span).Valid := by
  have hpos : 0 < tilt := hrate.trans_lt htilt
  have hpart : ∀ {a : ℝ}, 2 * tilt ≤ a → a / (a - tilt) ≤ 2 := fun {a} ha => by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hmgf : (d.episodes rate tilt span).mgf ≤ 2 := by
    change d.weight * (d.rate₁ / (d.rate₁ - tilt))
      + (1 - d.weight) * (d.rate₂ / (d.rate₂ - tilt)) ≤ 2
    linarith [mul_le_mul_of_nonneg_left (hpart h₁) d.weight_nonneg,
      mul_le_mul_of_nonneg_left (hpart h₂) (sub_nonneg.2 d.weight_le_one)]
  refine ⟨hrate, d.weight_nonneg, d.weight_le_one, hpos, ?_, ?_, ?_, hspan⟩
  · change tilt < d.rate₁
    linarith
  · change tilt < d.rate₂
    linarith
  · change rate * ((d.episodes rate tilt span).mgf - 1) < tilt
    nlinarith

end DurationLaw

namespace RegimeLayout

variable (r : RegimeLayout)

/-- The outages of the link from `i` to `j`, as episodes. -/
def outageEpisodes (i j : Fin 3) (tilt span : ℝ) : TwoPhaseEpisodes :=
  (r.link i j).outage.episodes (r.link i j).outageRate tilt span

/-- The storms at host `i`, as episodes. -/
def mediumEpisodes (i : Fin 3) (tilt span : ℝ) : TwoPhaseEpisodes :=
  (r.host i).storm.episodes (r.host i).stormRate tilt span

/-- The storms on the shared radio channel, as episodes. -/
def channelEpisodes (tilt span : ℝ) : TwoPhaseEpisodes :=
  r.channelStorm.episodes r.channelStormRate tilt span

/-- The burst losses that storms let through on the link from `i` to `j`, as episodes. -/
def burstEpisodes (i j : Fin 3) (tilt span : ℝ) : TwoPhaseEpisodes :=
  (r.link i j).stormLoss.episodes (r.link i j).stormLossRate tilt span

/-- `outageEpisodes` has the rate and the law of the member's outages. -/
theorem outageEpisodes_eq (i j : Fin 3) (tilt span : ℝ) :
    (r.outageEpisodes i j tilt span).rate = (mkRegimeMember r).outageRate i j
      ∧ (r.outageEpisodes i j tilt span).law = (mkRegimeMember r).outageLength i j :=
  ⟨rfl, rfl⟩

/-- `mediumEpisodes` has the rate and the law of the member's storms at a host. -/
theorem mediumEpisodes_eq (i : Fin 3) (tilt span : ℝ) :
    (r.mediumEpisodes i tilt span).rate = (mkRegimeMember r).stormRate i
      ∧ (r.mediumEpisodes i tilt span).law = (mkRegimeMember r).stormLaw i :=
  ⟨rfl, rfl⟩

/-- `channelEpisodes` has the rate and the law of the member's storms on the shared channel. -/
theorem channelEpisodes_eq (tilt span : ℝ) :
    (r.channelEpisodes tilt span).rate = (mkRegimeMember r).channelStormRate
      ∧ (r.channelEpisodes tilt span).law = (mkRegimeMember r).channelStormLaw :=
  ⟨rfl, rfl⟩

/-- `burstEpisodes` has the rate and the law of the member's storm-gated burst losses. -/
theorem burstEpisodes_eq (i j : Fin 3) (tilt span : ℝ) :
    (r.burstEpisodes i j tilt span).rate = (mkRegimeMember r).stormLossRate i j
      ∧ (r.burstEpisodes i j tilt span).law = (mkRegimeMember r).stormLossLaw i j :=
  ⟨rfl, rfl⟩

end RegimeLayout

end Unisono.Solutions.Regimes
