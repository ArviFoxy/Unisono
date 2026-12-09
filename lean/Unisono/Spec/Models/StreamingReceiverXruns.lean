/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Models.StreamingNull
public import Unisono.Spec.Models.StreamingShift
public import Unisono.Spec.AverageCost
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Irreducible receiver-xrun lower bound in `StreamingWorld`

Whenever a playback device's request for block `b` is handled at or after the
time an output sample `k` of block `b` leaves the speaker
(`(w.speaker r).out k ≤ (w.speaker r).asked b`), **every** causal solution
`τ` — regardless of protocol, estimation, or buffering — must miss sample `k`
(`Solution.plays_eq_none_of_out_le`).

In `StreamingWorld`, `(w.speaker r).asked b` is delayed past the nominal
request instant `requestAt f r b` by both the device's callback jitter
`deviceJitter (some (m.device r)) b` and the receiving host's scheduling-pause
backlog `backlog (hostPaused (m.host r))`. Because `deviceJitter`,
`hostPaused`, and the clocks are mutually independent and `hostPaused` has
stationary increments, the probability of a receiver xrun at offset `j` inside
block `b` is independent of `b` and of the clocks:

* `hostBacklogTail m f h z`: stationary tail probability
  `P(backlog (hostPaused h) 0 ≥ z)`.
* `rxSampleMissProb m f r thr`: convolution of `deviceJitterLaw` with
  `hostBacklogTail` at threshold `thr`.
* `rxXrunFloor m f c`: the exact irreducible missed-sample cost floor from
  receiver callback jitter and receiver host scheduling pauses.
* `rxXrunFloor_le_leastExpectedCost`: for **every** member `f : Member m`, **every**
  random world of `f`, and **every** solution `τ : Solution H R Msg`
  (without even requiring `Compared`),
  `rxXrunFloor m f c ≤ τ.leastExpectedCost P world lookahead c`.
-/

@[expose] public noncomputable section

namespace Unisono.Spec.StreamingWorld

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open GenerativeWorld (Orientation refOrientation pairOf refOrientation_pairOf
  backlog backlogM measurable_backlogM measurable_backlogM_comp backlogM_eq backlogM_eq_iSup
  isBacklog_backlog handledAt)

variable {H : Type} {R : ℕ}

/-! ## Receiver-xrun indicators and deterministic bounds -/

/-- Speaker `r`'s playback request for the block containing output sample `k`
arrives at or after sample `k` leaves the speaker. -/
def rxLate (m : Told H R) (w : World H R) (r : Fin R) (k : ℕ) : Prop :=
  (w.speaker r).out k ≤ (w.speaker r).asked (k / m.devBlockSize (some (m.device r)))

/-- Indicator (`1` or `0`) of an unavoidable receiver xrun at sample `k`. -/
def rxMissAt (m : Told H R) (w : World H R) (r : Fin R) (k : ℕ) : ℕ := by
  classical
  exact if rxLate m w r k then 1 else 0

/-- Every unavoidable receiver xrun forces every solution to miss sample `k`. -/
theorem rxMissAt_le_missedAt [DecidableEq H] {Msg : Type} (m : Told H R) (w : World H R)
    (hfirst : ∀ r b, (w.speaker r).first b = b * m.devBlockSize (some (m.device r)))
    (τ : Solution H R Msg) (lookahead : ℕ+) (r : Fin R) (k : ℕ) :
    rxMissAt m w r k ≤ missedAt (τ.plays w lookahead r) k := by
  classical
  unfold rxMissAt
  split_ifs with hlate
  · set b := k / m.devBlockSize (some (m.device r))
    have hmem : k ∈ (w.speaker r).block b := by
      unfold PlaybackDevice.block
      rw [List.mem_range'_1, hfirst r b, hfirst r (b + 1)]
      have hB := m.devBlockSize_pos (some (m.device r))
      have hdiv : b * m.devBlockSize (some (m.device r)) ≤ k :=
        Nat.div_mul_le_self k (m.devBlockSize (some (m.device r)))
      have hlt : k < (b + 1) * m.devBlockSize (some (m.device r)) := by
        have h1 : k < b * m.devBlockSize (some (m.device r)) + m.devBlockSize (some (m.device r)) :=
          Nat.lt_div_mul_add hB
        have h2 : (b + 1) * m.devBlockSize (some (m.device r))
            = b * m.devBlockSize (some (m.device r)) + m.devBlockSize (some (m.device r)) := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
      omega
    have hnone : τ.plays w lookahead r k = none :=
      τ.plays_eq_none_of_out_le w lookahead hmem hlate
    unfold missedAt
    rw [hnone]
  · exact Nat.zero_le _

/-- Deterministic bound on the true time at which host `h`'s clock reads `c₀`,
when `|d.offset h| ≤ f.offsetRange`. -/
theorem Draw.Regular.abs_timeOf_le {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Regular f) {h : H} (hoff : |d.offset h| ≤ f.offsetRange) (c₀ : ℝ) :
    |d.timeOf f h c₀| ≤ Real.exp m.clockTolerance * (|c₀| + f.offsetRange) := by
  set t := d.timeOf f h c₀
  have hread : clockAdvance (d.logRateAt f h) t = c₀ - d.offset h := by
    have h1 := hd.reading_timeOf h c₀
    rw [Draw.reading_eq] at h1
    linarith
  have hca0 : clockAdvance (d.logRateAt f h) 0 = 0 := by simp [clockAdvance]
  have hexp_pos : 0 < Real.exp (-m.clockTolerance) := Real.exp_pos _
  have hinv : (Real.exp (-m.clockTolerance))⁻¹ = Real.exp m.clockTolerance := by
    rw [Real.exp_neg, inv_inv]
  have hbound_ca : Real.exp (-m.clockTolerance) * |t| ≤ |c₀ - d.offset h| := by
    rcases le_total 0 t with ht | ht
    · have h1 := (clockAdvance_sub_bounds (hd.clock_continuous h) (hd.abs_logRateAt_le h) ht).1
      rw [hca0, sub_zero, sub_zero, hread] at h1
      rw [abs_of_nonneg ht]
      exact h1.trans (le_abs_self _)
    · have h1 := (clockAdvance_sub_bounds (hd.clock_continuous h) (hd.abs_logRateAt_le h) ht).1
      rw [hca0, zero_sub, zero_sub, hread] at h1
      rw [abs_of_nonpos ht]
      have h2 : -(c₀ - d.offset h) ≤ |c₀ - d.offset h| := neg_le_abs _
      linarith
  have htri : |c₀ - d.offset h| ≤ |c₀| + f.offsetRange := by
    calc |c₀ - d.offset h| ≤ |c₀| + |d.offset h| := abs_sub _ _
      _ ≤ |c₀| + f.offsetRange := add_le_add le_rfl hoff
  have hdiv : |t| ≤ (|c₀| + f.offsetRange) / Real.exp (-m.clockTolerance) :=
    (le_div_iff₀' hexp_pos).mpr (hbound_ca.trans htri)
  rw [div_eq_inv_mul, hinv] at hdiv
  exact hdiv

/-- Deterministic upper bound on `d.outAt f r 0` when host `m.host r`'s offset
lies in `[-f.offsetRange, f.offsetRange]`. -/
def speakerStartMax (m : Told H R) (f : Member m) (r : Fin R) : ℝ :=
  Real.exp m.clockTolerance * (|f.speakerStart (m.device r)| + f.offsetRange)

theorem Draw.Regular.outAt_zero_le_speakerStartMax {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Regular f) (r : Fin R) (hoff : |d.offset (m.host r)| ≤ f.offsetRange) :
    d.outAt f r 0 ≤ speakerStartMax m f r := by
  have h0 : d.outAt f r 0 = d.timeOf f (m.host r) (f.speakerStart (m.device r)) := by
    unfold Draw.outAt
    rw [Nat.cast_zero, zero_div, hd.deviceTime_zero]
  rw [h0]
  exact (le_abs_self _).trans (hd.abs_timeOf_le hoff _)

/-- Deterministic upper bound on the true time between `requestAt f r b` and
`outAt f r (b * m.devBlockSize (some (m.device r)) + j)`. -/
theorem Draw.Regular.outAt_sub_requestAt_le {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Regular f) (r : Fin R) (b j : ℕ) :
    d.outAt f r (b * m.devBlockSize (some (m.device r)) + j) - d.requestAt f r b
      ≤ Real.exp m.clockTolerance * (m.speakerLead r + (j : ℝ) / m.rate) := by
  have ha_le : ((b * m.devBlockSize (some (m.device r)) : ℕ) : ℝ) / m.rate - m.speakerLead r
      ≤ ((b * m.devBlockSize (some (m.device r)) + j : ℕ) : ℝ) / m.rate := by
    have hj : (0 : ℝ) ≤ (j : ℝ) / m.rate := div_nonneg (Nat.cast_nonneg j) m.rate_pos.le
    push_cast
    rw [add_div]
    linarith [m.speakerLead_pos r]
  have h := (hd.deviceTime_sub_bounds (some (m.device r))
    (d.timeOf f (m.host r) (f.speakerStart (m.device r))) ha_le).2
  have hdiff : ((b * m.devBlockSize (some (m.device r)) + j : ℕ) : ℝ) / m.rate
      - (((b * m.devBlockSize (some (m.device r)) : ℕ) : ℝ) / m.rate - m.speakerLead r)
      = m.speakerLead r + (j : ℝ) / m.rate := by
    push_cast
    rw [add_div]
    ring
  rw [hdiff] at h
  exact h

/-- Sufficient condition (in terms of measurable `requestAtM` and `backlogM`)
for an unavoidable receiver xrun at sample `b * m.devBlockSize (some (m.device r)) + j`. -/
def Draw.requestAtM {m : Told H R} (f : Member m) (d : Draw H R) (r : Fin R) (b : ℕ) : Time :=
  invMonoM (d.deviceReadingM f (some (m.device r)))
    (d.deviceReadingAtM f (some (m.device r))
      (d.timeOfM f (m.host r) (f.speakerStart (m.device r)))
      + (((b * m.devBlockSize (some (m.device r)) : ℕ) : ℝ) / m.rate - m.speakerLead r))

theorem Draw.requestAtM_eq {m : Told H R} {f : Member m} {d : Draw H R} (hd : d.Regular f)
    (r : Fin R) (b : ℕ) : d.requestAtM f r b = d.requestAt f r b := by
  unfold Draw.requestAtM Draw.requestAt Draw.deviceTime
  have hF : d.deviceReadingM f (some (m.device r))
      = clockAdvance (d.deviceLogRateAt f (some (m.device r))) :=
    funext fun t => Draw.deviceReadingM_eq hd (some (m.device r)) t
  rw [hF, Draw.timeOfM_eq hd (m.host r) (f.speakerStart (m.device r)),
    Draw.deviceReadingAtM_eq hd (some (m.device r))]
  exact invMonoM_eq (clockAdvance_strictMono (hd.device_continuous (some (m.device r))))
    (clockAdvance_clockAdvanceTime
      (clockAdvance_surjective (hd.device_continuous (some (m.device r)))
        (hd.device_top (some (m.device r))) (hd.device_bot (some (m.device r)))) _)

theorem measurable_requestAtM {m : Told H R} (f : Member m) (r : Fin R) (b : ℕ) :
    Measurable fun d : Draw H R => d.requestAtM f r b :=
  measurable_invMonoM (fun q => measurable_deviceReadingM f (some (m.device r)) q)
    ((measurable_deviceReadingAtM f (some (m.device r))
      (measurable_timeOfM f (m.host r) measurable_const)).add measurable_const)

/-- Measurable sufficient event for a receiver xrun at block `b`, offset `j`. -/
def rxSuffEvent (m : Told H R) (f : Member m) (r : Fin R) (b j : ℕ) : Set (Draw H R) :=
  {d | Real.exp m.clockTolerance * (m.speakerLead r + (j : ℝ) / m.rate)
    ≤ d.deviceJitter (some (m.device r)) b
      + backlogM (d.hostPaused (m.host r))
          (d.requestAtM f r b + d.deviceJitter (some (m.device r)) b)}

theorem measurableSet_rxSuffEvent (m : Told H R) (f : Member m) (r : Fin R) (b j : ℕ) :
    MeasurableSet (rxSuffEvent m f r b j) := by
  have hJ : Measurable fun d : Draw H R => d.deviceJitter (some (m.device r)) b :=
    (measurable_pi_apply b).comp
      ((measurable_pi_apply (some (m.device r))).comp measurable_draw_deviceJitter)
  have hHP : Measurable fun d : Draw H R => d.hostPaused (m.host r) :=
    (measurable_pi_apply (m.host r)).comp measurable_draw_hostPaused
  have hU : Measurable fun d : Draw H R =>
      d.requestAtM f r b + d.deviceJitter (some (m.device r)) b :=
    (measurable_requestAtM f r b).add hJ
  have hB : Measurable fun d : Draw H R =>
      backlogM (d.hostPaused (m.host r))
        (d.requestAtM f r b + d.deviceJitter (some (m.device r)) b) :=
    measurable_backlogM_comp hHP hU
  exact measurableSet_Ici.preimage (hJ.add hB)

/-- On any regular shaped draw `d`, membership in `rxSuffEvent` forces
`rxLate` at output sample `b * m.devBlockSize (some (m.device r)) + j`. -/
theorem Draw.Regular.rxLate_of_mem_rxSuffEvent {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Regular f) (hs : d.Shaped f)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    {r : Fin R} {b j : ℕ} (hj : j < m.devBlockSize (some (m.device r)))
    (hmem : d ∈ rxSuffEvent m f r b j) :
    rxLate m (drawWorld m f hex d hd) r (b * m.devBlockSize (some (m.device r)) + j) := by
  unfold rxLate
  have hdiv : (b * m.devBlockSize (some (m.device r)) + j) / m.devBlockSize (some (m.device r)) = b := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (m.devBlockSize_pos (some (m.device r))),
      Nat.div_eq_of_lt hj, Nat.zero_add]
  rw [hdiv]
  change d.outAt f r (b * m.devBlockSize (some (m.device r)) + j)
    ≤ handledAt (d.hostPaused (m.host r))
        (fifoMax (fun b' => d.requestAt f r b' + d.deviceJitter (some (m.device r)) b') b)
  have hmem' : Real.exp m.clockTolerance * (m.speakerLead r + (j : ℝ) / m.rate)
      ≤ d.deviceJitter (some (m.device r)) b
        + backlog (d.hostPaused (m.host r))
            (d.requestAt f r b + d.deviceJitter (some (m.device r)) b) := by
    have hbm := backlogM_eq (hd.hostPaused_monotone (m.host r)) (hs.hostPaused_right (m.host r))
      (isBacklog_backlog (hd.hostPaused_tame (m.host r)) (hd.hostPaused_monotone (m.host r))
        (d.requestAt f r b + d.deviceJitter (some (m.device r)) b))
    simpa only [rxSuffEvent, Set.mem_ofPred_eq, Draw.requestAtM_eq hd r b, hbm] using hmem
  have hout := hd.outAt_sub_requestAt_le r b j
  have hfm : d.requestAt f r b + d.deviceJitter (some (m.device r)) b
      ≤ fifoMax (fun b' => d.requestAt f r b' + d.deviceJitter (some (m.device r)) b') b :=
    le_fifoMax (fun b' => d.requestAt f r b' + d.deviceJitter (some (m.device r)) b') b
  have hha : handledAt (d.hostPaused (m.host r))
        (d.requestAt f r b + d.deviceJitter (some (m.device r)) b)
      ≤ handledAt (d.hostPaused (m.host r))
        (fifoMax (fun b' => d.requestAt f r b' + d.deviceJitter (some (m.device r)) b') b) :=
    GenerativeWorld.handledAt_mono (hd.hostPaused_tame (m.host r))
      (hd.hostPaused_monotone (m.host r)) hfm
  unfold handledAt at hha ⊢
  linarith

/-! ## Exact stationary probability of `rxSuffEvent` -/

/-- Stationary tail probability `P(backlog (hostPaused h) 0 ≥ z)` of host
`h`'s scheduling-pause backlog. -/
def hostBacklogTail (m : Told H R) (f : Member m) (h : H) (z : ℝ) : ℝ≥0∞ :=
  (GenerativeWorld.cellsLaw (Real.toNNReal (f.hostPauseRate h)) (f.hostPauseLength h))
    {c | z ≤ backlogM (GenerativeWorld.pausedPath c) 0}

theorem antitone_hostBacklogTail (m : Told H R) (f : Member m) (h : H) :
    Antitone (hostBacklogTail m f h) := fun _ _ hle =>
  measure_mono fun _ hc => hle.trans hc

theorem measurable_hostBacklogTail (m : Told H R) (f : Member m) (h : H) :
    Measurable (hostBacklogTail m f h) :=
  (antitone_hostBacklogTail m f h).measurable

/-- Stationary probability that a single playback sample with lead threshold
`thr` suffers a receiver xrun from callback jitter plus host pauses. -/
def rxSampleMissProb (m : Told H R) (f : Member m) (r : Fin R) (thr : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, hostBacklogTail m f (m.host r) (thr - y) ∂(f.deviceJitterLaw (some (m.device r)))

/-- Irreducible receiver-xrun sample miss rate (in samples per second) on
speaker `r`. -/
def rxXrunRateLower (m : Told H R) (f : Member m) (r : Fin R) : ℝ≥0∞ :=
  ENNReal.ofReal (m.rate * Real.exp (-m.clockTolerance) / m.devBlockSize (some (m.device r)))
    * ∑ j ∈ Finset.range (m.devBlockSize (some (m.device r))),
        rxSampleMissProb m f r (Real.exp m.clockTolerance * (m.speakerLead r + (j : ℝ) / m.rate))

/-- **Irreducible receiver-xrun cost floor** in `StreamingWorld` (weighted by
`c.missed` and averaged over speakers). -/
def rxXrunFloor (m : Told H R) (f : Member m) (c : Weights) : ℝ≥0∞ :=
  (c.missed : ℝ≥0∞) * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, rxXrunRateLower m f r)

/-- Shifting a right-continuous path by `u` moves `backlogM` from `u` to `0`. -/
theorem backlogM_shift_zero {X : Time → ℝ}
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) (u : Time) :
    backlogM (fun s => X (s + u) - X u) 0 = backlogM X u := by
  have hright_s : ∀ t, ContinuousWithinAt (fun s => X (s + u) - X u) (Set.Ici t) t := by
    intro t
    have hc : ContinuousWithinAt (fun s : ℝ => s + u) (Set.Ici t) t :=
      (continuous_id.add continuous_const).continuousWithinAt
    have hmap : Set.MapsTo (fun s : ℝ => s + u) (Set.Ici t) (Set.Ici (t + u)) :=
      fun s hs => by simp only [Set.mem_Ici] at hs ⊢; linarith
    exact (ContinuousWithinAt.comp (g := X) (f := fun s : ℝ => s + u)
      (hright (t + u)) hc hmap).sub continuousWithinAt_const
  rw [backlogM_eq_iSup hright_s 0, backlogM_eq_iSup hright u]
  congr 1
  funext q
  have h1 : (0 : ℝ) + u = u := zero_add u
  have h2 : (0 : ℝ) - (q.1 : ℝ) + u = u - (q.1 : ℝ) := by ring
  rw [h1, h2]
  ring

/-- For any fixed time `u` and threshold `z`, `P(backlogM (hostPaused h) u ≥ z)`
equals the stationary tail `hostBacklogTail m f h z`. -/
theorem Prior.measure_hostBacklogM_ge [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) (h : H) (u z : ℝ) :
    P {ω | z ≤ backlogM ((D ω).hostPaused h) u} = hostBacklogTail m f h z := by
  have hprob := hD.prob
  have hm := hD.aemeasurable
  have hshift := hD.map_shiftTime u
  have hS : MeasurableSet {d : Draw H R | z ≤ backlogM (d.hostPaused h) 0} :=
    measurableSet_Ici.preimage
      (measurable_backlogM_comp ((measurable_pi_apply h).comp measurable_draw_hostPaused)
        measurable_const)
  have hstep1 : P {ω | z ≤ backlogM ((D ω).hostPaused h) u}
      = P {ω | z ≤ backlogM ((D ω).hostPaused h) 0} := by
    have h1 : {ω | z ≤ backlogM ((D ω).hostPaused h) u}
        = (fun ω => (D ω).shiftTime m u) ⁻¹' {d : Draw H R | z ≤ backlogM (d.hostPaused h) 0} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      change z ≤ backlogM ((D ω).hostPaused h) u
        ↔ z ≤ backlogM (fun s => (D ω).hostPaused h (s + u) - (D ω).hostPaused h u) 0
      rw [backlogM_shift_zero ((hD.hostPaused_law h).rightContinuous ω) u]
    rw [h1]
    have hsh_m : AEMeasurable (fun ω => (D ω).shiftTime m u) P :=
      (measurable_shiftTime m u).comp_aemeasurable hm
    rw [← Measure.map_apply_of_aemeasurable hsh_m hS,
      hshift, Measure.map_apply_of_aemeasurable hm hS]
    rfl
  rw [hstep1]
  -- Compare with the canonical draw where `hostPaused h` is `tamePath` of `cellsLaw`.
  have hcan := hD.map_draw_eq (canonicalDraw_prior m f)
  rw [show P {ω | z ≤ backlogM ((D ω).hostPaused h) 0} = (P.map D) {d | z ≤ backlogM (d.hostPaused h) 0}
        from (Measure.map_apply_of_aemeasurable hm hS).symm,
    hcan, Measure.map_apply_of_aemeasurable (canonicalDraw_prior m f).aemeasurable hS]
  have hmp := measurePreserving_eval_infinitePi (partLaw m f) (.hostPaused h)
  have htame_ae : ∀ᵐ c ∂(partLaw m f (.hostPaused h)),
      GenerativeWorld.tamePath c = GenerativeWorld.pausedPath c := by
    have := f.hostPauseLength_prob h
    have hload : ((Real.toNNReal (f.hostPauseRate h) : ℝ≥0) : ℝ) * ∫ x, x ∂(f.hostPauseLength h) < 1 := by
      rw [Real.coe_toNNReal _ (f.hostPauseRate_nonneg h)]
      exact f.hostLoad_lt_one h
    exact (GenerativeWorld.ae_tame_pausedPath (Real.toNNReal (f.hostPauseRate h))
      (f.hostPauseLength h) (f.hostPauseLength_pos h) (f.hostPauseLength_mean h) hload).mono
      fun c hc => GenerativeWorld.tamePath_of_tame hc
  have hpre_eq : canonicalDraw f ⁻¹' {d | z ≤ backlogM (d.hostPaused h) 0}
      =ᵐ[Measure.infinitePi (partLaw m f)]
      (fun y : (p : Part H R) → p.Coordinate => y (.hostPaused h)) ⁻¹'
        {c | z ≤ backlogM (GenerativeWorld.pausedPath c) 0} := by
    refine (hmp.quasiMeasurePreserving.ae htame_ae).mono fun y hy => ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    change z ≤ backlogM (GenerativeWorld.tamePath (y (.hostPaused h))) 0
      ↔ z ≤ backlogM (GenerativeWorld.pausedPath (y (.hostPaused h))) 0
    rw [hy]
  rw [measure_congr hpre_eq]
  have hSc : MeasurableSet {c : GenerativeWorld.Cells | z ≤ backlogM (GenerativeWorld.pausedPath c) 0} :=
    measurableSet_Ici.preimage
      (measurable_backlogM_comp (measurable_pi_iff.mpr GenerativeWorld.measurable_pausedPath)
        measurable_const)
  exact hmp.measure_preimage hSc.nullMeasurableSet

/-- On any random world of `f`, the exact probability of `rxSuffEvent m f r b j`
is `rxSampleMissProb m f r (exp η * (lead + j / rate))`, independent of `b`. -/
theorem Prior.measure_rxSuffEvent [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D) (r : Fin R) (b j : ℕ) :
    P (D ⁻¹' rxSuffEvent m f r b j)
      = rxSampleMissProb m f r (Real.exp m.clockTolerance * (m.speakerLead r + (j : ℝ) / m.rate)) := by
  have hprob := hD.prob
  have hm := hD.aemeasurable
  set thr : ℝ := Real.exp m.clockTolerance * (m.speakerLead r + (j : ℝ) / m.rate)
  set h := m.host r
  set x := some (m.device r)
  -- Split `Part H R` into `{.hostPaused h}` and its complement.
  let o := refOrientation H
  let S₁ : Set (Part H R) := {.hostPaused h}
  let S₂ : Set (Part H R) := {p | p ≠ .hostPaused h}
  have hdisj : Disjoint S₂ S₁ :=
    Set.disjoint_singleton_right.mpr fun hmem => hmem rfl
  have hind := iIndepFun.indepFun_set₀ hdisj (hD.independent o)
    (fun p => (measurable_part o p).comp_aemeasurable hm)
  -- Define `U : Ω → ℝ × ℝ := (requestAtM, deviceJitter b)` and `X : Ω → (Time → ℝ) := hostPaused h`.
  let U : Ω → ℝ × ℝ := fun ω => ((D ω).requestAtM f r b, (D ω).deviceJitter x b)
  let X : Ω → Time → ℝ := fun ω => (D ω).hostPaused h
  have hU_m : AEMeasurable U P :=
    ((measurable_requestAtM f r b).prodMk
      ((measurable_pi_apply b).comp ((measurable_pi_apply x).comp measurable_draw_deviceJitter))).comp_aemeasurable hm
  have hX_m : AEMeasurable X P :=
    ((measurable_pi_apply h).comp measurable_draw_hostPaused).comp_aemeasurable hm
  have hswap : ∀ ω i j', (D ω).split i j' + (D ω).split j' i = 1 := hD.split_swap
  -- `U` is measurable w.r.t. parts in `S₂`, and `X` is measurable w.r.t. parts in `S₁`,
  -- so `U` and `X` are independent!
  have hind_UX : IndepFun U X P := by
    rw [IndepFun_iff_Indep] at hind ⊢
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right hind ?_) ?_
    · let _ : MeasurableSpace Ω := MeasurableSpace.comap
        (fun ω (p : S₁) => (D ω).part o p.1) inferInstance
      have hCI : Measurable fun ω (p : S₁) => (D ω).part o p.1 := comap_measurable _
      exact measurable_iff_comap_le.mp (measurable_pi_iff.mp hCI ⟨.hostPaused h, Set.mem_singleton _⟩)
    · let _ : MeasurableSpace Ω := MeasurableSpace.comap
        (fun ω (p : S₂) => (D ω).part o p.1) inferInstance
      have hCI : Measurable fun ω (p : S₂) => (D ω).part o p.1 := comap_measurable _
      have hcoord : ∀ (p : Part H R) (hp : p ≠ .hostPaused h),
          Measurable fun ω => (D ω).part o p := fun p hp =>
        measurable_pi_iff.mp hCI ⟨p, hp⟩
      -- Rebuild a dummy draw with `hostPaused := 0` that agrees with `D ω` on all clocks and `deviceJitter`.
      let D₀ : Ω → Draw H R := fun ω => { D ω with hostPaused := fun _ _ => 0 }
      have hD₀_m : Measurable D₀ := by
        refine measurable_draw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ measurable_const
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j' => ?_
          by_cases hij : i = j'
          · have e : (fun ω => (D₀ ω).split i j') = fun _ => 1 / 2 := funext fun ω => by
              have hs := hswap ω i j'; rw [← hij] at hs
              show (D ω).split i j' = 1 / 2; rw [← hij]; linarith
            rw [e]; exact measurable_const
          · have hc : Measurable fun ω =>
                (D ω).split (o (pairOf i j' hij)).1.1 (o (pairOf i j' hij)).1.2 :=
              hcoord (.split (pairOf i j' hij)) (by simp)
            rcases refOrientation_pairOf i j' hij with hp | hp
            · have e : (fun ω => (D₀ ω).split i j') = fun ω =>
                  (D ω).split (o (pairOf i j' hij)).1.1 (o (pairOf i j' hij)).1.2 :=
                funext fun ω => by rw [hp]
              rw [e]; exact hc
            · have e : (fun ω => (D₀ ω).split i j') = fun ω =>
                  1 - (D ω).split (o (pairOf i j' hij)).1.1 (o (pairOf i j' hij)).1.2 :=
                funext fun ω => by
                  rw [hp]; have hs := hswap ω i j'
                  show (D ω).split i j' = 1 - (D ω).split j' i; linarith
              rw [e]; exact measurable_const.sub hc
        · exact measurable_pi_iff.mpr fun h' => hcoord (.offset h') (by simp)
        · exact measurable_pi_iff.mpr fun h' => hcoord (.logRate h') (by simp)
        · exact measurable_pi_iff.mpr fun h' => measurable_pi_iff.mpr fun k =>
            hcoord (.wander h' k) (by simp)
        · exact measurable_pi_iff.mpr fun x' => hcoord (.deviceLogRate x') (by simp)
        · exact measurable_pi_iff.mpr fun x' => measurable_pi_iff.mpr fun k =>
            hcoord (.deviceWander x' k) (by simp)
        · exact measurable_pi_iff.mpr fun x' => hcoord (.reportError x') (by simp)
        · exact measurable_pi_iff.mpr fun x' => hcoord (.deviceJitter x') (by simp)
        · exact measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j' =>
            hcoord (.jitterCount i j') (by simp)
        · exact measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j' =>
            hcoord (.jitterLevel i j') (by simp)
        · exact measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j' =>
            hcoord (.linkPaused i j') (by simp)
        · exact measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j' =>
            hcoord (.outage i j') (by simp)
        · exact measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j' =>
            measurable_pi_iff.mpr fun q => hcoord (.dropped i j' q) (by simp)
        · exact measurable_pi_iff.mpr fun x' => hcoord (.reportQuant x') (by simp)
        · exact measurable_pi_iff.mpr fun x' => hcoord (.reportOutlier x') (by simp)
        · exact measurable_pi_iff.mpr fun h' => hcoord (.txJitterCount h') (by simp)
        · exact measurable_pi_iff.mpr fun h' => hcoord (.txJitterLevel h') (by simp)
        · exact measurable_pi_iff.mpr fun h' => hcoord (.rxJitterCount h') (by simp)
        · exact measurable_pi_iff.mpr fun h' => hcoord (.rxJitterLevel h') (by simp)
        · exact measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j' =>
            hcoord (.pktJitter i j') (by simp)
        · exact measurable_pi_iff.mpr fun h' => hcoord (.mediumStorm h') (by simp)
        · exact measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j' =>
            hcoord (.stormLoss i j') (by simp)
        · exact hcoord .channelStorm (by simp)
      have hU_eq : U = fun ω => ((D₀ ω).requestAtM f r b, (D₀ ω).deviceJitter x b) := rfl
      rw [hU_eq]
      exact measurable_iff_comap_le.mp
        (((measurable_requestAtM f r b).comp hD₀_m).prodMk
          (((measurable_pi_apply b).comp
            ((measurable_pi_apply x).comp measurable_draw_deviceJitter)).comp hD₀_m))
  -- Compute the joint event measure via `IndepFun.map_prod_eq_prod_map` and Tonelli.
  let E : Set ((ℝ × ℝ) × (Time → ℝ)) :=
    {p | thr ≤ p.1.2 + backlogM p.2 (p.1.1 + p.1.2)}
  have hEm : MeasurableSet E :=
    measurableSet_Ici.preimage
      (measurable_fst.snd.add
        (measurable_backlogM_comp measurable_snd (measurable_fst.fst.add measurable_fst.snd)))
  have hpre : D ⁻¹' rxSuffEvent m f r b j = (fun ω => (U ω, X ω)) ⁻¹' E := rfl
  have _ : IsProbabilityMeasure (P.map U) := (Measure.isProbabilityMeasure_map_iff hU_m).mpr hprob
  have _ : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX_m).mpr hprob
  rw [hpre, ← Measure.map_apply_of_aemeasurable (hU_m.prodMk hX_m) hEm,
    (indepFun_iff_map_prod_eq_prod_map_map hU_m hX_m).mp hind_UX,
    Measure.prod_apply hEm]
  have hsec : ∀ p : ℝ × ℝ,
      (P.map X) (Prod.mk p ⁻¹' E) = hostBacklogTail m f h (thr - p.2) := by
    intro p
    have hSp : MeasurableSet (Prod.mk p ⁻¹' E) := hEm.preimage (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply_of_aemeasurable hX_m hSp]
    have hset : X ⁻¹' (Prod.mk p ⁻¹' E) = {ω | thr - p.2 ≤ backlogM ((D ω).hostPaused h) (p.1 + p.2)} := by
      ext ω
      simp only [Set.mem_preimage, E, Set.mem_ofPred_eq, X]
      constructor <;> intro hle <;> linarith
    rw [hset]
    exact hD.measure_hostBacklogM_ge h (p.1 + p.2) (thr - p.2)
  simp_rw [hsec]
  have hf_m : Measurable fun p : ℝ × ℝ => hostBacklogTail m f h (thr - p.2) :=
    (measurable_hostBacklogTail m f h).comp (measurable_const.sub measurable_snd)
  rw [lintegral_map' hf_m.aemeasurable hU_m]
  -- Marginal law of `U.2 ω = (D ω).deviceJitter x b` is `f.deviceJitterLaw x`.
  have hJ_law : HasLaw (fun ω => (D ω).deviceJitter x b) (f.deviceJitterLaw x) P := by
    have h1 := hD.deviceJitter_law x
    have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ => f.deviceJitterLaw x) b
    refine ⟨(measurable_pi_apply b).comp_aemeasurable h1.aemeasurable, ?_⟩
    change Measure.map ((Function.eval b) ∘ fun ω => (D ω).deviceJitter x) P = f.deviceJitterLaw x
    rw [← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply b).aemeasurable h1.aemeasurable,
      h1.map_eq, hmp.map_eq]
  change ∫⁻ ω, hostBacklogTail m f h (thr - (D ω).deviceJitter x b) ∂P = rxSampleMissProb m f r thr
  have hg_m : Measurable fun y : ℝ => hostBacklogTail m f h (thr - y) :=
    (measurable_hostBacklogTail m f h).comp (measurable_const.sub measurable_id)
  rw [← lintegral_map' hg_m.aemeasurable hJ_law.aemeasurable, hJ_law.map_eq]
  rfl

/-! ## Unconditional receiver-xrun lower bound for every solution -/

/-- **Irreducible receiver-xrun lower bound in `StreamingWorld`:**
for every member `f : Member m` (with countably many hosts), every random world
of `f`, and **every** causal solution `τ : Solution H R Msg` (without requiring
`Compared`, `WithinStep`, `WithinBudget`, or `CarriesFramesOn`),
`rxXrunFloor m f c ≤ τ.leastExpectedCost P world lookahead c`. -/
theorem rxXrunFloor_le_leastExpectedCost [DecidableEq H] [Countable H]
    {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
    {P : Measure Ω} {world : Ω → World H R}
    (hH : Holds m f P world)
    {Msg : Type} (τ : Solution H R Msg) (lookahead : ℕ+) (c : Weights) :
    rxXrunFloor m f c ≤ τ.leastExpectedCost P world lookahead c := by
  classical
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [rxXrunFloor]
  obtain ⟨D, hD, hB⟩ := hH
  have hprob := hD.prob
  have hm := hD.aemeasurable
  have hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h := by
    have hω0 : Nonempty Ω := by
      by_contra hne
      have : IsEmpty Ω := not_nonempty_iff.mp hne
      have h1 : P Set.univ = 0 := by rw [Set.univ_eq_empty_iff.mpr inferInstance, measure_empty]
      rw [measure_univ] at h1
      exact one_ne_zero h1
    exact hω0.elim fun ω => by
      have h1 := (hB ω).sender_eq
      have h2 := (hB ω).host_eq
      intro h
      rcases (world ω).hosts h with hs | ⟨r, hr⟩
      · left; exact hs.trans h1
      · right; exact ⟨r, by rw [← h2]; exact hr⟩
  set ρ_lo : ℝ := m.rate * Real.exp (-m.clockTolerance)
  have hρlo : 0 < ρ_lo := mul_pos m.rate_pos (Real.exp_pos _)
  let B : Fin R → ℕ := fun r => m.devBlockSize (some (m.device r))
  have hBpos : ∀ r, 0 < B r := fun r => m.devBlockSize_pos (some (m.device r))
  set L : ℕ := ∏ r : Fin R, B r
  have hLpos : 0 < L := Finset.prod_pos fun r _ => hBpos r
  have hLposR : (0 : ℝ) < L := by exact_mod_cast hLpos
  let qB : Fin R → ℕ := fun r => L / B r
  have hqB_mul : ∀ r, qB r * B r = L := fun r =>
    Nat.div_mul_cancel (Finset.dvd_prod_of_mem B (Finset.mem_univ r))
  set t0Max : ℝ := Finset.univ.sup' ⟨⟨0, hR⟩, Finset.mem_univ _⟩ (speakerStartMax m f)
  have ht0Max_nn : 0 ≤ t0Max := by
    have h0 : 0 ≤ speakerStartMax m f ⟨0, hR⟩ := by
      unfold speakerStartMax
      exact mul_nonneg (Real.exp_pos _).le (add_nonneg (abs_nonneg _) f.offsetRange_pos.le)
    exact h0.trans (Finset.le_sup' (speakerStartMax m f) (Finset.mem_univ ⟨0, hR⟩))
  -- Deterministic horizon sequence `T n`: every sample `k < n * L` of every speaker
  -- leaves strictly before `T n` whenever `|d.offset (m.host r)| ≤ f.offsetRange`.
  let T : ℕ → ℝ := fun n => t0Max + 1 + ((n : ℝ) * L) / ρ_lo
  have hT_pos : ∀ n, 0 < T n := fun n => by
    have : 0 ≤ ((n : ℝ) * L) / ρ_lo := by positivity
    simp only [T]; linarith
  have hT_tendsto : Tendsto T atTop atTop := by
    have hlin : Tendsto (fun n : ℕ => ((n : ℝ) * L) / ρ_lo) atTop atTop := by
      have hpos : 0 < (L : ℝ) / ρ_lo := div_pos hLposR hρlo
      simpa [mul_div_assoc, mul_comm] using
        Tendsto.const_mul_atTop hpos tendsto_natCast_atTop_atTop
    exact tendsto_atTop_mono (fun n => by simp only [T]; linarith) hlin
  -- Per-horizon accrued indicator `A n ω` from `rxSuffEvent`.
  let ind (r : Fin R) (b j : ℕ) (ω : Ω) : ℝ≥0∞ :=
    (D ⁻¹' rxSuffEvent m f r b j).indicator (fun _ => (1 : ℝ≥0∞)) ω
  let A (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
    (c.missed : ℝ≥0∞) * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ∑ b ∈ Finset.range (n * qB r),
      ∑ j ∈ Finset.range (B r), ind r b j ω)
  -- Uniform finite bound `A n ω / T n ≤ c.missed * ρ_lo`.
  have hM_bound : ∀ n ω, A n ω / ENNReal.ofReal (T n)
      ≤ (c.missed : ℝ≥0∞) * ENNReal.ofReal ρ_lo := by
    intro n ω
    rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (hT_pos n)).ne' ENNReal.ofReal_ne_top]
    have hsum_le : ∑ r : Fin R, ∑ b ∈ Finset.range (n * qB r), ∑ j ∈ Finset.range (B r), ind r b j ω
        ≤ (R : ℝ≥0∞) * ((n : ℝ≥0∞) * (L : ℝ≥0∞)) := by
      calc _ ≤ ∑ r : Fin R, ∑ _b ∈ Finset.range (n * qB r), ∑ _j ∈ Finset.range (B r), (1 : ℝ≥0∞) := by
            refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun b _ =>
              Finset.sum_le_sum fun j _ => ?_
            unfold ind
            exact Set.indicator_le_self' (fun _ _ => zero_le) _
        _ = ∑ _r : Fin R, ((n : ℝ≥0∞) * (L : ℝ≥0∞)) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_mul,
              mul_assoc]
            rw [← Nat.cast_mul, hqB_mul r]
        _ = (R : ℝ≥0∞) * ((n : ℝ≥0∞) * (L : ℝ≥0∞)) := by
            simp [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    have hRne : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR.ne'
    have hRtop : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
    have hA_le : A n ω ≤ (c.missed : ℝ≥0∞) * ((n : ℝ≥0∞) * (L : ℝ≥0∞)) := by
      calc A n ω ≤ (c.missed : ℝ≥0∞) * ((R : ℝ≥0∞)⁻¹ * ((R : ℝ≥0∞) * ((n : ℝ≥0∞) * (L : ℝ≥0∞)))) :=
            mul_le_mul_right (mul_le_mul_right hsum_le _) _
        _ = (c.missed : ℝ≥0∞) * ((n : ℝ≥0∞) * (L : ℝ≥0∞)) := by
            rw [← mul_assoc ((R : ℝ≥0∞)⁻¹), ENNReal.inv_mul_cancel hRne hRtop, one_mul]
    have hnL_le : (n : ℝ≥0∞) * (L : ℝ≥0∞) ≤ ENNReal.ofReal ρ_lo * ENNReal.ofReal (T n) := by
      rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_natCast L,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg n), ← ENNReal.ofReal_mul hρlo.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : ρ_lo * T n = ρ_lo * (t0Max + 1) + (n : ℝ) * L := by
        simp only [T]
        rw [mul_add, mul_div_cancel₀ _ hρlo.ne']
      have h2 : 0 ≤ ρ_lo * (t0Max + 1) := by positivity
      linarith
    calc A n ω ≤ (c.missed : ℝ≥0∞) * ((n : ℝ≥0∞) * (L : ℝ≥0∞)) := hA_le
      _ ≤ (c.missed : ℝ≥0∞) * (ENNReal.ofReal ρ_lo * ENNReal.ofReal (T n)) :=
          mul_le_mul_right hnL_le _
      _ = (c.missed : ℝ≥0∞) * ENNReal.ofReal ρ_lo * ENNReal.ofReal (T n) := by ring
  -- Almost surely, `|offset (m.host r)| ≤ f.offsetRange` and `D ω` is regular and shaped.
  have hae_off : ∀ᵐ ω ∂P, ∀ r : Fin R, |(D ω).offset (m.host r)| ≤ f.offsetRange := by
    rw [ae_all_iff]
    intro r
    have hunif := hD.offset_law (m.host r)
    have hmem : ∀ᵐ ω ∂P, (D ω).offset (m.host r) ∈ Set.Icc (-f.offsetRange) f.offsetRange := by
      rw [ae_iff]
      have hpre : {ω | (D ω).offset (m.host r) ∉ Set.Icc (-f.offsetRange) f.offsetRange}
          = (fun ω => (D ω).offset (m.host r)) ⁻¹' (Set.Icc (-f.offsetRange) f.offsetRange)ᶜ := rfl
      rw [hpre, ← Measure.map_apply_of_aemeasurable hunif.aemeasurable measurableSet_Icc.compl,
        hunif.map_eq]
      exact (ae_iff.mp (ProbabilityTheory.ae_cond_mem (μ := volume) measurableSet_Icc))
    exact hmem.mono fun ω hω => abs_le.mpr hω
  -- Almost surely, `A n / T n` is at most the missed samples accrued until `T n`, per second.
  have hcost_ae : ∀ᵐ ω ∂P, ∀ n, A n ω / ENNReal.ofReal (T n)
      ≤ ((c.missed : ℝ≥0∞) * (world ω).accruedOutputs
          (fun r k => (missedAt (τ.plays (world ω) lookahead r) k : ℝ≥0∞)) (T n))
        / ENNReal.ofReal (T n) := by
    filter_upwards [hD.ae_regular, hae_off] with ω hreg hoff
    have hw_eq : world ω = drawWorld m f hex (D ω) hreg := (hB ω).eq_drawWorld hex hreg
    have hs := hD.shaped ω
    have hpt : ∀ n, A n ω / ENNReal.ofReal (T n)
        ≤ ((c.missed : ℝ≥0∞) * (world ω).accruedOutputs
            (fun r k => (missedAt (τ.plays (world ω) lookahead r) k : ℝ≥0∞)) (T n))
          / ENNReal.ofReal (T n) := by
      intro n
      refine ENNReal.div_le_div_right (mul_le_mul_right ?_ _) _
      have hout_lt : ∀ r, ∀ k ∈ Finset.range (n * L), ((world ω).speaker r).out k < T n := by
        intro r k hk
        have hk' : k < n * L := Finset.mem_range.mp hk
        rw [hw_eq]
        change (D ω).outAt f r k < T n
        have h0 := hreg.outAt_zero_le_speakerStartMax r (hoff r)
        have hsup : speakerStartMax m f r ≤ t0Max :=
          Finset.le_sup' (speakerStartMax m f) (Finset.mem_univ r)
        have hub := (hreg.outAt_bounds r k).2
        have hkR : (k : ℝ) < (n : ℝ) * L := by exact_mod_cast hk'
        have hdiv : (k : ℝ) / ρ_lo < ((n : ℝ) * L) / ρ_lo := div_lt_div_of_pos_right hkR hρlo
        simp only [T]
        linarith
      have hacc := (world ω).sum_le_accruedOutputs
        (fun r k => (missedAt (τ.plays (world ω) lookahead r) k : ℝ≥0∞))
        (fun _ => Finset.range (n * L)) hout_lt
      refine le_trans (mul_le_mul_right (Finset.sum_le_sum fun r _ => ?_) _) hacc
      -- Re-index `b ∈ range (n * qB r), j ∈ range (B r)` as `k = b * B r + j ∈ range (n * L)`.
      have hnL_eq : n * qB r * B r = n * L := by rw [mul_assoc, hqB_mul r]
      have hsum_eq : ∑ b ∈ Finset.range (n * qB r), ∑ j ∈ Finset.range (B r), ind r b j ω
          = ∑ k ∈ Finset.range (n * L), ind r (k / B r) (k % B r) ω := by
        rw [← Finset.sum_product']
        refine Finset.sum_nbij' (fun p => p.1 * B r + p.2) (fun k => (k / B r, k % B r))
          ?_ ?_ ?_ ?_ ?_
        · rintro ⟨b, j⟩ hp
          simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
          rw [← hnL_eq]
          nlinarith
        · intro k hk
          simp only [Finset.mem_range, Finset.mem_product] at hk ⊢
          rw [← hnL_eq] at hk
          exact ⟨(Nat.div_lt_iff_lt_mul (hBpos r)).mpr hk, Nat.mod_lt k (hBpos r)⟩
        · rintro ⟨b, j⟩ hp
          simp only [Finset.mem_product, Finset.mem_range] at hp
          ext
          · dsimp only
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (hBpos r), Nat.div_eq_of_lt hp.2, Nat.zero_add]
          · dsimp only
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp.2]
        · intro k _
          exact Nat.div_add_mod' k (B r)
        · rintro ⟨b, j⟩ hp
          simp only [Finset.mem_product, Finset.mem_range] at hp
          have hd : (b * B r + j) / B r = b := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (hBpos r), Nat.div_eq_of_lt hp.2, Nat.zero_add]
          have hm' : (b * B r + j) % B r = j := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp.2]
          rw [hd, hm']
      rw [hsum_eq]
      refine Finset.sum_le_sum fun k _ => ?_
      unfold ind
      by_cases hmem : D ω ∈ rxSuffEvent m f r (k / B r) (k % B r)
      · rw [Set.indicator_of_mem (Set.mem_preimage.mpr hmem)]
        have hltB : k % B r < B r := Nat.mod_lt k (hBpos r)
        have hlate := hreg.rxLate_of_mem_rxSuffEvent hs hex hltB hmem
        rw [Nat.div_add_mod' k (B r), ← hw_eq] at hlate
        have hmiss := rxMissAt_le_missedAt m (world ω) (hB ω).speaker_first τ lookahead r k
        have hrx1 : rxMissAt m (world ω) r k = 1 := by
          unfold rxMissAt; exact ite_eq_left hlate
        rw [hrx1] at hmiss
        exact_mod_cast hmiss
      · rw [Set.indicator_of_notMem (show ω ∉ D ⁻¹' rxSuffEvent m f r (k / B r) (k % B r) from hmem)]
        exact zero_le
    exact hpt
  -- Compute `∫⁻ ω, A n ω ∂P` exactly via `Prior.measure_rxSuffEvent`.
  have hmean : ∀ n,
      ∫⁻ ω, A n ω / ENNReal.ofReal (T n) ∂P
        = (n : ℝ≥0∞) / ENNReal.ofReal (T n)
            * ((c.missed : ℝ≥0∞) * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (qB r : ℝ≥0∞) * ∑ j ∈ Finset.range (B r),
                rxSampleMissProb m f r (Real.exp m.clockTolerance * (m.speakerLead r + (j : ℝ) / m.rate)))) := by
    intro n
    have hind_int : ∀ r b j, ∫⁻ ω, ind r b j ω ∂P
        = rxSampleMissProb m f r (Real.exp m.clockTolerance * (m.speakerLead r + (j : ℝ) / m.rate)) := by
      intro r b j
      unfold ind
      have hsm : NullMeasurableSet (D ⁻¹' rxSuffEvent m f r b j) P :=
        hm.nullMeasurable (measurableSet_rxSuffEvent m f r b j)
      rw [lintegral_indicator_const₀ hsm, one_mul]
      exact hD.measure_rxSuffEvent r b j
    have hind_am : ∀ r b j, AEMeasurable (ind r b j) P := fun r b j =>
      aemeasurable_const.indicator₀ (hm.nullMeasurable (measurableSet_rxSuffEvent m f r b j))
    have hA_int : ∫⁻ ω, A n ω ∂P
        = (n : ℝ≥0∞) * ((c.missed : ℝ≥0∞) * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (qB r : ℝ≥0∞) * ∑ j ∈ Finset.range (B r),
            rxSampleMissProb m f r (Real.exp m.clockTolerance * (m.speakerLead r + (j : ℝ) / m.rate)))) := by
      simp only [A]
      rw [lintegral_const_mul' (c.missed : ℝ≥0∞) _ ENNReal.coe_ne_top,
        lintegral_const_mul' ((R : ℝ≥0∞)⁻¹) _ (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hR.ne')),
        lintegral_finsetSum' _ fun r _ =>
          Finset.aemeasurable_fun_sum _ fun b _ => Finset.aemeasurable_fun_sum _ fun j _ => hind_am r b j]
      have hinner : ∀ r : Fin R,
          ∫⁻ ω, ∑ b ∈ Finset.range (n * qB r), ∑ j ∈ Finset.range (B r), ind r b j ω ∂P
            = (n : ℝ≥0∞) * ((qB r : ℝ≥0∞) * ∑ j ∈ Finset.range (B r),
                rxSampleMissProb m f r (Real.exp m.clockTolerance * (m.speakerLead r + (j : ℝ) / m.rate))) := by
        intro r
        rw [lintegral_finsetSum' _ fun b _ => Finset.aemeasurable_fun_sum _ fun j _ => hind_am r b j]
        have hb_eq : ∀ b : ℕ, ∫⁻ ω, ∑ j ∈ Finset.range (B r), ind r b j ω ∂P
            = ∑ j ∈ Finset.range (B r),
                rxSampleMissProb m f r (Real.exp m.clockTolerance * (m.speakerLead r + (j : ℝ) / m.rate)) := by
          intro b
          rw [lintegral_finsetSum' _ fun j _ => hind_am r b j]
          exact Finset.sum_congr rfl fun j _ => hind_int r b j
        simp_rw [hb_eq]
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
      simp_rw [hinner, ← Finset.mul_sum]
      ac_rfl
    have hdiv_eq : (fun ω => A n ω / ENNReal.ofReal (T n))
        = fun ω => A n ω * (ENNReal.ofReal (T n))⁻¹ := funext fun _ => div_eq_mul_inv _ _
    rw [hdiv_eq,
      lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (hT_pos n)).ne'),
      hA_int, div_eq_mul_inv (n : ℝ≥0∞) (ENNReal.ofReal (T n))]
    rw [mul_right_comm]
  -- Pass to the limit under both criteria.
  have hrf := τ.limsup_lintegral_le_leastExpectedCost_of_part (c := c) hT_tendsto
    (M := (c.missed : ℝ≥0∞) * ENNReal.ofReal ρ_lo)
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
    hM_bound (fun ω t => by unfold World.accruedCost; exact le_add_right le_add_self) hcost_ae
  refine le_trans ?_ hrf
  simp_rw [hmean]
  -- Show `(n : ℝ≥0∞) / ENNReal.ofReal (T n) → ENNReal.ofReal (ρ_lo / L)`.
  have hlim_ratio : Tendsto (fun n : ℕ => (n : ℝ≥0∞) / ENNReal.ofReal (T n)) atTop
      (𝓝 (ENNReal.ofReal (ρ_lo / L))) := by
    have hreal : Tendsto (fun n : ℕ => (n : ℝ) / T n) atTop (𝓝 (ρ_lo / L)) := by
      have hrew : ∀ᶠ n : ℕ in atTop,
          (n : ℝ) / T n = (1 : ℝ) / ((t0Max + 1) / (n : ℝ) + L / ρ_lo) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp only [T]
        field_simp [hn0, hρlo.ne']
      refine Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
      have hden : Tendsto (fun n : ℕ => (t0Max + 1) / (n : ℝ) + L / ρ_lo) atTop
          (𝓝 (0 + L / ρ_lo)) :=
        (tendsto_const_div_atTop_nhds_zero_nat (t0Max + 1)).add tendsto_const_nhds
      rw [zero_add] at hden
      have hne : (L : ℝ) / ρ_lo ≠ 0 := (div_pos hLposR hρlo).ne'
      simpa [one_div, inv_div] using hden.inv₀ hne
    have heq : (fun n : ℕ => (n : ℝ≥0∞) / ENNReal.ofReal (T n))
        = fun n : ℕ => ENNReal.ofReal ((n : ℝ) / T n) := funext fun n => by
      rw [ENNReal.ofReal_div_of_pos (hT_pos n), ENNReal.ofReal_natCast]
    rw [heq]
    exact (ENNReal.continuous_ofReal.tendsto _).comp hreal
  set K : ℝ≥0∞ := (c.missed : ℝ≥0∞) * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (qB r : ℝ≥0∞) * ∑ j ∈ Finset.range (B r),
    rxSampleMissProb m f r (Real.exp m.clockTolerance * (m.speakerLead r + (j : ℝ) / m.rate)))
  have hK_ne_top : K ≠ ⊤ := by
    have hprob_le1 : ∀ (r : Fin R) (j : ℕ),
        rxSampleMissProb m f r (Real.exp m.clockTolerance * (m.speakerLead r + (j : ℝ) / m.rate)) ≤ 1 := by
      intro r j
      have := f.deviceJitterLaw_prob (some (m.device r))
      have := f.hostPauseLength_prob (m.host r)
      have _ : IsProbabilityMeasure
          (GenerativeWorld.cellsLaw (Real.toNNReal (f.hostPauseRate (m.host r)))
            (f.hostPauseLength (m.host r))) := by
        unfold GenerativeWorld.cellsLaw
        infer_instance
      calc rxSampleMissProb m f r _
          ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂(f.deviceJitterLaw (some (m.device r))) :=
            lintegral_mono fun _ => prob_le_one
        _ = 1 := by rw [lintegral_const, measure_univ, mul_one]
    have hsum_top : ∑ r : Fin R, (qB r : ℝ≥0∞) * ∑ j ∈ Finset.range (B r),
        rxSampleMissProb m f r (Real.exp m.clockTolerance * (m.speakerLead r + (j : ℝ) / m.rate)) ≠ ⊤ :=
      ne_top_of_le_ne_top (by
        have h1 : ∑ r : Fin R, (qB r : ℝ≥0∞) * ∑ _j ∈ Finset.range (B r), (1 : ℝ≥0∞)
            = (R : ℝ≥0∞) * (L : ℝ≥0∞) := by
          have hterm : ∀ r : Fin R, (qB r : ℝ≥0∞) * ∑ _j ∈ Finset.range (B r), (1 : ℝ≥0∞) = (L : ℝ≥0∞) := by
            intro r
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
            rw [← Nat.cast_mul, hqB_mul r]
          simp_rw [hterm]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [h1]; exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _))
        (Finset.sum_le_sum fun r _ => mul_le_mul_right (Finset.sum_le_sum fun j _ => hprob_le1 r j) _)
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hR.ne')) hsum_top)
  have hlim_prod : Tendsto (fun n : ℕ => (n : ℝ≥0∞) / ENNReal.ofReal (T n) * K) atTop
      (𝓝 (ENNReal.ofReal (ρ_lo / L) * K)) :=
    ENNReal.Tendsto.mul_const hlim_ratio (Or.inr hK_ne_top)
  rw [hlim_prod.limsup_eq]
  -- `ENNReal.ofReal (ρ_lo / L) * K = rxXrunFloor m f c`.
  apply le_of_eq
  unfold rxXrunFloor rxXrunRateLower
  simp only [K]
  have hpush : ENNReal.ofReal (ρ_lo / L) * ((c.missed : ℝ≥0∞) * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
        (qB r : ℝ≥0∞) * ∑ j ∈ Finset.range (B r),
          rxSampleMissProb m f r (Real.exp m.clockTolerance * (m.speakerLead r + (j : ℝ) / m.rate))))
      = (c.missed : ℝ≥0∞) * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
          (ENNReal.ofReal (ρ_lo / L) * (qB r : ℝ≥0∞)) * ∑ j ∈ Finset.range (B r),
            rxSampleMissProb m f r (Real.exp m.clockTolerance * (m.speakerLead r + (j : ℝ) / m.rate))) := by
    rw [Finset.mul_sum]
    have h1 : ∀ r : Fin R,
        ENNReal.ofReal (ρ_lo / L) * ((qB r : ℝ≥0∞) * ∑ j ∈ Finset.range (B r),
            rxSampleMissProb m f r (Real.exp m.clockTolerance * (m.speakerLead r + (j : ℝ) / m.rate)))
          = (ENNReal.ofReal (ρ_lo / L) * (qB r : ℝ≥0∞)) * ∑ j ∈ Finset.range (B r),
              rxSampleMissProb m f r (Real.exp m.clockTolerance * (m.speakerLead r + (j : ℝ) / m.rate)) :=
      fun _ => (mul_assoc _ _ _).symm
    have h2 : ∑ r : Fin R, ENNReal.ofReal (ρ_lo / L) * ((qB r : ℝ≥0∞) * ∑ j ∈ Finset.range (B r),
            rxSampleMissProb m f r (Real.exp m.clockTolerance * (m.speakerLead r + (j : ℝ) / m.rate)))
        = ENNReal.ofReal (ρ_lo / L) * ∑ r : Fin R, (qB r : ℝ≥0∞) * ∑ j ∈ Finset.range (B r),
            rxSampleMissProb m f r (Real.exp m.clockTolerance * (m.speakerLead r + (j : ℝ) / m.rate)) :=
      (Finset.mul_sum _ _ _).symm
    rw [← Finset.mul_sum]
    simp_rw [← h1]
    rw [h2]
    ac_rfl
  rw [hpush]
  congr 2
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  rw [← ENNReal.ofReal_natCast (qB r), ← ENNReal.ofReal_mul (div_nonneg hρlo.le hLposR.le)]
  congr 1
  have hqB_real : (qB r : ℝ) * (B r : ℝ) = (L : ℝ) := by exact_mod_cast hqB_mul r
  have hBr_pos : (0 : ℝ) < B r := by exact_mod_cast hBpos r
  change ρ_lo / (B r : ℝ) = ρ_lo / (L : ℝ) * (qB r : ℝ)
  rw [div_mul_eq_mul_div, div_eq_div_iff hBr_pos.ne' hLposR.ne', mul_assoc ρ_lo, hqB_real]

end Unisono.Spec.StreamingWorld
