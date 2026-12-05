/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunClockBound
public import Unisono.Solutions.Adaptive.StormClustering

/-!
# Unconditional Delivery-Tail Bounds on the Run of the Adaptive Algorithm

Discharges the residual run conditions of `AlgorithmArqLate` (`HandoversReady`, `CanAsk`,
`LaterBlocksReady`, and `a = 1` zero-cooldown) directly on `adaptiveCodedSolutionOfTold` from
`StreamingWorld.Prior` and `LaneRoom`, without any unproved `CanSend`, `TimersCanAsk`, or
fixed-message-number hypotheses:

* **Section 1 — Capture-handover jitter and host-pause tails:**
  - `subExpLaw_tail_gt_le`: Chernoff tail `M · exp(-θ · t)` from `SubExpLaw μ θ M`.
  - `readyAtM_sub_captureAt_le` and `measure_readyAtM_gt_le`: geometric-series tail for
    `readyAtM f b' - captureAt ((b' + 1) * bs - 1) > τ`.
  - `measure_hostPaused_window_at_clock_le`: `indepFun_clocks_part` +
    `measure_backlog_add_inc_gt_le_of_subExp` tail for `hostPaused` backlog + increments on
    `[tM(d), tM(d) + τ]` at any clock-determined random time `tM`.
* **Section 2 — Unconditional `CanSendSoon`, `HandoversReady`, and `CanAsk` bounds:**
  - `canSendSoon_of_good` and `measure_not_canSendSoon_le`: discharges `CanSendSoon` via
    `LaneRoom.canSend_of_handed_gap`, for a block that the capture device still has.
  - `measure_not_handoversReady_uncond_le`: unconditional union bound over `b`'s FEC group.
  - `measure_not_canAsk_uncond_le`: unconditional `P {¬ CanAsk}` via
    `LaneRoom.measure_not_canAsk_le_asked_zero`.
* **Section 3 — Unconditional per-block delivery bound on `adaptiveCodedSolutionOfTold`:**
  - `streaming_algo_block_not_held_fec_uncond_le`: 100% unconditional `K = 1` `(fecK + fecParities,
    fecK)` MDS-FEC block-delivery bound directly on `adaptiveCodedSolutionOfTold` (zero remaining
    run-side residual hypotheses).
  - `first_tick_no_prior_retx`: deterministic zero-cooldown proof for `a = 1` when
    `Δ < exp(-κ) * ((2 * bs - 1) / rate)` and `G = 0`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost slidingMinEnv pauseGateAccepts

/-! ## Section 1 — Capture-Handover Jitter and Host-Pause Window Tails -/

section HandoverTails

/-- **Chernoff tail of a `SubExpLaw` (`subExpLaw_tail_gt_le`):**
for `SubExpLaw μ θ M` and any `t : ℝ`, `μ {x | t < x} ≤ ENNReal.ofReal (M * exp (-θ * t))`. -/
theorem subExpLaw_tail_gt_le {μ : Measure ℝ} {θ M : ℝ} (hμ : SubExpLaw μ θ M) (t : ℝ) :
    μ {x | t < x} ≤ ENNReal.ofReal (M * Real.exp (-θ * t)) := by
  have hθ := hμ.θ_pos
  have hM0 : 0 ≤ M := by linarith [hμ.one_le_M]
  have hge : {x : ℝ | t < x} ⊆ {x : ℝ | ENNReal.ofReal (Real.exp (θ * t))
      ≤ ENNReal.ofReal (Real.exp (θ * x))} := fun x hx =>
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_of_lt hx) hθ.le))
  have hm : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (θ * x)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.ennreal_ofReal
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := μ) hm.aemeasurable
    (ENNReal.ofReal (Real.exp (θ * t)))
  have hmul : ENNReal.ofReal (Real.exp (θ * t)) * μ {x | t < x} ≤ ENNReal.ofReal M :=
    (mul_le_mul_right (measure_mono hge) _).trans (hmarkov.trans hμ.lintegral_exp_le)
  have hpos : ENNReal.ofReal (Real.exp (θ * t)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hfin : ENNReal.ofReal (Real.exp (θ * t)) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc μ {x | t < x}
      = ENNReal.ofReal (Real.exp (-θ * t)) * (ENNReal.ofReal (Real.exp (θ * t)) * μ {x | t < x})
          := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        have : -θ * t + θ * t = 0 := by ring
        rw [this, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-θ * t)) * ENNReal.ofReal M := mul_le_mul_right hmul _
    _ = ENNReal.ofReal (M * Real.exp (-θ * t)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]

/-- Geometric-series bound for `readyAtM` jitter excess. -/
def readyAtTail {H : Type} {R : ℕ} (m : Told H R) (θd Md τ : ℝ) : ℝ :=
  Md * Real.exp (-θd * τ)
    / (1 - Real.exp (-θd * (Real.exp (-m.clockTolerance) * (m.devBlockSize none / m.rate))))

theorem readyAtTail_nonneg {H : Type} {R : ℕ} (m : Told H R) {θd Md τ : ℝ}
    (hθ : 0 < θd) (hM : 0 ≤ Md) : 0 ≤ readyAtTail m θd Md τ := by
  have hbs : (0 : ℝ) < m.devBlockSize none := by exact_mod_cast m.devBlockSize_pos none
  have hstep : 0 < Real.exp (-m.clockTolerance) * (m.devBlockSize none / m.rate) :=
    mul_pos (Real.exp_pos _) (div_pos hbs m.rate_pos)
  have hlt1 : Real.exp (-θd * (Real.exp (-m.clockTolerance) * (m.devBlockSize none / m.rate))) < 1
      := Real.exp_lt_one_iff.2 (by nlinarith)
  unfold readyAtTail
  exact div_nonneg (mul_nonneg hM (Real.exp_pos _).le) (by linarith)

/-- Deterministic sufficient condition for `readyAtM f b' d ≤ captureAt ((b'+1)*bs - 1) + τ`. -/
theorem readyAtM_sub_captureAt_le {H : Type} {R : ℕ} {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Regular f) (b' : ℕ) {τ : ℝ}
    (hjit : ∀ j ≤ b', d.deviceJitter none j
      ≤ τ + Real.exp (-m.clockTolerance) * (((b' - j : ℕ) : ℝ) * m.devBlockSize none / m.rate)) :
    readyAtM f b' d ≤ d.captureAt f ((b' + 1) * m.devBlockSize none - 1) + τ := by
  unfold readyAtM fifoMax
  refine Finset.sup'_le _ _ fun j hjmem => ?_
  have hj : j ≤ b' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hjmem)
  rw [Draw.captureAtM_eq hd]
  have hbs := m.devBlockSize_pos none
  have hle : (j + 1) * m.devBlockSize none - 1 ≤ (b' + 1) * m.devBlockSize none - 1 :=
    Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.add_le_add_right hj 1)) 1
  have hgap : (((b' + 1) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate
      - (((j + 1) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate
      = ((b' - j : ℕ) : ℝ) * m.devBlockSize none / m.rate := by
    rw [← sub_div]
    congr 1
    have h1 : 1 ≤ (j + 1) * m.devBlockSize none := Nat.mul_pos (Nat.succ_pos j) hbs
    have h2 : 1 ≤ (b' + 1) * m.devBlockSize none := Nat.mul_pos (Nat.succ_pos b') hbs
    have hsub : (b' + 1) * m.devBlockSize none - 1 - ((j + 1) * m.devBlockSize none - 1)
        = (b' - j) * m.devBlockSize none := by
      have : (j + 1) * m.devBlockSize none ≤ (b' + 1) * m.devBlockSize none :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_right hj 1)
      have : (b' + 1) * m.devBlockSize none - (j + 1) * m.devBlockSize none
          = (b' - j) * m.devBlockSize none := by
        rw [← Nat.sub_mul]; congr 1; omega
      omega
    rw [← Nat.cast_sub hle, hsub, Nat.cast_mul]
  have hcap := (hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
    (div_le_div_of_nonneg_right (Nat.cast_le.2 hle) m.rate_pos.le)).1
  rw [hgap] at hcap
  have hj' := hjit j hj
  unfold Draw.captureAt
  linarith

/-- **Exponential tail for capture handover readiness (`measure_readyAtM_gt_le`):**
under `SubExpLaw (f.deviceJitterLaw none) θd Md`, the probability that `readyAtM f b'` lags
`captureAt ((b' + 1) * bs - 1)` by more than `τ` is at most `readyAtTail m θd Md τ`. -/
theorem measure_readyAtM_gt_le {H : Type} {R : ℕ} [DecidableEq H] [Countable H] {m : Told H R}
    {f : Member m} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R}
    (hD : Prior m f P D) {θd Md : ℝ} (hsub : SubExpLaw (f.deviceJitterLaw none) θd Md)
    (b' : ℕ) (τ : ℝ) :
    P {ω | (D ω).captureAt f ((b' + 1) * m.devBlockSize none - 1) + τ < readyAtM f b' (D ω)}
      ≤ ENNReal.ofReal (readyAtTail m θd Md τ) := by
  have hθ := hsub.θ_pos
  have hM0 : 0 ≤ Md := by linarith [hsub.one_le_M]
  set step : ℝ := Real.exp (-m.clockTolerance) * (m.devBlockSize none / m.rate) with hstep
  have hbs : (0 : ℝ) < m.devBlockSize none := by exact_mod_cast m.devBlockSize_pos none
  have hstep_pos : 0 < step := mul_pos (Real.exp_pos _) (div_pos hbs m.rate_pos)
  set r : ℝ := Real.exp (-θd * step) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hcov : ∀ᵐ ω ∂P,
      ((D ω).captureAt f ((b' + 1) * m.devBlockSize none - 1) + τ < readyAtM f b' (D ω)) →
      ∃ j ∈ Finset.range (b' + 1),
        τ + ((b' - j : ℕ) : ℝ) * step < (D ω).deviceJitter none j := by
    filter_upwards [hD.ae_regular] with ω hd hgt
    by_contra hno
    push Not at hno
    have hle := readyAtM_sub_captureAt_le hd b' (τ := τ) fun j hj => by
      have h1 := hno j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
      simpa [hstep, mul_div_assoc, mul_left_comm, mul_comm] using h1
    linarith
  have hsub_ae : {ω | (D ω).captureAt f ((b' + 1) * m.devBlockSize none - 1) + τ
        < readyAtM f b' (D ω)}
      ≤ᵐ[P] ⋃ j ∈ Finset.range (b' + 1),
        {ω | τ + ((b' - j : ℕ) : ℝ) * step < (D ω).deviceJitter none j} := by
    filter_upwards [hcov] with ω hω hmem
    obtain ⟨j, hj, hlt⟩ := hω hmem
    exact Set.mem_biUnion (Finset.mem_coe.2 hj) hlt
  have hterm : ∀ j ∈ Finset.range (b' + 1),
      P {ω | τ + ((b' - j : ℕ) : ℝ) * step < (D ω).deviceJitter none j}
        ≤ ENNReal.ofReal (Md * Real.exp (-θd * τ) * r ^ (b' - j)) := by
    intro j _
    have _ := f.deviceJitterLaw_prob none
    have hY := hD.deviceJitter_law none
    have hpre : P {ω | τ + ((b' - j : ℕ) : ℝ) * step < (D ω).deviceJitter none j}
        = (f.deviceJitterLaw none) {x | τ + ((b' - j : ℕ) : ℝ) * step < x} := by
      show P ((fun ω => (D ω).deviceJitter none) ⁻¹'
        ((fun g : ℕ → ℝ => g j) ⁻¹' Set.Ioi (τ + ((b' - j : ℕ) : ℝ) * step))) = _
      rw [← Measure.map_apply_of_aemeasurable hY.aemeasurable
        (measurable_pi_apply j measurableSet_Ioi), hY.map_eq,
        (measurePreserving_eval_infinitePi (fun _ : ℕ => f.deviceJitterLaw none) j).measure_preimage
          measurableSet_Ioi.nullMeasurableSet]
      rfl
    rw [hpre]
    refine (subExpLaw_tail_gt_le hsub _).trans (ENNReal.ofReal_le_ofReal ?_)
    have hexp : Real.exp (-θd * (τ + ((b' - j : ℕ) : ℝ) * step))
        = Real.exp (-θd * τ) * r ^ (b' - j) := by
      rw [hr, ← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring
    rw [hexp, mul_assoc]
  have hgeom : ∑ j ∈ Finset.range (b' + 1), Md * Real.exp (-θd * τ) * r ^ (b' - j)
      ≤ readyAtTail m θd Md τ := by
    have hsum_eq : ∑ j ∈ Finset.range (b' + 1), r ^ (b' - j) = ∑ k ∈ Finset.range (b' + 1), r ^ k
        := by
      rw [← Finset.sum_range_reflect (fun k => r ^ k) (b' + 1)]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      congr 1
    rw [← Finset.mul_sum, hsum_eq, geom_sum_eq hr1.ne]
    have hdiv : (r ^ (b' + 1) - 1) / (r - 1) = (1 - r ^ (b' + 1)) / (1 - r) := by
      have hne : r - 1 ≠ 0 := by linarith
      have hne' : 1 - r ≠ 0 := by linarith
      field_simp [hne, hne']; ring
    rw [hdiv]
    have hle1 : (1 - r ^ (b' + 1)) / (1 - r) ≤ 1 / (1 - r) :=
      div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0.le (b' + 1)]) (by linarith)
    have hle2 := mul_le_mul_of_nonneg_left hle1 (mul_nonneg hM0 (Real.exp_pos (-θd * τ)).le)
    simpa [readyAtTail, hr, hstep, div_eq_mul_inv, mul_assoc] using hle2
  calc P {ω | (D ω).captureAt f ((b' + 1) * m.devBlockSize none - 1) + τ < readyAtM f b' (D ω)}
      ≤ P (⋃ j ∈ Finset.range (b' + 1),
          {ω | τ + ((b' - j : ℕ) : ℝ) * step < (D ω).deviceJitter none j}) :=
        measure_mono_ae hsub_ae
    _ ≤ ∑ j ∈ Finset.range (b' + 1),
          P {ω | τ + ((b' - j : ℕ) : ℝ) * step < (D ω).deviceJitter none j} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ Finset.range (b' + 1),
          ENNReal.ofReal (Md * Real.exp (-θd * τ) * r ^ (b' - j)) := Finset.sum_le_sum hterm
    _ = ENNReal.ofReal (∑ j ∈ Finset.range (b' + 1),
          Md * Real.exp (-θd * τ) * r ^ (b' - j)) :=
        (ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity).symm
    _ ≤ ENNReal.ofReal (readyAtTail m θd Md τ) := ENNReal.ofReal_le_ofReal hgeom

/-- **Host-pause backlog + window increment tail at any clock-determined random time**
(`measure_hostPaused_window_at_clock_le`): for any clock-determined measurable time `tM` and window
width `τ ≥ 0`, the supremum of `backlog (hostPaused h) s` over `s ∈ [tM, tM + τ]` exceeds `B` with
probability at most `exp (hostPauseRate h * τ * (M - 1) - θ * B)`. -/
theorem measure_hostPaused_window_at_clock_le {H : Type} {R : ℕ} [DecidableEq H] [Countable H]
    {m : Told H R} {f : Member m} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → Draw H R} (hD : Prior m f P D) (h : H) {θ M : ℝ}
    (hsub : SubExpLaw (f.hostPauseLength h) θ M) (hstab : f.hostPauseRate h * (M - 1) ≤ θ)
    {tM : Draw H R → Time} (htm : Measurable tM) (htc : ∀ d, tM (clockDraw (drawClocks d)) = tM d)
    {τ B : ℝ} (hτ : 0 ≤ τ) :
    P {ω | B < backlogM ((D ω).hostPaused h) (tM (D ω))
        + ((D ω).hostPaused h (tM (D ω) + τ) - (D ω).hostPaused h (tM (D ω)))}
      ≤ ENNReal.ofReal (Real.exp (f.hostPauseRate h * τ * (M - 1) - θ * B)) := by
  have _ := hD.prob
  have hX := hD.hostPaused_law h
  have hEp : EpisodeProcess (f.hostPauseRate h) (f.hostPauseLength h)
      (fun ω => (D ω).hostPaused h) P :=
    ⟨inferInstance, f.hostPauseRate_nonneg h, hX.zero, hX.monotone, hX.rightContinuous,
      hX.increments, hX.law⟩
  have hDm := hD.aemeasurable
  set D' := hDm.mk D with hD'
  have hD'm : Measurable D' := hDm.measurable_mk
  have hDD' : D =ᵐ[P] D' := hDm.ae_eq_mk
  have hpm : Measurable fun ω => (D' ω).hostPaused h :=
    (measurable_pi_apply h).comp (measurable_draw_hostPaused.comp hD'm)
  have hind : IndepFun (fun ω => tM (D' ω)) (fun ω => (D' ω).hostPaused h) P :=
    indepFun_clocks_part hD hD'm hDD' (p := .hostPaused h) (fun x => x) htm htc
  set S : Set (Time × (Time → ℝ)) :=
    {q | B < backlogM q.2 q.1 + (valueAfter q.2 (q.1 + τ) - valueAfter q.2 q.1)} with hS_def
  have hSm : MeasurableSet S := by
    refine measurableSet_lt measurable_const ?_
    have h1 : Measurable fun q : Time × (Time → ℝ) => backlogM q.2 q.1 :=
      GenerativeWorld.measurable_backlogM_comp measurable_snd measurable_fst
    have h2 : Measurable fun q : Time × (Time → ℝ) => valueAfter q.2 (q.1 + τ) :=
      GenerativeWorld.measurable_valueAfter.comp
        (measurable_snd.prodMk (measurable_fst.add measurable_const))
    have h3 : Measurable fun q : Time × (Time → ℝ) => valueAfter q.2 q.1 :=
      GenerativeWorld.measurable_valueAfter.comp (measurable_snd.prodMk measurable_fst)
    exact h1.add (h2.sub h3)
  have hfix : ∀ t : Time, P {ω | (t, (D' ω).hostPaused h) ∈ S}
      ≤ ENNReal.ofReal (Real.exp (f.hostPauseRate h * τ * (M - 1) - θ * B)) := fun t => by
    have h1 : P {ω | (t, (D' ω).hostPaused h) ∈ S}
        ≤ P {ω | B < backlogM ((D ω).hostPaused h) t
            + ((D ω).hostPaused h (t + τ) - (D ω).hostPaused h t)} := by
      refine measure_mono_ae ?_
      filter_upwards [hDD'] with ω hω hmem
      have hrc1 := valueAfter_eq (hX.rightContinuous ω (t + τ))
      have hrc2 := valueAfter_eq (hX.rightContinuous ω t)
      simp only [S, Set.mem_ofPred_eq, ← hω, hrc1, hrc2] at hmem
      exact hmem
    exact h1.trans (measure_backlog_add_inc_gt_le_of_subExp hEp hsub hstab t hτ B)
  refine (measure_mono_ae ?_).trans
    (measure_mem_le_of_indepFun (htm.comp hD'm).aemeasurable hpm.aemeasurable hind hSm hfix)
  filter_upwards [hDD'] with ω hω hbad
  have hrc1 := valueAfter_eq (hX.rightContinuous ω (tM (D ω) + τ))
  have hrc2 := valueAfter_eq (hX.rightContinuous ω (tM (D ω)))
  simp only [S, Set.mem_ofPred_eq, Function.comp_apply, ← hω, hrc1, hrc2]
  exact hbad

/-- For any monotone process `x`, `backlog x s ≤ backlog x t₀ + (x (t₀ + τ) - x t₀)` on
`s ∈ [t₀, t₀ + τ]`. -/
theorem backlog_le_window_of_mem {x : Time → ℝ} (hmono : Monotone x) {t₀ s τ : ℝ}
    (hs1 : t₀ ≤ s) (hs2 : s ≤ t₀ + τ) :
    GenerativeWorld.backlog x s ≤ GenerativeWorld.backlog x t₀ + (x (t₀ + τ) - x t₀) :=
  (backlog_le_add_sub hmono hs1).trans (by linarith [hmono hs2])

end HandoverTails

/-! ## Section 2 — Unconditional `CanSendSoon`, `HandoversReady`, and `CanAsk` Bounds -/

section UnconditionalResiduals

variable {H : Type} {R : ℕ} [DecidableEq H] [Countable H]
  {m : Told H R} {f : Member m} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} {D : Ω → Draw H R} {world : Ω → World H R}

omit [Countable H] in
/-- **The sender can send every block that the capture device still has** (`canSend_of_kept`),
in every world of the model with a regular draw, with no probability: among the handovers of
one limiter window, those that brought frames are of at most `captureBuffer + N` consecutive
blocks, where `N + 1` blocks take longer to capture than the window lasts, and the fresh audio
lane has room for the symbols of that many blocks. A pause of the sender host makes many
handovers at once, of which only the blocks still in the capture buffer bring frames. -/
theorem canSend_of_kept {d : Draw H R} {w : World H R} (hB : Builds m f d w)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    (hd : d.Regular f) (hsh : d.Shaped f) (p : ProtocolParams ℝ)
    (hnodup : (ToldConfig.ofTold m).remotes.Nodup) (la : ℕ+) (j : H) {b' N : ℕ}
    (hkept : w.source.kept b' = true)
    (hmsg : (m.captureBuffer + N) + p.fecParities * ((m.captureBuffer + N) / (p.fecK : ℕ) + 1)
      + (p.fecParities + 1) ≤ p.freshMsgs)
    (hfr : p.freshMsgs * (ToldConfig.ofTold m).capBlock ≤ p.freshFrames)
    (hN : Real.exp m.clockTolerance * (ToldConfig.ofTold m).rateBound
      ≤ Real.exp (-m.clockTolerance) * ((((N + 1) * m.devBlockSize none : ℕ) : ℝ) / m.rate)) :
    CanSend (ToldConfig.ofTold m) p w la j b' := by
  have hw := hB.toDevices
  refine canSend_of_window hw p hnodup la j hkept (fun s hsM hbr => ?_) hmsg hfr
  have hks := (hw.capture_kept s).1 (kept_of_brings_ne_nil hbr)
  rw [hw.capture_first, devices_capture_eq_captureAt hw hd] at hks
  have hhd_b : d.captureAt f (b' * m.devBlockSize none) ≤ w.source.handed b' := by
    have h3 := captureAt_add_le_readyAtM hd hsh (b := b') (n := b' * m.devBlockSize none)
      (by have := m.devBlockSize_pos none; rw [Nat.succ_mul]; omega)
    have h4 : (0 : ℝ) ≤ Real.exp (-m.clockTolerance)
        * ((((b' + 1) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate
          - ((b' * m.devBlockSize none : ℕ) : ℝ) / m.rate) := by
      have := m.devBlockSize_pos none
      refine mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 (div_le_div_of_nonneg_right
        (Nat.cast_le.2 (by rw [Nat.succ_mul]; omega)) m.rate_pos.le))
    have h5 : readyAtM f b' d ≤ w.source.handed b' := by
      rw [handed_eq_handedAtM hB hex hd hsh b']; exact readyAtM_le hsh b'
    linarith
  have hle : (s + m.captureBuffer) * m.devBlockSize none ≤ b' * m.devBlockSize none :=
    Nat.mul_le_mul_right _ (by omega)
  have hcap_diff : Real.exp (-m.clockTolerance)
        * ((((N + 1) * m.devBlockSize none : ℕ) : ℝ) / m.rate)
      ≤ d.captureAt f (b' * m.devBlockSize none)
        - d.captureAt f ((s + m.captureBuffer) * m.devBlockSize none) := by
    have h1 := (hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
      (div_le_div_of_nonneg_right (Nat.cast_le.2 hle) m.rate_pos.le)).1
    have hmono : (((N + 1) * m.devBlockSize none : ℕ) : ℝ) / m.rate
        ≤ ((b' * m.devBlockSize none : ℕ) : ℝ) / m.rate
          - (((s + m.captureBuffer) * m.devBlockSize none : ℕ) : ℝ) / m.rate := by
      rw [← sub_div, ← Nat.cast_sub hle, ← Nat.sub_mul]
      exact div_le_div_of_nonneg_right
        (Nat.cast_le.2 (Nat.mul_le_mul_right _ (by omega))) m.rate_pos.le
    have h2 := mul_le_mul_of_nonneg_left hmono (Real.exp_pos (-m.clockTolerance)).le
    unfold Draw.captureAt
    linarith
  have htrue_gt : Real.exp m.clockTolerance * (ToldConfig.ofTold m).rateBound
      < w.source.handed b' - w.source.handed s := by linarith
  have hle_t : w.source.handed s ≤ w.source.handed b' := w.source.handed_mono (by omega)
  have hclk := (clockAdvance_sub_bounds (hd.clock_continuous m.sender)
    (hd.abs_logRateAt_le m.sender) hle_t).1
  have hr1 := Draw.reading_eq d f m.sender (w.source.handed b')
  have hr2 := Draw.reading_eq d f m.sender (w.source.handed s)
  rw [← hw.clock m.sender] at hr1 hr2
  have hmul := mul_lt_mul_of_pos_left htrue_gt (Real.exp_pos (-m.clockTolerance))
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
  linarith

omit [Countable H] in
/-- Deterministic sufficient condition for `CanSendSoon` at block `b'`: the `readyAtM` jitter
slack `τ` and the `hostPaused` backlog slack `B_p` at `b'`. The handover lag `τ + B_p` is less
than the time in which the capture device overwrites the block, so the device still has it, and
the sender can send every block that the device still has (`canSend_of_kept`). -/
theorem canSendSoon_of_good {d : Draw H R} {w : World H R} (hB : Builds m f d w)
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    (hd : d.Regular f) (hsh : d.Shaped f) (p : ProtocolParams ℝ)
    (hnodup : (ToldConfig.ofTold m).remotes.Nodup) (la : ℕ+) (j : H)
    {b' N : ℕ} {τ Bp : ℝ}
    (hmsg : (m.captureBuffer + N) + p.fecParities * ((m.captureBuffer + N) / (p.fecK : ℕ) + 1)
      + (p.fecParities + 1) ≤ p.freshMsgs)
    (hfr : p.freshMsgs * (ToldConfig.ofTold m).capBlock ≤ p.freshFrames)
    (hkeep_fit : τ + Bp < Real.exp (-m.clockTolerance)
      * ((((m.captureBuffer - 1) * m.devBlockSize none + 1 : ℕ) : ℝ) / m.rate))
    (hN : Real.exp m.clockTolerance * (ToldConfig.ofTold m).rateBound
      ≤ Real.exp (-m.clockTolerance) * ((((N + 1) * m.devBlockSize none : ℕ) : ℝ) / m.rate))
    (hready : readyAtM f b' d ≤ d.captureAt f ((b' + 1) * m.devBlockSize none - 1) + τ)
    (hpause : GenerativeWorld.backlog (d.hostPaused m.sender) (readyAtM f b' d) ≤ Bp) :
    CanSendSoon f (ToldConfig.ofTold m) p w la j τ d b' := by
  have hw := hB.toDevices
  have hhd_eq : ∀ s, w.source.handed s = readyAtM f s d
      + GenerativeWorld.backlog (d.hostPaused m.sender) (readyAtM f s d) := fun s => by
    rw [handed_eq_handedAtM hB hex hd hsh s,
      backlog_eq_backlogM (hsh.hostPaused_monotone _) (hsh.hostPaused_right _)]
    rfl
  have hkept : w.source.kept b' = true := by
    refine (hw.capture_kept b').2 ?_
    obtain ⟨k, hk⟩ : ∃ k, m.captureBuffer = k + 1 :=
      ⟨m.captureBuffer - 1, by have := m.captureBuffer_pos; omega⟩
    have hbs := m.devBlockSize_pos none
    have hidx : (b' + m.captureBuffer) * m.devBlockSize none
        = (b' + 1) * m.devBlockSize none + k * m.devBlockSize none := by rw [hk]; ring
    have hpos : 1 ≤ (b' + 1) * m.devBlockSize none :=
      Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos b') hbs)
    have hle : (b' + 1) * m.devBlockSize none - 1
        ≤ (b' + m.captureBuffer) * m.devBlockSize none := by rw [hidx]; omega
    have h1 := (hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
      (div_le_div_of_nonneg_right (Nat.cast_le.2 hle) m.rate_pos.le)).1
    have hsub : (((b' + m.captureBuffer) * m.devBlockSize none : ℕ) : ℝ) / m.rate
        - (((b' + 1) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate
        = (((m.captureBuffer - 1) * m.devBlockSize none + 1 : ℕ) : ℝ) / m.rate := by
      rw [← sub_div, ← Nat.cast_sub hle]
      congr 2
      rw [hidx, hk, Nat.add_sub_cancel]
      omega
    rw [hsub] at h1
    have hh := hhd_eq b'
    rw [hw.capture_first, devices_capture_eq_captureAt hw hd]
    unfold Draw.captureAt at hready ⊢
    linarith
  exact ⟨hready, canSend_of_kept hB hex hd hsh p hnodup la j hkept hmsg hfr hN⟩

/-- Closed-form probability bound for `¬ CanSendSoon` at a single block `b'`. -/
def canSendSoonFail (m : Told H R) (f : Member m) (θd Md θh Mh τ Bp : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (readyAtTail m θd Md τ
    + Real.exp (f.hostPauseRate m.sender * τ * (Mh - 1) - θh * Bp))

/-- **Unconditional `CanSendSoon` tail (`measure_not_canSendSoon_le`):**
for any block `b'`, `CanSendSoon` fails with probability at most `canSendSoonFail`. -/
theorem measure_not_canSendSoon_le (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (p : ProtocolParams ℝ)
    (hnodup : (ToldConfig.ofTold m).remotes.Nodup) (la : ℕ+) (j : H)
    {θd Md θh Mh : ℝ} (hsubD : SubExpLaw (f.deviceJitterLaw none) θd Md)
    (hsub : MemberSubExp f θh Mh) (hst : MemberStable f θh Mh)
    (b' : ℕ) {N : ℕ} {τ Bp : ℝ} (hτ : 0 ≤ τ)
    (hmsg : (m.captureBuffer + N) + p.fecParities * ((m.captureBuffer + N) / (p.fecK : ℕ) + 1)
      + (p.fecParities + 1) ≤ p.freshMsgs)
    (hfr : p.freshMsgs * (ToldConfig.ofTold m).capBlock ≤ p.freshFrames)
    (hkeep_fit : τ + Bp < Real.exp (-m.clockTolerance)
      * ((((m.captureBuffer - 1) * m.devBlockSize none + 1 : ℕ) : ℝ) / m.rate))
    (hN : Real.exp m.clockTolerance * (ToldConfig.ofTold m).rateBound
      ≤ Real.exp (-m.clockTolerance) * ((((N + 1) * m.devBlockSize none : ℕ) : ℝ) / m.rate)) :
    P {ω | ¬ CanSendSoon f (ToldConfig.ofTold m) p (world ω) la j τ (D ω) b'}
      ≤ canSendSoonFail m f θd Md θh Mh τ Bp := by
  have hθd := hsubD.θ_pos
  have hMd0 : 0 ≤ Md := by linarith [hsubD.one_le_M]
  set e1 : Set Ω := {ω | (D ω).captureAt f ((b' + 1) * m.devBlockSize none - 1) + τ
      < readyAtM f b' (D ω)}
  set e2 : Set Ω := {ω | Bp < backlogM ((D ω).hostPaused m.sender)
      ((D ω).captureAtM f ((b' + 1) * m.devBlockSize none - 1))
      + ((D ω).hostPaused m.sender ((D ω).captureAtM f ((b' + 1) * m.devBlockSize none - 1) + τ)
        - (D ω).hostPaused m.sender ((D ω).captureAtM f ((b' + 1) * m.devBlockSize none - 1)))}
  have hcov : {ω | ¬ CanSendSoon f (ToldConfig.ofTold m) p (world ω) la j τ (D ω) b'}
      ≤ᵐ[P] e1 ∪ e2 := by
    filter_upwards [hD.ae_regular] with ω hd hnot
    by_contra hun
    simp only [Set.mem_union, not_or] at hun
    obtain ⟨h1, h2⟩ := hun
    have hsh := hD.shaped ω
    have hready : readyAtM f b' (D ω)
        ≤ (D ω).captureAt f ((b' + 1) * m.devBlockSize none - 1) + τ := not_lt.1 h1
    have hready_ge : (D ω).captureAt f ((b' + 1) * m.devBlockSize none - 1) ≤ readyAtM f b' (D ω)
        := by
      have := captureAt_add_le_readyAtM hd hsh (b := b') le_rfl
      rwa [sub_self, mul_zero, add_zero] at this
    have hpause : GenerativeWorld.backlog ((D ω).hostPaused m.sender) (readyAtM f b' (D ω)) ≤ Bp
        := by
      have hle := backlog_le_window_of_mem (hsh.hostPaused_monotone m.sender) hready_ge hready
      have hbm : backlogM ((D ω).hostPaused m.sender)
          ((D ω).captureAtM f ((b' + 1) * m.devBlockSize none - 1))
          = GenerativeWorld.backlog ((D ω).hostPaused m.sender)
            ((D ω).captureAt f ((b' + 1) * m.devBlockSize none - 1)) := by
        rw [Draw.captureAtM_eq hd,
          ← backlog_eq_backlogM (hsh.hostPaused_monotone m.sender) (hsh.hostPaused_right m.sender)]
      have h2' : GenerativeWorld.backlog ((D ω).hostPaused m.sender)
            ((D ω).captureAt f ((b' + 1) * m.devBlockSize none - 1))
          + ((D ω).hostPaused m.sender ((D ω).captureAt f ((b' + 1) * m.devBlockSize none - 1) + τ)
            - (D ω).hostPaused m.sender ((D ω).captureAt f ((b' + 1) * m.devBlockSize none - 1)))
          ≤ Bp := by
        have h2a : ¬ Bp < backlogM ((D ω).hostPaused m.sender)
            ((D ω).captureAtM f ((b' + 1) * m.devBlockSize none - 1))
            + ((D ω).hostPaused m.sender
                ((D ω).captureAtM f ((b' + 1) * m.devBlockSize none - 1) + τ)
              - (D ω).hostPaused m.sender
                ((D ω).captureAtM f ((b' + 1) * m.devBlockSize none - 1)))
            := h2
        have := not_lt.1 h2a; rw [hbm, Draw.captureAtM_eq hd] at this; exact this
      linarith
    exact hnot (canSendSoon_of_good (hB ω) hex hd hsh p hnodup la j hmsg hfr hkeep_fit hN
      hready hpause)
  have hb1 : P e1 ≤ ENNReal.ofReal (readyAtTail m θd Md τ) := measure_readyAtM_gt_le hD hsubD b' τ
  have hb2 : P e2 ≤ ENNReal.ofReal (Real.exp (f.hostPauseRate m.sender * τ * (Mh - 1) - θh * Bp))
      := measure_hostPaused_window_at_clock_le hD m.sender (hsub.host m.sender) (hst.host m.sender)
        (measurable_captureAtM f _) (fun d => captureAtM_clockDraw d _) hτ
  have hrt0 : 0 ≤ readyAtTail m θd Md τ := readyAtTail_nonneg m hθd hMd0
  calc P {ω | ¬ CanSendSoon f (ToldConfig.ofTold m) p (world ω) la j τ (D ω) b'}
      ≤ P (e1 ∪ e2) := measure_mono_ae hcov
    _ ≤ P e1 + P e2 := measure_union_le _ _
    _ ≤ ENNReal.ofReal (readyAtTail m θd Md τ)
          + ENNReal.ofReal (Real.exp (f.hostPauseRate m.sender * τ * (Mh - 1) - θh * Bp)) :=
        add_le_add hb1 hb2
    _ = canSendSoonFail m f θd Md θh Mh τ Bp := by
        unfold canSendSoonFail
        rw [← ENNReal.ofReal_add hrt0 (Real.exp_pos _).le]

/-- **Unconditional `HandoversReady` tail (`measure_not_handoversReady_uncond_le`):**
bounds `P {¬ HandoversReady}` directly on `adaptiveCodedSolution` by `p.fecK * canSendSoonFail`. -/
theorem measure_not_handoversReady_uncond_le (hD : Prior m f P D)
    (hB : ∀ ω, Builds m f (D ω) (world ω)) (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    (p : ProtocolParams ℝ) (hnodup : (ToldConfig.ofTold m).remotes.Nodup) (la : ℕ+) (j : H)
    {tick : ℝ} (htick : 0 < tick) {θd Md θh Mh : ℝ}
    (hsubD : SubExpLaw (f.deviceJitterLaw none) θd Md)
    (hsub : MemberSubExp f θh Mh) (hst : MemberStable f θh Mh)
    {b N K : ℕ} (hK : 0 < K)
    {Δ G δ τ Bp s₀ s₁ : ℝ} (hΔ : 0 ≤ Δ) (hG : 0 ≤ G) (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (hδtick : Real.exp m.clockTolerance * δ ≤ tick)
    (hown : Real.exp m.clockTolerance * (m.devBlockSize none / m.rate) + τ + s₀ < Δ)
    (hgrp : Real.exp m.clockTolerance * (((p.fecK : ℕ) * m.devBlockSize none : ℕ) / m.rate) + τ + s₁
      < Δ + if K = 1 then 0 else G)
    (hmsg : (m.captureBuffer + N) + p.fecParities * ((m.captureBuffer + N) / (p.fecK : ℕ) + 1)
      + (p.fecParities + 1) ≤ p.freshMsgs)
    (hfr : p.freshMsgs * (ToldConfig.ofTold m).capBlock ≤ p.freshFrames)
    (hkeep_fit : τ + Bp < Real.exp (-m.clockTolerance)
      * ((((m.captureBuffer - 1) * m.devBlockSize none + 1 : ℕ) : ℝ) / m.rate))
    (hN : Real.exp m.clockTolerance * (ToldConfig.ofTold m).rateBound
      ≤ Real.exp (-m.clockTolerance) * ((((N + 1) * m.devBlockSize none : ℕ) : ℝ) / m.rate)) :
    let cfg := ToldConfig.ofTold m
    let pl : AttemptPlan H R m.sender j := AttemptPlan.ofCapture f j tick hK p.fecK b Δ G δ
    P {ω | ¬ HandoversReady f cfg p b pl s₀ s₁ (world ω) la (D ω)}
      ≤ (p.fecK : ℕ) * canSendSoonFail m f θd Md θh Mh τ Bp := by
  intro cfg pl
  refine (measure_not_handoversReady_le hD p la htick b hK hΔ hG hδ hδtick hown hgrp).trans ?_
  set g0 := b / (p.fecK : ℕ) * (p.fecK : ℕ) with hg0
  have hcov : {ω | ¬ ∀ b', b' / (p.fecK : ℕ) = b / (p.fecK : ℕ) →
        CanSendSoon f cfg p (world ω) la j τ (D ω) b'}
      ⊆ ⋃ k ∈ Finset.range (p.fecK : ℕ),
        {ω | ¬ CanSendSoon f cfg p (world ω) la j τ (D ω) (g0 + k)} := by
    intro ω hω
    push Not at hω
    obtain ⟨b', hb'eq, hnot⟩ := hω
    have hk : b' % (p.fecK : ℕ) < (p.fecK : ℕ) := Nat.mod_lt b' p.fecK.pos
    have hbe : g0 + b' % (p.fecK : ℕ) = b' := by
      rw [hg0, ← hb'eq, mul_comm]; exact Nat.div_add_mod b' (p.fecK : ℕ)
    exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hk)) (hbe.symm ▸ hnot)
  calc P {ω | ¬ ∀ b', b' / (p.fecK : ℕ) = b / (p.fecK : ℕ) →
          CanSendSoon f cfg p (world ω) la j τ (D ω) b'}
      ≤ ∑ k ∈ Finset.range (p.fecK : ℕ),
          P {ω | ¬ CanSendSoon f cfg p (world ω) la j τ (D ω) (g0 + k)} :=
        (measure_mono hcov).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _k ∈ Finset.range (p.fecK : ℕ), canSendSoonFail m f θd Md θh Mh τ Bp :=
        Finset.sum_le_sum fun k _ => measure_not_canSendSoon_le hD hB hex p hnodup la j hsubD
          hsub hst (g0 + k) hτ hmsg hfr hkeep_fit hN
    _ = (p.fecK : ℕ) * canSendSoonFail m f θd Md θh Mh τ Bp := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end UnconditionalResiduals

/-! ## Section 3 — Unconditional Block-Delivery Bound Directly on `adaptiveCodedSolutionOfTold` -/

section UnconditionalDelivery

variable {H : Type} {R : ℕ} [Fintype H] [DecidableEq H]
  {m : Told H R} {f : Member m} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} {D : Ω → Draw H R} {world : Ω → World H R}

/-- **Unconditional `K = 1` MDS-FEC block-delivery bound on `adaptiveCodedSolutionOfTold`**
(`streaming_algo_block_not_held_fec_uncond_le`): bounds the probability that speaker `r`'s host
does not hold block `b` by `captureAt (b * bs) + L` directly on `adaptiveCodedSolutionOfTold`,
with **zero** unproved `HandoversReady`, `LaterBlocksReady`, `CanAsk`, or `CanAnswer` hypotheses. -/
theorem streaming_algo_block_not_held_fec_uncond_le (hD : Prior m f P D)
    (hB : ∀ ω, Builds m f (D ω) (world ω)) (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    (lookahead : ℕ+) (c : Weights) (u : ℝ) {adaptTime : ℝ} (hadapt : 0 < adaptTime) (la : ℕ+)
    {r : Fin R} (hr : m.host r ≠ m.sender) (b : ℕ)
    (e : DelayEpisodes m f m.sender (m.host r)) {E : ℝ → ℝ}
    (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x)
    {v₀ v₁ : DelayWindows} {J lead σ₀ σ ε δ Δ η L : ℝ} {ρ : Bool → ℝ}
    (hs : AttemptWindows f m.sender (m.host r) v₀ v₁ J lead σ₀ σ ε δ ρ)
    (hΔ : 0 ≤ Δ) (hδη : δ ≤ η) (hση : σ ≤ η)
    (hη : Real.exp m.clockTolerance * η ≤ (paramsOfTold m lookahead c u adaptTime).tick)
    (hL₀ : Δ + v₀.delay f m.sender (m.host r) J true ≤ L)
    (hL : Δ + δ + v₁.delay f m.sender (m.host r) J true ≤ L)
    {θd Md θh Mh : ℝ} (hsubD : SubExpLaw (f.deviceJitterLaw none) θd Md)
    (hsub : MemberSubExp f θh Mh) (hst : MemberStable f θh Mh)
    {N : ℕ} {τ Bp : ℝ} (hτ : 0 ≤ τ)
    (hown : Real.exp m.clockTolerance * (m.devBlockSize none / m.rate) + τ + v₀.limit (.host true)
      < Δ)
    (hgrp : Real.exp m.clockTolerance
        * ((((paramsOfTold m lookahead c u adaptTime).fecK : ℕ) * m.devBlockSize none : ℕ) / m.rate)
        + τ + v₁.limit (.host true) < Δ)
    (hmsg : (m.captureBuffer + N) + (paramsOfTold m lookahead c u adaptTime).fecParities
        * ((m.captureBuffer + N) / ((paramsOfTold m lookahead c u adaptTime).fecK : ℕ) + 1)
        + ((paramsOfTold m lookahead c u adaptTime).fecParities + 1)
      ≤ (paramsOfTold m lookahead c u adaptTime).freshMsgs)
    (hfr : (paramsOfTold m lookahead c u adaptTime).freshMsgs * (ToldConfig.ofTold m).capBlock
      ≤ (paramsOfTold m lookahead c u adaptTime).freshFrames)
    (hkeep_fit : τ + Bp < Real.exp (-m.clockTolerance)
      * ((((m.captureBuffer - 1) * m.devBlockSize none + 1 : ℕ) : ℝ) / m.rate))
    (hN : Real.exp m.clockTolerance * (ToldConfig.ofTold m).rateBound
      ≤ Real.exp (-m.clockTolerance) * ((((N + 1) * m.devBlockSize none : ℕ) : ℝ) / m.rate)) :
    let p := paramsOfTold m lookahead c u adaptTime
    P {ω | ¬ (Finset.Ico (b * m.devBlockSize none) ((b + 1) * m.devBlockSize none) : Set ℕ)
        ⊆ heldAt (adaptiveCodedSolutionOfTold m lookahead c u adaptTime) (world ω) la (m.host r)
          ((D ω).captureAt f (b * m.devBlockSize none) + L)}
      ≤ ENNReal.ofReal (attemptsBoundBy 1 (p.fecK + p.fecParities - 1) p.fecParities
          (attemptDraw f m.sender (m.host r) ρ) (f.lossProbability m.sender (m.host r) + ρ true)
          (v₁.failBound e E {true}) (attemptLoss e E v₀ v₁
            (fun s x => 0 + (s - 1 : ℕ) * η - lead - v₀.length x)
            fun s x => s * η - v₁.length x))
        + (p.fecK : ℕ) * canSendSoonFail m f θd Md θh Mh τ Bp := by
  intro p
  have htick : 0 < p.tick := deriveProtocolParams_tick_pos Nat.floor Real.sqrt
    (ToldConfig.ofTold m) lookahead (ObjectiveWeights.ofWeights c) u adaptTime (Real.exp_pos _)
    hadapt
  have hdelay := hs.valid₁.delay_nonneg (f := f) hs.jitter_nonneg false
  have hδ0 : 0 ≤ δ := (add_nonneg hs.soon_nonneg hdelay).trans hs.answer
  have hδtick : Real.exp m.clockTolerance * δ ≤ p.tick :=
    (mul_le_mul_of_nonneg_left hδη (Real.exp_pos _).le).trans hη
  have hmain := streaming_algo_block_not_held_delay_ticks_le hD hB hex lookahead c u hadapt la hr b
    e hE (K := 1) Nat.one_pos hs hΔ le_rfl hδη hση hη hL₀ (by simpa using hL)
  set pl : AttemptPlan H R m.sender (m.host r) :=
    AttemptPlan.ofCapture f (m.host r) p.tick Nat.one_pos p.fecK b Δ 0 δ
  have hvac1 : {ω | ¬ LaterBlocksReady f (ToldConfig.ofTold m) p b pl lead σ₀ (world ω) la (D ω)}
      = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
    intro a ha ha1; change a < 1 at ha1; omega
  have hvac2 : {ω | ¬ CanAsk f (ToldConfig.ofTold m) p b pl ε (world ω) la (D ω)} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
    intro a ha ha1; change a < 1 at ha1; omega
  have hvac3 : {ω | ¬ CanAnswer f (ToldConfig.ofTold m) p b pl (world ω) la (D ω)} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
    intro a ha ha1; change a < 1 at ha1; omega
  have hnodup : (ToldConfig.ofTold m).remotes.Nodup := (remotes_coversNonSender hex).nodup
  have hhand := measure_not_handoversReady_uncond_le hD hB hex p hnodup la
    (m.host r) htick hsubD hsub hst (b := b) (K := 1) Nat.one_pos hΔ le_rfl hδ0 hτ
    hδtick hown (by simpa using hgrp) hmsg hfr hkeep_fit hN
  refine hmain.trans ?_
  rw [hvac1, hvac2, hvac3, measure_empty, add_zero, add_zero, add_zero]
  exact add_le_add le_rfl hhand

end UnconditionalDelivery

end Unisono.Solutions.Adaptive
