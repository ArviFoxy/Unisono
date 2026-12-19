/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Optimal.ClockDeviceStreamingBridge
public import Unisono.Solutions.Optimal.CleanProbeTailV2

/-!
# Failure tails of the device timestamp filter and of the mesh BLUE

Two non-asymptotic failure bounds in every random world of a member `f` of the streaming model
(`Unisono.Spec.Models.StreamingWorld`).

## The device timestamp filter

The median filter of `ClockDeviceStreamingBridge` (`capture_medianResidualEst_error_le`,
`speaker_medianResidualEst_error_le`) is accurate whenever the Gaussian report errors of a window
of `M` blocks stay within `E` and fewer than half of its blocks carry a gross outlier.

* `gaussianReal_abs_gt_le`, `measure_abs_gt_le_exp_of_gaussian`: a centered normal variable of
  variance `v` exceeds `ε ≥ 0` in size with probability at most `2 exp (-ε² / (2 v))`.
* `measure_lt_abs_eval_le_of_indepFun`: a continuous random path evaluated at an independent
  random time obeys every tail bound that holds at each fixed time. The proof evaluates the path
  on finer and finer grids, where the time takes countably many values.
* `indepFun_clockTime_reportError`, `measure_reportError_clockTime_gt_le`: a time that the clocks
  of the draw fix (a measurable function of the draw that reads only its clock fields, through
  `clockDraw`) is independent of the report errors, so the report error at that time is centered
  normal with variance `reportSize x ^ 2` (`hasLaw_reportError`).
* `measure_capture_reportError_window_gt_le`, `measure_speaker_reportError_window_gt_le`: some
  block of a window of `M` blocks has a report error above `E` with probability at most
  `M · 2 exp (-E² / (2 reportSize²))`; the capture and output times are those of the draw
  (`capture_eq_captureAtM_of_devices`, `out_eq_outAtM_of_devices`).
* `measure_window_outliers_ge_le_rate`: at least `q` of the `M` blocks carry a gross outlier with
  probability at most `C(M, q) p ^ q` for the member's outlier rate `p`.
* `streaming_capture_deviceFilter_fail_le`, `streaming_speaker_deviceFilter_fail_le`: when
  `pauseReportBias = 0` (or on clean-pause windows with `backlog ≤ B` via
  `*_of_pauseBound`, adding `|pauseReportBias| B`), the median misses the clock reading by more
  than `E + q / 2 + 2 κ T` with probability at most
  `M · 2 exp (-E² / (2 reportSize²)) + C(M, M - M / 2) p ^ (M - M / 2)`. Here `q` is the
  quantisation step, `κ = exp m.clockTolerance - 1 < 1` bounds the deviation of a clock rate from
  one, and `T = deviceSpan m x M = (M - 1) N / (rate (1 - κ))`, for the block size `N`, bounds how
  long after the window's first block its last block starts (`abs_capture_sub_le_of_devices`).

## The mesh BLUE

Each edge `z` of the complete host graph measures the offset `C_tgt(t) - C_src(t)` of the clocks
of its hosts plus `(σ_z - 1/2) R_z`, where `σ_z` is the split of its round-trip time `R_z`. The
estimator runs `n` Jacobi sweeps of `graphBlueShift` with weights `w'`, for instance computed from
measured round-trip times (`abs_splitWeight_sub_le`).

* `meshJacobi_contraction`: for weights in `[wmin, wmax]` on the complete graph of `|H| ≥ 2` hosts,
  the Jacobi sweeps contract with the rate `meshJacobiRate H wmin wmax = 1 - wmin / ((|H| - 1)
  wmax)`; the number of edges at a host is at most `|H| - 1` (`card_incident_le`).
* `abs_grounded_le`: a solution of the grounded system with right-hand side built from edge values
  of size at most `ε` is at most `ε / (1 - ρ)` in size. `lapApply_sub_add_eq` writes the error of
  the estimate as such a solution: its edge values are the measurement errors plus the mismatch of
  the weights times the residuals of the exact BLUE.
* `meshBlue_error_le`: after `n` sweeps the estimate is within `meshBlueBound` of the clock offsets
  minus the exact BLUE `blueShift` of the gauge shift at every host:
  `(Y ρⁿ + εp + η X (3 - ρ) / (1 - ρ)) / (1 - ρ)` for measurement errors at most `εp`, weights
  within the relative error `η` of `edgeWeight`, split measurements at most `X` in size and
  measurements whose sizes sum to at most `Y`.
* `streaming_meshBlue_fail_le`: if each edge's measurement and weight are good outside an event of
  probability at most `pEdge z`, the estimate misses that bound at some host with probability at
  most `∑ z, pEdge z`.
-/

@[expose] public section

namespace Unisono.Solutions.Optimal.V2

open Unisono.Spec Unisono.Spec.StreamingWorld MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-! ## Gaussian tails -/

/-- **The tail of a centered normal law** (`gaussianReal_abs_gt_le`): under the normal law of mean
zero and variance `v`, the event `ε < |x|` has probability at most `2 exp (-ε² / (2 v))`, for every
`ε ≥ 0`. -/
theorem gaussianReal_abs_gt_le (v : ℝ≥0) {ε : ℝ} (hε : 0 ≤ ε) :
    gaussianReal 0 v {x | ε < |x|} ≤ ENNReal.ofReal (2 * Real.exp (-ε ^ 2 / (2 * v))) := by
  rcases eq_zero_or_pos v with hv | hv
  · subst hv
    rw [gaussianReal_zero_var, Measure.dirac_apply' _
      (measurableSet_lt measurable_const continuous_abs.measurable)]
    have h0 : (0 : ℝ) ∉ {x : ℝ | ε < |x|} := fun h => by
      have h' : ε < |(0 : ℝ)| := h
      rw [abs_zero] at h'
      linarith
    rw [Set.indicator_of_notMem h0]
    exact zero_le
  have hv' : (0 : ℝ) < v := hv
  have hup : (gaussianReal 0 v).real {x | ε ≤ x} ≤ Real.exp (-ε ^ 2 / (2 * v)) := by
    have h := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 v) (X := fun x => x) ε
      (div_nonneg hε hv'.le) (integrable_exp_mul_gaussianReal (ε / v))
    have hm : mgf (fun x : ℝ => x) (gaussianReal 0 v) (ε / v)
        = Real.exp (0 * (ε / v) + v * (ε / v) ^ 2 / 2) := by
      rw [mgf_fun_id_gaussianReal]
    rw [hm, ← Real.exp_add] at h
    refine h.trans_eq (congrArg Real.exp ?_)
    field_simp
    ring
  have hlow : (gaussianReal 0 v).real {x | x ≤ -ε} ≤ Real.exp (-ε ^ 2 / (2 * v)) := by
    have h := measure_le_le_exp_mul_mgf (μ := gaussianReal 0 v) (X := fun x => x) (-ε)
      (t := -(ε / v)) (by linarith [div_nonneg hε hv'.le]) (integrable_exp_mul_gaussianReal _)
    have hm : mgf (fun x : ℝ => x) (gaussianReal 0 v) (-(ε / v))
        = Real.exp (0 * -(ε / v) + v * (-(ε / v)) ^ 2 / 2) := by
      rw [mgf_fun_id_gaussianReal]
    rw [hm, ← Real.exp_add] at h
    refine h.trans_eq (congrArg Real.exp ?_)
    field_simp
    ring
  have hsub : {x : ℝ | ε < |x|} ⊆ {x | ε ≤ x} ∪ {x | x ≤ -ε} := fun x hx => by
    rcases lt_abs.1 (show ε < |x| from hx) with h | h
    · exact Or.inl h.le
    · exact Or.inr (show x ≤ -ε by linarith)
  calc gaussianReal 0 v {x | ε < |x|}
      ≤ gaussianReal 0 v ({x | ε ≤ x} ∪ {x | x ≤ -ε}) := measure_mono hsub
    _ ≤ gaussianReal 0 v {x | ε ≤ x} + gaussianReal 0 v {x | x ≤ -ε} := measure_union_le _ _
    _ = ENNReal.ofReal ((gaussianReal 0 v).real {x | ε ≤ x})
          + ENNReal.ofReal ((gaussianReal 0 v).real {x | x ≤ -ε}) := by
        rw [ofReal_measureReal, ofReal_measureReal]
    _ ≤ ENNReal.ofReal (Real.exp (-ε ^ 2 / (2 * v)) + Real.exp (-ε ^ 2 / (2 * v))) := by
        rw [← ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg]
        exact ENNReal.ofReal_le_ofReal (add_le_add hup hlow)
    _ = ENNReal.ofReal (2 * Real.exp (-ε ^ 2 / (2 * v))) := by
        congr 1
        ring

/-- **Gaussian tail** (`measure_abs_gt_le_exp_of_gaussian`): a random variable with the centered
normal law of variance `v` exceeds `ε ≥ 0` in size with probability at most
`2 exp (-ε² / (2 v))`. -/
theorem measure_abs_gt_le_exp_of_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) {ε : ℝ} (hε : 0 ≤ ε) :
    P {ω | ε < |X ω|} ≤ ENNReal.ofReal (2 * Real.exp (-ε ^ 2 / (2 * v))) := by
  have hs : MeasurableSet {x : ℝ | ε < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have h := Measure.map_apply_of_aemeasurable hX.aemeasurable hs
  rw [hX.map_eq] at h
  calc P {ω | ε < |X ω|} = P (X ⁻¹' {x | ε < |x|}) := rfl
    _ = gaussianReal 0 v {x | ε < |x|} := h.symm
    _ ≤ _ := gaussianReal_abs_gt_le v hε

/-- **A value of a continuous random path at an independent random time**
(`measure_lt_abs_eval_le_of_indepFun`). If the random time `T` is independent of the random path
`Z`, whose paths are almost surely continuous, and at every fixed time `s` the value `Z s` exceeds
`E` in size with probability at most `g`, then so does `Z T`. The proof evaluates `Z` at the grid
points `⌊(n + 1) T⌋ / (n + 1)`, which take countably many values, and lets `n` grow. -/
theorem measure_lt_abs_eval_le_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Ω → ℝ} {Z : Ω → ℝ → ℝ} (hT : Measurable T)
    (hind : IndepFun T Z P) (hcont : ∀ᵐ ω ∂P, Continuous (Z ω)) {E : ℝ} {g : ℝ≥0∞}
    (htail : ∀ s, P {ω | E < |Z ω s|} ≤ g) :
    P {ω | E < |Z ω (T ω)|} ≤ g := by
  -- the grid point at or below `t` at level `n`
  set a : ℕ → ℝ → ℝ := fun n t => (⌊t * ((n : ℝ) + 1)⌋ : ℝ) / ((n : ℝ) + 1) with ha
  have ha_tend : ∀ t, Tendsto (fun n => a n t) atTop (𝓝 t) := by
    intro t
    have hlow : ∀ n : ℕ, t - 1 / ((n : ℝ) + 1) ≤ a n t := fun n => by
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h1 := Int.lt_floor_add_one (t * ((n : ℝ) + 1))
      simp only [ha]
      rw [le_div_iff₀ hn]
      have e : (t - 1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) = t * ((n : ℝ) + 1) - 1 := by
        field_simp
      linarith
    have hup : ∀ n : ℕ, a n t ≤ t := fun n => by
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      simp only [ha]
      rw [div_le_iff₀ hn]
      exact Int.floor_le _
    have hlim : Tendsto (fun n : ℕ => t - 1 / ((n : ℝ) + 1)) atTop (𝓝 t) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds hlow hup
  set A : ℕ → Set Ω := fun n => {ω | E < |Z ω (a n (T ω))|} with hA
  have hA_le : ∀ n, P (A n) ≤ g := by
    intro n
    set B : ℤ → Set Ω := fun k => T ⁻¹' {t | ⌊t * ((n : ℝ) + 1)⌋ = k} with hB
    have hBs : ∀ k : ℤ, MeasurableSet {t : ℝ | ⌊t * ((n : ℝ) + 1)⌋ = k} := fun k =>
      (Int.measurable_floor.comp (measurable_id.mul_const _)) (measurableSet_singleton k)
    have hZs : ∀ s : ℝ, MeasurableSet {z : ℝ → ℝ | E < |z s|} := fun s =>
      measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_pi_apply s))
    have hBd : Pairwise (Function.onFun Disjoint B) := fun k k' hkk' =>
      Set.disjoint_left.2 fun ω h1 h2 => hkk' ((show ⌊T ω * ((n : ℝ) + 1)⌋ = k from h1).symm.trans
        (show ⌊T ω * ((n : ℝ) + 1)⌋ = k' from h2))
    have hsub : A n ⊆ ⋃ k : ℤ, B k ∩ Z ⁻¹' {z | E < |z ((k : ℝ) / ((n : ℝ) + 1))|} :=
      fun ω hω => Set.mem_iUnion.2 ⟨⌊T ω * ((n : ℝ) + 1)⌋, rfl, hω⟩
    calc P (A n) ≤ P (⋃ k : ℤ, B k ∩ Z ⁻¹' {z | E < |z ((k : ℝ) / ((n : ℝ) + 1))|}) :=
          measure_mono hsub
      _ ≤ ∑' k : ℤ, P (B k ∩ Z ⁻¹' {z | E < |z ((k : ℝ) / ((n : ℝ) + 1))|}) :=
          measure_iUnion_le _
      _ = ∑' k : ℤ, P (B k) * P (Z ⁻¹' {z | E < |z ((k : ℝ) / ((n : ℝ) + 1))|}) := by
          congr 1
          funext k
          exact hind.measure_inter_preimage_eq_mul _ _ (hBs k) (hZs _)
      _ ≤ ∑' k : ℤ, P (B k) * g :=
          tsum_le_tsum fun k => by gcongr; exact htail _
      _ = P (⋃ k, B k) * g := by
          rw [ENNReal.tsum_mul_right, measure_iUnion hBd fun k => hT (hBs k)]
      _ ≤ 1 * g := by gcongr; exact prob_le_one
      _ = g := one_mul g
  have hmono : Monotone fun N : ℕ => ⋂ n ≥ N, A n := fun N N' hNN' ω hω => by
    simp only [Set.mem_iInter] at hω ⊢
    exact fun n hn => hω n (hNN'.trans hn)
  have hsub : {ω | E < |Z ω (T ω)|} ≤ᵐ[P] ⋃ N : ℕ, ⋂ n ≥ N, A n := by
    filter_upwards [hcont] with ω hc hω
    have hlim : Tendsto (fun n => Z ω (a n (T ω))) atTop (𝓝 (Z ω (T ω))) :=
      (hc.tendsto _).comp (ha_tend _)
    have hopen : IsOpen {y : ℝ | E < |y|} := isOpen_lt continuous_const continuous_abs
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (hopen.mem_nhds hω))
    exact Set.mem_iUnion.2 ⟨N, Set.mem_iInter₂.2 fun n hn => hN n hn⟩
  calc P {ω | E < |Z ω (T ω)|} ≤ P (⋃ N : ℕ, ⋂ n ≥ N, A n) := measure_mono_ae hsub
    _ = ⨆ N : ℕ, P (⋂ n ≥ N, A n) := hmono.measure_iUnion
    _ ≤ g := iSup_le fun N => (measure_mono (Set.iInter₂_subset N le_rfl)).trans (hA_le N)

/-! ## Times fixed by the clocks -/

section ClockTimes

variable {H : Type} {R : ℕ} {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
  {P : Measure Ω} {D : Ω → Draw H R}

/-- The clock fields of a draw: the offsets, log-rates and wanders of the hosts' clocks, and the
log-rates and wanders of the audio devices' clocks. -/
abbrev ClockFields (H : Type) (R : ℕ) :=
  (H → ℝ) × (H → ℝ) × (H → ℕ → Time → ℝ) × (Option (Fin R) → ℝ)
    × (Option (Fin R) → ℕ → Time → ℝ)

/-- The clock fields of draw `d`. -/
def drawClocks (d : Draw H R) : ClockFields H R :=
  (d.offset, d.logRate, d.wander, d.deviceLogRate, d.deviceWander)

/-- The draw with clock fields `c` and every other field zero (`clockDraw`). A function of the
draw that reads only its clocks takes the same value on `d` and on `clockDraw (drawClocks d)`. -/
def clockDraw (c : ClockFields H R) : Draw H R where
  split := 0
  offset := c.1
  logRate := c.2.1
  wander := c.2.2.1
  deviceLogRate := c.2.2.2.1
  deviceWander := c.2.2.2.2
  reportError := 0
  deviceJitter := 0
  jitterCount := 0
  jitterLevel := 0
  linkPaused := 0
  outage := 0
  dropped := fun _ _ _ => false
  hostPaused := 0
  reportQuant := 0
  reportOutlier := 0
  txJitterCount := 0
  txJitterLevel := 0
  rxJitterCount := 0
  rxJitterLevel := 0
  pktJitter := 0
  mediumStorm := 0
  stormLoss := 0
  channelStorm := 0

/-- `clockDraw` is measurable. -/
theorem measurable_clockDraw : Measurable (clockDraw (H := H) (R := R)) :=
  measurable_draw measurable_const measurable_fst (measurable_fst.comp measurable_snd)
    (measurable_fst.comp (measurable_snd.comp measurable_snd))
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    measurable_const measurable_const measurable_const measurable_const measurable_const
    measurable_const measurable_const measurable_const measurable_const measurable_const
    measurable_const measurable_const measurable_const measurable_const measurable_const
    measurable_const measurable_const measurable_const

/-- The capture time of frame `n` reads only the clocks of the draw. -/
theorem captureAtM_clockDraw (d : Draw H R) (n : ℕ) :
    (clockDraw (drawClocks d)).captureAtM f n = d.captureAtM f n := rfl

/-- The output time of sample `k` of speaker `r` reads only the clocks of the draw. -/
theorem outAtM_clockDraw (d : Draw H R) (r : Fin R) (k : ℕ) :
    (clockDraw (drawClocks d)).outAtM f r k = d.outAtM f r k := rfl

/-- The clock parts of a draw: the offsets, log-rates and wanders of hosts and devices. -/
def isClockPart : Part H R → Prop
  | .offset _ => True
  | .logRate _ => True
  | .wander _ _ => True
  | .deviceLogRate _ => True
  | .deviceWander _ _ => True
  | _ => False

/-- The σ-algebra generated by the clock parts of the draws `D'`. -/
noncomputable abbrev clockSigma (D' : Ω → Draw H R) : MeasurableSpace Ω :=
  ⨆ p ∈ {p : Part H R | isClockPart p},
    MeasurableSpace.comap (fun ω => (D' ω).part (GenerativeWorld.refOrientation H) p) inferInstance

omit [MeasurableSpace Ω] in
/-- The clock fields of the draws `D'` are measurable with respect to `clockSigma`. -/
theorem measurable_drawClocks_clockSigma (D' : Ω → Draw H R) :
    Measurable[clockSigma D'] fun ω => drawClocks (D' ω) := by
  have hpart : ∀ p : Part H R, isClockPart p →
      Measurable[clockSigma D'] fun ω => (D' ω).part (GenerativeWorld.refOrientation H) p :=
    fun p hp => (comap_measurable _).mono (le_iSup₂ (f := fun p
      (_ : p ∈ {p : Part H R | isClockPart p}) => MeasurableSpace.comap
        (fun ω => (D' ω).part (GenerativeWorld.refOrientation H) p) inferInstance) p hp) le_rfl
  show Measurable[clockSigma D'] fun ω => ((D' ω).offset, (D' ω).logRate, (D' ω).wander,
    (D' ω).deviceLogRate, (D' ω).deviceWander)
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ (Measurable.prodMk ?_
    (Measurable.prodMk ?_ ?_)))
  · exact @Measurable.of_eval Ω H (fun _ => ℝ) (clockSigma D') _ _ fun h =>
      hpart (.offset h) trivial
  · exact @Measurable.of_eval Ω H (fun _ => ℝ) (clockSigma D') _ _ fun h =>
      hpart (.logRate h) trivial
  · exact @Measurable.of_eval Ω H (fun _ => ℕ → Time → ℝ) (clockSigma D') _ _ fun h =>
      @Measurable.of_eval Ω ℕ (fun _ => Time → ℝ) (clockSigma D') _ _ fun k =>
        hpart (.wander h k) trivial
  · exact @Measurable.of_eval Ω (Option (Fin R)) (fun _ => ℝ) (clockSigma D') _ _ fun x =>
      hpart (.deviceLogRate x) trivial
  · exact @Measurable.of_eval Ω (Option (Fin R)) (fun _ => ℕ → Time → ℝ) (clockSigma D') _ _
      fun x => @Measurable.of_eval Ω ℕ (fun _ => Time → ℝ) (clockSigma D') _ _ fun k =>
        hpart (.deviceWander x k) trivial

/-- **A time fixed by the clocks is independent of the report errors**
(`indepFun_clockTime_reportError`). Let `D'` be a measurable version of the draws of a random world
of member `f`, and `τ` a measurable function of the draw that reads only its clocks. Then the time
`τ (D' ω)` is independent of the report-error path of device `x`. -/
theorem indepFun_clockTime_reportError (hD : Prior m f P D) {D' : Ω → Draw H R}
    (hD'm : Measurable D') (hDD' : D =ᵐ[P] D') (x : Option (Fin R)) {τ : Draw H R → ℝ}
    (hτ : Measurable τ) (hτc : ∀ d, τ (clockDraw (drawClocks d)) = τ d) :
    IndepFun (fun ω => τ (D' ω)) (fun ω => (D' ω).reportError x) P := by
  set o := GenerativeWorld.refOrientation H with ho
  have hpm : ∀ p, Measurable fun ω => (D' ω).part o p := fun p =>
    (measurable_part o p).comp hD'm
  have hind : iIndepFun (fun p ω => (D' ω).part o p) P :=
    (hD.independent o).congr fun p => hDD'.fun_comp fun d => d.part o p
  have hdisj : Disjoint {p : Part H R | isClockPart p} {p | p = Part.reportError x} :=
    Set.disjoint_left.2 fun p hp hq => by
      cases (show p = Part.reportError x from hq)
      exact hp
  have hI := indep_iSup_of_disjoint (fun p => (hpm p).comap_le)
    ((iIndepFun_iff_iIndep _ _ _).1 hind) hdisj
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hI ?_) ?_
  · have hm : Measurable[clockSigma D'] fun ω => τ (clockDraw (drawClocks (D' ω))) :=
      (hτ.comp measurable_clockDraw).comp (measurable_drawClocks_clockSigma D')
    simp only [hτc] at hm
    exact hm.comap_le
  · exact le_iSup₂ (f := fun p (_ : p ∈ {p : Part H R | p = Part.reportError x}) =>
      MeasurableSpace.comap (fun ω => (D' ω).part o p) inferInstance) (Part.reportError x) rfl

/-- **The report error at a fixed time is centered normal** (`hasLaw_reportError`): in every random
world of member `f`, the report error of device `x` at time `s` has the normal law of mean zero and
variance `reportSize x ^ 2`. -/
theorem hasLaw_reportError (hD : Prior m f P D) (x : Option (Fin R)) (s : Time) :
    HasLaw (fun ω => (D ω).reportError x s) (gaussianReal 0 (f.reportSize x ^ 2).toNNReal) P := by
  have hG : HasGaussianLaw (fun ω => (D ω).reportError x s) P :=
    (hD.reportError_gaussian x).hasGaussianLaw_eval s
  have hmeas : AEMeasurable (fun ω => (D ω).reportError x s) P :=
    (hD.reportError_gaussian x).aemeasurable s
  have hvar : Var[fun ω => (D ω).reportError x s; P] = f.reportSize x ^ 2 := by
    rw [← covariance_self hmeas, hD.reportError_covariance x s s]
    simp
  refine ⟨hmeas, ?_⟩
  rw [hG.map_eq_gaussianReal, hD.reportError_mean x s, hvar]

/-- **The report error at a time fixed by the clocks** (`measure_reportError_clockTime_gt_le`). In
every random world of member `f`, if the time `T` equals, almost surely, a measurable function of
the draw that reads only its clocks, then the report error of device `x` at `T` exceeds `E ≥ 0` in
size with probability at most `2 exp (-E² / (2 reportSize x ²))`, as at a fixed time. -/
theorem measure_reportError_clockTime_gt_le [Countable H] (hD : Prior m f P D)
    (x : Option (Fin R)) {τ : Draw H R → ℝ} (hτ : Measurable τ)
    (hτc : ∀ d, τ (clockDraw (drawClocks d)) = τ d) {T : Ω → ℝ}
    (hT : ∀ᵐ ω ∂P, T ω = τ (D ω)) {E : ℝ} (hE : 0 ≤ E) :
    P {ω | E < |(D ω).reportError x (T ω)|}
      ≤ ENNReal.ofReal (2 * Real.exp (-E ^ 2 / (2 * f.reportSize x ^ 2))) := by
  have hP := hD.prob
  have hDm := hD.aemeasurable
  have hind := indepFun_clockTime_reportError hD hDm.measurable_mk hDm.ae_eq_mk x hτ hτc
  have hcont : ∀ᵐ ω ∂P, Continuous ((hDm.mk D ω).reportError x) :=
    hDm.ae_eq_mk.mono fun ω h => by
      rw [← h]
      exact hD.reportError_continuous ω x
  have htail : ∀ s, P {ω | E < |(hDm.mk D ω).reportError x s|}
      ≤ ENNReal.ofReal (2 * Real.exp (-E ^ 2 / (2 * f.reportSize x ^ 2))) := fun s => by
    refine (measure_mono_ae ?_).trans
      ((measure_abs_gt_le_exp_of_gaussian (hasLaw_reportError hD x s) hE).trans_eq ?_)
    · filter_upwards [hDm.ae_eq_mk] with ω h hω
      show E < |(D ω).reportError x s|
      rw [h]
      exact hω
    · rw [Real.coe_toNNReal _ (sq_nonneg _)]
  refine (measure_mono_ae ?_).trans
    (measure_lt_abs_eval_le_of_indepFun (hτ.comp hDm.measurable_mk) hind hcont htail)
  filter_upwards [hT, hDm.ae_eq_mk] with ω h1 h2 hω
  show E < |(hDm.mk D ω).reportError x (τ (hDm.mk D ω))|
  rw [← h2, ← h1]
  exact hω

end ClockTimes

/-! ## Device windows -/

section DeviceWindows

variable {H : Type} {R : ℕ} {Ω : Type} [MeasurableSpace Ω] {m : Told H R} {f : Member m}
  {P : Measure Ω} {D : Ω → Draw H R}

/-- In a world built from a regular draw, the capture times are those of the draw. -/
theorem capture_eq_captureAtM_of_devices {d : Draw H R} {w : World H R}
    (hw : Devices m f d w) (hd : d.Regular f) (n : ℕ) :
    w.source.capture n = d.captureAtM f n := by
  rw [Draw.captureAtM_eq hd n]
  have hclock_inj : Function.Injective (d.reading f m.sender) :=
    StrictMono.injective fun a b hab => by
      have := clockAdvance_strictMono (hd.clock_continuous m.sender) hab
      rw [Draw.reading_eq, Draw.reading_eq]
      linarith
  have hdev_inj : Function.Injective (d.deviceReading f none) :=
    (clockAdvance_strictMono (hd.device_continuous none)).injective
  have hcap0 : w.source.capture 0 = d.timeOf f m.sender f.captureStart := by
    apply hclock_inj
    have h1 := hw.capture_start
    rw [hw.sender_eq, hw.clock] at h1
    rw [h1, Draw.reading_eq, Draw.timeOf,
      clockAdvance_clockAdvanceTime
        (clockAdvance_surjective (hd.clock_continuous m.sender)
          (hd.clock_top m.sender) (hd.clock_bot m.sender))]
    ring
  apply hdev_inj
  have h1 := hw.capture n
  rw [hcap0] at h1
  change clockAdvance (d.deviceLogRateAt f none) (w.source.capture n)
    = clockAdvance (d.deviceLogRateAt f none) (d.captureAt f n)
  rw [Draw.captureAt, Draw.deviceTime,
    clockAdvance_clockAdvanceTime
      (clockAdvance_surjective (hd.device_continuous none)
        (hd.device_top none) (hd.device_bot none))]
  change clockAdvance (d.deviceLogRateAt f none) (w.source.capture n)
    - clockAdvance (d.deviceLogRateAt f none) (d.timeOf f m.sender f.captureStart)
    = (n : ℝ) / m.rate at h1
  linarith

/-- In a world built from a regular draw, the output times of each speaker are those of the
draw. -/
theorem out_eq_outAtM_of_devices {d : Draw H R} {w : World H R}
    (hw : Devices m f d w) (hd : d.Regular f) (r : Fin R) (k : ℕ) :
    (w.speaker r).out k = d.outAtM f r k := by
  rw [Draw.outAtM_eq hd r k]
  have hclock_inj : Function.Injective (d.reading f (m.host r)) :=
    StrictMono.injective fun a b hab => by
      have := clockAdvance_strictMono (hd.clock_continuous (m.host r)) hab
      rw [Draw.reading_eq, Draw.reading_eq]
      linarith
  have hdev_inj : Function.Injective (d.deviceReading f (some (m.device r))) :=
    (clockAdvance_strictMono (hd.device_continuous (some (m.device r)))).injective
  have hout0 : (w.speaker r).out 0 = d.timeOf f (m.host r) (f.speakerStart (m.device r)) := by
    apply hclock_inj
    have h1 := hw.speaker_start r
    rw [hw.host_eq, hw.clock] at h1
    rw [h1, Draw.reading_eq, Draw.timeOf,
      clockAdvance_clockAdvanceTime
        (clockAdvance_surjective (hd.clock_continuous (m.host r))
          (hd.clock_top (m.host r)) (hd.clock_bot (m.host r)))]
    ring
  apply hdev_inj
  have h1 := hw.speaker_out r k
  rw [hout0] at h1
  change clockAdvance (d.deviceLogRateAt f (some (m.device r))) ((w.speaker r).out k)
    = clockAdvance (d.deviceLogRateAt f (some (m.device r))) (d.outAt f r k)
  rw [Draw.outAt, Draw.deviceTime,
    clockAdvance_clockAdvanceTime
      (clockAdvance_surjective (hd.device_continuous (some (m.device r)))
        (hd.device_top (some (m.device r))) (hd.device_bot (some (m.device r))))]
  change clockAdvance (d.deviceLogRateAt f (some (m.device r))) ((w.speaker r).out k)
    - clockAdvance (d.deviceLogRateAt f (some (m.device r)))
      (d.timeOf f (m.host r) (f.speakerStart (m.device r)))
    = (k : ℝ) / m.rate at h1
  linarith

/-- The time span of a window of `M` blocks of device `x` (`deviceSpan`):
`(M - 1) N / (rate (1 - κ))` for the block size `N` and `κ = exp m.clockTolerance - 1`. -/
noncomputable def deviceSpan (m : Told H R) (x : Option (Fin R)) (M : ℕ) : ℝ :=
  ((M : ℝ) - 1) * m.devBlockSize x / (m.rate * (1 - (Real.exp m.clockTolerance - 1)))

/-- Two true times whose readings on a clock with rate within `κ < 1` of one differ by
`j N / rate ≤ (M - 1) N / rate` lie within `(M - 1) N / (rate (1 - κ))` of each other. -/
theorem abs_sub_le_of_rateBounds {C : Clock} {ρ : ℝ → ℝ} {κ L : ℝ} (hC : RateBounds C ρ κ L)
    (hκ : κ < 1) {M : ℕ} (j : Fin M) {N rate t₀ t : ℝ} (hN : 0 ≤ N) (hrate : 0 < rate)
    (hread : C.read t - C.read t₀ = (j : ℝ) * N / rate) :
    |t - t₀| ≤ ((M : ℝ) - 1) * N / (rate * (1 - κ)) := by
  have hu : 0 < 1 - κ := by linarith
  have hb := hC.abs_read_sub_sub_le t t₀
  rw [hread] at hb
  have hj : (j : ℝ) + 1 ≤ M := by exact_mod_cast j.isLt
  have hpos : 0 ≤ (j : ℝ) * N / rate := by positivity
  have hjN : (j : ℝ) * N / rate ≤ ((M : ℝ) - 1) * N / rate := by
    gcongr
    linarith
  have h3 : (1 - κ) * |t - t₀| ≤ (j : ℝ) * N / rate := by
    have h4 := abs_sub_abs_le_abs_sub (t - t₀) ((j : ℝ) * N / rate)
    have h5 : |t - t₀ - (j : ℝ) * N / rate| = |(j : ℝ) * N / rate - (t - t₀)| :=
      abs_sub_comm _ _
    rw [abs_of_nonneg hpos] at h4
    linarith
  have h5 : (1 - κ) * |t - t₀| * rate ≤ ((M : ℝ) - 1) * N := by
    have := h3.trans hjN
    rwa [le_div_iff₀ hrate] at this
  rw [le_div_iff₀ (mul_pos hrate hu)]
  linarith

/-- **The blocks of a capture window start within its span** (`abs_capture_sub_le_of_devices`):
block `b₀ + j` of a window of `M` blocks starts within `deviceSpan m none M` of block `b₀`. -/
theorem abs_capture_sub_le_of_devices {d : Draw H R} {w : World H R} (hw : Devices m f d w)
    (hd : d.Shaped f) (hκ : Real.exp m.clockTolerance - 1 < 1) (b₀ M : ℕ) (j : Fin M) :
    |w.source.capture (w.source.first (b₀ + j)) - w.source.capture (w.source.first b₀)|
      ≤ deviceSpan m none M := by
  refine abs_sub_le_of_rateBounds (Draw.deviceRateBounds hd none) hκ j (Nat.cast_nonneg _)
    m.rate_pos ?_
  have h1 := hw.capture (w.source.first (b₀ + j))
  have h2 := hw.capture (w.source.first b₀)
  have e : ((w.source.first (b₀ + j) : ℕ) : ℝ) - (w.source.first b₀ : ℝ)
      = (j : ℝ) * m.devBlockSize none := by
    rw [hw.capture_first, hw.capture_first]
    push_cast
    ring
  simp only [Draw.deviceClock]
  rw [← e, sub_div]
  linarith

/-- **The blocks of a playback window start within its span** (`abs_out_sub_le_of_devices`): block
`b₀ + j` of a window of `M` playback blocks of speaker `r` starts within
`deviceSpan m (some (m.device r)) M` of block `b₀`. -/
theorem abs_out_sub_le_of_devices {d : Draw H R} {w : World H R} (hw : Devices m f d w)
    (hd : d.Shaped f) (hκ : Real.exp m.clockTolerance - 1 < 1) (r : Fin R) (b₀ M : ℕ)
    (j : Fin M) :
    |(w.speaker r).out ((w.speaker r).first (b₀ + j)) - (w.speaker r).out ((w.speaker r).first b₀)|
      ≤ deviceSpan m (some (m.device r)) M := by
  refine abs_sub_le_of_rateBounds (Draw.deviceRateBounds hd (some (m.device r))) hκ j
    (Nat.cast_nonneg _) m.rate_pos ?_
  have h1 := hw.speaker_out r ((w.speaker r).first (b₀ + j))
  have h2 := hw.speaker_out r ((w.speaker r).first b₀)
  have e : (((w.speaker r).first (b₀ + j) : ℕ) : ℝ) - ((w.speaker r).first b₀ : ℝ)
      = (j : ℝ) * m.devBlockSize (some (m.device r)) := by
    rw [hw.speaker_first, hw.speaker_first]
    push_cast
    ring
  simp only [Draw.deviceClock]
  rw [← e, sub_div]
  linarith

/-- **Gaussian report errors of a capture window** (`measure_capture_reportError_window_gt_le`): in
every random world of member `f`, some block of the window of `M` capture blocks from `b₀` has a
report error larger than `E ≥ 0` in size with probability at most
`M · 2 exp (-E² / (2 reportSize none ²))`. -/
theorem measure_capture_reportError_window_gt_le [DecidableEq H] [Countable H]
    (hD : Prior m f P D) {Wd : Ω → World H R} (hW : ∀ ω, Devices m f (D ω) (Wd ω))
    (b₀ M : ℕ) {E : ℝ} (hE : 0 ≤ E) :
    P (⋃ j : Fin M, {ω | E < |(D ω).reportError none
        ((Wd ω).source.capture ((Wd ω).source.first (b₀ + j)))|})
      ≤ M * ENNReal.ofReal (2 * Real.exp (-E ^ 2 / (2 * f.reportSize none ^ 2))) := by
  refine (measure_iUnion_fintype_le P _).trans ((Finset.sum_le_sum (g := fun _ =>
    ENNReal.ofReal (2 * Real.exp (-E ^ 2 / (2 * f.reportSize none ^ 2))))
    fun j _ => ?_).trans_eq ?_)
  · refine measure_reportError_clockTime_gt_le hD none
      (τ := fun d => d.captureAtM f ((b₀ + j) * m.devBlockSize none))
      (measurable_captureAtM f _) (fun d => captureAtM_clockDraw d _) ?_ hE
    filter_upwards [hD.ae_regular] with ω hreg
    rw [(hW ω).capture_first, capture_eq_captureAtM_of_devices (hW ω) hreg]
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Gaussian report errors of a playback window** (`measure_speaker_reportError_window_gt_le`):
in every random world of member `f`, some block of the window of `M` playback blocks of speaker `r`
from `b₀` has a report error larger than `E ≥ 0` in size with probability at most
`M · 2 exp (-E² / (2 reportSize² ))` for the speaker's device. -/
theorem measure_speaker_reportError_window_gt_le [DecidableEq H] [Countable H]
    (hD : Prior m f P D) {Wd : Ω → World H R} (hW : ∀ ω, Devices m f (D ω) (Wd ω)) (r : Fin R)
    (b₀ M : ℕ) {E : ℝ} (hE : 0 ≤ E) :
    P (⋃ j : Fin M, {ω | E < |(D ω).reportError (some (m.device r))
        (((Wd ω).speaker r).out (((Wd ω).speaker r).first (b₀ + j)))|})
      ≤ M * ENNReal.ofReal
          (2 * Real.exp (-E ^ 2 / (2 * f.reportSize (some (m.device r)) ^ 2))) := by
  refine (measure_iUnion_fintype_le P _).trans ((Finset.sum_le_sum (g := fun _ =>
    ENNReal.ofReal (2 * Real.exp (-E ^ 2 / (2 * f.reportSize (some (m.device r)) ^ 2))))
    fun j _ => ?_).trans_eq ?_)
  · refine measure_reportError_clockTime_gt_le hD (some (m.device r))
      (τ := fun d => d.outAtM f r ((b₀ + j) * m.devBlockSize (some (m.device r))))
      (measurable_outAtM f r _) (fun d => outAtM_clockDraw d r _) ?_ hE
    filter_upwards [hD.ae_regular] with ω hreg
    rw [(hW ω).speaker_first, out_eq_outAtM_of_devices (hW ω) hreg]
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Gross outliers of a device window, at the member's rate**
(`measure_window_outliers_ge_le_rate`): in every random world of member `f`, at least `q` of the
`M` blocks `b₀, …, b₀ + M - 1` of device `x` carry a gross timestamp outlier with probability at
most `C(M, q) p ^ q`, for the member's outlier rate `p = f.reportOutlierRate x`. -/
theorem measure_window_outliers_ge_le_rate (hD : Prior m f P D) (x : Option (Fin R))
    (b₀ M q : ℕ) :
    P {ω | q ≤ (Finset.univ.filter fun j : Fin M => (D ω).reportOutlier x (b₀ + j) ≠ 0).card}
      ≤ ENNReal.ofReal (M.choose q * f.reportOutlierRate x ^ q) := by
  classical
  have hY := hD.reportOutlier_law x
  have hp0 := f.reportOutlierRate_nonneg x
  have hset : {ω | q ≤ (Finset.univ.filter fun j : Fin M =>
        (D ω).reportOutlier x (b₀ + j) ≠ 0).card}
      = {ω | q ≤ (Finset.univ.filter fun j : Fin M =>
          ω ∈ {ω' | (D ω').reportOutlier x (b₀ + j) ≠ 0}).card} := rfl
  rw [hset]
  refine measure_card_ge_le P _ fun T hT => ?_
  set T' : Finset ℕ := T.image fun j : Fin M => b₀ + (j : ℕ) with hT'
  have hinj : Function.Injective fun j : Fin M => b₀ + (j : ℕ) := fun a b hab =>
    Fin.ext (by simpa using hab)
  have hcardT' : T'.card = T.card := Finset.card_image_of_injective _ hinj
  have hpre : (⋂ j ∈ T, {ω | (D ω).reportOutlier x (b₀ + j) ≠ 0})
      = (fun ω => (D ω).reportOutlier x) ⁻¹' Set.pi (↑T') (fun _ => ({0}ᶜ : Set ℝ)) := by
    ext ω
    simp [hT', Set.mem_pi]
  have hmeas : MeasurableSet (Set.pi (↑T' : Set ℕ) (fun _ => ({0}ᶜ : Set ℝ))) :=
    MeasurableSet.pi T'.countable_toSet fun _ _ => (measurableSet_singleton 0).compl
  have hinst : ∀ _ : ℕ,
      IsProbabilityMeasure (outlierLaw (f.reportOutlierRate x) (f.reportOutlierLaw x)) :=
    fun _ => outlierLaw_prob (f.reportOutlierRate_nonneg x) (f.reportOutlierRate_le_one x)
  rw [hpre, ← Measure.map_apply_of_aemeasurable hY.aemeasurable hmeas, hY.map_eq,
    Measure.infinitePi_pi (hμ := hinst) _ fun _ _ => (measurableSet_singleton 0).compl]
  calc ∏ n ∈ T', outlierLaw (f.reportOutlierRate x) (f.reportOutlierLaw x) {0}ᶜ
      ≤ ∏ _n ∈ T', ENNReal.ofReal (f.reportOutlierRate x) :=
        Finset.prod_le_prod fun n _ => outlierLaw_compl_zero_le
    _ = ENNReal.ofReal (f.reportOutlierRate x ^ q) := by
        rw [Finset.prod_const, hcardT', hT, ENNReal.ofReal_pow hp0]

/-- **The capture timestamp filter fails rarely** (`streaming_capture_deviceFilter_fail_le`). In
every random world of member `f` with `f.pauseReportBias none = 0` and
`κ = exp m.clockTolerance - 1 < 1`, the median of the residuals of the `M` capture blocks from `b₀`
misses the sender's clock reading at the capture of block `b₀` by more than `E + q / 2 + 2 κ T`
with probability at most
`M · 2 exp (-E² / (2 reportSize none ²)) + C(M, M - M / 2) p ^ (M - M / 2)`, where `q` is the
quantisation step, `T = deviceSpan m none M` and `p` the member's outlier rate of the capture
device. For `M = 2 h - 1`, `M - M / 2 = h`. -/
theorem streaming_capture_deviceFilter_fail_le [DecidableEq H] [Countable H]
    (hD : Prior m f P D) {Wd : Ω → World H R} (hW : ∀ ω, Devices m f (D ω) (Wd ω))
    (hκ : Real.exp m.clockTolerance - 1 < 1) (hbias : f.pauseReportBias none = 0)
    (b₀ M : ℕ) {E : ℝ} (hE : 0 ≤ E) :
    P {ω | E + m.reportQuantum none / 2 + 2 * (Real.exp m.clockTolerance - 1) * deviceSpan m none M
        < |medianResidualEst (List.ofFn (captureWindow (Wd ω) b₀ M))
          - ((Wd ω).clock (Wd ω).sender).read ((Wd ω).source.capture ((Wd ω).source.first b₀))|}
      ≤ M * ENNReal.ofReal (2 * Real.exp (-E ^ 2 / (2 * f.reportSize none ^ 2)))
        + ENNReal.ofReal (M.choose (M - M / 2) * f.reportOutlierRate none ^ (M - M / 2)) := by
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add
    (measure_capture_reportError_window_gt_le hD hW b₀ M hE)
    (measure_window_outliers_ge_le_rate hD none b₀ M (M - M / 2))))
  intro ω hω
  by_contra hno
  rw [Set.mem_union, not_or] at hno
  obtain ⟨h1, h2⟩ := hno
  have herr : ∀ j : Fin M, |(D ω).reportError none
      ((Wd ω).source.capture ((Wd ω).source.first (b₀ + j)))| ≤ E := fun j => by
    by_contra hj
    exact h1 (Set.mem_iUnion.2 ⟨j, lt_of_not_ge hj⟩)
  have hcard : 2 * (Finset.univ.filter fun j : Fin M =>
      (D ω).reportOutlier none (b₀ + j) ≠ 0).card < M := by
    have h2' : ¬ (M - M / 2 ≤ (Finset.univ.filter fun j : Fin M =>
        (D ω).reportOutlier none (b₀ + j) ≠ 0).card) := h2
    omega
  exact absurd (capture_medianResidualEst_error_le_of_bias_zero (hW ω) (hD.shaped ω) b₀ M herr
    (fun j => abs_capture_sub_le_of_devices (hW ω) (hD.shaped ω) hκ b₀ M j) hbias hcard)
    (not_le.2 hω)

/-- **The capture timestamp filter with arbitrary pause bias**
(`streaming_capture_deviceFilter_fail_le_of_pauseBound`). For any `f.pauseReportBias none` and
pause-backlog budget `B`, the event that the capture median misses by more than
`E + q / 2 + 2 κ T + |pauseReportBias none| B` while every clean block has host-pause backlog at
most `B` has probability at most
`M · 2 exp (-E² / (2 reportSize none ²)) + C(M, M - M / 2) p ^ (M - M / 2)`. -/
theorem streaming_capture_deviceFilter_fail_le_of_pauseBound [DecidableEq H] [Countable H]
    (hD : Prior m f P D) {Wd : Ω → World H R} (hW : ∀ ω, Devices m f (D ω) (Wd ω))
    (hκ : Real.exp m.clockTolerance - 1 < 1) (b₀ M : ℕ) {E B : ℝ} (hE : 0 ≤ E) :
    P {ω | E + m.reportQuantum none / 2
          + 2 * (Real.exp m.clockTolerance - 1) * deviceSpan m none M
          + |f.pauseReportBias none| * B
        < |medianResidualEst (List.ofFn (captureWindow (Wd ω) b₀ M))
          - ((Wd ω).clock (Wd ω).sender).read ((Wd ω).source.capture ((Wd ω).source.first b₀))|
      ∧ ∀ j : Fin M, (D ω).reportOutlier none (b₀ + j) = 0 →
          GenerativeWorld.backlog ((D ω).hostPaused (Wd ω).sender)
            (capturePrePauseTime (Wd ω) (D ω) (b₀ + j)) ≤ B}
      ≤ M * ENNReal.ofReal (2 * Real.exp (-E ^ 2 / (2 * f.reportSize none ^ 2)))
        + ENNReal.ofReal (M.choose (M - M / 2) * f.reportOutlierRate none ^ (M - M / 2)) := by
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add
    (measure_capture_reportError_window_gt_le hD hW b₀ M hE)
    (measure_window_outliers_ge_le_rate hD none b₀ M (M - M / 2))))
  intro ω hω
  by_contra hno
  rw [Set.mem_union, not_or] at hno
  obtain ⟨h1, h2⟩ := hno
  have herr : ∀ j : Fin M, |(D ω).reportError none
      ((Wd ω).source.capture ((Wd ω).source.first (b₀ + j)))| ≤ E := fun j => by
    by_contra hj
    exact h1 (Set.mem_iUnion.2 ⟨j, lt_of_not_ge hj⟩)
  have hcard : 2 * (Finset.univ.filter fun j : Fin M =>
      (D ω).reportOutlier none (b₀ + j) ≠ 0).card < M := by
    have h2' : ¬ (M - M / 2 ≤ (Finset.univ.filter fun j : Fin M =>
        (D ω).reportOutlier none (b₀ + j) ≠ 0).card) := h2
    omega
  exact absurd (capture_medianResidualEst_error_le (hW ω) (hD.shaped ω) b₀ M herr
    (fun j => abs_capture_sub_le_of_devices (hW ω) (hD.shaped ω) hκ b₀ M j) hω.2 hcard)
    (not_le.2 hω.1)

/-- **The playback timestamp filter fails rarely** (`streaming_speaker_deviceFilter_fail_le`). In
every random world of member `f` with `f.pauseReportBias (some (m.device r)) = 0` and
`κ = exp m.clockTolerance - 1 < 1`, the median of the residuals of the `M` playback blocks of
speaker `r` from `b₀` misses the speaker's host clock reading when block `b₀` leaves by more than
`E + q / 2 + 2 κ T` with probability at most
`M · 2 exp (-E² / (2 reportSize²)) + C(M, M - M / 2) p ^ (M - M / 2)`, for the speaker's device,
its quantisation step `q`, `T = deviceSpan m (some (m.device r)) M` and its outlier rate `p`. -/
theorem streaming_speaker_deviceFilter_fail_le [DecidableEq H] [Countable H]
    (hD : Prior m f P D) {Wd : Ω → World H R} (hW : ∀ ω, Devices m f (D ω) (Wd ω))
    (hκ : Real.exp m.clockTolerance - 1 < 1) (r : Fin R)
    (hbias : f.pauseReportBias (some (m.device r)) = 0) (b₀ M : ℕ) {E : ℝ} (hE : 0 ≤ E) :
    P {ω | E + m.reportQuantum (some (m.device r)) / 2
          + 2 * (Real.exp m.clockTolerance - 1) * deviceSpan m (some (m.device r)) M
        < |medianResidualEst (List.ofFn (speakerWindow (Wd ω) r b₀ M))
          - ((Wd ω).clock ((Wd ω).host r)).read
            (((Wd ω).speaker r).out (((Wd ω).speaker r).first b₀))|}
      ≤ M * ENNReal.ofReal
          (2 * Real.exp (-E ^ 2 / (2 * f.reportSize (some (m.device r)) ^ 2)))
        + ENNReal.ofReal (M.choose (M - M / 2)
          * f.reportOutlierRate (some (m.device r)) ^ (M - M / 2)) := by
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add
    (measure_speaker_reportError_window_gt_le hD hW r b₀ M hE)
    (measure_window_outliers_ge_le_rate hD (some (m.device r)) b₀ M (M - M / 2))))
  intro ω hω
  by_contra hno
  rw [Set.mem_union, not_or] at hno
  obtain ⟨h1, h2⟩ := hno
  have herr : ∀ j : Fin M, |(D ω).reportError (some (m.device r))
      (((Wd ω).speaker r).out (((Wd ω).speaker r).first (b₀ + j)))| ≤ E := fun j => by
    by_contra hj
    exact h1 (Set.mem_iUnion.2 ⟨j, lt_of_not_ge hj⟩)
  have hcard : 2 * (Finset.univ.filter fun j : Fin M =>
      (D ω).reportOutlier (some (m.device r)) (b₀ + j) ≠ 0).card < M := by
    have h2' : ¬ (M - M / 2 ≤ (Finset.univ.filter fun j : Fin M =>
        (D ω).reportOutlier (some (m.device r)) (b₀ + j) ≠ 0).card) := h2
    omega
  exact absurd (speaker_medianResidualEst_error_le_of_bias_zero (hW ω) (hD.shaped ω) r b₀ M herr
    (fun j => abs_out_sub_le_of_devices (hW ω) (hD.shaped ω) hκ r b₀ M j) hbias hcard)
    (not_le.2 hω)

/-- **The playback timestamp filter with arbitrary pause bias**
(`streaming_speaker_deviceFilter_fail_le_of_pauseBound`). The playback counterpart of
`streaming_capture_deviceFilter_fail_le_of_pauseBound` for speaker `r`. -/
theorem streaming_speaker_deviceFilter_fail_le_of_pauseBound [DecidableEq H] [Countable H]
    (hD : Prior m f P D) {Wd : Ω → World H R} (hW : ∀ ω, Devices m f (D ω) (Wd ω))
    (hκ : Real.exp m.clockTolerance - 1 < 1) (r : Fin R) (b₀ M : ℕ) {E B : ℝ} (hE : 0 ≤ E) :
    P {ω | E + m.reportQuantum (some (m.device r)) / 2
          + 2 * (Real.exp m.clockTolerance - 1) * deviceSpan m (some (m.device r)) M
          + |f.pauseReportBias (some (m.device r))| * B
        < |medianResidualEst (List.ofFn (speakerWindow (Wd ω) r b₀ M))
          - ((Wd ω).clock ((Wd ω).host r)).read
            (((Wd ω).speaker r).out (((Wd ω).speaker r).first b₀))|
      ∧ ∀ j : Fin M, (D ω).reportOutlier (some (m.device r)) (b₀ + j) = 0 →
          GenerativeWorld.backlog ((D ω).hostPaused ((Wd ω).host r))
            (speakerPrePauseTime (hW ω) r (b₀ + j)) ≤ B}
      ≤ M * ENNReal.ofReal
          (2 * Real.exp (-E ^ 2 / (2 * f.reportSize (some (m.device r)) ^ 2)))
        + ENNReal.ofReal (M.choose (M - M / 2)
          * f.reportOutlierRate (some (m.device r)) ^ (M - M / 2)) := by
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add
    (measure_speaker_reportError_window_gt_le hD hW r b₀ M hE)
    (measure_window_outliers_ge_le_rate hD (some (m.device r)) b₀ M (M - M / 2))))
  intro ω hω
  by_contra hno
  rw [Set.mem_union, not_or] at hno
  obtain ⟨h1, h2⟩ := hno
  have herr : ∀ j : Fin M, |(D ω).reportError (some (m.device r))
      (((Wd ω).speaker r).out (((Wd ω).speaker r).first (b₀ + j)))| ≤ E := fun j => by
    by_contra hj
    exact h1 (Set.mem_iUnion.2 ⟨j, lt_of_not_ge hj⟩)
  have hcard : 2 * (Finset.univ.filter fun j : Fin M =>
      (D ω).reportOutlier (some (m.device r)) (b₀ + j) ≠ 0).card < M := by
    have h2' : ¬ (M - M / 2 ≤ (Finset.univ.filter fun j : Fin M =>
        (D ω).reportOutlier (some (m.device r)) (b₀ + j) ≠ 0).card) := h2
    omega
  exact absurd (speaker_medianResidualEst_error_le (hW ω) (hD.shaped ω) r b₀ M herr
    (fun j => abs_out_sub_le_of_devices (hW ω) (hD.shaped ω) hκ r b₀ M j) hω.2 hcard)
    (not_le.2 hω.1)

end DeviceWindows

/-! ## Grounded systems -/

/-- The right-hand side `Bᵀ W y` of the normal equations at host `v`, as one sum over the edges:
`∑ e, c e (w e y e)` with `c e = [tgt e = v] - [src e = v]`. -/
theorem lapRhs_eq_sum {V E : Type*} [Fintype E] [DecidableEq V] (src tgt : E → V)
    (w y : E → ℝ) (v : V) :
    lapRhs src tgt w y v
      = ∑ e, ((if tgt e = v then 1 else 0) - (if src e = v then 1 else 0)) * (w e * y e) := by
  unfold lapRhs
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> ring

/-- **The grounded solve is bounded by its edge values** (`abs_grounded_le`). Under the contraction
hypotheses of `jacobiStep_contracting` with rate `ρ < 1`, a solution `χ` of the grounded system
(`χ r = 0`, and `L χ = Bᵀ W e` at every other host) whose edge values `e` are at most `ε` in size
is at most `ε / (1 - ρ)` in size at every host. -/
theorem abs_grounded_le {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (src tgt : E → V)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (r : V) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hdeg : ∀ v, v ≠ r → 0 < wdeg src tgt w v)
    (hρ : ∀ v, v ≠ r → wdeg src tgt w v - refWeight src tgt w r v ≤ ρ * wdeg src tgt w v)
    (e : E → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (he : ∀ z, |e z| ≤ ε) {χ : V → ℝ} (hχr : χ r = 0)
    (hχ : ∀ v, v ≠ r → lapApply src tgt w χ v = lapRhs src tgt w e v) (u : V) :
    |χ u| ≤ ε / (1 - ρ) := by
  have h := graphBlueShift_dist_le src tgt w r hw hρ0 hρ1 hdeg hρ e hχr hχ 0
  have hJ := dist_zero_jacobiStep_le src tgt w hw r hdeg e hε he
  have h0 : graphBlueShift src tgt w e r 0 = 0 := rfl
  rw [h0, pow_zero, mul_one] at h
  have hu := dist_le_pi_dist (0 : V → ℝ) χ u
  rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs] at hu
  exact hu.trans (h.trans (div_le_div_of_nonneg_right hJ (by linarith)))

/-- **The error of a least-squares fit with other weights** (`lapApply_sub_add_eq`). Let `φ` solve
the normal equations at host `v` for the edge values `y` with weights `w'`, and `ψ` those for the
edge values `x` with weights `w`. Then `φ - θ + ψ` solves them at `v` with weights `w'` for the edge
values `(y - (Δθ - x)) + (w' - w) / w' · (Δψ - x)`, where `Δθ e = θ (tgt e) - θ (src e)`: the
errors of `y` as measurements of `Δθ - x`, plus the mismatch of the weights times the residuals of
`ψ`. -/
theorem lapApply_sub_add_eq {V E : Type*} [Fintype E] [DecidableEq V] (src tgt : E → V)
    {w w' : E → ℝ} (hw' : ∀ e, w' e ≠ 0) {φ θ ψ : V → ℝ} {x y : E → ℝ} {v : V}
    (hφ : lapApply src tgt w' φ v = lapRhs src tgt w' y v)
    (hψ : lapApply src tgt w ψ v = lapRhs src tgt w x v) :
    lapApply src tgt w' (fun u => φ u - θ u + ψ u) v
      = lapRhs src tgt w' (fun e => (y e - (θ (tgt e) - θ (src e) - x e))
        + (w' e - w e) / w' e * (ψ (tgt e) - ψ (src e) - x e)) v := by
  have h1 : lapRhs src tgt w' (fun e => φ (tgt e) - φ (src e)) v = lapRhs src tgt w' y v := hφ
  have h2 : lapRhs src tgt w (fun e => ψ (tgt e) - ψ (src e)) v = lapRhs src tgt w x v := hψ
  have key : lapRhs src tgt w'
        (fun e => (φ (tgt e) - θ (tgt e) + ψ (tgt e)) - (φ (src e) - θ (src e) + ψ (src e))) v
      - lapRhs src tgt w' (fun e => (y e - (θ (tgt e) - θ (src e) - x e))
        + (w' e - w e) / w' e * (ψ (tgt e) - ψ (src e) - x e)) v
      = (lapRhs src tgt w' (fun e => φ (tgt e) - φ (src e)) v - lapRhs src tgt w' y v)
        + (lapRhs src tgt w (fun e => ψ (tgt e) - ψ (src e)) v - lapRhs src tgt w x v) := by
    simp only [lapRhs_eq_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hne := hw' e
    field_simp
    ring
  show lapRhs src tgt w'
      (fun e => (φ (tgt e) - θ (tgt e) + ψ (tgt e)) - (φ (src e) - θ (src e) + ψ (src e))) v = _
  linarith

/-! ## The mesh BLUE -/

section Mesh

variable {H : Type} [Fintype H] [DecidableEq H]

omit [Fintype H] [DecidableEq H] in
/-- The two hosts of an edge span it. -/
theorem mk_edgeSrc_edgeTgt (e : Edge H) : s(edgeSrc e, edgeTgt e) = e.1 :=
  (GenerativeWorld.refOrientation H e).2

omit [Fintype H] [DecidableEq H] in
/-- The two hosts of an edge differ. -/
theorem edgeSrc_ne_edgeTgt (e : Edge H) : edgeSrc e ≠ edgeTgt e := fun h =>
  e.2 (by rw [← mk_edgeSrc_edgeTgt e, h]; exact Sym2.mk_isDiag_iff.2 rfl)

/-- At most `|H| - 1` edges of the complete host graph meet a host. -/
theorem card_incident_le (v : H) :
    (Finset.univ.filter fun e : Edge H => edgeTgt e = v ∨ edgeSrc e = v).card
      ≤ Fintype.card H - 1 := by
  set other : Edge H → H := fun e => if edgeTgt e = v then edgeSrc e else edgeTgt e with hother
  have hspan : ∀ e : Edge H, (edgeTgt e = v ∨ edgeSrc e = v) → e.1 = s(v, other e) := by
    intro e he
    rw [← mk_edgeSrc_edgeTgt e]
    simp only [hother]
    split_ifs with ht
    · rw [ht, Sym2.eq_swap]
    · rw [he.resolve_left ht]
  have hmaps : Set.MapsTo other
      ↑(Finset.univ.filter fun e : Edge H => edgeTgt e = v ∨ edgeSrc e = v)
      ↑(Finset.univ.erase v) := by
    intro e he
    have he' : edgeTgt e = v ∨ edgeSrc e = v := by simpa using he
    rw [Finset.coe_erase, Finset.coe_univ]
    refine ⟨Set.mem_univ _, fun hv => e.2 ?_⟩
    have hv' : other e = v := hv
    rw [hspan e he', hv']
    exact Sym2.mk_isDiag_iff.2 rfl
  have hinj : Set.InjOn other
      ↑(Finset.univ.filter fun e : Edge H => edgeTgt e = v ∨ edgeSrc e = v) := by
    intro e he e' he' heq
    have h1 : edgeTgt e = v ∨ edgeSrc e = v := by simpa using he
    have h2 : edgeTgt e' = v ∨ edgeSrc e' = v := by simpa using he'
    exact Subtype.ext ((hspan e h1).trans (by rw [heq]; exact (hspan e' h2).symm))
  calc _ ≤ (Finset.univ.erase v).card := Finset.card_le_card_of_injOn other hmaps hinj
    _ = Fintype.card H - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

/-- With edge weights in `[0, wmax]`, every host has weighted degree at most `(|H| - 1) wmax`. -/
theorem wdeg_le_card_mul {w : Edge H → ℝ} {wmax : ℝ} (hmax : ∀ e, w e ≤ wmax)
    (hwmax : 0 ≤ wmax) (v : H) :
    wdeg edgeSrc edgeTgt w v ≤ ((Fintype.card H : ℝ) - 1) * wmax := by
  have hterm : ∀ e : Edge H,
      (if edgeTgt e = v then w e else 0) + (if edgeSrc e = v then w e else 0)
        ≤ if edgeTgt e = v ∨ edgeSrc e = v then wmax else 0 := by
    intro e
    by_cases ht : edgeTgt e = v <;> by_cases hs : edgeSrc e = v
    · exact absurd (hs.trans ht.symm) (edgeSrc_ne_edgeTgt e)
    · rw [ite_eq_left ht, ite_eq_right hs, ite_eq_left (Or.inl ht), add_zero]
      exact hmax e
    · rw [ite_eq_right ht, ite_eq_left hs, ite_eq_left (Or.inr hs), zero_add]
      exact hmax e
    · rw [ite_eq_right ht, ite_eq_right hs, ite_eq_right (not_or.2 ⟨ht, hs⟩), add_zero]
  have hcard := card_incident_le v
  have hH1 : 1 ≤ Fintype.card H := Fintype.card_pos_iff.2 ⟨v⟩
  calc wdeg edgeSrc edgeTgt w v
      = ∑ e, ((if edgeTgt e = v then w e else 0) + (if edgeSrc e = v then w e else 0)) := by
        unfold wdeg
        rw [Finset.sum_add_distrib]
    _ ≤ ∑ e : Edge H, (if edgeTgt e = v ∨ edgeSrc e = v then wmax else 0) :=
        Finset.sum_le_sum fun e _ => hterm e
    _ = (Finset.univ.filter fun e : Edge H => edgeTgt e = v ∨ edgeSrc e = v).card * wmax := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Fintype.card H - 1 : ℕ) : ℝ) * wmax := by gcongr
    _ = ((Fintype.card H : ℝ) - 1) * wmax := by rw [Nat.cast_sub hH1, Nat.cast_one]

/-- For nonnegative weights, the weight of the edges between `v` and the reference host is at most
the weighted degree of `v`. -/
theorem refWeight_le_wdeg {w : Edge H → ℝ} (hw0 : ∀ e, 0 ≤ w e) (r v : H) :
    refWeight edgeSrc edgeTgt w r v ≤ wdeg edgeSrc edgeTgt w v := by
  unfold refWeight wdeg
  refine add_le_add (Finset.sum_le_sum fun e _ => ?_) (Finset.sum_le_sum fun e _ => ?_)
  · by_cases ht : edgeTgt e = v
    · by_cases hs : edgeSrc e = r
      · rw [ite_eq_left ⟨ht, hs⟩, ite_eq_left ht]
      · rw [ite_eq_right fun h => hs h.2, ite_eq_left ht]
        exact hw0 e
    · rw [ite_eq_right fun h => ht h.1, ite_eq_right ht]
  · by_cases hs : edgeSrc e = v
    · by_cases ht : edgeTgt e = r
      · rw [ite_eq_left ⟨hs, ht⟩, ite_eq_left hs]
      · rw [ite_eq_right fun h => ht h.2, ite_eq_left hs]
        exact hw0 e
    · rw [ite_eq_right fun h => hs h.1, ite_eq_right hs]

/-- In the complete host graph every host `v` other than the reference host `r` has an edge to
`r`, so the weight of its edges to `r` is at least the least weight `wmin`. -/
theorem le_refWeight {w : Edge H → ℝ} {wmin : ℝ} (hmin : ∀ e, wmin ≤ w e) (hw0 : ∀ e, 0 ≤ w e)
    {r v : H} (hv : v ≠ r) : wmin ≤ refWeight edgeSrc edgeTgt w r v := by
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, z₀ = GenerativeWorld.pairOf r v hv.symm := ⟨_, rfl⟩
  have hnn₁ : ∀ e ∈ (Finset.univ : Finset (Edge H)),
      0 ≤ (if edgeTgt e = v ∧ edgeSrc e = r then w e else 0) := fun e _ => by
    split_ifs
    · exact hw0 e
    · exact le_rfl
  have hnn₂ : ∀ e ∈ (Finset.univ : Finset (Edge H)),
      0 ≤ (if edgeSrc e = v ∧ edgeTgt e = r then w e else 0) := fun e _ => by
    split_ifs
    · exact hw0 e
    · exact le_rfl
  unfold refWeight
  rcases GenerativeWorld.refOrientation_pairOf r v hv.symm with hp | hp
  · rw [← hz₀] at hp
    have hs : edgeSrc z₀ = r := by unfold edgeSrc; rw [hp]
    have ht : edgeTgt z₀ = v := by unfold edgeTgt; rw [hp]
    have h1 := Finset.single_le_sum hnn₁ (Finset.mem_univ z₀)
    simp only [hs, ht, and_self, ite_true] at h1
    have h2 := Finset.sum_nonneg hnn₂
    linarith [hmin z₀]
  · rw [← hz₀] at hp
    have hs : edgeSrc z₀ = v := by unfold edgeSrc; rw [hp]
    have ht : edgeTgt z₀ = r := by unfold edgeTgt; rw [hp]
    have h1 := Finset.single_le_sum hnn₂ (Finset.mem_univ z₀)
    simp only [hs, ht, and_self, ite_true] at h1
    have h2 := Finset.sum_nonneg hnn₁
    linarith [hmin z₀]

/-- The closed-form Jacobi rate of the complete host graph (`meshJacobiRate`):
`1 - wmin / ((|H| - 1) wmax)` for edge weights in `[wmin, wmax]`. -/
noncomputable def meshJacobiRate (H : Type) [Fintype H] (wmin wmax : ℝ) : ℝ :=
  1 - wmin / (((Fintype.card H : ℝ) - 1) * wmax)

/-- **The Jacobi sweeps of the complete host graph contract at a closed-form rate**
(`meshJacobi_contraction`). With `|H| ≥ 2` hosts and edge weights in `[wmin, wmax]`, `wmin > 0`, the
rate `meshJacobiRate H wmin wmax` lies in `[0, 1)` and satisfies the hypotheses of
`jacobiStep_contracting` for every reference host `r`. -/
theorem meshJacobi_contraction (hH : 2 ≤ Fintype.card H) {w : Edge H → ℝ} {wmin wmax : ℝ}
    (hmin : 0 < wmin) (hminmax : wmin ≤ wmax) (hw : ∀ e, wmin ≤ w e ∧ w e ≤ wmax) (r : H) :
    0 ≤ meshJacobiRate H wmin wmax ∧ meshJacobiRate H wmin wmax < 1
      ∧ (∀ v, v ≠ r → 0 < wdeg edgeSrc edgeTgt w v)
      ∧ ∀ v, v ≠ r → wdeg edgeSrc edgeTgt w v - refWeight edgeSrc edgeTgt w r v
        ≤ meshJacobiRate H wmin wmax * wdeg edgeSrc edgeTgt w v := by
  have hw0 : ∀ e, 0 ≤ w e := fun e => hmin.le.trans (hw e).1
  have hN : (1 : ℝ) ≤ (Fintype.card H : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card H := by exact_mod_cast hH
    linarith
  have hwmax : 0 < wmax := hmin.trans_le hminmax
  have hden : 0 < ((Fintype.card H : ℝ) - 1) * wmax := mul_pos (by linarith) hwmax
  have hq : 0 < wmin / (((Fintype.card H : ℝ) - 1) * wmax) := div_pos hmin hden
  have hq1 : wmin / (((Fintype.card H : ℝ) - 1) * wmax) ≤ 1 := by
    rw [div_le_one hden]
    nlinarith
  have href : ∀ v, v ≠ r → wmin ≤ refWeight edgeSrc edgeTgt w r v := fun v hv =>
    le_refWeight (fun e => (hw e).1) hw0 hv
  refine ⟨by unfold meshJacobiRate; linarith, by unfold meshJacobiRate; linarith,
    fun v hv => hmin.trans_le ((href v hv).trans (refWeight_le_wdeg hw0 r v)), fun v hv => ?_⟩
  have hdeg := wdeg_le_card_mul (fun e => (hw e).2) hwmax.le v
  have h1 : wmin / (((Fintype.card H : ℝ) - 1) * wmax) * wdeg edgeSrc edgeTgt w v ≤ wmin := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    exact mul_le_mul_of_nonneg_left hdeg hmin.le
  unfold meshJacobiRate
  linarith [href v hv]

/-- The error bound of the mesh BLUE after `n` Jacobi sweeps (`meshBlueBound`), with
`ρ = meshJacobiRate H wmin wmax`: `(Y ρⁿ + εp + η X (3 - ρ) / (1 - ρ)) / (1 - ρ)`. Here `Y` bounds
the sum of the sizes of the edge measurements, `εp` their errors, `η` the relative error of the
estimator's weights, and `X` the size of the split terms `(1/2 - σ) R` of the edges. -/
noncomputable def meshBlueBound (H : Type) [Fintype H] (wmin wmax Y εp η X : ℝ) (n : ℕ) : ℝ :=
  (Y * meshJacobiRate H wmin wmax ^ n + εp
      + η * (X * (3 - meshJacobiRate H wmin wmax) / (1 - meshJacobiRate H wmin wmax)))
    / (1 - meshJacobiRate H wmin wmax)

/-- **The mesh BLUE after `n` Jacobi sweeps** (`meshBlue_error_le`). On the complete graph of
`|H| ≥ 2` hosts with reference host `r`, let `ψ` be the exact weighted least-squares solution for
the split terms `x` with weights `w` (the BLUE), and let the estimator run `n` sweeps of
`graphBlueShift` with weights `w'` on measurements `y` of the differences of `θ` minus `x`, where
`θ r = 0`. If both weight vectors lie in `[wmin, wmax]`, `w'` is within the relative error `η` of
`w`, every measurement is within `εp` and every split term is at most `X` in size, then the
estimate is within `meshBlueBound H wmin wmax (∑ e, |y e|) εp η X n` of `θ - ψ` at every host. -/
theorem meshBlue_error_le (hH : 2 ≤ Fintype.card H) {r : H} {w w' : Edge H → ℝ}
    {wmin wmax η εp X : ℝ} (hmin : 0 < wmin) (hminmax : wmin ≤ wmax)
    (hw : ∀ e, wmin ≤ w e ∧ w e ≤ wmax) (hw' : ∀ e, wmin ≤ w' e ∧ w' e ≤ wmax)
    (hη0 : 0 ≤ η) (hη : ∀ e, |w' e - w e| ≤ η * w' e) (hεp : 0 ≤ εp) (hX0 : 0 ≤ X)
    {θ ψ : H → ℝ} {x y : Edge H → ℝ} (hX : ∀ e, |x e| ≤ X) (hθr : θ r = 0) (hψr : ψ r = 0)
    (hψ : ∀ v, v ≠ r → lapApply edgeSrc edgeTgt w ψ v = lapRhs edgeSrc edgeTgt w x v)
    (hy : ∀ e, |y e - (θ (edgeTgt e) - θ (edgeSrc e) - x e)| ≤ εp) (n : ℕ) (u : H) :
    |graphBlueShift edgeSrc edgeTgt w' y r n u - (θ u - ψ u)|
      ≤ meshBlueBound H wmin wmax (∑ e, |y e|) εp η X n := by
  set ρ := meshJacobiRate H wmin wmax with hρdef
  obtain ⟨hρ0, hρ1, hdeg, hρ⟩ := meshJacobi_contraction hH hmin hminmax hw r
  obtain ⟨-, -, hdeg', hρ'⟩ := meshJacobi_contraction hH hmin hminmax hw' r
  have hu : 0 < 1 - ρ := by linarith
  have hw0 : ∀ e, 0 ≤ w e := fun e => hmin.le.trans (hw e).1
  have hw'pos : ∀ e, 0 < w' e := fun e => hmin.trans_le (hw' e).1
  have hw'0 : ∀ e, 0 ≤ w' e := fun e => (hw'pos e).le
  -- the exact weighted least-squares solution for the estimator's weights
  obtain ⟨φ, ⟨hφr, hφ⟩, -⟩ := existsUnique_grounded edgeSrc edgeTgt w' r hw'0 hρ0 hρ1 hdeg'
    hρ' (lapRhs edgeSrc edgeTgt w' y)
  -- the residual of the sweeps
  have hY0 : 0 ≤ ∑ e, |y e| := Finset.sum_nonneg fun e _ => abs_nonneg (y e)
  have hjac : |graphBlueShift edgeSrc edgeTgt w' y r n u - φ u|
      ≤ (∑ e, |y e|) * ρ ^ n / (1 - ρ) := by
    have h := graphBlueShift_dist_le edgeSrc edgeTgt w' r hw'0 hρ0 hρ1 hdeg' hρ' y hφr hφ n
    have hJ := dist_zero_jacobiStep_le edgeSrc edgeTgt w' hw'0 r hdeg' y hY0
      fun e => Finset.single_le_sum (fun e _ => abs_nonneg (y e)) (Finset.mem_univ e)
    rw [← Real.dist_eq]
    refine (dist_le_pi_dist _ _ u).trans (h.trans ?_)
    gcongr
  -- the size of the exact BLUE
  have hψb : ∀ v, |ψ v| ≤ X / (1 - ρ) := fun v =>
    abs_grounded_le edgeSrc edgeTgt w hw0 r hρ0 hρ1 hdeg hρ x hX0 hX hψr hψ v
  -- the edge values of the remaining error: the measurement error plus the weight mismatch
  set residualEdge : Edge H → ℝ := fun e => (y e - (θ (edgeTgt e) - θ (edgeSrc e) - x e))
    + (w' e - w e) / w' e * (ψ (edgeTgt e) - ψ (edgeSrc e) - x e)
  have hB0 : 0 ≤ εp + η * (X * (3 - ρ) / (1 - ρ)) :=
    add_nonneg hεp (mul_nonneg hη0 (div_nonneg (mul_nonneg hX0 (by linarith)) hu.le))
  have hresb : ∀ e, |residualEdge e| ≤ εp + η * (X * (3 - ρ) / (1 - ρ)) := by
    intro e
    have h1 : |(w' e - w e) / w' e| ≤ η := by
      rw [abs_div, abs_of_pos (hw'pos e), div_le_iff₀ (hw'pos e)]
      exact hη e
    have h2 : |ψ (edgeTgt e) - ψ (edgeSrc e) - x e| ≤ X * (3 - ρ) / (1 - ρ) := by
      have e3 : X * (3 - ρ) / (1 - ρ) = X / (1 - ρ) + X / (1 - ρ) + X := by
        field_simp
        ring
      rw [e3]
      have h3 := abs_sub (ψ (edgeTgt e) - ψ (edgeSrc e)) (x e)
      have h4 := abs_sub (ψ (edgeTgt e)) (ψ (edgeSrc e))
      linarith [hψb (edgeTgt e), hψb (edgeSrc e), hX e]
    calc |residualEdge e| ≤ |y e - (θ (edgeTgt e) - θ (edgeSrc e) - x e)|
          + |(w' e - w e) / w' e| * |ψ (edgeTgt e) - ψ (edgeSrc e) - x e| := by
          rw [← abs_mul]
          exact abs_add_le _ _
      _ ≤ εp + η * (X * (3 - ρ) / (1 - ρ)) :=
          add_le_add (hy e) (mul_le_mul h1 h2 (abs_nonneg _) hη0)
  -- the remaining error solves the grounded system with weights `w'` and edge values `residualEdge`
  set χ : H → ℝ := fun v => φ v - θ v + ψ v with hχ
  have hχr : χ r = 0 := by
    simp only [hχ, hφr, hθr, hψr]
    ring
  have hχeq : ∀ v, v ≠ r →
      lapApply edgeSrc edgeTgt w' χ v = lapRhs edgeSrc edgeTgt w' residualEdge v := fun v hv =>
    lapApply_sub_add_eq edgeSrc edgeTgt (fun e => (hw'pos e).ne') (hφ v hv) (hψ v hv)
  have hχb := abs_grounded_le edgeSrc edgeTgt w' hw'0 r hρ0 hρ1 hdeg' hρ' residualEdge hB0 hresb
    hχr hχeq u
  have hsplit : graphBlueShift edgeSrc edgeTgt w' y r n u - (θ u - ψ u)
      = (graphBlueShift edgeSrc edgeTgt w' y r n u - φ u) + χ u := by
    simp only [hχ]
    ring
  rw [hsplit]
  calc _ ≤ |graphBlueShift edgeSrc edgeTgt w' y r n u - φ u| + |χ u| := abs_add_le _ _
    _ ≤ (∑ e, |y e|) * ρ ^ n / (1 - ρ) + (εp + η * (X * (3 - ρ) / (1 - ρ))) / (1 - ρ) :=
        add_le_add hjac hχb
    _ = meshBlueBound H wmin wmax (∑ e, |y e|) εp η X n := by
        unfold meshBlueBound
        rw [← hρdef]
        ring

omit [Fintype H] [DecidableEq H] in
/-- **Weights from measured round-trip times** (`abs_splitWeight_sub_le`): if a measured round-trip
time `R'` is within `εr` of the true `R > 0`, the weight `splitWeight k R'` differs from
`splitWeight k R` by at most `εr (2 R + εr) / R²` times `splitWeight k R'`. This is the relative
error `η` of the weights in `streaming_meshBlue_fail_le`. -/
theorem abs_splitWeight_sub_le {k R R' εr : ℝ} (hk : 0 ≤ k) (hR : 0 < R) (hR' : 0 < R')
    (h : |R' - R| ≤ εr) :
    |splitWeight k R' - splitWeight k R| ≤ εr * (2 * R + εr) / R ^ 2 * splitWeight k R' := by
  have hR0 := hR.ne'
  have hR'0 := hR'.ne'
  have hw' : 0 ≤ splitWeight k R' := div_nonneg (by linarith) (sq_nonneg _)
  have e : splitWeight k R' - splitWeight k R
      = splitWeight k R' * ((R ^ 2 - R' ^ 2) / R ^ 2) := by
    unfold splitWeight
    field_simp
  have hsq : |R ^ 2 - R' ^ 2| ≤ εr * (2 * R + εr) := by
    have e2 : R ^ 2 - R' ^ 2 = (R - R') * (R + R') := by ring
    rw [e2, abs_mul, abs_of_pos (by linarith : 0 < R + R')]
    have h1 : |R - R'| ≤ εr := by rwa [abs_sub_comm]
    have h2 : R + R' ≤ 2 * R + εr := by linarith [(abs_le.1 h).2]
    calc |R - R'| * (R + R') ≤ εr * (R + R') := mul_le_mul_of_nonneg_right h1 (by linarith)
      _ ≤ εr * (2 * R + εr) := mul_le_mul_of_nonneg_left h2 ((abs_nonneg _).trans h1)
  rw [e, abs_mul, abs_of_nonneg hw', abs_div, abs_of_pos (by positivity : (0 : ℝ) < R ^ 2),
    mul_comm (εr * (2 * R + εr) / R ^ 2)]
  gcongr

/-- **The mesh BLUE fails rarely** (`streaming_meshBlue_fail_le`). In every random world of member
`f` with `|H| ≥ 2` hosts, let edge `z` measure at true time `t` the reading of the clock of
`edgeTgt z` minus that of `edgeSrc z` plus `(σ_z - 1/2) R_z`, for the split `σ_z` and the round-trip
time `R_z` of the edge, and let the estimator weigh it by `w' z`. Suppose that outside an event of
probability at most `pEdge z` the measurement is within `εp`, and the weight lies in
`[wmin, wmax]` and within the relative error `η` of `edgeWeight m f z`, which also lies in
`[wmin, wmax]`. Then `n` Jacobi sweeps of `graphBlueShift` miss `C_h(t) - C_sender(t)` minus the
exact BLUE `blueShift` of the gauge shift by more than `meshBlueBound` at some host `h` with
probability at most `∑ z, pEdge z`. -/
theorem streaming_meshBlue_fail_le {Ω : Type} [MeasurableSpace Ω] {R : ℕ} {m : Told H R}
    {f : Member m} {P : Measure Ω} {D : Ω → Draw H R} (hD : Prior m f P D)
    {Wd : Ω → World H R} (hH : 2 ≤ Fintype.card H) (t : Time) {wmin wmax η εp : ℝ}
    (hmin : 0 < wmin) (hminmax : wmin ≤ wmax) (hη0 : 0 ≤ η) (hεp : 0 ≤ εp)
    (hw : ∀ z, wmin ≤ edgeWeight m f z ∧ edgeWeight m f z ≤ wmax)
    {off w' : Ω → Edge H → ℝ} {good : Edge H → Set Ω} {pEdge : Edge H → ℝ≥0∞}
    (hgood : ∀ z, P (good z)ᶜ ≤ pEdge z)
    (hoff : ∀ ω z, ω ∈ good z →
      |off ω z - (((Wd ω).clock (edgeTgt z)).read t - ((Wd ω).clock (edgeSrc z)).read t
        + ((D ω).split (edgeSrc z) (edgeTgt z) - 1 / 2) * f.roundTrip (edgeSrc z) (edgeTgt z))|
        ≤ εp)
    (hw' : ∀ ω z, ω ∈ good z →
      (wmin ≤ w' ω z ∧ w' ω z ≤ wmax) ∧ |w' ω z - edgeWeight m f z| ≤ η * w' ω z)
    (n : ℕ) :
    P {ω | ∃ h : H, meshBlueBound H wmin wmax (∑ z, |off ω z|) εp η (edgeMeasBound m f) n
        < |graphBlueShift edgeSrc edgeTgt (w' ω) (off ω) m.sender n h
          - ((((Wd ω).clock h).read t - ((Wd ω).clock m.sender).read t)
            - blueShift m f (D ω).edgeSplits h)|}
      ≤ ∑ z, pEdge z := by
  refine (measure_mono ?_).trans ((measure_iUnion_fintype_le P _).trans
    (Finset.sum_le_sum fun z _ => hgood z))
  intro ω hω
  obtain ⟨h, hh⟩ := hω
  by_contra hno
  have hall : ∀ z, ω ∈ good z := fun z => by
    by_contra hz
    exact hno (Set.mem_iUnion.2 ⟨z, hz⟩)
  refine absurd ?_ (not_le.2 hh)
  have hs : ∀ z, (D ω).edgeSplits z ∈ Set.Icc (0 : ℝ) 1 := fun z =>
    Set.Ioo_subset_Icc_self (hD.split_mem ω _ _)
  refine meshBlue_error_le hH hmin hminmax hw (fun z => (hw' ω z (hall z)).1) hη0
    (fun z => (hw' ω z (hall z)).2) hεp (edgeMeasBound_nonneg m f)
    (θ := fun v => ((Wd ω).clock v).read t - ((Wd ω).clock m.sender).read t)
    (abs_edgeMeas_le m f hs) (sub_self _) (blueShift_sender m f _)
    (fun v hv => blueShift_normal m f _ hv) (fun z => ?_) n h
  refine le_trans (le_of_eq ?_) (hoff ω z (hall z))
  congr 2
  simp only [edgeMeas, Draw.edgeSplits, edgeSrc, edgeTgt]
  ring

end Mesh

end Unisono.Solutions.Optimal.V2
