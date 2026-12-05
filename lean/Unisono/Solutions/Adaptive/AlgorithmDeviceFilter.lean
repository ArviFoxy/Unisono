/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.Algorithm
public import Unisono.Solutions.Adaptive.HandoverFrames
public import Unisono.Solutions.Optimal.PingPongClockV2
public import Unisono.Solutions.Optimal.DeviceFilterTailV2
public import Unisono.Solutions.Optimal.ClockDeviceStreamingBridge
public import Unisono.Solutions.Optimal.CostDecompV2

/-!
# The device filter of the adaptive algorithm in the streaming model

How accurate the readings are at which `Unisono.Solutions.Adaptive.Algorithm` places the blocks of
the capture device and of the playback devices, in every member of the streaming model. Every clock
has a rate within `κ = exp m.clockTolerance - 1` of one.

* **The filter on the ring of callbacks** (`deviceOrigin?_deviceRing`): on the ring of the newest
  `2 win` callbacks, `deviceOrigin?` returns the median of the report residuals over the blocks that
  the pause gate accepts among the newest `win`, or nothing when it accepts none.
* **The origin on a calm window** (`deviceOrigin?_error_le_of_calm`): when the gate accepts more
  than `2 (h - 1)` blocks, each with a pause backlog of at most `B` (`DeviceCalm`), fewer than `h`
  blocks of the window carry a gross outlier and the Gaussian errors of the reports are at most `E`,
  the origin is within `deviceErr` of the reading at which the block starts, minus the block's
  position.
* **The origins of both devices fail rarely** (`streaming_algo_device_fail_le`), for the capture
  device and for the playback device of a speaker, with the Gaussian and outlier tails of the
  windows, and with the probability that a window is not calm.
* **The same for the run of the algorithm** (`streaming_algo_device_run_fail_le`): the rings that
  the run keeps are those of the true callbacks (`algo_capRing`, `algo_outRing`), whatever the
  network does.
* **From the pause gate to calm windows** (`DeviceCallbacks.calm_of_clean`): callbacks without
  backlog that are at most half a block late (`le_gateTol_ofTold`) pass the gate, and near them the
  gate accepts no callback with a large backlog, whatever the host's pauses in between.
* **The readings that the algorithm uses** (`capRead_error_le`, `outRead_error_le`).

What this file does not show: the probability that a window is calm (`DeviceCalm`) under the pauses
of the host and the jitter of the callbacks. A window with few accepted blocks is decided by few
reports, and no bound that is small for every window follows from the outlier rate alone.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost slidingMinEnv pauseGateAccepts
open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ## The filter on the ring of callbacks -/

section DeviceFilter

/-- The newest `n` blocks up to block `b`. -/
def lastBlocks (n b : ℕ) : List ℕ := List.range' (b + 1 - n) (b + 1 - (b + 1 - n))

/-- The blocks `j` with `b - n < j ≤ b`. -/
theorem mem_lastBlocks {n b j : ℕ} : j ∈ lastBlocks n b ↔ b + 1 ≤ j + n ∧ j ≤ b := by
  rw [lastBlocks, List.mem_range'_1]
  omega

/-- **The callback ring of a device** (`deviceRing`): the entries `(j, tcb j, rep j)` of the newest
`cap` blocks up to block `b`, for the handling readings `tcb` and the reports `rep`. -/
def deviceRing (cap : ℕ) (tcb rep : ℕ → ℝ) (b : ℕ) : List (ℕ × ℝ × ℝ) :=
  (lastBlocks cap b).map fun j => (j, tcb j, rep j)

/-- Pushing the entry of a block onto the ring up to the block before gives the ring up to it. -/
theorem pushBounded_deviceRing (cap : ℕ) (tcb rep : ℕ → ℝ) (b : ℕ) :
    pushBounded cap (b + 1, tcb (b + 1), rep (b + 1)) (deviceRing cap tcb rep b)
      = deviceRing cap tcb rep (b + 1) := by
  unfold pushBounded deviceRing
  rw [← List.map_singleton (f := fun j => (j, tcb j, rep j)), ← List.map_append, ← List.map_drop]
  congr 1
  have hlen : (lastBlocks cap b).length = b + 1 - (b + 1 - cap) := List.length_range'
  have happ : lastBlocks cap b ++ [b + 1] = List.range' (b + 1 - cap) (b + 2 - (b + 1 - cap)) := by
    unfold lastBlocks
    rw [show b + 2 - (b + 1 - cap) = (b + 1 - (b + 1 - cap)) + 1 by omega, List.range'_concat]
    congr 2
    omega
  rw [List.length_map, hlen, happ, List.drop_range', lastBlocks]
  congr 1 <;> omega

/-- The ring with the one entry of block zero. -/
theorem pushBounded_deviceRing_zero {cap : ℕ} (hcap : 1 ≤ cap) (tcb rep : ℕ → ℝ) :
    pushBounded cap (0, tcb 0, rep 0) [] = deviceRing cap tcb rep 0 := by
  obtain ⟨c, rfl⟩ : ∃ c, cap = c + 1 := ⟨cap - 1, by omega⟩
  simp [pushBounded, deviceRing, lastBlocks]

private theorem ringValue_deviceRing {cap b j : ℕ} {tcb rep : ℕ → ℝ} (D : ℝ)
    (pick : ℝ × ℝ → ℝ) (hj : j ∈ lastBlocks cap b) :
    ringValue D pick (deviceRing cap tcb rep b) j = pick (tcb j, rep j) := by
  unfold ringValue deviceRing
  have hf : ((lastBlocks cap b).map fun j => (j, tcb j, rep j)).find? (fun e => decide (e.1 = j))
      = some (j, tcb j, rep j) := by
    rw [List.find?_map]
    have hsome : ((lastBlocks cap b).find?
        ((fun e : ℕ × ℝ × ℝ => decide (e.1 = j)) ∘ fun j => (j, tcb j, rep j))).isSome := by
      rw [List.find?_isSome]
      exact ⟨j, hj, by simp⟩
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hsome
    have := List.find?_some hi
    simp only [Function.comp_apply, decide_eq_true_eq] at this
    rw [hi, this]
    rfl
  rw [hf]

/-- The blocks that the pause gate accepts among the newest `win` blocks. -/
def acceptedBlocks (win : ℕ) (tol D : ℝ) (tcb : ℕ → ℝ) (b : ℕ) : List ℕ :=
  (lastBlocks win b).filter (Adaptive.pauseGateAccepts win tol D tcb)

/-- The median of the algorithm is the median of `RobustDeviceFilter`. -/
theorem medianOf_eq (l : List ℝ) : medianOf l = medianResidualEst l := by
  rw [medianOf, medianResidualEst, sortList_eq]

/-- **The device filter on a ring of callbacks** (`deviceOrigin?_deviceRing`): on the ring of the
newest `2 win` blocks it returns the median of the report residuals over the accepted blocks of the
newest `win`, or nothing when no block is accepted. -/
theorem deviceOrigin?_deviceRing {win : ℕ} (tol D : ℝ) (tcb rep : ℕ → ℝ) (b : ℕ) :
    deviceOrigin? win tol D (deviceRing (2 * win) tcb rep b)
      = if acceptedBlocks win tol D tcb b = [] then none
        else some (medianResidualEst ((acceptedBlocks win tol D tcb b).map
          fun j => rep j - (j : ℝ) * D)) := by
  set ring := deviceRing (2 * win) tcb rep b with hring
  have hlen : ring.length = b + 1 - (b + 1 - 2 * win) := by
    rw [hring, deviceRing, List.length_map, lastBlocks, List.length_range']
  have hblocks : (ring.drop (ring.length - win)).map Prod.fst = lastBlocks win b := by
    rw [hlen, hring, deviceRing, ← List.map_drop, List.map_map]
    show List.map id _ = _
    rw [List.map_id, lastBlocks, List.drop_range', lastBlocks]
    congr 1 <;> omega
  have hval : ∀ j ∈ lastBlocks win b, ∀ i, j - win ≤ i → i ≤ j →
      ringValue D Prod.fst ring i = tcb i := by
    intro j hj i hi1 hi2
    rw [mem_lastBlocks] at hj
    exact ringValue_deviceRing D Prod.fst (mem_lastBlocks.2 ⟨by omega, by omega⟩)
  have hgate : ∀ j ∈ lastBlocks win b,
      Adaptive.pauseGateAccepts win tol D (ringValue D Prod.fst ring) j
        = Adaptive.pauseGateAccepts win tol D tcb j := by
    intro j hj
    unfold Adaptive.pauseGateAccepts Adaptive.slidingMinEnv
    rw [hval j hj j (Nat.sub_le j win) le_rfl]
    congr 3
    refine Finset.inf'_congr _ rfl fun i hi => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
    rw [hval j hj i h1 h2]
  have hacc : ((ring.drop (ring.length - win)).map Prod.fst).filter
      (Adaptive.pauseGateAccepts win tol D (ringValue D Prod.fst ring))
      = acceptedBlocks win tol D tcb b := by
    rw [hblocks, acceptedBlocks]
    exact List.filter_congr hgate
  have hres : (acceptedBlocks win tol D tcb b).map
      (fun j => ringValue D Prod.snd ring j - (j : ℝ) * D)
      = (acceptedBlocks win tol D tcb b).map fun j => rep j - (j : ℝ) * D := by
    refine List.map_congr_left fun j hj => ?_
    have hj' := List.mem_of_mem_filter hj
    rw [mem_lastBlocks] at hj'
    rw [ringValue_deviceRing D Prod.snd (mem_lastBlocks.2 ⟨by omega, by omega⟩)]
  unfold deviceOrigin?
  dsimp only
  rw [hacc, hres, medianOf_eq]
  simp only [List.isEmpty_iff]

/-- **Error of the pause-gated median** (`deviceOrigin?_error_le`): if every accepted block without
a gross outlier (`o j = 0`) has a residual within `δ` of `c`, and fewer than half of the accepted
blocks carry a gross outlier, the device filter returns an origin within `δ` of `c`. -/
theorem deviceOrigin?_error_le {win : ℕ} {tol D : ℝ} {tcb rep o : ℕ → ℝ} {b : ℕ} {c δ : ℝ}
    (hband : ∀ j ∈ acceptedBlocks win tol D tcb b, o j = 0 → |rep j - (j : ℝ) * D - c| ≤ δ)
    (hfew : 2 * (acceptedBlocks win tol D tcb b).countP (fun j => decide (o j ≠ 0))
      < (acceptedBlocks win tol D tcb b).length) :
    ∃ x, deviceOrigin? win tol D (deviceRing (2 * win) tcb rep b) = some x ∧ |x - c| ≤ δ := by
  have hne : acceptedBlocks win tol D tcb b ≠ [] := by
    intro h
    rw [h] at hfew
    simp at hfew
  refine ⟨_, by rw [deviceOrigin?_deviceRing, ite_eq_right hne], ?_⟩
  apply medianResidualEst_error_le
  rw [List.countP_map, List.length_map]
  refine lt_of_le_of_lt ?_ hfew
  gcongr
  refine List.countP_mono_left fun j hj hfar => ?_
  simp only [Function.comp_apply, decide_eq_true_eq] at hfar ⊢
  intro ho
  exact absurd (hband j hj ho) (not_le.2 hfar)

variable {H : Type} {R : ℕ} {m : Told H R} {f : Member m} {d : Draw H R}

/-- **The blocks of an audio device in a world** (`DeviceBlocks`): block `b` of device `x` of host
`h` starts at true time `start b`, its callback is due at `pre b` and handled after the pause
backlog of the host at that time, and the device reports `rep b` for its start. -/
structure DeviceBlocks (m : Told H R) (f : Member m) (d : Draw H R) (w : World H R)
    (x : Option (Fin R)) (h : H) (start pre : ℕ → Time) (rep : ℕ → ℝ) : Prop where
  /-- The report of a block: the reading of its start, the report error, and the pause bias. -/
  rep_eq : ∀ b, rep b = (w.clock h).read (start b) + d.totalReportError x b (start b)
    + f.pauseReportBias x * GenerativeWorld.backlog (d.hostPaused h) (pre b)
  /-- The starts of the blocks are one block length apart on the device clock. -/
  dev : ∀ b b' : ℕ, d.deviceReading f x (start b') - d.deviceReading f x (start b)
    = ((b' : ℝ) - b) * (m.devBlockSize x / m.rate)

/-- The capture device of a world built from a draw. -/
theorem deviceBlocks_capture {w : World H R} (hw : Devices m f d w) :
    DeviceBlocks m f d w none w.sender (fun b => w.source.capture (w.source.first b))
      (capturePrePauseTime w d) w.source.reported where
  rep_eq b := hw.capture_reported b
  dev b b' := by
    have h1 := hw.capture (w.source.first b')
    have h2 := hw.capture (w.source.first b)
    rw [hw.capture_first] at h1 h2
    push_cast at h1 h2
    rw [hw.capture_first, hw.capture_first, sub_mul, ← mul_div_assoc, ← mul_div_assoc, ← h1, ← h2]
    ring

/-- The playback device of speaker `r` of a world built from a draw. -/
theorem deviceBlocks_speaker {w : World H R} (hw : Devices m f d w) (r : Fin R) :
    DeviceBlocks m f d w (some (m.device r)) (w.host r)
      (fun b => (w.speaker r).out ((w.speaker r).first b)) (speakerPrePauseTime hw r)
      (w.speaker r).reported where
  rep_eq b := hw.speaker_reported r b (hw.speaker_asked r b).choose
    (hw.speaker_asked r b).choose_spec.1
  dev b b' := by
    have h1 := hw.speaker_out r ((w.speaker r).first b')
    have h2 := hw.speaker_out r ((w.speaker r).first b)
    rw [hw.speaker_first] at h1 h2
    push_cast at h1 h2
    rw [hw.speaker_first, hw.speaker_first, sub_mul, ← mul_div_assoc, ← mul_div_assoc, ← h1, ← h2]
    ring

/-- **The residual of a block without outlier** (`DeviceBlocks.residual_le`): in a world built from
a shaped draw, a block `j` without a gross outlier, with Gaussian report error at most `E` and pause
backlog at most `B`, has a report residual within
`E + q / 2 + 2 κ T + |pauseReportBias| B` of that of the true start of block `b`, for
`κ = exp m.clockTolerance - 1` and blocks `b` and `j` at most `T` apart. -/
theorem DeviceBlocks.residual_le {w : World H R} (hw : Devices m f d w) (hd : d.Shaped f)
    {x : Option (Fin R)} {h : H} {start pre : ℕ → Time} {rep : ℕ → ℝ}
    (hB : DeviceBlocks m f d w x h start pre rep) {b j : ℕ} {E T B : ℝ}
    (ho : d.reportOutlier x j = 0) (hE : |d.reportError x (start j)| ≤ E)
    (hT : |start j - start b| ≤ T)
    (hback : GenerativeWorld.backlog (d.hostPaused h) (pre j) ≤ B) :
    |rep j - (j : ℝ) * (m.devBlockSize x / m.rate)
        - ((w.clock h).read (start b) - (b : ℝ) * (m.devBlockSize x / m.rate))|
      ≤ E + m.reportQuantum x / 2 + 2 * (Real.exp m.clockTolerance - 1) * T
        + |f.pauseReportBias x| * B := by
  have hclock := abs_read_sub_sub_read_le (Draw.hostRateBounds hw hd h)
    (Draw.deviceRateBounds hd x) (start b) (start j)
  have hq := abs_le.2 (hd.reportQuant_mem x j)
  have hκ : 0 ≤ Real.exp m.clockTolerance - 1 := by
    have := Real.add_one_le_exp m.clockTolerance
    linarith [m.clockTolerance_nonneg]
  have hdev := hB.dev b j
  have hdecomp : rep j - (j : ℝ) * (m.devBlockSize x / m.rate)
        - ((w.clock h).read (start b) - (b : ℝ) * (m.devBlockSize x / m.rate))
      = ((w.clock h).read (start j) - (w.clock h).read (start b)
          - ((Draw.deviceClock hd x).read (start j) - (Draw.deviceClock hd x).read (start b)))
        + d.reportError x (start j) + d.reportQuant x j
        + f.pauseReportBias x * GenerativeWorld.backlog (d.hostPaused h) (pre j) := by
    rw [hB.rep_eq j]
    simp only [Draw.totalReportError, ho, add_zero, Draw.deviceClock]
    rw [hdev]
    ring
  have hbias : |f.pauseReportBias x * GenerativeWorld.backlog (d.hostPaused h) (pre j)|
      ≤ |f.pauseReportBias x| * B := by
    rw [abs_mul, abs_of_nonneg (backlog_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left hback (abs_nonneg _)
  rw [hdecomp]
  have h1 := mul_le_mul_of_nonneg_left hT (show 0 ≤ 2 * (Real.exp m.clockTolerance - 1) by
    positivity)
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_three _ _ _) hbias).trans ?_
  linarith

end DeviceFilter

/-! ## The origins of the devices fail rarely -/

section DeviceTails

variable {H : Type} {R : ℕ} {m : Told H R} {f : Member m}

/-- The block duration of the algorithm is that of the told capture device. -/
theorem blockDur_ofTold (m : Told H R) :
    (ToldConfig.ofTold m).blockDur = (m.devBlockSize none : ℝ) / m.rate := by
  unfold ToldConfig.blockDur ToldConfig.capBlock ToldConfig.ofTold
  rw [max_eq_right (Nat.one_le_iff_ne_zero.2 (m.devBlockSize_pos none).ne')]

/-- The block duration of the algorithm is that of the told playback device. -/
theorem outBlockDur_ofTold (m : Told H R) (r : Fin R) :
    (ToldConfig.ofTold m).outBlockDur r = (m.devBlockSize (some (m.device r)) : ℝ) / m.rate := by
  unfold ToldConfig.outBlockDur ToldConfig.outBlock ToldConfig.ofTold
  rw [max_eq_right (Nat.one_le_iff_ne_zero.2 (m.devBlockSize_pos _).ne')]

/-- **A calm window of a device** (`DeviceCalm`): the pause gate accepts more than `2 (h - 1)` of
the newest `win` blocks up to block `b`, and every accepted block has pause backlog at most `B`.
This reads only when the callbacks were handled, not what the device reported. -/
def DeviceCalm (win h : ℕ) (tol D B : ℝ) (tcb backlog : ℕ → ℝ) (b : ℕ) : Prop :=
  2 * (h - 1) < (acceptedBlocks win tol D tcb b).length
    ∧ ∀ j ∈ acceptedBlocks win tol D tcb b, backlog j ≤ B

/-- The error of the device origin on a calm window. -/
def deviceErr (m : Told H R) (f : Member m) (x : Option (Fin R)) (win : ℕ) (E B : ℝ) : ℝ :=
  E + m.reportQuantum x / 2 + 2 * (Real.exp m.clockTolerance - 1) * deviceSpan m x win
    + |f.pauseReportBias x| * B

/-- **On a calm window with few outliers and small report errors the device origin is accurate**
(`deviceOrigin?_error_le_of_calm`). -/
theorem deviceOrigin?_error_le_of_calm {d : Draw H R} {w : World H R} (hw : Devices m f d w)
    (hd : d.Shaped f) (hκ : Real.exp m.clockTolerance - 1 < 1) {x : Option (Fin R)} {h₀ : H}
    {start pre : ℕ → Time} {rep tcb : ℕ → ℝ} (hB : DeviceBlocks m f d w x h₀ start pre rep)
    {win h b : ℕ} (hh : 1 ≤ h) {tol E B : ℝ}
    (hE : ∀ j ∈ lastBlocks win b, |d.reportError x (start j)| ≤ E)
    (ho : (lastBlocks win b).countP (fun j => decide (d.reportOutlier x j ≠ 0)) < h)
    (hcalm : DeviceCalm win h tol (m.devBlockSize x / m.rate) B tcb
      (fun j => GenerativeWorld.backlog (d.hostPaused h₀) (pre j)) b) :
    ∃ o, deviceOrigin? win tol (m.devBlockSize x / m.rate) (deviceRing (2 * win) tcb rep b) = some o
      ∧ |o - ((w.clock h₀).read (start b) - (b : ℝ) * (m.devBlockSize x / m.rate))|
        ≤ deviceErr m f x win E B := by
  obtain ⟨hlen, hback⟩ := hcalm
  refine deviceOrigin?_error_le (o := d.reportOutlier x) (fun j hj hoj => ?_) ?_
  · have hj' := List.mem_of_mem_filter hj
    have hjb := mem_lastBlocks.1 hj'
    refine hB.residual_le hw hd hoj (hE j hj') ?_ (hback j hj)
    have hwin : b - j < win := by omega
    have h1 := abs_sub_le_of_rateBounds (Draw.deviceRateBounds hd x) hκ (M := win)
      (⟨b - j, hwin⟩ : Fin win) (N := m.devBlockSize x) (rate := m.rate) (t₀ := start j)
      (t := start b) (Nat.cast_nonneg _) m.rate_pos (by
        have h2 := hB.dev j b
        simp only [Draw.deviceClock]
        rw [h2, Nat.cast_sub hjb.2]
        ring)
    rw [abs_sub_comm]
    exact h1
  · have hsub := (List.filter_sublist (l := lastBlocks win b)
      (p := Adaptive.pauseGateAccepts win tol (m.devBlockSize x / m.rate) tcb)).countP_le
        (p := fun j => decide (d.reportOutlier x j ≠ 0))
    have hsub' : (acceptedBlocks win tol (m.devBlockSize x / m.rate) tcb b).countP
        (fun j => decide (d.reportOutlier x j ≠ 0))
        ≤ (lastBlocks win b).countP fun j => decide (d.reportOutlier x j ≠ 0) := hsub
    omega

private theorem countP_lastBlocks (win b : ℕ) (q : ℕ → Prop) [DecidablePred q] :
    (lastBlocks win b).countP (fun j => decide (q j))
      = (Finset.univ.filter fun j : Fin (b + 1 - (b + 1 - win)) => q (b + 1 - win + j)).card := by
  have e : lastBlocks win b
      = List.ofFn fun j : Fin (b + 1 - (b + 1 - win)) => b + 1 - win + (j : ℕ) := by
    unfold lastBlocks
    refine List.ext_getElem (by simp) fun i h1 h2 => by simp
  rw [e, List.countP_ofFn]
  congr 1

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R}

/-- **The device origin fails rarely** (`streaming_device_fail_le_of_gauss`), for a device whose
Gaussian report errors over the window exceed `E` with probability at most `G`. -/
private theorem streaming_device_fail_le_of_gauss (hD : Prior m f P D) {Wd : Ω → World H R}
    (hW : ∀ ω, Devices m f (D ω) (Wd ω)) (hκ : Real.exp m.clockTolerance - 1 < 1)
    {x : Option (Fin R)} {h₀ : H} {start pre : Ω → ℕ → Time} {rep tcb : Ω → ℕ → ℝ}
    (hB : ∀ ω, DeviceBlocks m f (D ω) (Wd ω) x h₀ (start ω) (pre ω) (rep ω))
    {win h b : ℕ} (hh : 1 ≤ h) {tol E B : ℝ} {G : ℝ≥0∞}
    (hG : P (⋃ j : Fin (b + 1 - (b + 1 - win)),
      {ω | E < |(D ω).reportError x (start ω (b + 1 - win + j))|}) ≤ G) :
    P {ω | ¬ ∃ o, deviceOrigin? win tol (m.devBlockSize x / m.rate)
            (deviceRing (2 * win) (tcb ω) (rep ω) b) = some o
          ∧ |o - (((Wd ω).clock h₀).read (start ω b) - (b : ℝ) * (m.devBlockSize x / m.rate))|
            ≤ deviceErr m f x win E B}
      ≤ G + ENNReal.ofReal (win.choose h * f.reportOutlierRate x ^ h)
        + P {ω | ¬ DeviceCalm win h tol (m.devBlockSize x / m.rate) B (tcb ω)
          (fun j => GenerativeWorld.backlog ((D ω).hostPaused h₀) (pre ω j)) b} := by
  classical
  set N := b + 1 - (b + 1 - win) with hN
  have hNw : N ≤ win := by omega
  have hout : P {ω | h ≤ (Finset.univ.filter fun j : Fin N =>
        (D ω).reportOutlier x (b + 1 - win + j) ≠ 0).card}
      ≤ ENNReal.ofReal (win.choose h * f.reportOutlierRate x ^ h) := by
    refine (measure_window_outliers_ge_le_rate hD x (b + 1 - win) N h).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have : (N.choose h : ℝ) ≤ win.choose h := by exact_mod_cast Nat.choose_le_choose h hNw
    exact mul_le_mul_of_nonneg_right this (pow_nonneg (f.reportOutlierRate_nonneg x) h)
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add hG hout)) le_rfl))
  intro ω hω
  by_contra hno
  simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_not] at hno
  obtain ⟨⟨h1, h2⟩, h3⟩ := hno
  apply hω
  refine deviceOrigin?_error_le_of_calm (hW ω) (hD.shaped ω) hκ (hB ω) hh (fun j hj => ?_) ?_ h3
  · by_contra hj'
    have hjb := mem_lastBlocks.1 hj
    apply h1
    refine Set.mem_iUnion.2 ⟨⟨j - (b + 1 - win), by omega⟩, ?_⟩
    have e : b + 1 - win + (j - (b + 1 - win)) = j := by omega
    simp only [Set.mem_ofPred_eq, e]
    exact lt_of_not_ge hj'
  · rw [countP_lastBlocks]
    exact not_le.1 h2

/-- **Both device origins are accurate except with small probability**
(`streaming_algo_device_fail_le`). Let the rings of the capture device up to block `bc` and of the
playback device of speaker `r` up to block `bs` hold the readings at which the hosts handled the
callbacks and the reports of the devices. Except with probability at most the Gaussian and outlier
tails of the two windows plus the probabilities that a window is not calm (`DeviceCalm`, which reads
only the handling times), the algorithm's pause-gated median of each ring is within `deviceErr` of
the host clock's reading at the true start of the block, minus the block's position on the
frame counter. -/
theorem streaming_algo_device_fail_le [DecidableEq H] [Countable H] (hD : Prior m f P D)
    {Wd : Ω → World H R} (hW : ∀ ω, Devices m f (D ω) (Wd ω))
    (hκ : Real.exp m.clockTolerance - 1 < 1) {win h : ℕ} (hh : 1 ≤ h) (tolc tols : ℝ)
    (bc bs : ℕ) (r : Fin R) {E B : ℝ} (hE : 0 ≤ E) :
    P {ω | ¬ ((∃ o, deviceOrigin? win tolc (ToldConfig.ofTold m).blockDur
            (deviceRing (2 * win) (fun b => ((Wd ω).clock m.sender).read ((Wd ω).source.handed b))
              (Wd ω).source.reported bc) = some o
          ∧ |o - (((Wd ω).clock m.sender).read ((Wd ω).source.capture ((Wd ω).source.first bc))
              - (bc : ℝ) * (ToldConfig.ofTold m).blockDur)| ≤ deviceErr m f none win E B)
        ∧ ∃ o, deviceOrigin? win tols ((ToldConfig.ofTold m).outBlockDur r)
            (deviceRing (2 * win)
              (fun b => ((Wd ω).clock (m.host r)).read (((Wd ω).speaker r).asked b))
              ((Wd ω).speaker r).reported bs) = some o
          ∧ |o - (((Wd ω).clock (m.host r)).read (((Wd ω).speaker r).out
                (((Wd ω).speaker r).first bs)) - (bs : ℝ) * (ToldConfig.ofTold m).outBlockDur r)|
            ≤ deviceErr m f (some (m.device r)) win E B)}
      ≤ ((win : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-E ^ 2 / (2 * f.reportSize none ^ 2)))
          + ENNReal.ofReal (win.choose h * f.reportOutlierRate none ^ h)
          + P {ω | ¬ DeviceCalm win h tolc (ToldConfig.ofTold m).blockDur B
              (fun b => ((Wd ω).clock m.sender).read ((Wd ω).source.handed b))
              (fun j => GenerativeWorld.backlog ((D ω).hostPaused m.sender)
                (capturePrePauseTime (Wd ω) (D ω) j)) bc})
        + ((win : ℝ≥0∞) * ENNReal.ofReal
              (2 * Real.exp (-E ^ 2 / (2 * f.reportSize (some (m.device r)) ^ 2)))
          + ENNReal.ofReal (win.choose h * f.reportOutlierRate (some (m.device r)) ^ h)
          + P {ω | ¬ DeviceCalm win h tols ((ToldConfig.ofTold m).outBlockDur r) B
              (fun b => ((Wd ω).clock (m.host r)).read (((Wd ω).speaker r).asked b))
              (fun j => GenerativeWorld.backlog ((D ω).hostPaused (m.host r))
                (speakerPrePauseTime (hW ω) r j)) bs}) := by
  rw [blockDur_ofTold, outBlockDur_ofTold]
  have hNw : ∀ b, ((b + 1 - (b + 1 - win) : ℕ) : ℝ≥0∞) ≤ win := fun b => by
    exact_mod_cast (show b + 1 - (b + 1 - win) ≤ win by omega)
  have hc := streaming_device_fail_le_of_gauss hD hW hκ (x := none) (h₀ := m.sender)
    (tcb := fun ω b => ((Wd ω).clock m.sender).read ((Wd ω).source.handed b))
    (fun ω => (hW ω).sender_eq ▸ deviceBlocks_capture (hW ω)) (b := bc) hh (tol := tolc) (B := B)
    ((measure_capture_reportError_window_gt_le hD hW (bc + 1 - win) _ hE).trans
      (mul_le_mul_left (hNw bc) _))
  have hs := streaming_device_fail_le_of_gauss hD hW hκ (x := some (m.device r)) (h₀ := m.host r)
    (tcb := fun ω b => ((Wd ω).clock (m.host r)).read (((Wd ω).speaker r).asked b))
    (pre := fun ω => speakerPrePauseTime (hW ω) r)
    (fun ω => congrFun (hW ω).host_eq r ▸ deviceBlocks_speaker (hW ω) r) (b := bs) hh (tol := tols)
    (B := B) ((measure_speaker_reportError_window_gt_le hD hW r (bs + 1 - win) _ hE).trans
      (mul_le_mul_left (hNw bs) _))
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add hc hs))
  intro ω hω
  by_contra hno
  rw [Set.mem_union, not_or] at hno
  exact hω ⟨not_not.1 hno.1, not_not.1 hno.2⟩

end DeviceTails

/-! ## From the pause gate to calm windows -/

section PauseGate

variable {H : Type} {R : ℕ} {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}

/-- **The callbacks of an audio device in a world** (`DeviceCallbacks`): the callback of block `b`
of device `x` of host `h` is due at `fin b`, one block length apart on the device clock; it is
delayed by the device's callback jitter, in order, to `pre b`, and by the host's pause backlog at
`pre b`; and host `h` reads `tcb b` when it handles it. -/
structure DeviceCallbacks (m : Told H R) (f : Member m) (d : Draw H R) (w : World H R)
    (x : Option (Fin R)) (h : H) (fin pre : ℕ → Time) (tcb : ℕ → ℝ) : Prop where
  /-- The callback jitter delays the callbacks in order. -/
  pre_eq : ∀ b, pre b = fifoMax (fun b' => fin b' + d.deviceJitter x b') b
  /-- The pause backlog of the host delays the handling. -/
  tcb_eq : ∀ b, tcb b
    = (w.clock h).read (pre b + GenerativeWorld.backlog (d.hostPaused h) (pre b))
  /-- The callbacks are due one block length apart on the device clock. -/
  dev : ∀ b b' : ℕ, d.deviceReading f x (fin b') - d.deviceReading f x (fin b)
    = ((b' : ℝ) - b) * (m.devBlockSize x / m.rate)

/-- The callbacks of the capture device: due at the last frame of the block. -/
theorem deviceCallbacks_capture (hw : Devices m f d w) :
    DeviceCallbacks m f d w none w.sender
      (fun b => w.source.capture (w.source.first (b + 1) - 1)) (capturePrePauseTime w d)
      (fun b => (w.clock w.sender).read (w.source.handed b)) where
  pre_eq _ := rfl
  tcb_eq b := by
    have h : w.source.handed b = _ := hw.capture_handed b
    show (w.clock w.sender).read (w.source.handed b) = _
    rw [h]
    rfl
  dev b b' := by
    have hN := m.devBlockSize_pos none
    have hfr : ∀ b, ((w.source.first (b + 1) - 1 : ℕ) : ℝ)
        = ((b : ℝ) + 1) * m.devBlockSize none - 1 := fun b => by
        rw [hw.capture_first, Nat.cast_sub (Nat.one_le_iff_ne_zero.2
          (Nat.mul_ne_zero (Nat.succ_ne_zero b) hN.ne'))]
        push_cast
        ring
    have h1 := hw.capture (w.source.first (b' + 1) - 1)
    have h2 := hw.capture (w.source.first (b + 1) - 1)
    rw [hfr] at h1 h2
    have e : d.deviceReading f none (w.source.capture (w.source.first (b' + 1) - 1))
        - d.deviceReading f none (w.source.capture (w.source.first (b + 1) - 1))
        = (((b' : ℝ) + 1) * m.devBlockSize none - 1) / m.rate
          - (((b : ℝ) + 1) * m.devBlockSize none - 1) / m.rate := by linarith
    rw [e]
    ring

/-- The callbacks of the playback device of speaker `r`: due the speaker's lead before the first
sample of the block. -/
theorem deviceCallbacks_speaker (hw : Devices m f d w) (hd : d.Shaped f) (r : Fin R) :
    DeviceCallbacks m f d w (some (m.device r)) (w.host r)
      (fun b => (hw.speaker_asked r b).choose b) (speakerPrePauseTime hw r)
      (fun b => (w.clock (w.host r)).read ((w.speaker r).asked b)) where
  pre_eq b := (speakerPrePauseTime_eq hw hd r b _ fun b' _ =>
    (hw.speaker_asked r b').choose_spec.1 b' le_rfl).symm
  tcb_eq b := by
    have h : (w.speaker r).asked b = _ := (hw.speaker_asked r b).choose_spec.2
    show (w.clock (w.host r)).read ((w.speaker r).asked b) = _
    rw [h]
    rfl
  dev b b' := by
    have h1 := (hw.speaker_asked r b').choose_spec.1 b' le_rfl
    have h2 := (hw.speaker_asked r b).choose_spec.1 b le_rfl
    have h3 := (deviceBlocks_speaker hw r).dev b b'
    linarith

/-- **A clean callback** (`CleanCallback`): the host has no pause backlog when the callback of block
`j` reaches it, at most `δf` after it is due. -/
def CleanCallback (d : Draw H R) (h : H) (fin pre : ℕ → Time) (δf : ℝ) (j : ℕ) : Prop :=
  GenerativeWorld.backlog (d.hostPaused h) (pre j) = 0 ∧ pre j ≤ fin j + δf

/-- **Clean callbacks make the window calm** (`DeviceCallbacks.calm_of_clean`). Let
`κ = exp m.clockTolerance - 1 < 1`, `D` the block length, and let the tolerance of the pause gate be
at least `(1 + κ) δf + win · 2 κ D / (1 - κ)`. If each of the newest `win` blocks up to `b` has a
clean callback among its `win` predecessors and itself, and more than `2 (h - 1)` of the newest
`win` blocks have one themselves, the window is calm (`DeviceCalm`) with the backlog bound
`pauseGateBacklogBound` of the gate: the gate accepts every clean callback, and it accepts no
callback whose backlog exceeds that bound, whatever the host's pauses in between. -/
theorem DeviceCallbacks.calm_of_clean (hw : Devices m f d w) (hd : d.Shaped f)
    (hκ : Real.exp m.clockTolerance - 1 < 1) {x : Option (Fin R)} {h₀ : H} {fin pre : ℕ → Time}
    {tcb : ℕ → ℝ} (hC : DeviceCallbacks m f d w x h₀ fin pre tcb) {win h b : ℕ} {tol δf : ℝ}
    (htol : (1 + (Real.exp m.clockTolerance - 1)) * δf
      + win * (2 * (Real.exp m.clockTolerance - 1) * (m.devBlockSize x / m.rate)
        / (1 - (Real.exp m.clockTolerance - 1))) ≤ tol)
    (hclean : ∀ j ∈ lastBlocks win b, ∃ i, j - win ≤ i ∧ i ≤ j
      ∧ CleanCallback d h₀ fin pre δf i)
    [DecidablePred (CleanCallback d h₀ fin pre δf)]
    (hmany : 2 * (h - 1) < (lastBlocks win b).countP
      fun j => decide (CleanCallback d h₀ fin pre δf j)) :
    DeviceCalm win h tol (m.devBlockSize x / m.rate)
      (pauseGateBacklogBound (Real.exp m.clockTolerance - 1) tol (m.devBlockSize x / m.rate)
        (m.devBlockSize x / m.rate / (1 + (Real.exp m.clockTolerance - 1))) δf win) tcb
      (fun j => GenerativeWorld.backlog (d.hostPaused h₀) (pre j)) b := by
  have hcl := Draw.hostRateBounds hw hd h₀
  have hdv := Draw.deviceRateBounds hd x
  set κ := Real.exp m.clockTolerance - 1 with hκdef
  set D : ℝ := m.devBlockSize x / m.rate with hDdef
  have hκ0 := hcl.kappa_nonneg
  have hu : 0 < 1 - κ := by linarith
  have hD0 : 0 ≤ D := div_nonneg (Nat.cast_nonneg _) m.rate_pos.le
  set back : ℕ → ℝ := fun j => GenerativeWorld.backlog (d.hostPaused h₀) (pre j) with hback
  have hback0 : ∀ j, 0 ≤ back j := fun j => backlog_nonneg _ _
  have htcb : tcb = fun b => (w.clock h₀).read
      (fifoMax (fun b' => fin b' + d.deviceJitter x b') b + back b) := by
    funext b
    have h1 : tcb b = (w.clock h₀).read (pre b + back b) := hC.tcb_eq b
    rw [h1, hC.pre_eq b]
  -- the spacing of the due times
  have hspace : ∀ i j : ℕ, i ≤ j → ((j : ℝ) - i) * D ≤ (1 + κ) * (fin j - fin i)
      ∧ (1 - κ) * (fin j - fin i) ≤ ((j : ℝ) - i) * D ∧ fin i ≤ fin j := by
    intro i j hij
    have hij' : (0 : ℝ) ≤ (j : ℝ) - i := by
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      linarith
    have hdev : (Draw.deviceClock hd x).read (fin j) - (Draw.deviceClock hd x).read (fin i)
        = ((j : ℝ) - i) * D := hC.dev i j
    have hle : fin i ≤ fin j := by
      by_contra hlt
      have := (Draw.deviceClock hd x).strictMono (not_le.1 hlt)
      nlinarith [mul_nonneg hij' hD0]
    have hr := hdv.read_sub_mem hle
    rw [hdev] at hr
    exact ⟨hr.2, hr.1, hle⟩
  have hpre : ∀ j, fin j ≤ pre j := by
    intro j
    rw [hC.pre_eq j]
    have := le_fifoMax (fun b' => fin b' + d.deviceJitter x b') j
    linarith [hd.deviceJitter_nonneg x j]
  -- the gate accepts every clean callback
  have hacc : ∀ j, CleanCallback d h₀ fin pre δf j →
      Adaptive.pauseGateAccepts win tol D tcb j = true := by
    intro j hj
    refine decide_eq_true ?_
    have hbound : ∀ i ∈ Finset.Icc (j - win) j,
        tcb j - (j : ℝ) * D - tol ≤ tcb i - (i : ℝ) * D := by
      intro i hi
      obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.1 hi
      obtain ⟨-, hs2, hs3⟩ := hspace i j hi2
      have hji : ((j : ℝ) - i) ≤ win := by
        have : (j : ℝ) ≤ i + win := by exact_mod_cast (show j ≤ i + win by omega)
        linarith
      have hji0 : (0 : ℝ) ≤ (j : ℝ) - i := by
        have : (i : ℝ) ≤ j := by exact_mod_cast hi2
        linarith
      have h1 : tcb j ≤ (w.clock h₀).read (fin j) + (1 + κ) * δf := by
        rw [hC.tcb_eq j, hj.1, add_zero]
        have h2 := (hcl.read_sub_mem (hpre j)).2
        have h3 : (1 + κ) * (pre j - fin j) ≤ (1 + κ) * δf :=
          mul_le_mul_of_nonneg_left (by linarith [hj.2]) (by linarith)
        linarith
      have h2 : (w.clock h₀).read (fin i) ≤ tcb i := by
        rw [hC.tcb_eq i]
        exact (w.clock h₀).strictMono.monotone (by linarith [hpre i, hback0 i])
      have h3 := (abs_le.1 (abs_read_sub_sub_read_le hcl hdv (fin i) (fin j))).2
      have hdev : (Draw.deviceClock hd x).read (fin j) - (Draw.deviceClock hd x).read (fin i)
          = ((j : ℝ) - i) * D := hC.dev i j
      rw [hdev, abs_of_nonneg (sub_nonneg.2 hs3)] at h3
      have h4 : 2 * κ * (fin j - fin i) ≤ win * (2 * κ * D / (1 - κ)) := by
        have h5 : fin j - fin i ≤ win * D / (1 - κ) := by
          rw [le_div_iff₀ hu]
          have := mul_le_mul_of_nonneg_right hji hD0
          linarith
        calc 2 * κ * (fin j - fin i) ≤ 2 * κ * (win * D / (1 - κ)) :=
              mul_le_mul_of_nonneg_left h5 (by linarith)
          _ = win * (2 * κ * D / (1 - κ)) := by ring
      linarith
    have hmin : tcb j - (j : ℝ) * D - tol
        ≤ Adaptive.slidingMinEnv win (fun i => tcb i - (i : ℝ) * D) j :=
      Finset.le_inf' _ _ hbound
    linarith
  refine ⟨hmany.trans_le ?_, fun j hj => ?_⟩
  · unfold acceptedBlocks
    rw [← List.countP_eq_length_filter]
    exact List.countP_mono_left fun j _ hj => hacc j (of_decide_eq_true hj)
  · obtain ⟨hjl, hja⟩ := List.mem_filter.1 hj
    obtain ⟨i, hi1, hi2, hi0, hi3⟩ := hclean j hjl
    refine backlog_le_of_pauseGate hcl hκ (trueEnd := fin) (jit := d.deviceJitter x)
      (backlog := back) (hd.deviceJitter_nonneg x) (div_nonneg hD0 (by linarith)) ?_ hi1 hi2 hi0
      (by rw [← hC.pre_eq]; exact hi3) (by rw [← htcb]; exact hja)
    intro i j hij
    obtain ⟨hs1, -, -⟩ := hspace i j hij
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    linarith

/-- The tolerance of the algorithm's pause gate admits callbacks up to half a block late: the
condition of `DeviceCallbacks.calm_of_clean` holds for `δf ≤ D / (2 (1 + κ))`. -/
theorem le_gateTol_ofTold (m : Told H R) {win : ℕ} {D δf : ℝ}
    (hδ : (1 + (Real.exp m.clockTolerance - 1)) * δf ≤ D / 2) :
    (1 + (Real.exp m.clockTolerance - 1)) * δf
      + win * (2 * (Real.exp m.clockTolerance - 1) * D / (1 - (Real.exp m.clockTolerance - 1)))
      ≤ gateTol (ToldConfig.ofTold m).rateBound win D := by
  unfold gateTol
  have e : 2 * D * ((ToldConfig.ofTold m).rateBound - 1) / (2 - (ToldConfig.ofTold m).rateBound)
      = 2 * (Real.exp m.clockTolerance - 1) * D / (1 - (Real.exp m.clockTolerance - 1)) := by
    show 2 * D * (Real.exp m.clockTolerance - 1) / (2 - Real.exp m.clockTolerance) = _
    congr 1 <;> ring
  rw [e]
  linarith

/-- The reading `capRead` that the algorithm sends with block `b` is as accurate as the origin of
the capture device (`capRead_error_le`). -/
theorem capRead_error_le (hw : Devices m f d w) {b : ℕ} {o e : ℝ}
    (ho : |o - ((w.clock m.sender).read (w.source.capture (w.source.first b))
      - (b : ℝ) * (ToldConfig.ofTold m).blockDur)| ≤ e) :
    |o + (w.source.first b : ℝ) / (ToldConfig.ofTold m).rate
      - (w.clock m.sender).read (w.source.capture (w.source.first b))| ≤ e := by
  have h : (w.source.first b : ℝ) / (ToldConfig.ofTold m).rate
      = (b : ℝ) * (ToldConfig.ofTold m).blockDur := by
    rw [blockDur_ofTold, hw.capture_first]
    show ((b * m.devBlockSize none : ℕ) : ℝ) / m.rate = _
    push_cast
    ring
  rw [h]
  have e1 : o + (b : ℝ) * (ToldConfig.ofTold m).blockDur
      - (w.clock m.sender).read (w.source.capture (w.source.first b))
      = o - ((w.clock m.sender).read (w.source.capture (w.source.first b))
        - (b : ℝ) * (ToldConfig.ofTold m).blockDur) := by ring
  rw [e1]
  exact ho

/-- **The reading of an output sample** (`outRead_error_le`): the reading `o + j / rate` that the
algorithm predicts for sample `j` of playback block `b` misses the host's reading when the sample
leaves by at most the error of the origin plus `2 κ` times the block's duration. -/
theorem outRead_error_le (hw : Devices m f d w) (hd : d.Shaped f)
    (hκ : Real.exp m.clockTolerance - 1 < 1) (r : Fin R) {b j : ℕ}
    (hj : (w.speaker r).first b ≤ j) (hj' : j < (w.speaker r).first (b + 1)) {o e : ℝ}
    (ho : |o - ((w.clock (m.host r)).read ((w.speaker r).out ((w.speaker r).first b))
      - (b : ℝ) * (ToldConfig.ofTold m).outBlockDur r)| ≤ e) :
    |o + (j : ℝ) / (ToldConfig.ofTold m).rate - (w.clock (m.host r)).read ((w.speaker r).out j)|
      ≤ e + 2 * (Real.exp m.clockTolerance - 1) * deviceSpan m (some (m.device r)) 2 := by
  have hcl := Draw.hostRateBounds hw hd (m.host r)
  have hdv := Draw.deviceRateBounds hd (some (m.device r))
  set κ := Real.exp m.clockTolerance - 1 with hκdef
  have hκ0 := hcl.kappa_nonneg
  set N := m.devBlockSize (some (m.device r)) with hN
  set F := (w.speaker r).first b with hF
  have hFN : F = b * N := hw.speaker_first r b
  have hjN : j - F ≤ N := by
    have : (w.speaker r).first (b + 1) = (b + 1) * N := hw.speaker_first r (b + 1)
    rw [this, Nat.add_mul, one_mul, ← hFN] at hj'
    omega
  have hdev : (Draw.deviceClock hd (some (m.device r))).read ((w.speaker r).out j)
      - (Draw.deviceClock hd (some (m.device r))).read ((w.speaker r).out F)
      = ((j - F : ℕ) : ℝ) / m.rate := by
    have h1 := hw.speaker_out r j
    have h2 := hw.speaker_out r F
    rw [Nat.cast_sub hj]
    simp only [Draw.deviceClock]
    rw [sub_div]
    linarith
  have hspan : |(w.speaker r).out j - (w.speaker r).out F|
      ≤ deviceSpan m (some (m.device r)) 2 := by
    have h := abs_sub_le_of_rateBounds hdv hκ (M := 2) (1 : Fin 2) (N := ((j - F : ℕ) : ℝ))
      (rate := m.rate) (Nat.cast_nonneg _) m.rate_pos (by rw [hdev]; simp)
    refine h.trans ?_
    unfold deviceSpan
    have hN' : ((j - F : ℕ) : ℝ) ≤ N := by exact_mod_cast hjN
    have hpos : 0 < m.rate * (1 - κ) := mul_pos m.rate_pos (by linarith)
    gcongr
  have hclk := abs_read_sub_sub_read_le hcl hdv ((w.speaker r).out F) ((w.speaker r).out j)
  have h1 : |((w.clock (m.host r)).read ((w.speaker r).out j)
        - (w.clock (m.host r)).read ((w.speaker r).out F)) - ((j - F : ℕ) : ℝ) / m.rate|
      ≤ 2 * κ * deviceSpan m (some (m.device r)) 2 := by
    rw [← hdev]
    exact hclk.trans (mul_le_mul_of_nonneg_left hspan (by linarith))
  have hDb : (b : ℝ) * (ToldConfig.ofTold m).outBlockDur r = (F : ℝ) / m.rate := by
    rw [outBlockDur_ofTold, hFN]
    push_cast
    ring
  have e1 : o + (j : ℝ) / (ToldConfig.ofTold m).rate
        - (w.clock (m.host r)).read ((w.speaker r).out j)
      = (o - ((w.clock (m.host r)).read ((w.speaker r).out F)
          - (b : ℝ) * (ToldConfig.ofTold m).outBlockDur r))
        - (((w.clock (m.host r)).read ((w.speaker r).out j)
          - (w.clock (m.host r)).read ((w.speaker r).out F)) - ((j - F : ℕ) : ℝ) / m.rate) := by
    rw [hDb, Nat.cast_sub hj]
    show o + (j : ℝ) / m.rate - _ = _
    ring
  rw [e1]
  exact (abs_sub _ _).trans (add_le_add ho h1)

end PauseGate

/-! ## The rings of the run -/

section DeviceRings

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- The entries `(j, tcb j, rep j)` of the newest `cap` of the blocks before block `k`. -/
private def callbackRing (cap : ℕ) (tcb rep : ℕ → ℝ) (k : ℕ) : List (ℕ × ℝ × ℝ) :=
  (List.range' (k - cap) (k - (k - cap))).map fun j => (j, tcb j, rep j)

private theorem pushBounded_callbackRing (cap : ℕ) (tcb rep : ℕ → ℝ) (k : ℕ) :
    pushBounded cap (k, tcb k, rep k) (callbackRing cap tcb rep k)
      = callbackRing cap tcb rep (k + 1) := by
  unfold pushBounded callbackRing
  rw [← List.map_singleton (f := fun j => (j, tcb j, rep j)), ← List.map_append, ← List.map_drop,
    List.length_map, List.length_range']
  congr 1
  have happ : List.range' (k - cap) (k - (k - cap)) ++ [k]
      = List.range' (k - cap) (k + 1 - (k - cap)) := by
    rw [show k + 1 - (k - cap) = (k - (k - cap)) + 1 by omega, List.range'_concat]
    congr 2
    omega
  rw [happ, List.drop_range']
  congr 1 <;> omega

section OneEvent

variable {K : Type} [Field K] [LinearOrder K]

/-- The handler of an event. -/
private def handlerOutcome (toNat : K → ℕ) (cfg : ToldConfig H R K) (p : ProtocolParams K) (h : H)
    (st : HostState H R K) (e : HostEvent H R K) : Outcome H R K :=
  match e.obs with
  | .handed frames reported => stepHanded cfg p h st e.reading frames reported
  | .asked r outputs reported => stepAsked toNat cfg p h st e.reading r outputs reported
  | .received origin contents brought stamp =>
      stepReceived toNat cfg p h st e.reading origin contents brought stamp
  | .timer => stepTimer cfg p h st e.reading

/-- The state that an event starts from. -/
private def initState (st : HostState H R K) (e : HostEvent H R K) : HostState H R K :=
  if st.ticking then st else { st with epochStart := e.reading }

omit [DecidableEq H] [Field K] in
private theorem applySync_device (s : HostState H R K) (info : SyncInfo R K) :
    ((applySync s info).capRing = s.capRing ∧ (applySync s info).capCount = s.capCount)
      ∧ (applySync s info).outRing = s.outRing ∧ (applySync s info).outCount = s.outCount := by
  unfold applySync
  dsimp only
  split_ifs <;> exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-- Arrivals and timers keep the callback rings. -/
private theorem handlerOutcome_device (toNat : K → ℕ) (cfg : ToldConfig H R K)
    (p : ProtocolParams K) (h : H) (st : HostState H R K) (e : HostEvent H R K)
    (hh : ∀ frames rep, e.obs ≠ .handed frames rep) (ha : ∀ r outs rep, e.obs ≠ .asked r outs rep) :
    ((handlerOutcome toNat cfg p h st e).state.capRing = st.capRing
        ∧ (handlerOutcome toNat cfg p h st e).state.capCount = st.capCount)
      ∧ (handlerOutcome toNat cfg p h st e).state.outRing = st.outRing
        ∧ (handlerOutcome toNat cfg p h st e).state.outCount = st.outCount := by
  unfold handlerOutcome
  cases ho : e.obs with
  | handed frames reported => exact absurd ho (hh _ _)
  | asked r outputs reported => exact absurd ho (ha _ _ _)
  | timer =>
    dsimp only
    unfold stepTimer
    dsimp only
    by_cases hs : h = cfg.sender
    · rw [ite_eq_left hs]; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    · rw [ite_eq_right hs]; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  | received origin contents brought stamp =>
    dsimp only
    cases contents with
    | ping t1 => exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    | pong t1 t2 t3 =>
      simp only [stepReceived]
      unfold receivePong
      dsimp only
      by_cases hs : h = cfg.sender
      · rw [ite_eq_left hs]
        split <;> exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
      · rw [ite_eq_right hs]; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    | edgeReport peer est =>
      simp only [stepReceived]
      by_cases hs : h = cfg.sender ∧ origin ≠ peer ∧ 0 < est.minRtt
      · rw [ite_eq_left hs]; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
      · rw [ite_eq_right hs]; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    | sync info =>
      simp only [stepReceived]
      by_cases hs : h = cfg.sender
      · rw [ite_eq_left hs]; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
      · rw [ite_eq_right hs]
        exact applySync_device _ info
    | audio seq first cr tl fr info =>
      simp only [stepReceived]
      by_cases hs : h = cfg.sender
      · rw [ite_eq_left hs]; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
      · rw [ite_eq_right hs]
        exact applySync_device _ info
    | feedback ep missing stats =>
      simp only [stepReceived]
      by_cases hs : h = cfg.sender
      · rw [ite_eq_left hs]; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
      · rw [ite_eq_right hs]; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

omit [DecidableEq H] [Field K] [LinearOrder K] in
private theorem initState_device (st : HostState H R K) (e : HostEvent H R K) :
    ((initState st e).capRing = st.capRing ∧ (initState st e).capCount = st.capCount)
      ∧ (initState st e).outRing = st.outRing ∧ (initState st e).outCount = st.outCount := by
  unfold initState
  split_ifs <;> exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-- The callback rings and block counts after an event. -/
private theorem stepHost_device (toNat : K → ℕ) (floorInt : K → ℤ) (cfg : ToldConfig H R K)
    (p : ProtocolParams K) (h : H) (st : HostState H R K) (e : HostEvent H R K) :
    ((∀ frames rep, e.obs ≠ .handed frames rep) →
        (stepHost toNat floorInt cfg p h st e).1.capRing = st.capRing
          ∧ (stepHost toNat floorInt cfg p h st e).1.capCount = st.capCount)
      ∧ (∀ frames rep, e.obs = .handed frames rep →
        (stepHost toNat floorInt cfg p h st e).1.capCount = st.capCount + 1
          ∧ (stepHost toNat floorInt cfg p h st e).1.capRing
            = pushBounded (2 * p.devWin) (st.capCount, e.reading,
              rep - ((((frames.head?.map Prod.fst).getD (st.capCount * cfg.capBlock) : ℕ) : K)
                - ((st.capCount * cfg.capBlock : ℕ) : K)) / cfg.rate) st.capRing)
      ∧ (∀ r, (∀ outs rep, e.obs ≠ .asked r outs rep) →
        (stepHost toNat floorInt cfg p h st e).1.outRing r = st.outRing r
          ∧ (stepHost toNat floorInt cfg p h st e).1.outCount r = st.outCount r)
      ∧ ∀ r outs rep, e.obs = .asked r outs rep →
        (stepHost toNat floorInt cfg p h st e).1.outCount r = st.outCount r + 1
          ∧ (stepHost toNat floorInt cfg p h st e).1.outRing r
            = pushBounded (2 * p.devWin) (st.outCount r, e.reading,
              rep - (((outs.head?.getD 0 : ℕ) : K)
                - ((st.outCount r * cfg.outBlock r : ℕ) : K)) / cfg.rate) (st.outRing r) := by
  have hstate : ((stepHost toNat floorInt cfg p h st e).1.capRing
        = (handlerOutcome toNat cfg p h (initState st e) e).state.capRing
      ∧ (stepHost toNat floorInt cfg p h st e).1.capCount
        = (handlerOutcome toNat cfg p h (initState st e) e).state.capCount)
      ∧ (stepHost toNat floorInt cfg p h st e).1.outRing
        = (handlerOutcome toNat cfg p h (initState st e) e).state.outRing
      ∧ (stepHost toNat floorInt cfg p h st e).1.outCount
        = (handlerOutcome toNat cfg p h (initState st e) e).state.outCount :=
    ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  obtain ⟨⟨s1, s2⟩, s3, s4⟩ := hstate
  obtain ⟨⟨i1, i2⟩, i3, i4⟩ := initState_device st e
  rw [s1, s2, s3, s4]
  cases ho : e.obs with
  | handed frames reported =>
    have hout : handlerOutcome toNat cfg p h (initState st e) e
        = stepHanded cfg p h (initState st e) e.reading frames reported := by
      unfold handlerOutcome; rw [ho]
    rw [hout]
    refine ⟨fun hc => absurd rfl (hc frames reported), fun fr rep hfr => ?_, fun r _ => ?_,
      fun r outs rep hc => by simp at hc⟩
    · obtain ⟨rfl, rfl⟩ := Obs.handed.inj hfr
      unfold stepHanded
      dsimp only
      rw [i1, i2]
      exact ⟨rfl, rfl⟩
    · unfold stepHanded
      dsimp only
      rw [i3, i4]
      exact ⟨rfl, rfl⟩
  | asked r' outputs reported =>
    have hout : handlerOutcome toNat cfg p h (initState st e) e
        = stepAsked toNat cfg p h (initState st e) e.reading r' outputs reported := by
      unfold handlerOutcome; rw [ho]
    rw [hout]
    refine ⟨fun _ => ?_, fun fr rep hc => by simp at hc, fun r hr => ?_, fun r outs rep hc => ?_⟩
    · unfold stepAsked
      dsimp only
      rw [i1, i2]
      exact ⟨rfl, rfl⟩
    · have hne : r ≠ r' := fun h' => hr outputs reported (by rw [h'])
      unfold stepAsked
      dsimp only
      rw [Function.update_of_ne hne, Function.update_of_ne hne, i3, i4]
      exact ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl, rfl⟩ := Obs.asked.inj hc
      unfold stepAsked
      dsimp only
      rw [Function.update_self, Function.update_self, i3, i4]
      exact ⟨rfl, rfl⟩
  | received origin contents brought stamp =>
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := handlerOutcome_device toNat cfg p h (initState st e) e
      (fun fr rep hc => by rw [ho] at hc; simp at hc)
      (fun r outs rep hc => by rw [ho] at hc; simp at hc)
    rw [h1, h2, h3, h4, i1, i2, i3, i4]
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun fr rep hc => by simp at hc, fun r _ => ⟨rfl, rfl⟩,
      fun r outs rep hc => by simp at hc⟩
  | timer =>
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := handlerOutcome_device toNat cfg p h (initState st e) e
      (fun fr rep hc => by rw [ho] at hc; simp at hc)
      (fun r outs rep hc => by rw [ho] at hc; simp at hc)
    rw [h1, h2, h3, h4, i1, i2, i3, i4]
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun fr rep hc => by simp at hc, fun r _ => ⟨rfl, rfl⟩,
      fun r outs rep hc => by simp at hc⟩

end OneEvent

section RunSteps

variable {Msg' : Type}

/-- One step of a coded run: at its event time, the run handles the next handover of the capture
device, the next request of a speaker, the arrival of a message in transit, or a timer. -/
private theorem coded_states_succ (σ : CodedSolution H R Msg') (w : World H R) (lookahead : ℕ+)
    (n : ℕ) :
    (∃ b, b = (σ.states w lookahead n).handedNext
        ∧ σ.eventTime w lookahead n = w.source.handed b
        ∧ σ.states w lookahead (n + 1) = { (σ.states w lookahead n).handle σ w lookahead w.sender
            (σ.eventTime w lookahead n)
            (.handed ((w.source.brings b).map fun k => (k, w.target k)) (w.source.reported b)) with
          handedNext := b + 1 })
      ∨ (∃ r b, b = (σ.states w lookahead n).askedNext r
        ∧ σ.eventTime w lookahead n = (w.speaker r).asked b
        ∧ σ.states w lookahead (n + 1) = { (σ.states w lookahead n).handle σ w lookahead (w.host r)
            (σ.eventTime w lookahead n)
            (.asked r ((w.speaker r).block b) ((w.speaker r).reported b)) with
          askedNext := Function.update (σ.states w lookahead n).askedNext r (b + 1) })
      ∨ (∃ (q : ℕ) (M : InFlight H (Msg' × CodedSend)),
        (σ.states w lookahead n).inFlight[q]? = some M
        ∧ σ.eventTime w lookahead n = M.arrival
        ∧ σ.states w lookahead (n + 1)
          = ({ σ.states w lookahead n with
              inFlight := (σ.states w lookahead n).inFlight.eraseIdx q }).handle σ w lookahead
            M.destination (σ.eventTime w lookahead n)
            (.received M.origin M.contents ((σ.states w lookahead n).brought M)
              ((w.clock M.destination).read M.reached)))
      ∨ ∃ (q : ℕ) (u : Unisono.Spec.Timer H), (σ.states w lookahead n).timers[q]? = some u
        ∧ σ.eventTime w lookahead n = u.time
        ∧ σ.states w lookahead (n + 1)
          = ({ σ.states w lookahead n with
              timers := (σ.states w lookahead n).timers.eraseIdx q }).handle σ w lookahead
            u.host (σ.eventTime w lookahead n) .timer := by
  set st := σ.states w lookahead n with hst
  obtain ⟨e, he⟩ := earliest_exists (st.toState.key w) st.toState.due_ne_nil
  have hmem := (earliest_spec _ _ _ he).1
  have ht : σ.eventTime w lookahead n = (st.toState.key w e).1 := by
    simp only [CodedSolution.eventTime, ← hst, he]
  have hsucc : σ.states w lookahead (n + 1) = st.step σ w lookahead := rfl
  rw [hsucc, ht]
  unfold CodedState.step
  rw [he]
  rcases st.toState.mem_due hmem with rfl | ⟨r, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · exact Or.inl ⟨_, rfl, rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨r, _, rfl, rfl, rfl⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨q, st.inFlight[q], List.getElem?_eq_getElem hq, ?_, ?_⟩))
    · simp [State.key, List.getElem?_eq_getElem hq]
    · have hkey : (st.toState.key w (.arrival q)).1 = st.inFlight[q].arrival := by
        simp [State.key, List.getElem?_eq_getElem hq]
      rw [hkey]
      simp only [List.getElem?_eq_getElem hq]
  · refine Or.inr (Or.inr (Or.inr ⟨q, st.timers[q], List.getElem?_eq_getElem hq, ?_, ?_⟩))
    · simp [State.key, List.getElem?_eq_getElem hq]
    · have hkey : (st.toState.key w (.timer q)).1 = st.timers[q].time := by
        simp [State.key, List.getElem?_eq_getElem hq]
      rw [hkey]
      simp only [List.getElem?_eq_getElem hq]

/-- Handling an event adds it to the view of the host and leaves the other views. -/
private theorem coded_handle_views (σ : CodedSolution H R Msg') (w : World H R) (lookahead : ℕ+)
    (st : CodedState H R Msg') (h : H) (t : Time) (obs : Observation H R (Msg' × CodedSend)) :
    (st.handle σ w lookahead h t obs).views
      = Function.update st.views h (st.views h ++ [⟨(w.clock h).read t, obs⟩]) := by
  have key : ∀ (sends : List (H × Msg' × CodedSend)) (s : CodedState H R Msg'),
      (s.sendAll w h t (st.held h ∪ obs.frames) sends).views = s.views := by
    intro sends
    induction sends with
    | nil => exact fun s => rfl
    | cons a l ih => exact fun s => ih _
  show ((st.observe w h t obs).sendAll w h t _ _).views = _
  rw [key]
  rfl

end RunSteps

variable {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R} {lookahead : ℕ+}
  {p : ProtocolParams ℝ}

/-- The state of host `h` after a step in which host `h₀` handles an event. -/
private theorem runHost_handle (st : CodedState H R (Msg H R ℝ)) (h₀ : H) (t : Time)
    (obs : Observation H R (Msg H R ℝ × CodedSend)) (h : H) (cfg : ToldConfig H R ℝ) :
    runHost Nat.floor Int.floor cfg p h
        (((st.handle (adaptiveCodedSolution cfg p) w lookahead h₀ t obs).views h).map toHostEvent)
      = if h = h₀ then (stepHost Nat.floor Int.floor cfg p h
          (runHost Nat.floor Int.floor cfg p h ((st.views h).map toHostEvent))
          (toHostEvent ⟨(w.clock h).read t, obs⟩)).1
        else runHost Nat.floor Int.floor cfg p h ((st.views h).map toHostEvent) := by
  rw [coded_handle_views]
  by_cases hh : h = h₀
  · subst hh
    rw [Function.update_self, ite_eq_left rfl, List.map_append]
    unfold runHost
    rw [List.map_singleton, runHostStep_append]
    rfl
  · rw [Function.update_of_ne hh, ite_eq_right hh]

/-- What an event keeps of a host's state, a step of the run keeps. -/
private theorem runHost_handle_keep {α : Type*} (F : HostState H R ℝ → α)
    (st : CodedState H R (Msg H R ℝ)) (h₀ : H) (t : Time)
    (obs : Observation H R (Msg H R ℝ × CodedSend)) (h : H) (cfg : ToldConfig H R ℝ)
    (hF : ∀ s, F (stepHost Nat.floor Int.floor cfg p h s
      (toHostEvent ⟨(w.clock h).read t, obs⟩)).1 = F s) :
    F (runHost Nat.floor Int.floor cfg p h (((st.handle (adaptiveCodedSolution cfg p) w lookahead h₀
        t obs).views h).map toHostEvent))
      = F (runHost Nat.floor Int.floor cfg p h ((st.views h).map toHostEvent)) := by
  rw [runHost_handle]
  split_ifs
  · exact hF _
  · rfl

private theorem coded_handle_handedNext (σ : CodedSolution H R (Msg H R ℝ))
    (st : CodedState H R (Msg H R ℝ)) (h : H) (t : Time)
    (obs : Observation H R (Msg H R ℝ × CodedSend)) :
    (st.handle σ w lookahead h t obs).handedNext = st.handedNext := by
  show ((st.observe w h t obs).sendAll w h t _ _).handedNext = _
  rw [(CodedState.sendAll_fields w h t _ _ _).2.2.1]
  rfl

private theorem capRing_aux (hw : Devices m f d w) (n : ℕ) :
    let st := (adaptiveCodedSolution (ToldConfig.ofTold m) p).states w lookahead n
    let s := runHost Nat.floor Int.floor (ToldConfig.ofTold m) p w.sender
      ((st.views w.sender).map toHostEvent)
    s.capCount = st.handedNext
      ∧ s.capRing = callbackRing (2 * p.devWin)
        (fun b => (w.clock w.sender).read (w.source.handed b)) w.source.reported
        st.handedNext := by
  dsimp only
  set cfg := ToldConfig.ofTold m with hcfg
  have hkeep : ∀ (st : CodedState H R (Msg H R ℝ)) (h₀ : H) (t : Time)
      (obs : Observation H R (Msg H R ℝ × CodedSend)), (∀ fr rep, obs ≠ .handed fr rep) → _ :=
    fun st h₀ t obs hobs => runHost_handle_keep (w := w) (lookahead := lookahead) (p := p)
      (fun s => (s.capRing, s.capCount)) st h₀ t obs w.sender cfg fun s => by
        obtain ⟨hd, -⟩ := stepHost_device Nat.floor Int.floor cfg p w.sender s
          (toHostEvent ⟨(w.clock w.sender).read t, obs⟩)
        obtain ⟨h1, h2⟩ := hd fun fr rep hc => by
          cases obs with
          | handed a b => exact hobs a b rfl
          | asked a b c => simp [toHostEvent, toObs] at hc
          | received a b c e => simp [toHostEvent, toObs] at hc
          | timer => simp [toHostEvent, toObs] at hc
        rw [h1, h2]
  induction n with
  | zero =>
    refine ⟨rfl, ?_⟩
    show ([] : List (ℕ × ℝ × ℝ)) = callbackRing _ _ _ 0
    simp [callbackRing]
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rcases coded_states_succ (adaptiveCodedSolution cfg p) w lookahead n with
      ⟨b, hb, ht, hs⟩ | ⟨r, b, -, -, hs⟩ | ⟨q, M, -, -, hs⟩ | ⟨q, u, -, -, hs⟩ <;> rw [hs]
    · -- a block of the capture device
      have hrun := runHost_handle (w := w) (lookahead := lookahead) (p := p)
        ((adaptiveCodedSolution cfg p).states w lookahead n) w.sender
        ((adaptiveCodedSolution cfg p).eventTime w lookahead n)
        (.handed ((w.source.brings b).map fun k => (k, w.target k)) (w.source.reported b)) w.sender
        cfg
      rw [ite_eq_left rfl] at hrun
      obtain ⟨-, hd, -, -⟩ := stepHost_device Nat.floor Int.floor cfg p w.sender
        (runHost Nat.floor Int.floor cfg p w.sender
          ((((adaptiveCodedSolution cfg p).states w lookahead n).views w.sender).map toHostEvent))
        (toHostEvent ⟨(w.clock w.sender).read
          ((adaptiveCodedSolution cfg p).eventTime w lookahead n),
          .handed ((w.source.brings b).map fun k => (k, w.target k)) (w.source.reported b)⟩)
      obtain ⟨h1, h2⟩ := hd _ _ rfl
      rw [← hrun] at h1 h2
      refine ⟨h1.trans (by rw [ih1, hb]), h2.trans ?_⟩
      rw [ih1, ih2, ← hb]
      have hfirst : (((((w.source.brings b).map fun k => (k, w.target k)).head?.map
          Prod.fst).getD (b * cfg.capBlock) : ℕ) : ℝ) = ((b * cfg.capBlock : ℕ) : ℝ) :=
        congrArg Nat.cast (handed_first_eq hw b)
      rw [hfirst, sub_self, zero_div, sub_zero]
      show pushBounded _ (b, (w.clock w.sender).read
        ((adaptiveCodedSolution cfg p).eventTime w lookahead n), w.source.reported b) _ = _
      rw [ht]
      exact pushBounded_callbackRing _ _ _ b
    · have h := hkeep ((adaptiveCodedSolution cfg p).states w lookahead n) (w.host r)
        ((adaptiveCodedSolution cfg p).eventTime w lookahead n)
        (.asked r ((w.speaker r).block b) ((w.speaker r).reported b)) (by simp)
      rw [Prod.mk.injEq] at h
      have ha := coded_handle_handedNext (w := w) (lookahead := lookahead)
        (adaptiveCodedSolution cfg p) ((adaptiveCodedSolution cfg p).states w lookahead n)
        (w.host r) ((adaptiveCodedSolution cfg p).eventTime w lookahead n)
        (.asked r ((w.speaker r).block b) ((w.speaker r).reported b))
      exact ⟨h.2.trans (ih1.trans ha.symm), h.1.trans (ih2.trans (by rw [← ha]))⟩
    · have h := hkeep { (adaptiveCodedSolution cfg p).states w lookahead n with
          inFlight := ((adaptiveCodedSolution cfg p).states w lookahead n).inFlight.eraseIdx q }
        M.destination ((adaptiveCodedSolution cfg p).eventTime w lookahead n)
        (.received M.origin M.contents
          (((adaptiveCodedSolution cfg p).states w lookahead n).brought M)
          ((w.clock M.destination).read M.reached)) (by simp)
      rw [Prod.mk.injEq] at h
      rw [coded_handle_handedNext]
      exact ⟨h.2.trans ih1, h.1.trans ih2⟩
    · have h := hkeep { (adaptiveCodedSolution cfg p).states w lookahead n with
          timers := ((adaptiveCodedSolution cfg p).states w lookahead n).timers.eraseIdx q }
        u.host ((adaptiveCodedSolution cfg p).eventTime w lookahead n) .timer (by simp)
      rw [Prod.mk.injEq] at h
      rw [coded_handle_handedNext]
      exact ⟨h.2.trans ih1, h.1.trans ih2⟩

/-- **The capture ring of the run** (`algo_capRing`). In a world built from a draw, at every state
of the run of the algorithm after the sender's host has handled block `b` of its capture device and
before it handles the next one, the host has counted `b + 1` blocks, and its ring is that of the
newest `2 devWin` callbacks up to block `b` (`deviceRing`): the readings of its clock when it
handled the blocks, and the reports of the device. -/
theorem algo_capRing (hw : Devices m f d w) (n : ℕ) {b : ℕ}
    (hb : ((adaptiveCodedSolution (ToldConfig.ofTold m) p).states w lookahead n).handedNext
      = b + 1) :
    let s := runHost Nat.floor Int.floor (ToldConfig.ofTold m) p w.sender
      ((((adaptiveCodedSolution (ToldConfig.ofTold m) p).states w lookahead n).views
        w.sender).map toHostEvent)
    s.capCount = b + 1
      ∧ s.capRing = deviceRing (2 * p.devWin)
        (fun b => (w.clock w.sender).read (w.source.handed b)) w.source.reported b := by
  obtain ⟨h1, h2⟩ := capRing_aux (p := p) (lookahead := lookahead) hw n
  rw [hb] at h1 h2
  exact ⟨h1, h2⟩

private theorem outRing_aux (hw : Devices m f d w) (r : Fin R) (n : ℕ) :
    let st := (adaptiveCodedSolution (ToldConfig.ofTold m) p).states w lookahead n
    let s := runHost Nat.floor Int.floor (ToldConfig.ofTold m) p (w.host r)
      ((st.views (w.host r)).map toHostEvent)
    s.outCount r = st.askedNext r
      ∧ s.outRing r = callbackRing (2 * p.devWin)
        (fun b => (w.clock (w.host r)).read ((w.speaker r).asked b)) (w.speaker r).reported
        (st.askedNext r) := by
  dsimp only
  set cfg := ToldConfig.ofTold m with hcfg
  have hkeep : ∀ (st : CodedState H R (Msg H R ℝ)) (h₀ : H) (t : Time)
      (obs : Observation H R (Msg H R ℝ × CodedSend)), (∀ outs rep, obs ≠ .asked r outs rep) → _ :=
    fun st h₀ t obs hobs => runHost_handle_keep (w := w) (lookahead := lookahead) (p := p)
      (fun s => (s.outRing r, s.outCount r)) st h₀ t obs (w.host r) cfg fun s => by
        obtain ⟨-, -, hd, -⟩ := stepHost_device Nat.floor Int.floor cfg p (w.host r) s
          (toHostEvent ⟨(w.clock (w.host r)).read t, obs⟩)
        obtain ⟨h1, h2⟩ := hd r fun outs rep hc => by
          cases obs with
          | handed a b => simp [toHostEvent, toObs] at hc
          | asked a b c =>
            simp only [toHostEvent, toObs, Obs.asked.injEq] at hc
            obtain ⟨rfl, rfl, rfl⟩ := hc
            exact hobs b c rfl
          | received a b c e => simp [toHostEvent, toObs] at hc
          | timer => simp [toHostEvent, toObs] at hc
        rw [h1, h2]
  induction n with
  | zero =>
    refine ⟨rfl, ?_⟩
    show ([] : List (ℕ × ℝ × ℝ)) = callbackRing _ _ _ 0
    simp [callbackRing]
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rcases coded_states_succ (adaptiveCodedSolution cfg p) w lookahead n with
      ⟨b, -, -, hs⟩ | ⟨r', b, hb, ht, hs⟩ | ⟨q, M, -, -, hs⟩ | ⟨q, u, -, -, hs⟩ <;> rw [hs]
    · have h := hkeep ((adaptiveCodedSolution cfg p).states w lookahead n) w.sender
        ((adaptiveCodedSolution cfg p).eventTime w lookahead n)
        (.handed ((w.source.brings b).map fun k => (k, w.target k)) (w.source.reported b)) (by simp)
      rw [Prod.mk.injEq] at h
      have ha := congrFun (coded_handle_askedNext (adaptiveCodedSolution cfg p) w lookahead
        ((adaptiveCodedSolution cfg p).states w lookahead n) w.sender
        ((adaptiveCodedSolution cfg p).eventTime w lookahead n)
        (.handed ((w.source.brings b).map fun k => (k, w.target k)) (w.source.reported b))) r
      exact ⟨h.2.trans (ih1.trans ha.symm), h.1.trans (ih2.trans (by rw [← ha]))⟩
    · by_cases hr : r' = r
      · -- a block of the speaker's device
        subst hr
        have hrun := runHost_handle (w := w) (lookahead := lookahead) (p := p)
          ((adaptiveCodedSolution cfg p).states w lookahead n) (w.host r')
          ((adaptiveCodedSolution cfg p).eventTime w lookahead n)
          (.asked r' ((w.speaker r').block b) ((w.speaker r').reported b)) (w.host r') cfg
        rw [ite_eq_left rfl] at hrun
        obtain ⟨-, -, -, hd⟩ := stepHost_device Nat.floor Int.floor cfg p (w.host r')
          (runHost Nat.floor Int.floor cfg p (w.host r')
            ((((adaptiveCodedSolution cfg p).states w lookahead n).views
              (w.host r')).map toHostEvent))
          (toHostEvent ⟨(w.clock (w.host r')).read
            ((adaptiveCodedSolution cfg p).eventTime w lookahead n),
            .asked r' ((w.speaker r').block b) ((w.speaker r').reported b)⟩)
        obtain ⟨h1, h2⟩ := hd _ _ _ rfl
        rw [← hrun] at h1 h2
        simp only [Function.update_self]
        refine ⟨h1.trans (by rw [ih1, hb]), h2.trans ?_⟩
        rw [ih1, ih2, ← hb]
        have hN := m.devBlockSize_pos (some (m.device r'))
        have hfirst : ((((w.speaker r').block b).head?.getD 0 : ℕ) : ℝ)
            = ((b * cfg.outBlock r' : ℕ) : ℝ) := by
          have hlt : (w.speaker r').first b < (w.speaker r').first (b + 1) := by
            rw [hw.speaker_first, hw.speaker_first]
            exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self b) hN
          have hblk : ((w.speaker r').block b).head? = some ((w.speaker r').first b) := by
            unfold PlaybackDevice.block
            rw [List.head?_range', ite_eq_right (by omega)]
          have hout : cfg.outBlock r' = m.devBlockSize (some (m.device r')) := max_eq_right hN
          rw [hblk, hout, ← hw.speaker_first]
          rfl
        rw [hfirst, sub_self, zero_div, sub_zero]
        show pushBounded _ (b, (w.clock (w.host r')).read
          ((adaptiveCodedSolution cfg p).eventTime w lookahead n), (w.speaker r').reported b) _ = _
        rw [ht]
        exact pushBounded_callbackRing _ _ _ b
      · have h := hkeep ((adaptiveCodedSolution cfg p).states w lookahead n) (w.host r')
          ((adaptiveCodedSolution cfg p).eventTime w lookahead n)
          (.asked r' ((w.speaker r').block b) ((w.speaker r').reported b))
          (fun outs rep hc => hr (Observation.asked.inj hc).1)
        rw [Prod.mk.injEq] at h
        simp only [Function.update_of_ne (Ne.symm hr)]
        exact ⟨h.2.trans ih1, h.1.trans ih2⟩
    · have h := hkeep { (adaptiveCodedSolution cfg p).states w lookahead n with
          inFlight := ((adaptiveCodedSolution cfg p).states w lookahead n).inFlight.eraseIdx q }
        M.destination ((adaptiveCodedSolution cfg p).eventTime w lookahead n)
        (.received M.origin M.contents
          (((adaptiveCodedSolution cfg p).states w lookahead n).brought M)
          ((w.clock M.destination).read M.reached)) (by simp)
      rw [Prod.mk.injEq] at h
      rw [coded_handle_askedNext]
      exact ⟨h.2.trans ih1, h.1.trans ih2⟩
    · have h := hkeep { (adaptiveCodedSolution cfg p).states w lookahead n with
          timers := ((adaptiveCodedSolution cfg p).states w lookahead n).timers.eraseIdx q }
        u.host ((adaptiveCodedSolution cfg p).eventTime w lookahead n) .timer (by simp)
      rw [Prod.mk.injEq] at h
      rw [coded_handle_askedNext]
      exact ⟨h.2.trans ih1, h.1.trans ih2⟩

/-- **The playback ring of the run** (`algo_outRing`). In a world built from a draw, at every state
of the run of the algorithm after the host of speaker `r` has handled the request of block `b` and
before it handles the next one, the host has counted `b + 1` blocks of the speaker's device, and its
ring is that of the newest `2 devWin` callbacks up to block `b` (`deviceRing`). -/
theorem algo_outRing (hw : Devices m f d w) (r : Fin R) (n : ℕ) {b : ℕ}
    (hb : ((adaptiveCodedSolution (ToldConfig.ofTold m) p).states w lookahead n).askedNext r
      = b + 1) :
    let s := runHost Nat.floor Int.floor (ToldConfig.ofTold m) p (w.host r)
      ((((adaptiveCodedSolution (ToldConfig.ofTold m) p).states w lookahead n).views
        (w.host r)).map toHostEvent)
    s.outCount r = b + 1
      ∧ s.outRing r = deviceRing (2 * p.devWin)
        (fun b => (w.clock (w.host r)).read ((w.speaker r).asked b)) (w.speaker r).reported b := by
  obtain ⟨h1, h2⟩ := outRing_aux (p := p) (lookahead := lookahead) hw r n
  rw [hb] at h1 h2
  exact ⟨h1, h2⟩

end DeviceRings

/-! ## The device filter of the run -/

section DeviceRun

variable {H : Type} {R : ℕ} [DecidableEq H] [Countable H] {m : Told H R} {f : Member m}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R}

/-- **The device filter of the run fails rarely** (`streaming_algo_device_run_fail_le`). Run the
algorithm in the worlds of a prior. Except with probability at most the bound of
`streaming_algo_device_fail_le`, at every state of the run after block `bc` of the capture device
and before the next one, the sender's pause-gated median, with the tolerance `gateTol` of the
algorithm, of its capture ring is within `deviceErr` of the reading of the block's start, minus its
position; and at every state after block `bs` of speaker `r` and before the next one, so is that of
the speaker's ring on the speaker's host. -/
theorem streaming_algo_device_run_fail_le (hD : Prior m f P D) {Wd : Ω → World H R}
    (hW : ∀ ω, Devices m f (D ω) (Wd ω)) (hκ : Real.exp m.clockTolerance - 1 < 1)
    (p : ProtocolParams ℝ) (lookahead : ℕ+) {h : ℕ} (hh : 1 ≤ h) (bc bs : ℕ) (r : Fin R)
    {E B : ℝ} (hE : 0 ≤ E) :
    P {ω | ¬ ∀ n,
        (((adaptiveCodedSolution (ToldConfig.ofTold m) p).states (Wd ω) lookahead n).handedNext
            = bc + 1 →
          ∃ o, deviceOrigin? p.devWin (gateTol (ToldConfig.ofTold m).rateBound p.devWin
              (ToldConfig.ofTold m).blockDur) (ToldConfig.ofTold m).blockDur
              (runHost Nat.floor Int.floor (ToldConfig.ofTold m) p (Wd ω).sender
                ((((adaptiveCodedSolution (ToldConfig.ofTold m) p).states (Wd ω) lookahead n).views
                  (Wd ω).sender).map toHostEvent)).capRing = some o
            ∧ |o - (((Wd ω).clock m.sender).read ((Wd ω).source.capture ((Wd ω).source.first bc))
                - (bc : ℝ) * (ToldConfig.ofTold m).blockDur)| ≤ deviceErr m f none p.devWin E B)
        ∧ (((adaptiveCodedSolution (ToldConfig.ofTold m) p).states (Wd ω) lookahead n).askedNext r
            = bs + 1 →
          ∃ o, deviceOrigin? p.devWin (gateTol (ToldConfig.ofTold m).rateBound p.devWin
              ((ToldConfig.ofTold m).outBlockDur r)) ((ToldConfig.ofTold m).outBlockDur r)
              ((runHost Nat.floor Int.floor (ToldConfig.ofTold m) p ((Wd ω).host r)
                ((((adaptiveCodedSolution (ToldConfig.ofTold m) p).states (Wd ω) lookahead n).views
                  ((Wd ω).host r)).map toHostEvent)).outRing r) = some o
            ∧ |o - (((Wd ω).clock (m.host r)).read (((Wd ω).speaker r).out
                  (((Wd ω).speaker r).first bs)) - (bs : ℝ) * (ToldConfig.ofTold m).outBlockDur r)|
              ≤ deviceErr m f (some (m.device r)) p.devWin E B)}
      ≤ ((p.devWin : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-E ^ 2 / (2 * f.reportSize none ^ 2)))
          + ENNReal.ofReal (p.devWin.choose h * f.reportOutlierRate none ^ h)
          + P {ω | ¬ DeviceCalm p.devWin h (gateTol (ToldConfig.ofTold m).rateBound p.devWin
              (ToldConfig.ofTold m).blockDur) (ToldConfig.ofTold m).blockDur B
              (fun b => ((Wd ω).clock m.sender).read ((Wd ω).source.handed b))
              (fun j => GenerativeWorld.backlog ((D ω).hostPaused m.sender)
                (capturePrePauseTime (Wd ω) (D ω) j)) bc})
        + ((p.devWin : ℝ≥0∞) * ENNReal.ofReal
              (2 * Real.exp (-E ^ 2 / (2 * f.reportSize (some (m.device r)) ^ 2)))
          + ENNReal.ofReal (p.devWin.choose h * f.reportOutlierRate (some (m.device r)) ^ h)
          + P {ω | ¬ DeviceCalm p.devWin h (gateTol (ToldConfig.ofTold m).rateBound p.devWin
              ((ToldConfig.ofTold m).outBlockDur r)) ((ToldConfig.ofTold m).outBlockDur r) B
              (fun b => ((Wd ω).clock (m.host r)).read (((Wd ω).speaker r).asked b))
              (fun j => GenerativeWorld.backlog ((D ω).hostPaused (m.host r))
                (speakerPrePauseTime (hW ω) r j)) bs}) := by
  refine (measure_mono fun ω hω => ?_).trans (streaming_algo_device_fail_le hD hW hκ hh
    (gateTol (ToldConfig.ofTold m).rateBound p.devWin (ToldConfig.ofTold m).blockDur)
    (gateTol (ToldConfig.ofTold m).rateBound p.devWin ((ToldConfig.ofTold m).outBlockDur r)) bc bs r
    hE)
  intro hgood
  apply hω
  intro n
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · obtain ⟨-, hring⟩ := algo_capRing (p := p) (lookahead := lookahead) (hW ω) n hb
    rw [hring, (hW ω).sender_eq]
    exact hgood.1
  · obtain ⟨-, hring⟩ := algo_outRing (p := p) (lookahead := lookahead) (hW ω) r n hb
    rw [hring, (hW ω).host_eq]
    exact hgood.2

end DeviceRun

end Unisono.Solutions.Adaptive
