/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunArqDrainAct
public import Unisono.Solutions.Adaptive.RunArqDrainWiredArq
public import Unisono.Solutions.Adaptive.RunArqDrainDet

/-!
# Deterministic Busy-Period ARQ Drain for Wi-Fi, Hybrid, and Asymmetric Regimes

Provides the complete deterministic half of the unconditional Wi-Fi / hybrid / asymmetric ARQ
block-delivery bound on `adaptiveCodedSolutionOfTold`:

* **Section 1 — `clockSplitParts` Conditioning & `WifiArqPlan` Grid Geometry:**
  - `clockSplitParts H R`: clock and link-split parts (`split`, `offset`, `logRate`, `wander`,
    `deviceLogRate`, `deviceWander`), disjoint from `deviceJitter`, episodes, redrawn jitter,
    `pktJitter`, and `dropped`.
  - `blockAtTimeM`, `WifiArqPlan`, `gridTime`, `sTrig`, `nextGrid`, `slotOf`: clock/split-determined
    receiver feedback grid, zero-drift trigger block sequence `sTrig`, exact first-eligible grid
    index `nextGrid s` (via `Int.ceil`), and injective 5-slot partition `slotOf s ∈ {0,1,2,3,4}`
    per grid tick (`slot 0` free; `slots 1..4` with gaps `≥ 2, 3, 4, 5` block durations).
* **Section 2 — Algebraic Active-Cell, Past-Backlog, and Receiver `missing`/`AliveAt` Lemmas:**
  - `remAct_sub_le_of_le`: exact boundary transition `remAct X Δ p₂ u - remAct X Δ p₁ u ≤ p₂ - p₁`.
  - `free_alpha_activeCell_le`: 1-line free-`α` + Slot-0 `(5/6 + w_U)` active-cell inequality.
  - `sum_past_backlog_tilt_le`: 3-line past-backlog tilt identity for `B_rev_prev` with zero Hölder
    loss.
  - `blockHeldAt`, `mem_missing_imp_not_heldAt`, `AliveAt`, `exists_busyStart_le`: unconditional
    existence of the largest busy-period start `z_* ≤ z_0` with `(AliveAt (z_* - 1)).card < Q_th`
    and `Q_th ≤ (AliveAt z).card` for all `z ∈ [z_*, z_0)`.
* **Section 3 — Receiver `missing`, `AliveAt`, Parity-Overtake, and `mem_U_cases`:**
  - `rxMax_mono_nonSender`, `missing_within_nonSender`, `mem_sender_cache_earlier_of_mem`,
    `trigger_arrived_imp_mem_missing`, `b_mem_cache_fresh_at`: receiver/sender invariants across
    the busy period `[z_*, z_0 + K_L)`.
  - `inFlight_audio_symbol_props`, `rxMax_eq_missing_imp_parity_arrived`, `mem_U_cases`: complete
    classification of every block `s < b` in `AliveCache(n, n_fb)`, including the MDS-FEC
    parity-overtake subcase when `rxMax = some s` with `s ∈ missing`. -/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost
open GenerativeWorld (refOrientation)

/-! ## Section 1 — `clockSplitParts` Conditioning & `WifiArqPlan` Grid Geometry -/

section ClockSplitAndPlan

variable {H : Type} {R : ℕ}

/-- Clock and link-split coordinates of a draw: independent of `deviceJitter`, all episodes,
all redrawn jitters, `pktJitter`, and `dropped`, and invariant under `maskDraw`. -/
def clockSplitParts (H : Type) (R : ℕ) : Set (Part H R) :=
  {p | match p with
    | .split _ | .offset _ | .logRate _ | .wander _ _
    | .deviceLogRate _ | .deviceWander _ _ => True
    | _ => False}

theorem clockSplitParts_disjoint_deviceJitter (x : Option (Fin R)) :
    Part.deviceJitter x ∉ clockSplitParts H R := fun h => h

theorem clockSplitParts_no_pktJitter (i j : H) :
    Part.pktJitter i j ∉ clockSplitParts H R := fun h => h

theorem clockSplitParts_no_dropped (i j : H) (q : ℕ) :
    Part.dropped i j q ∉ clockSplitParts H R := fun h => h

section KeepClockSplit

variable [DecidableEq H]

theorem keepDraw_clockSplit_maskDraw (c : H × H → ℕ) (d : Draw H R) :
    keepDraw (clockSplitParts H R) (maskDraw c d) = keepDraw (clockSplitParts H R) d :=
  keepDraw_maskDraw clockSplitParts_no_pktJitter clockSplitParts_no_dropped c d

/-- `clockSplitParts`-determined link split coordinate, agreeing with `d.split i j` on every
shaped draw for `i ≠ j`. -/
def splitPart (d : Draw H R) (i j : H) : ℝ :=
  (keepDraw (clockSplitParts H R) d).split i j

theorem splitPart_keepDraw_clockSplit (d : Draw H R) (i j : H) :
    splitPart (keepDraw (clockSplitParts H R) d) i j = splitPart d i j := by
  classical
  unfold splitPart keepDraw
  congr 2
  funext q
  unfold keepParts
  by_cases hq : q ∈ clockSplitParts H R
  · simp only [hq, ↓reduceIte]
    cases q with
    | split z =>
      have hz := z.2
      simp only [Draw.part, Draw.ofParts]
      set p := refOrientation H z
      have hne : p.1.1 ≠ p.1.2 := by
        intro heq
        have hmem := p.2
        rw [heq] at hmem
        exact hz (hmem ▸ Sym2.mk_isDiag_iff.2 rfl)
      simp only [hne, ↓reduceDIte]
      have hpair : GenerativeWorld.pairOf p.1.1 p.1.2 hne = z := Subtype.ext p.2
      have hro : (refOrientation H (GenerativeWorld.pairOf p.1.1 p.1.2 hne)).1
          = (p.1.1, p.1.2) := by
        rw [hpair]
      simp only [hro, ↓reduceIte, hpair, hq]
    | offset _ | logRate _ | wander _ _ | deviceLogRate _ | deviceWander _ _ =>
      simp [Draw.part, Draw.ofParts, hq]
    | _ => simp [clockSplitParts] at hq
  · simp only [hq, ↓reduceIte]

theorem splitPart_maskDraw (c : H × H → ℕ) (d : Draw H R) (i j : H) :
    splitPart (maskDraw c d) i j = splitPart d i j := by
  unfold splitPart; rw [keepDraw_clockSplit_maskDraw]

theorem splitPart_eq_split {m : Told H R} {f : Member m} {d : Draw H R} (hsh : d.Shaped f)
    {i j : H} (hij : i ≠ j) :
    splitPart d i j = d.split i j := by
  classical
  unfold splitPart keepDraw Draw.ofParts Draw.split
  simp only [hij, ↓reduceDIte]
  set z := GenerativeWorld.pairOf i j hij
  have hmem : Part.split z ∈ clockSplitParts H R := trivial
  simp only [keepParts, hmem, ↓reduceIte, Draw.part]
  split_ifs with hor
  · have h1 : (refOrientation H z).1.1 = i := congrArg Prod.fst hor
    have h2 : (refOrientation H z).1.2 = j := congrArg Prod.snd hor
    rw [h1, h2]
  · have hsym : (refOrientation H z).1 = (j, i) := by
      have hmk : s((refOrientation H z).1.1, (refOrientation H z).1.2) = s(i, j) :=
        (refOrientation H z).2
      rcases Sym2.eq_iff.1 hmk with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd (Prod.ext h1 h2) hor
      · exact Prod.ext h1 h2
    have h1 : (refOrientation H z).1.1 = j := congrArg Prod.fst hsym
    have h2 : (refOrientation H z).1.2 = i := congrArg Prod.snd hsym
    rw [h1, h2]
    linarith [hsh.split_swap i j]

theorem measurable_splitPart (i j : H) :
    Measurable fun d : Draw H R => splitPart d i j := by
  unfold splitPart
  exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_draw_split)).comp
    (measurable_keepDraw (clockSplitParts H R))

theorem keepDraw_clockSplit_timeOfM {m : Told H R} (f : Member m) (d : Draw H R)
    (h : H) (c : ℝ) :
    (keepDraw (clockSplitParts H R) d).timeOfM f h c = d.timeOfM f h c := by
  classical
  have h1 : (keepDraw (clockSplitParts H R) d).offset = d.offset := by
    funext x; simp [keepDraw, keepParts, clockSplitParts, Draw.ofParts, Draw.part]
  have h2 : (keepDraw (clockSplitParts H R) d).logRate = d.logRate := by
    funext x; simp [keepDraw, keepParts, clockSplitParts, Draw.ofParts, Draw.part]
  have h3 : (keepDraw (clockSplitParts H R) d).wander = d.wander := by
    funext x k; simp [keepDraw, keepParts, clockSplitParts, Draw.ofParts, Draw.part]
  unfold Draw.timeOfM Draw.clockAdvanceM Draw.logRateAtM
  simp only [h1, h2, h3]

theorem keepDraw_clockSplit_readingAtM {m : Told H R} (f : Member m) (d : Draw H R)
    (h : H) (t : Time) :
    (keepDraw (clockSplitParts H R) d).readingAtM f h t = d.readingAtM f h t := by
  classical
  have h1 : (keepDraw (clockSplitParts H R) d).offset = d.offset := by
    funext x; simp [keepDraw, keepParts, clockSplitParts, Draw.ofParts, Draw.part]
  have h2 : (keepDraw (clockSplitParts H R) d).logRate = d.logRate := by
    funext x; simp [keepDraw, keepParts, clockSplitParts, Draw.ofParts, Draw.part]
  have h3 : (keepDraw (clockSplitParts H R) d).wander = d.wander := by
    funext x k; simp [keepDraw, keepParts, clockSplitParts, Draw.ofParts, Draw.part]
  unfold Draw.readingAtM Draw.clockAdvanceM Draw.logRateAtM
  simp only [h1, h2, h3]

theorem keepDraw_clockSplit_deviceReadingAtM {m : Told H R} (f : Member m) (d : Draw H R)
    (x : Option (Fin R)) (t : Time) :
    (keepDraw (clockSplitParts H R) d).deviceReadingAtM f x t = d.deviceReadingAtM f x t := by
  classical
  have h4 : (keepDraw (clockSplitParts H R) d).deviceLogRate = d.deviceLogRate := by
    funext y; simp [keepDraw, keepParts, clockSplitParts, Draw.ofParts, Draw.part]
  have h5 : (keepDraw (clockSplitParts H R) d).deviceWander = d.deviceWander := by
    funext y k; simp [keepDraw, keepParts, clockSplitParts, Draw.ofParts, Draw.part]
  have hdev : (keepDraw (clockSplitParts H R) d).deviceReadingM f x = d.deviceReadingM f x := by
    funext u; unfold Draw.deviceReadingM Draw.deviceLogRateAtM; simp only [h4, h5]
  unfold Draw.deviceReadingAtM
  simp only [hdev]

theorem keepDraw_clockSplit_captureAtM {m : Told H R} (f : Member m) (d : Draw H R) (n : ℕ) :
    (keepDraw (clockSplitParts H R) d).captureAtM f n = d.captureAtM f n := by
  classical
  have h4 : (keepDraw (clockSplitParts H R) d).deviceLogRate = d.deviceLogRate := by
    funext y; simp [keepDraw, keepParts, clockSplitParts, Draw.ofParts, Draw.part]
  have h5 : (keepDraw (clockSplitParts H R) d).deviceWander = d.deviceWander := by
    funext y k; simp [keepDraw, keepParts, clockSplitParts, Draw.ofParts, Draw.part]
  have hdev : (keepDraw (clockSplitParts H R) d).deviceReadingM f none
      = d.deviceReadingM f none := by
    funext u; unfold Draw.deviceReadingM Draw.deviceLogRateAtM; simp only [h4, h5]
  unfold Draw.captureAtM
  rw [keepDraw_clockSplit_timeOfM, keepDraw_clockSplit_deviceReadingAtM, hdev]

end KeepClockSplit

/-- Capture block count elapsed on the capture device by true time `t`:
`⌊(deviceReading none t - deviceReading none captureStart) * rate / devBlockSize none⌋₊`. -/
def blockCountAtM {m : Told H R} (f : Member m) (d : Draw H R) (t : Time) : ℕ :=
  Nat.floor ((d.deviceReadingAtM f none t
    - d.deviceReadingAtM f none (d.timeOfM f m.sender f.captureStart))
    * m.rate / (m.devBlockSize none : ℝ))

theorem blockCountAtM_keepDraw_clockSplit [DecidableEq H] {m : Told H R} (f : Member m)
    (d : Draw H R) (t : Time) :
    blockCountAtM f (keepDraw (clockSplitParts H R) d) t = blockCountAtM f d t := by
  unfold blockCountAtM
  rw [keepDraw_clockSplit_deviceReadingAtM, keepDraw_clockSplit_timeOfM,
    keepDraw_clockSplit_deviceReadingAtM]

theorem measurable_blockCountAtM {m : Told H R} (f : Member m) {t : Draw H R → Time}
    (ht : Measurable t) :
    Measurable fun d : Draw H R => blockCountAtM f d (t d) := by
  unfold blockCountAtM
  refine Nat.measurable_floor.comp ?_
  have h1 : Measurable fun d : Draw H R => d.deviceReadingAtM f none (t d) :=
    measurable_deviceReadingAtM f none ht
  have h2 : Measurable fun d : Draw H R =>
      d.deviceReadingAtM f none (d.timeOfM f m.sender f.captureStart) :=
    measurable_deviceReadingAtM f none (measurable_timeOfM f m.sender measurable_const)
  exact ((h1.sub h2).mul_const m.rate).div_const _

/-- Clock-rate slope bounds on `deviceReading f none`: on any regular draw, for `t₁ ≤ t₂`,
`exp(-tol) * (t₂ - t₁) ≤ deviceReading none t₂ - deviceReading none t₁ ≤ exp(tol) * (t₂ - t₁)`. -/
theorem deviceReading_diff_bounds {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Regular f) (x : Option (Fin R)) {t₁ t₂ : Time} (hle : t₁ ≤ t₂) :
    Real.exp (-m.clockTolerance) * (t₂ - t₁)
        ≤ d.deviceReading f x t₂ - d.deviceReading f x t₁
      ∧ d.deviceReading f x t₂ - d.deviceReading f x t₁
        ≤ Real.exp m.clockTolerance * (t₂ - t₁) :=
  clockAdvance_sub_bounds (hd.device_continuous x) (hd.abs_deviceLogRateAt_le x) hle

/-- Exact device-reading value at `captureAt f n`. -/
theorem deviceReading_captureAt {m : Told H R} {f : Member m} {d : Draw H R} (hd : d.Regular f)
    (n : ℕ) :
    d.deviceReading f none (d.captureAt f n)
      = d.deviceReading f none (d.timeOf f m.sender f.captureStart) + (n : ℝ) / m.rate := by
  unfold Draw.captureAt Draw.deviceTime Draw.deviceReading
  exact clockAdvance_clockAdvanceTime
    (clockAdvance_surjective (hd.device_continuous none) (hd.device_top none)
      (hd.device_bot none)) _

/-- Spacing of `captureAt` for blocks `s₁ ≤ s₂`:
`exp(-tol) * ((s₂ - s₁) * bs / rate) ≤ captureAt((s₂+1)*bs-1) - captureAt((s₁+1)*bs-1) ≤ ...`. -/
theorem captureAt_blockEnd_diff_bounds {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Regular f) {s₁ s₂ : ℕ} (hle : s₁ ≤ s₂) :
    let bs := m.devBlockSize none
    Real.exp (-m.clockTolerance) * (((s₂ - s₁ : ℕ) : ℝ) * (bs : ℝ) / m.rate)
        ≤ d.captureAt f ((s₂ + 1) * bs - 1) - d.captureAt f ((s₁ + 1) * bs - 1)
      ∧ d.captureAt f ((s₂ + 1) * bs - 1) - d.captureAt f ((s₁ + 1) * bs - 1)
        ≤ Real.exp m.clockTolerance * (((s₂ - s₁ : ℕ) : ℝ) * (bs : ℝ) / m.rate) := by
  intro bs
  have hbs : 1 ≤ bs := m.devBlockSize_pos none
  have hle_n : (s₁ + 1) * bs - 1 ≤ (s₂ + 1) * bs - 1 :=
    Nat.sub_le_sub_right (Nat.mul_le_mul_right bs (Nat.add_le_add_right hle 1)) 1
  have hmono : d.captureAt f ((s₁ + 1) * bs - 1) ≤ d.captureAt f ((s₂ + 1) * bs - 1) := by
    have hsm : StrictMono (d.deviceReading f none) :=
      clockAdvance_strictMono (hd.device_continuous none)
    refine hsm.le_iff_le.1 ?_
    rw [deviceReading_captureAt hd, deviceReading_captureAt hd]
    have hcast : (((s₁ + 1) * bs - 1 : ℕ) : ℝ) ≤ (((s₂ + 1) * bs - 1 : ℕ) : ℝ) := by
      exact_mod_cast hle_n
    have hr := m.rate_pos
    linarith [div_le_div_of_nonneg_right hcast hr.le]
  have hdiff_eq : d.deviceReading f none (d.captureAt f ((s₂ + 1) * bs - 1))
      - d.deviceReading f none (d.captureAt f ((s₁ + 1) * bs - 1))
      = ((s₂ - s₁ : ℕ) : ℝ) * (bs : ℝ) / m.rate := by
    rw [deviceReading_captureAt hd, deviceReading_captureAt hd]
    have hsub_nat : ((s₂ + 1) * bs - 1) - ((s₁ + 1) * bs - 1) = (s₂ - s₁) * bs := by
      have h1 : 1 ≤ (s₁ + 1) * bs := by nlinarith
      have h2 : 1 ≤ (s₂ + 1) * bs := by nlinarith
      have h3 : (s₁ + 1) * bs ≤ (s₂ + 1) * bs := Nat.mul_le_mul_right bs (by omega)
      have h4 : (s₂ + 1) * bs - (s₁ + 1) * bs = (s₂ - s₁) * bs := by
        rw [← Nat.sub_mul]; congr 1; omega
      omega
    have hcast : (((s₂ + 1) * bs - 1 : ℕ) : ℝ) - (((s₁ + 1) * bs - 1 : ℕ) : ℝ)
        = ((s₂ - s₁ : ℕ) : ℝ) * (bs : ℝ) := by
      have : (((s₂ + 1) * bs - 1 - ((s₁ + 1) * bs - 1) : ℕ) : ℝ)
          = (((s₂ + 1) * bs - 1 : ℕ) : ℝ) - (((s₁ + 1) * bs - 1 : ℕ) : ℝ) := Nat.cast_sub hle_n
      rw [← this, hsub_nat, Nat.cast_mul]
    rw [add_sub_add_left_eq_sub, ← sub_div, hcast]
  obtain ⟨hlo, hhi⟩ := deviceReading_diff_bounds hd none hmono
  rw [hdiff_eq] at hlo hhi
  have hexp1 : Real.exp (-m.clockTolerance) * Real.exp m.clockTolerance = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexp2 : Real.exp m.clockTolerance * Real.exp (-m.clockTolerance) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  constructor
  · have := mul_le_mul_of_nonneg_left hhi (Real.exp_pos (-m.clockTolerance)).le
    rwa [← mul_assoc, hexp1, one_mul] at this
  · have := mul_le_mul_of_nonneg_left hlo (Real.exp_pos m.clockTolerance).le
    rwa [← mul_assoc, hexp2, one_mul] at this

/-- Lower and upper bounds on `t - captureAt ((blockCountAtM f d t - 1 + 1) * bs - 1)`:
whenever `1 ≤ blockCountAtM f d t`, the block `s := blockCountAtM f d t - 1` satisfies
`0 ≤ t - captureAt ((s + 1) * bs - 1) ≤ exp(tol) * ((bs + 1) / rate)`. -/
theorem blockCountAtM_pred_bounds {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Regular f) {t : Time} (hpos : 1 ≤ blockCountAtM f d t) :
    let bs := m.devBlockSize none
    let s := blockCountAtM f d t - 1
    d.captureAt f ((s + 1) * bs - 1) ≤ t
      ∧ t - d.captureAt f ((s + 1) * bs - 1)
        ≤ Real.exp m.clockTolerance * (((bs + 1 : ℕ) : ℝ) / m.rate) := by
  intro bs s
  have hbs : (0 : ℝ) < (bs : ℝ) := by exact_mod_cast m.devBlockSize_pos none
  have hr : 0 < m.rate := m.rate_pos
  set t0 := d.timeOf f m.sender f.captureStart
  set φ := (d.deviceReading f none t - d.deviceReading f none t0) * m.rate / (bs : ℝ)
  have hbc : blockCountAtM f d t = Nat.floor φ := by
    unfold blockCountAtM
    rw [Draw.deviceReadingAtM_eq hd, Draw.timeOfM_eq hd, Draw.deviceReadingAtM_eq hd]
  have hφ_ge1 : (1 : ℝ) ≤ φ := by
    have h1 : (1 : ℕ) ≤ Nat.floor φ := hbc ▸ hpos
    have hnn : 0 ≤ φ := by
      by_contra hlt; push Not at hlt
      have : Nat.floor φ = 0 := Nat.floor_of_nonpos hlt.le
      omega
    have h1r : (1 : ℝ) ≤ (Nat.floor φ : ℝ) := by exact_mod_cast h1
    exact h1r.trans (Nat.floor_le hnn)
  have hs1 : s + 1 = Nat.floor φ := by dsimp only [s]; omega
  have hfl_le : ((s + 1 : ℕ) : ℝ) ≤ φ := hs1 ▸ Nat.floor_le (by linarith)
  have hfl_lt : φ < ((s + 1 : ℕ) : ℝ) + 1 := hs1 ▸ Nat.lt_floor_add_one φ
  have hsub_dr : d.deviceReading f none t
      - d.deviceReading f none (d.captureAt f ((s + 1) * bs - 1))
      = (φ * (bs : ℝ) - (((s + 1) * bs - 1 : ℕ) : ℝ)) / m.rate := by
    rw [deviceReading_captureAt hd]
    have hφ_def : φ * (bs : ℝ) = (d.deviceReading f none t - d.deviceReading f none t0) * m.rate :=
      div_mul_cancel₀ _ hbs.ne'
    rw [hφ_def, sub_div, mul_div_cancel_right₀ _ hr.ne']
    ring
  have h1le : 1 ≤ (s + 1) * bs := by
    have : 1 ≤ bs := m.devBlockSize_pos none; nlinarith
  have hcast : (((s + 1) * bs - 1 : ℕ) : ℝ) = ((s + 1 : ℕ) : ℝ) * (bs : ℝ) - 1 := by
    rw [Nat.cast_sub h1le, Nat.cast_mul, Nat.cast_one]
  have hnum_pos : 0 < φ * (bs : ℝ) - (((s + 1) * bs - 1 : ℕ) : ℝ) := by
    rw [hcast]; nlinarith
  have hnum_le : φ * (bs : ℝ) - (((s + 1) * bs - 1 : ℕ) : ℝ) ≤ ((bs + 1 : ℕ) : ℝ) := by
    rw [hcast, Nat.cast_add (m := bs), Nat.cast_one]
    nlinarith
  have hle_t : d.captureAt f ((s + 1) * bs - 1) ≤ t := by
    have hsm : StrictMono (d.deviceReading f none) :=
      clockAdvance_strictMono (hd.device_continuous none)
    refine hsm.le_iff_le.1 ?_
    have : 0 < d.deviceReading f none t
        - d.deviceReading f none (d.captureAt f ((s + 1) * bs - 1)) := by
      rw [hsub_dr]; exact div_pos hnum_pos hr
    linarith
  obtain ⟨hlo, _⟩ := deviceReading_diff_bounds hd none hle_t
  rw [hsub_dr] at hlo
  have hle_div : (φ * (bs : ℝ) - (((s + 1) * bs - 1 : ℕ) : ℝ)) / m.rate
      ≤ ((bs + 1 : ℕ) : ℝ) / m.rate :=
    div_le_div_of_nonneg_right hnum_le hr.le
  have hexp : Real.exp m.clockTolerance * Real.exp (-m.clockTolerance) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hsc := mul_le_mul_of_nonneg_left (hlo.trans hle_div) (Real.exp_pos m.clockTolerance).le
  rw [← mul_assoc, hexp, one_mul] at hsc
  exact ⟨hle_t, hsc⟩

/-- Tuning and grid bundle for the unconditional Wi-Fi / hybrid / asymmetric ARQ busy-period
drain bound on link `(m.sender, j)`. -/
structure WifiArqPlan (m : Told H R) (f : Member m) (p : ProtocolParams ℝ) (j : H) (L : ℝ) where
  /-- Reverse feedback delay budget `D_rev`. -/
  D_rev : ℝ
  /-- Forward retransmission delay budget `D_fwd`. -/
  D_fwd : ℝ
  /-- Sender capture-to-handover device-jitter budget `τ_can`. -/
  τ_can : ℝ
  /-- Trigger lead time `D_trig` before each receiver tick `u_z`. -/
  D_trig : ℝ
  /-- Receiver host-pause global cap `D_hpj_b` on `[tCap b, tCap b + L]`. -/
  D_hpj_b : ℝ
  /-- Forward redrawn-jitter global cap `D_red_b` on `[tCap b, tCap b + L]`. -/
  D_red_b : ℝ
  /-- Forward `txJitter` cap `D_tx_f` used for `channelTime` shift. -/
  D_tx_f : ℝ
  /-- Number of receiver ticks `K_L` in `[u_{z_0}, tCap b + L - ...]` after block `b`. -/
  K_L : ℕ
  /-- Active-cell step `Δ > 0`. -/
  Δ : ℝ
  /-- Integer cell spacing per receiver tick (`m_tick * Δ ≤ tick_lo`). -/
  m_tick : ℕ
  /-- Integer cell spacing per capture block (`m_blk * Δ ≤ blk_lo`). -/
  m_blk : ℕ
  hD_rev : 0 ≤ D_rev
  hD_fwd : 0 ≤ D_fwd
  hτ_can : 0 ≤ τ_can
  hD_trig : 0 ≤ D_trig
  hD_hpj_b : 0 ≤ D_hpj_b
  hD_red_b : 0 ≤ D_red_b
  hD_tx_f : 0 ≤ D_tx_f
  hKL_pos : 2 ≤ K_L
  hΔ_pos : 0 < Δ
  hm_tick : 1 ≤ m_tick
  hm_blk : 1 ≤ m_blk
  hm_tick_le : (m_tick : ℝ) * Δ ≤ Real.exp (-m.clockTolerance) * p.tick
  hm_blk_le : (m_blk : ℝ) * Δ
    ≤ Real.exp (-m.clockTolerance) * ((m.devBlockSize none : ℝ) / m.rate)
  /-- Cooldown covers one forward+reverse ARQ round trip (`arq_backFwd_conservation.hcd_cover`). -/
  hcd_cover : Real.exp m.clockTolerance * (D_fwd + D_rev) ≤ p.retxCooldown
  /-- Reverse feedback delay budget fits inside one receiver tick (`D_rev < tick_lo`). -/
  hrev_lt_tick : D_rev < Real.exp (-m.clockTolerance) * p.tick
  /-- ARQ pacing window `3 * tick / 4` (in real time) fits inside one receiver tick. -/
  h34_lt_tick : Real.exp m.clockTolerance * (3 * p.tick / 4)
    < Real.exp (-m.clockTolerance) * p.tick
  /-- `tick_hi < 5 * blk_lo` so every tick contains at most 5 `nextGrid` slots (`0..4`). -/
  htick_lt_5blk : Real.exp m.clockTolerance * p.tick
    < 5 * (Real.exp (-m.clockTolerance) * ((m.devBlockSize none : ℝ) / m.rate))
  /-- Trigger spacing: `2 * blk_hi < tick_lo` ensures `sTrig` is strictly increasing in `z`. -/
  h2blk_lt_tick : 2 * (Real.exp m.clockTolerance * ((m.devBlockSize none : ℝ) / m.rate))
    < Real.exp (-m.clockTolerance) * p.tick
  /-- Every tick `z ∈ [z_0, z_0 + K_L)` finishes its retransmission of `b` before `tCap b + L`. -/
  hKL_fit :
    Real.exp m.clockTolerance * (((3 : ℕ) * m.devBlockSize none : ℕ) / m.rate)
      + D_trig + ((K_L + 1 : ℕ) : ℝ) * (Real.exp m.clockTolerance * p.tick)
      + D_rev + f.roundTrip m.sender j + D_red_b + D_hpj_b ≤ L
  /-- Capture-origin reading error bound `e_orig` used for cache freshness (`hcache_lat`). -/
  e_orig : ℝ
  he_orig : 0 ≤ e_orig
  /-- Block `b` remains inside the sender's `maxLat` cache window throughout `[z_0, z_0 + K_L)`. -/
  hcache_lat :
    Real.exp m.clockTolerance * L + e_orig ≤ p.maxLat
  /-- Block `b` is not evicted from the `p.cacheCap`-entry FIFO cache before `tCap b + L`. -/
  hcache_cap :
    L + τ_can
      < Real.exp (-m.clockTolerance) * (((p.cacheCap - 1 : ℕ) * m.devBlockSize none : ℕ) / m.rate)

namespace WifiArqPlan

variable {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}

/-- Block `b` capture anchor `tCap(b, d) = d.captureAtM f (b * bs)`. -/
def tCap (_pl : WifiArqPlan m f p j L) (b : ℕ) (d : Draw H R) : Time :=
  d.captureAtM f (b * m.devBlockSize none)

/-- First post-`b` receiver grid index `z_0(b, d)`: chosen so `u_{z_0 - 1}` is strictly after
`captureAt((b + 2) * bs) + D_trig`, guaranteeing `sTrig (z_0 - 1) ≥ b + 1 > b`. -/
def z0 (pl : WifiArqPlan m f p j L) (b : ℕ) (d : Draw H R) : ℤ :=
  ⌊d.readingAtM f j
      (d.captureAtM f ((b + 2) * m.devBlockSize none) + pl.D_trig) / p.tick⌋ + 2

/-- Receiver timer grid time `u_{z_0 + k}(d)` for offset `k : ℤ`. -/
def gridTime (pl : WifiArqPlan m f p j L) (b : ℕ) (k : ℤ) (d : Draw H R) : Time :=
  d.timeOfM f j (((pl.z0 b d + k : ℤ) : ℝ) * p.tick)

/-- Clock-determined trigger block `sTrig b k d` associated with receiver tick `z_0 + k`. -/
def sTrig (pl : WifiArqPlan m f p j L) (b : ℕ) (k : ℤ) (d : Draw H R) : ℕ :=
  blockCountAtM f d (pl.gridTime b k d - pl.D_trig) - 1

/-- First receiver grid index `z` with `captureAt((s + 2) * bs - 1) + split * rtt ≤ u_z`. -/
def nextGrid [DecidableEq H] (_pl : WifiArqPlan m f p j L) (s : ℕ) (d : Draw H R) : ℤ :=
  ⌈d.readingAtM f j
      (d.captureAtM f ((s + 2) * m.devBlockSize none - 1)
        + splitPart d m.sender j * f.roundTrip m.sender j) / p.tick⌉

/-- Lower block duration `blkLo = exp(-tol) * bs / rate`. -/
def blkLo (_pl : WifiArqPlan m f p j L) : ℝ :=
  Real.exp (-m.clockTolerance) * ((m.devBlockSize none : ℝ) / m.rate)

/-- Lower receiver tick duration `tickLo = exp(-tol) * p.tick`. -/
def tickLo (_pl : WifiArqPlan m f p j L) : ℝ :=
  Real.exp (-m.clockTolerance) * p.tick

/-- Upper receiver tick duration `tickHi = exp(tol) * p.tick`. -/
def tickHi (_pl : WifiArqPlan m f p j L) : ℝ :=
  Real.exp m.clockTolerance * p.tick

/-- Busy-period queue threshold `Q_th` matching `arq_backFwd_conservation`. -/
def Q_th (_pl : WifiArqPlan m f p j L) : ℕ :=
  (Nat.floor (p.retxCooldown / (3 * p.tick / 4)) + 1) * p.arqBatchCap + p.arqBatchCap

/-- Cooldown multiplier `c_cd + 2 = ⌊retxCooldown / (3*tick/4)⌋₊ + 2` from
`arq_backFwd_conservation`. -/
def cdMult (_pl : WifiArqPlan m f p j L) : ℕ :=
  Nat.floor (p.retxCooldown / (3 * p.tick / 4)) + 2

/-- Slot index `q ∈ {0, 1, 2, 3, 4}` of block `s` within its `nextGrid s` receiver tick. -/
def slotOf [DecidableEq H] (pl : WifiArqPlan m f p j L) (s : ℕ) (d : Draw H R) : ℕ :=
  Nat.floor ((d.timeOfM f j ((pl.nextGrid s d : ℝ) * p.tick)
    - (d.captureAtM f ((s + 2) * m.devBlockSize none - 1)
      + splitPart d m.sender j * f.roundTrip m.sender j)) / pl.blkLo)

theorem tCap_keepDraw_clockSplit [DecidableEq H] (pl : WifiArqPlan m f p j L) (b : ℕ)
    (d : Draw H R) :
    pl.tCap b (keepDraw (clockSplitParts H R) d) = pl.tCap b d :=
  keepDraw_clockSplit_captureAtM f d _

theorem z0_keepDraw_clockSplit [DecidableEq H] (pl : WifiArqPlan m f p j L) (b : ℕ)
    (d : Draw H R) :
    pl.z0 b (keepDraw (clockSplitParts H R) d) = pl.z0 b d := by
  unfold z0
  rw [keepDraw_clockSplit_captureAtM, keepDraw_clockSplit_readingAtM]

theorem gridTime_keepDraw_clockSplit [DecidableEq H] (pl : WifiArqPlan m f p j L) (b : ℕ)
    (k : ℤ) (d : Draw H R) :
    pl.gridTime b k (keepDraw (clockSplitParts H R) d) = pl.gridTime b k d := by
  unfold gridTime
  rw [pl.z0_keepDraw_clockSplit, keepDraw_clockSplit_timeOfM]

theorem sTrig_keepDraw_clockSplit [DecidableEq H] (pl : WifiArqPlan m f p j L) (b : ℕ)
    (k : ℤ) (d : Draw H R) :
    pl.sTrig b k (keepDraw (clockSplitParts H R) d) = pl.sTrig b k d := by
  unfold sTrig
  rw [pl.gridTime_keepDraw_clockSplit, blockCountAtM_keepDraw_clockSplit]

theorem nextGrid_keepDraw_clockSplit [DecidableEq H] (pl : WifiArqPlan m f p j L) (s : ℕ)
    (d : Draw H R) :
    pl.nextGrid s (keepDraw (clockSplitParts H R) d) = pl.nextGrid s d := by
  unfold nextGrid
  rw [keepDraw_clockSplit_captureAtM, splitPart_keepDraw_clockSplit, keepDraw_clockSplit_readingAtM]

theorem slotOf_keepDraw_clockSplit [DecidableEq H] (pl : WifiArqPlan m f p j L) (s : ℕ)
    (d : Draw H R) :
    pl.slotOf s (keepDraw (clockSplitParts H R) d) = pl.slotOf s d := by
  unfold slotOf
  rw [pl.nextGrid_keepDraw_clockSplit, keepDraw_clockSplit_timeOfM,
    keepDraw_clockSplit_captureAtM, splitPart_keepDraw_clockSplit]

theorem z0_maskDraw [DecidableEq H] (pl : WifiArqPlan m f p j L) (b : ℕ)
    (c : H × H → ℕ) (d : Draw H R) :
    pl.z0 b (maskDraw c d) = pl.z0 b d := by
  rw [← pl.z0_keepDraw_clockSplit b (maskDraw c d), keepDraw_clockSplit_maskDraw,
    pl.z0_keepDraw_clockSplit]

theorem measurable_z0 (pl : WifiArqPlan m f p j L) (b : ℕ) :
    Measurable (pl.z0 b) := by
  unfold z0
  exact (Int.measurable_floor.comp
    ((measurable_readingAtM f j
      ((measurable_captureAtM f _).add_const _)).div_const p.tick)).add_const 2

theorem measurable_gridTime (pl : WifiArqPlan m f p j L) (b : ℕ) (k : ℤ) :
    Measurable (pl.gridTime b k) := by
  unfold gridTime
  exact measurable_timeOfM f j
    (((measurable_of_countable fun z : ℤ => (z : ℝ)).comp
      ((pl.measurable_z0 b).add_const k)).mul_const p.tick)

theorem measurable_sTrig (pl : WifiArqPlan m f p j L) (b : ℕ) (k : ℤ) :
    Measurable (pl.sTrig b k) := by
  unfold sTrig
  exact (measurable_blockCountAtM f ((pl.measurable_gridTime b k).sub_const _)).sub_const 1

/-- Clock bounds on any host `h` for `t₁ ≤ t₂` on a regular draw. -/
theorem hostClock_diff_bounds {d : Draw H R} (hd : d.Regular f) (h : H)
    {t₁ t₂ : Time} (hle : t₁ ≤ t₂) :
    Real.exp (-m.clockTolerance) * (t₂ - t₁)
        ≤ d.reading f h t₂ - d.reading f h t₁
      ∧ d.reading f h t₂ - d.reading f h t₁
        ≤ Real.exp m.clockTolerance * (t₂ - t₁) := by
  rw [Draw.reading_eq, Draw.reading_eq]
  simpa [add_sub_add_left_eq_sub] using
    clockAdvance_sub_bounds (hd.clock_continuous h) (hd.abs_logRateAt_le h) hle

/-- Grid step spacing: for `k₁ ≤ k₂`,
`(k₂ - k₁) * tickLo ≤ gridTime b k₂ d - gridTime b k₁ d ≤ (k₂ - k₁) * tickHi`. -/
theorem gridTime_diff_bounds (pl : WifiArqPlan m f p j L) (htick : 0 < p.tick)
    {d : Draw H R} (hd : d.Regular f) (b : ℕ) {k₁ k₂ : ℤ} (hle : k₁ ≤ k₂) :
    ((k₂ - k₁ : ℤ) : ℝ) * pl.tickLo ≤ pl.gridTime b k₂ d - pl.gridTime b k₁ d
      ∧ pl.gridTime b k₂ d - pl.gridTime b k₁ d ≤ ((k₂ - k₁ : ℤ) : ℝ) * pl.tickHi := by
  unfold gridTime tickLo tickHi
  rw [Draw.timeOfM_eq hd, Draw.timeOfM_eq hd]
  have hsm : StrictMono (d.reading f j) := by
    intro a c hac
    have := (hostClock_diff_bounds (f := f) hd j hac.le).1
    have hpos : 0 < Real.exp (-m.clockTolerance) * (c - a) :=
      mul_pos (Real.exp_pos _) (sub_pos.2 hac)
    linarith
  have hc_le : ((pl.z0 b d + k₁ : ℤ) : ℝ) * p.tick ≤ ((pl.z0 b d + k₂ : ℤ) : ℝ) * p.tick := by
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (by omega : pl.z0 b d + k₁ ≤ pl.z0 b d + k₂))
      htick.le
  have ht_le : d.timeOf f j (((pl.z0 b d + k₁ : ℤ) : ℝ) * p.tick)
      ≤ d.timeOf f j (((pl.z0 b d + k₂ : ℤ) : ℝ) * p.tick) := by
    refine hsm.le_iff_le.1 ?_
    rwa [hd.reading_timeOf, hd.reading_timeOf]
  obtain ⟨hlo, hhi⟩ := hostClock_diff_bounds (f := f) hd j ht_le
  rw [hd.reading_timeOf, hd.reading_timeOf] at hlo hhi
  have hdiff : ((pl.z0 b d + k₂ : ℤ) : ℝ) * p.tick - ((pl.z0 b d + k₁ : ℤ) : ℝ) * p.tick
      = ((k₂ - k₁ : ℤ) : ℝ) * p.tick := by push_cast; ring
  rw [hdiff] at hlo hhi
  have hexp1 : Real.exp (-m.clockTolerance) * Real.exp m.clockTolerance = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexp2 : Real.exp m.clockTolerance * Real.exp (-m.clockTolerance) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  constructor
  · have := mul_le_mul_of_nonneg_left hhi (Real.exp_pos (-m.clockTolerance)).le
    have h1 : Real.exp (-m.clockTolerance) * (Real.exp m.clockTolerance
        * (d.timeOf f j (((pl.z0 b d + k₂ : ℤ) : ℝ) * p.tick)
          - d.timeOf f j (((pl.z0 b d + k₁ : ℤ) : ℝ) * p.tick)))
        = d.timeOf f j (((pl.z0 b d + k₂ : ℤ) : ℝ) * p.tick)
          - d.timeOf f j (((pl.z0 b d + k₁ : ℤ) : ℝ) * p.tick) := by
      rw [← mul_assoc, hexp1, one_mul]
    rw [h1] at this; linarith
  · have := mul_le_mul_of_nonneg_left hlo (Real.exp_pos m.clockTolerance).le
    have h2 : Real.exp m.clockTolerance * (Real.exp (-m.clockTolerance)
        * (d.timeOf f j (((pl.z0 b d + k₂ : ℤ) : ℝ) * p.tick)
          - d.timeOf f j (((pl.z0 b d + k₁ : ℤ) : ℝ) * p.tick)))
        = d.timeOf f j (((pl.z0 b d + k₂ : ℤ) : ℝ) * p.tick)
          - d.timeOf f j (((pl.z0 b d + k₁ : ℤ) : ℝ) * p.tick) := by
      rw [← mul_assoc, hexp2, one_mul]
    rw [h2] at this; linarith

/-- Exact bracket for `nextGrid s d`: `u_{z - 1} < capAt(s+1) + split*rtt ≤ u_z`. -/
theorem nextGrid_bracket [DecidableEq H] (pl : WifiArqPlan m f p j L) (htick : 0 < p.tick)
    (hj : j ≠ m.sender) {d : Draw H R} (hd : d.Regular f) (hsh : d.Shaped f) (s : ℕ) :
    let z := pl.nextGrid s d
    let t1 := d.captureAt f ((s + 2) * m.devBlockSize none - 1)
      + d.split m.sender j * f.roundTrip m.sender j
    d.timeOf f j (((z - 1 : ℤ) : ℝ) * p.tick) < t1
      ∧ t1 ≤ d.timeOf f j ((z : ℝ) * p.tick) := by
  intro z t1
  have hsm : StrictMono (d.reading f j) := fun a c hac => by
    have := (hostClock_diff_bounds (f := f) hd j hac.le).1
    linarith [mul_pos (Real.exp_pos (-m.clockTolerance)) (sub_pos.2 hac)]
  have hz : z = ⌈d.reading f j t1 / p.tick⌉ := by
    dsimp only [z, nextGrid, t1]
    rw [Draw.captureAtM_eq hd, splitPart_eq_split hsh hj.symm, Draw.readingAtM_eq hd]
  have hlt : ((z : ℝ) - 1) < d.reading f j t1 / p.tick := by
    rw [hz]
    have h := Int.ceil_lt_add_one (d.reading f j t1 / p.tick)
    linarith
  have hle : d.reading f j t1 / p.tick ≤ (z : ℝ) := by
    rw [hz]; exact Int.le_ceil _
  constructor
  · refine hsm.lt_iff_lt.1 ?_
    rw [hd.reading_timeOf]
    have h1 := (lt_div_iff₀ htick).1 hlt
    push_cast; linarith
  · refine hsm.le_iff_le.1 ?_
    rw [hd.reading_timeOf]
    exact (div_le_iff₀ htick).1 hle

/-- Injective 5-slot partition: within any fixed `nextGrid = z`, distinct blocks `s₁ < s₂` have
strictly ordered `slotOf s₂ < slotOf s₁ < 5`, and every block in slot `q` has slack
`(q + 1) * blkLo ≤ u_z - (capAt(s) + split * rtt)`. -/
theorem slotOf_props [DecidableEq H] (pl : WifiArqPlan m f p j L) (htick : 0 < p.tick)
    (hj : j ≠ m.sender) {d : Draw H R} (hd : d.Regular f) (hsh : d.Shaped f) :
    (∀ s, pl.slotOf s d < 5)
    ∧ (∀ s₁ s₂, s₁ < s₂ → pl.nextGrid s₁ d = pl.nextGrid s₂ d →
        pl.slotOf s₂ d < pl.slotOf s₁ d)
    ∧ (∀ s, ((pl.slotOf s d + 1 : ℕ) : ℝ) * pl.blkLo
        ≤ d.timeOf f j ((pl.nextGrid s d : ℝ) * p.tick)
          - (d.captureAt f ((s + 1) * m.devBlockSize none - 1)
            + d.split m.sender j * f.roundTrip m.sender j)) := by
  have hblk_pos : 0 < pl.blkLo :=
    mul_pos (Real.exp_pos _) (div_pos (by exact_mod_cast m.devBlockSize_pos none) m.rate_pos)
  have hslot_eq : ∀ s, pl.slotOf s d
      = Nat.floor ((d.timeOf f j ((pl.nextGrid s d : ℝ) * p.tick)
          - (d.captureAt f ((s + 2) * m.devBlockSize none - 1)
            + d.split m.sender j * f.roundTrip m.sender j)) / pl.blkLo) := fun s => by
    unfold slotOf
    rw [Draw.timeOfM_eq hd, Draw.captureAtM_eq hd, splitPart_eq_split hsh hj.symm]
  refine ⟨fun s => ?_, fun s₁ s₂ hlt heq => ?_, fun s => ?_⟩
  · rw [hslot_eq s]
    obtain ⟨h1, h2⟩ := pl.nextGrid_bracket htick hj hd hsh s
    have hdiff_t : d.timeOf f j ((pl.nextGrid s d : ℝ) * p.tick)
        - d.timeOf f j (((pl.nextGrid s d - 1 : ℤ) : ℝ) * p.tick) ≤ pl.tickHi := by
      have hsm : StrictMono (d.reading f j) := fun a c hac => by
        have := (hostClock_diff_bounds (f := f) hd j hac.le).1
        linarith [mul_pos (Real.exp_pos (-m.clockTolerance)) (sub_pos.2 hac)]
      have hle_t : d.timeOf f j (((pl.nextGrid s d - 1 : ℤ) : ℝ) * p.tick)
          ≤ d.timeOf f j ((pl.nextGrid s d : ℝ) * p.tick) := by
        refine hsm.le_iff_le.1 ?_
        rw [hd.reading_timeOf, hd.reading_timeOf]
        push_cast; linarith
      obtain ⟨hlo, _⟩ := hostClock_diff_bounds (f := f) hd j hle_t
      rw [hd.reading_timeOf, hd.reading_timeOf] at hlo
      have hexp : Real.exp m.clockTolerance * Real.exp (-m.clockTolerance) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hsub : (pl.nextGrid s d : ℝ) * p.tick
          - ((pl.nextGrid s d - 1 : ℤ) : ℝ) * p.tick = p.tick := by push_cast; ring
      rw [hsub] at hlo
      have hsc := mul_le_mul_of_nonneg_left hlo (Real.exp_pos m.clockTolerance).le
      rw [← mul_assoc, hexp, one_mul] at hsc; exact hsc
    have hq_lt : (d.timeOf f j ((pl.nextGrid s d : ℝ) * p.tick)
        - (d.captureAt f ((s + 2) * m.devBlockSize none - 1)
          + d.split m.sender j * f.roundTrip m.sender j)) / pl.blkLo < 5 := by
      rw [div_lt_iff₀ hblk_pos]
      have h5 := pl.htick_lt_5blk
      unfold blkLo tickHi at *
      linarith
    exact (Nat.floor_lt (div_nonneg (sub_nonneg.2 h2) hblk_pos.le)).2 (by exact_mod_cast hq_lt)
  · rw [hslot_eq s₁, hslot_eq s₂, heq]
    have hcap := (captureAt_blockEnd_diff_bounds hd (s₁ := s₁ + 1) (s₂ := s₂ + 1) (by omega)).1
    have h1le : (1 : ℝ) ≤ ((s₂ + 1 - (s₁ + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ s₂ + 1 - (s₁ + 1))
    have hgap : pl.blkLo ≤ d.captureAt f ((s₂ + 2) * m.devBlockSize none - 1)
        - d.captureAt f ((s₁ + 2) * m.devBlockSize none - 1) := by
      unfold blkLo
      have hpos_br : 0 ≤ (m.devBlockSize none : ℝ) / m.rate :=
        div_nonneg (Nat.cast_nonneg _) m.rate_pos.le
      have h1 : Real.exp (-m.clockTolerance) * ((m.devBlockSize none : ℝ) / m.rate)
          ≤ Real.exp (-m.clockTolerance) * (((s₂ + 1 - (s₁ + 1) : ℕ) : ℝ)
            * (m.devBlockSize none : ℝ) / m.rate) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hpos_br h1le) (Real.exp_pos _).le
      exact h1.trans hcap
    obtain ⟨_, h2⟩ := pl.nextGrid_bracket htick hj hd hsh s₂
    set x₂ := (d.timeOf f j ((pl.nextGrid s₂ d : ℝ) * p.tick)
      - (d.captureAt f ((s₂ + 2) * m.devBlockSize none - 1)
        + d.split m.sender j * f.roundTrip m.sender j)) / pl.blkLo
    set x₁ := (d.timeOf f j ((pl.nextGrid s₂ d : ℝ) * p.tick)
      - (d.captureAt f ((s₁ + 2) * m.devBlockSize none - 1)
        + d.split m.sender j * f.roundTrip m.sender j)) / pl.blkLo
    have hx₂_nn : 0 ≤ x₂ := div_nonneg (sub_nonneg.2 h2) hblk_pos.le
    have hdiff_x : x₂ + 1 ≤ x₁ := by
      have hdiff_num : (d.timeOf f j ((pl.nextGrid s₂ d : ℝ) * p.tick)
          - (d.captureAt f ((s₂ + 2) * m.devBlockSize none - 1)
            + d.split m.sender j * f.roundTrip m.sender j)) + pl.blkLo
          ≤ d.timeOf f j ((pl.nextGrid s₂ d : ℝ) * p.tick)
          - (d.captureAt f ((s₁ + 2) * m.devBlockSize none - 1)
            + d.split m.sender j * f.roundTrip m.sender j) := by linarith
      have := div_le_div_of_nonneg_right hdiff_num hblk_pos.le
      rw [add_div, div_self hblk_pos.ne'] at this; exact this
    have hlt_fl : Nat.floor x₂ + 1 ≤ Nat.floor x₁ := by
      rw [← Nat.floor_add_one hx₂_nn]
      exact Nat.floor_mono hdiff_x
    omega
  · rw [hslot_eq s]
    obtain ⟨_, h2⟩ := pl.nextGrid_bracket htick hj hd hsh s
    have hfl := (le_div_iff₀ hblk_pos).1 (Nat.floor_le (div_nonneg (sub_nonneg.2 h2) hblk_pos.le))
    have hcap := (captureAt_blockEnd_diff_bounds hd (s₁ := s) (s₂ := s + 1) (Nat.le_succ s)).1
    have h1 : pl.blkLo ≤ d.captureAt f ((s + 2) * m.devBlockSize none - 1)
        - d.captureAt f ((s + 1) * m.devBlockSize none - 1) := by
      simpa [blkLo] using hcap
    push_cast; linarith

end WifiArqPlan

end ClockSplitAndPlan

/-! ## Section 2 — Active-Cell, Past-Backlog, and Receiver `AliveAt` Lemmas -/

section ActiveAndPastLemmas

open Classical in
/-- **Exact boundary-pad jump (`remAct_sub_le_of_le`):** increasing the pad parameter from `p₁`
to `p₂ ≥ p₁` increases `remAct X Δ p u` by at most `p₂ - p₁`. -/
theorem remAct_sub_le_of_le (X : Time → ℝ) (Δ : ℝ) {p₁ p₂ : ℕ} (hle : p₁ ≤ p₂) (u : Time) :
    remAct X Δ p₂ u ≤ remAct X Δ p₁ u + (p₂ - p₁) := by
  unfold remAct
  refine Finset.sup_le fun r hr => ?_
  rw [Finset.mem_filter, Finset.mem_range] at hr
  by_cases hr1 : r < p₁
  · have hmem1 : r ∈ (Finset.range p₁).filter fun r : ℕ =>
        0 < backlogM X (u - (r : ℝ) * Δ)
          ∨ (0 < r ∧ 0 < X (u - (r : ℝ) * Δ + Δ) - X (u - (r : ℝ) * Δ)) :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 hr1, hr.2⟩
    have hle1 : p₁ - r ≤ ((Finset.range p₁).filter fun r : ℕ =>
        0 < backlogM X (u - (r : ℝ) * Δ)
          ∨ (0 < r ∧ 0 < X (u - (r : ℝ) * Δ + Δ) - X (u - (r : ℝ) * Δ))).sup (fun r => p₁ - r) :=
      Finset.le_sup (f := fun r => p₁ - r) hmem1
    omega
  · omega

/-- **1-line Free-`α` active-cell lemma (`free_alpha_activeCell_le`):** for any `A ≤ Δ` and
`α ≤ c_0 + w_U`, `(c_0 + w_U) * A - c_0 * Δ ≤ α * A - (α - w_U) * Δ`. -/
theorem free_alpha_activeCell_le {A Δ c_0 w_U α : ℝ} (hA : A ≤ Δ) (hα : α ≤ c_0 + w_U) :
    (c_0 + w_U) * A - c_0 * Δ ≤ α * A - (α - w_U) * Δ := by
  nlinarith

/-- **1-line 2-of-4 indicator inequality (`two_of_four_le_sum`):** for `a, b, c, d ∈ {0, 1}`,
`1_{a+b+c+d ≥ 1} + 1_{a+b+c+d ≥ 2} ≤ a + b + c + d`. -/
theorem two_of_four_le_sum {a b c d : ℕ} :
    (if 1 ≤ a + b + c + d then 1 else 0) + (if 2 ≤ a + b + c + d then 1 else 0)
      ≤ a + b + c + d := by
  split_ifs <;> omega

/-- **Monotonicity lower bound on `backlogM` (`backlogM_sub_le`):** for monotone right-continuous
tame `X` and `u ≤ v`, `backlogM X u - (v - u) ≤ backlogM X v`. -/
theorem backlogM_sub_le {X : Time → ℝ} (hmono : Monotone X)
    (hright : ∀ t, ContinuousWithinAt X (Set.Ici t) t) (htame : Tame X)
    {u v : Time} (hle : u ≤ v) :
    backlogM X u - (v - u) ≤ backlogM X v := by
  rw [← backlog_eq_backlogM hmono hright u, ← backlog_eq_backlogM hmono hright v]
  have hu := GenerativeWorld.isBacklog_backlog htame hmono u
  have hv := GenerativeWorld.isBacklog_backlog htame hmono v
  -- `backlog X u` is the LUB of `{X u - X s - (u - s) | s ≤ u}`,
  -- each bounded by `backlog X v + (v - u)`.
  have hle_lub : GenerativeWorld.backlog X u ≤ GenerativeWorld.backlog X v + (v - u) := by
    refine hu.2 fun y hy => ?_
    rcases hy with ⟨s, hsu, rfl⟩
    have hsv : s ≤ v := hsu.trans hle
    have h1 : X v - X s - (v - s) ≤ GenerativeWorld.backlog X v :=
      hv.1 ⟨s, hsv, rfl⟩
    have h2 : X u ≤ X v := hmono hle
    linarith
  linarith

/-- **3-line past-backlog tilt identity (`sum_past_backlog_tilt_le`):**
for any finset `I`, nonnegative values `V i ≥ 0`, tilts `0 ≤ a i ≤ θ`, gap `t_d ≥ 0`, and
threshold `0 ≤ x ≤ t_d`, if `x ≤ ∑ i ∈ I, V i`, then
`∑ i ∈ I, a i * max 0 (V i - t_d) ≤ (∑ i ∈ I, θ * V i) - θ * x`. -/
theorem sum_past_backlog_tilt_le {ι : Type*} (I : Finset ι) {V a : ι → ℝ} {θ t_d x : ℝ}
    (hV : ∀ i ∈ I, 0 ≤ V i) (ha : ∀ i ∈ I, a i ≤ θ) (hθ : 0 ≤ θ) (htd : 0 ≤ t_d)
    (hx_le : x ≤ t_d) (hx_sum : x ≤ ∑ i ∈ I, V i) :
    ∑ i ∈ I, a i * max 0 (V i - t_d) ≤ (∑ i ∈ I, θ * V i) - θ * x := by
  have hterm : ∀ i ∈ I, a i * max 0 (V i - t_d) + θ * min (V i) t_d ≤ θ * V i := fun i hi => by
    rcases le_total (V i) t_d with hle | hge
    · rw [max_eq_left (sub_nonpos.2 hle), mul_zero, zero_add, min_eq_left hle]
    · rw [max_eq_right (sub_nonneg.2 hge), min_eq_right hge]
      nlinarith [ha i hi, sub_nonneg.2 hge]
  have hmin : min (∑ i ∈ I, V i) t_d ≤ ∑ i ∈ I, min (V i) t_d := by
    by_cases hex : ∃ i ∈ I, t_d ≤ V i
    · obtain ⟨i₀, hi₀, hge⟩ := hex
      have h1 : t_d ≤ min (V i₀) t_d := le_min hge le_rfl
      have h2 : min (V i₀) t_d ≤ ∑ i ∈ I, min (V i) t_d :=
        Finset.single_le_sum (fun i hi => le_min (hV i hi) htd) hi₀
      exact (min_le_right _ _).trans (h1.trans h2)
    · push Not at hex
      have heq : ∑ i ∈ I, min (V i) t_d = ∑ i ∈ I, V i :=
        Finset.sum_congr rfl fun i hi => min_eq_left (hex i hi).le
      rw [heq]; exact min_le_left _ _
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hx_min : x ≤ min (∑ i ∈ I, V i) t_d := le_min hx_sum hx_le
  nlinarith [mul_le_mul_of_nonneg_left (hx_min.trans hmin) hθ]

end ActiveAndPastLemmas

/-! ## Section 3 — Receiver `missing`/`heldAt` Invariants & `AliveAt` Busy-Period Start -/

section BusyPeriodStart

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- Predicate that host `h` holds every frame of block `s` by true time `t`. -/
def blockHeldAt {Msg : Type} (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+)
    (bs : ℕ) (h : H) (t : Time) (s : ℕ) : Prop :=
  (Finset.Ico (s * bs) ((s + 1) * bs) : Set ℕ) ⊆ heldAt σ w la h t

theorem blockHeldAt_mono {Msg : Type} {σ : CodedSolution H R Msg} {w : World H R} {la : ℕ+}
    {bs : ℕ} {h : H} {t₁ t₂ : Time} (hle : t₁ ≤ t₂) {s : ℕ}
    (hh : blockHeldAt σ w la bs h t₁ s) :
    blockHeldAt σ w la bs h t₂ s := fun x hx => by
  obtain ⟨n, hn, hmem⟩ := hh hx
  exact ⟨n, hn.trans hle, hmem⟩

/-- Helper: every entry emitted by `receiveFeedback` is a fresh systematic `.audio` retransmission
of some block `e ∈ st.cache` with symbol `(e.1 / p.fecK, e.1 % p.fecK)`. -/
private theorem receiveFeedback_audio_mem (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (origin : H) (st : HostState H R ℝ) (now : ℝ) (ep : ℕ) (miss : List ℕ)
    (stats : List (Fin R × SpeakerStats)) {a : H × Msg H R ℝ × ℕ × ℕ}
    (ha : a ∈ (receiveFeedback cfg p origin st now ep miss stats).2) :
    ∃ e ∈ st.cache, ∃ info,
      a = (origin, Msg.audio e.1 e.2.1 e.2.2.1 e.2.2.2 false info,
        e.1 / (p.fecK : ℕ), e.1 % (p.fecK : ℕ)) := by
  unfold receiveFeedback at ha; dsimp only at ha
  split_ifs at ha with hpc
  · set info := syncFor cfg p { st with
      epochStats := stats.foldl (fun acc x =>
        if (acc x.1).total ≤ x.2.total then Function.update acc x.1 x.2 else acc)
        st.epochStats } origin
    set k : ℕ := (p.fecK : ℕ)
    set step : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ) → ℕ →
        List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ) := fun acc s =>
      if acc.1.length < p.arqBatchCap ∧ !onRetxCooldown p.retxCooldown acc.2 now s then
        match st.cache.find? fun e => decide (e.1 = s ∧ now - e.2.2.1 ≤ p.maxLat) with
        | some e =>
            (acc.1 ++ [(origin, Msg.audio e.1 e.2.1 e.2.2.1 e.2.2.2 false info, e.1 / k, e.1 % k)],
             recordRetx p.cacheCap acc.2 s now)
        | none => acc
      else acc
    have hfold : ∀ (q : List ℕ) (acc : List (H × Msg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)),
        a ∈ (q.foldl step acc).1 →
        a ∈ acc.1 ∨ ∃ e ∈ st.cache,
          a = (origin, Msg.audio e.1 e.2.1 e.2.2.1 e.2.2.2 false info, e.1 / k, e.1 % k) := by
      intro q; induction q with
      | nil => intro acc h; exact Or.inl h
      | cons s qs ih =>
        intro acc h; rw [List.foldl_cons] at h
        rcases ih _ h with h1 | h2
        · dsimp only [step] at h1; split_ifs at h1
          · cases hfind : st.cache.find? fun e => decide (e.1 = s ∧ now - e.2.2.1 ≤ p.maxLat) with
            | none => rw [hfind] at h1; exact Or.inl h1
            | some e =>
              rw [hfind] at h1
              rcases List.mem_append.1 h1 with h1 | h1
              · exact Or.inl h1
              · exact Or.inr ⟨e, List.mem_of_find?_eq_some hfind, List.mem_singleton.1 h1⟩
          · exact Or.inl h1
        · exact Or.inr h2
    have ha' : a ∈ ((sortNat miss.dedup).foldl step ([], st.lastRetx origin)).1 := by
      convert ha using 3
      funext acc s
      by_cases hc : acc.1.length < p.arqBatchCap
          ∧ (!onRetxCooldown p.retxCooldown acc.2 now s) = true
      · dsimp only [step]; simp only [hc, and_self, ↓reduceIte]
        split <;> split
        · rename_i _ e1 h1 _ e2 h2
          have heq : some e1 = some e2 := h1.symm.trans ((by congr 1 : _ = _).trans h2)
          injection heq with he; subst he; rfl
        · rename_i _ e1 h1 _ h2
          have heq : some e1 = none := h1.symm.trans ((by congr 1 : _ = _).trans h2); cases heq
        · rename_i _ h1 _ e2 h2
          have heq : none = some e2 := h1.symm.trans ((by congr 1 : _ = _).trans h2); cases heq
        · rfl
      · dsimp only [step]; simp only [hc, ↓reduceIte]
    rcases hfold (sortNat miss.dedup) ([], st.lastRetx origin) ha' with h0 | ⟨e, he, hEq⟩
    · cases h0
    · exact ⟨e, he, info, hEq⟩
  · cases ha

/-- Every element of `(handlerOutcome cfg p h st e).audio` carries a `Msg.audio` message. -/
private theorem handlerOutcome_audio_isAudio (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (h : H) (st : HostState H R ℝ) (e : HostEvent H R ℝ)
    {a : H × Msg H R ℝ × ℕ × ℕ} (ha : a ∈ (handlerOutcome cfg p h st e).audio) :
    ∃ seq first cr tl fr inf, a.2.1 = .audio seq first cr tl fr inf := by
  rcases e with ⟨now, obs⟩
  unfold handlerOutcome at ha; dsimp only at ha
  cases obs with
  | handed frames rep =>
    set st0 := if st.ticking then st else { st with epochStart := now }
    unfold stepHanded at ha; dsimp only at ha
    obtain ⟨dst, -, hdst⟩ := List.mem_flatMap.1 ha
    by_cases hlost : frames.isEmpty = true
    · rw [ite_eq_left hlost] at hdst; cases hdst
    · rw [ite_eq_right hlost] at hdst
      rcases List.mem_cons.1 hdst with rfl | hpar
      · exact ⟨_, _, _, _, _, _, rfl⟩
      · by_cases hgrp : (st0.capCount + 1) % (p.fecK : ℕ) = 0
            ∧ groupCached (st0.cache.map Prod.fst) st0.capCount ((p.fecK : ℕ) - 1) = true
        · rw [ite_eq_left hgrp] at hpar
          obtain ⟨k, -, rfl⟩ := List.mem_map.1 hpar
          exact ⟨_, _, _, _, _, _, rfl⟩
        · rw [ite_eq_right hgrp] at hpar; cases hpar
  | asked _ _ _ =>
    unfold stepAsked at ha; dsimp only at ha; cases ha
  | timer =>
    unfold stepTimer at ha; dsimp only at ha
    by_cases hhs : h = cfg.sender
    · rw [ite_eq_left hhs] at ha; cases ha
    · rw [ite_eq_right hhs] at ha; cases ha
  | received orig contents brought stamp =>
    unfold stepReceived at ha; dsimp only at ha
    cases contents with
    | ping _ => simp at ha
    | pong _ _ _ => simp at ha
    | sync _ => simp at ha
    | edgeReport _ _ =>
      dsimp only at ha
      split_ifs at ha <;> cases ha
    | audio _ _ _ _ _ _ =>
      dsimp only at ha
      by_cases hhs : h = cfg.sender
      · rw [ite_eq_left hhs] at ha; cases ha
      · rw [ite_eq_right hhs] at ha; cases ha
    | feedback ep miss stats =>
      dsimp only at ha
      by_cases hhs : h = cfg.sender
      · simp only [hhs, ↓reduceIte] at ha
        obtain ⟨e, -, info, heq_a⟩ := receiveFeedback_audio_mem cfg p orig _ now ep miss stats ha
        exact ⟨e.1, e.2.1, e.2.2.1, e.2.2.2, false, info, by rw [heq_a]⟩
      · simp only [hhs, ↓reduceIte] at ha; cases ha

/-- In `adaptiveCodedSolution`, every non-`.audio` in-flight message carries `.raw ∅` (hence
brings no frames). -/
theorem inFlight_nonAudio_raw_empty (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (w : World H R) (la : ℕ+) (n : ℕ) :
    ∀ msg ∈ ((adaptiveCodedSolution cfg p).states w la n).inFlight,
      (∀ seq first cr tl fr inf, msg.contents.1 ≠ .audio seq first cr tl fr inf) →
      msg.contents.2 = .raw ∅ := by
  induction n with
  | zero => exact fun msg hmsg => absurd hmsg List.not_mem_nil
  | succ n ih =>
    obtain ⟨h, obs, st', -, -, -, -, -, -, -, -, -, hf, -, -, hsub, -⟩ :=
      coded_step (adaptiveCodedSolution cfg p) w la n
    intro msg hmsg hna
    rw [hf] at hmsg
    rcases mem_coded_sendAll_inFlight w h _ _ _ _ hmsg with h1 | ⟨s, hs, hc⟩
    · exact ih msg (hsub msg h1) hna
    · rw [adaptiveCodedSolution_append] at hs
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs
      have hcand := mem_handlerCands_of_mem_sends hx
      unfold handlerCands at hcand
      rcases List.mem_append.1 hcand with h1 | h2
      · by_cases hhs : h = cfg.sender
        · rw [ite_eq_left hhs] at h1
          obtain ⟨a, ha, ha_eq⟩ := List.mem_map.1 h1
          obtain ⟨seq, first, cr, tl, fr, inf, hmsg_a⟩ :=
            handlerOutcome_audio_isAudio cfg p h _ _ ha
          have hc1 : msg.contents.1 = x.2.1 := congrArg Prod.fst hc
          have hx21 : x.2.1 = a.2.1 := by rw [← ha_eq]
          exact absurd (hc1.trans (hx21.trans hmsg_a)) (hna seq first cr tl fr inf)
        · rw [ite_eq_right hhs, List.map_nil] at h1; cases h1
      · obtain ⟨a, -, ha_eq⟩ := List.mem_map.1 h2
        rw [← ha_eq] at hc
        have hc2 : msg.contents.2 = (codedSendOf p.fecK cfg.capBlock none).authorize _ :=
          congrArg Prod.snd hc
        simpa [codedSendOf, CodedSend.authorize] using hc2

/-- Extract the exact `earliest = some (.arrival q)` step from `HandlesAt ... (.received ...)`. -/
theorem handlesAt_received_imp_arrival {cfg : ToldConfig H R ℝ} {p : ProtocolParams ℝ}
    {w : World H R} {la : ℕ+} {n : ℕ} {h orig : H} {ct : Msg H R ℝ × CodedSend}
    {br : Finset ℕ} {stp : ℝ}
    (hat : HandlesAt (adaptiveCodedSolution cfg p) w la n h (.received orig ct br stp)) :
    ∃ q msg, earliest (((adaptiveCodedSolution cfg p).states w la n).toState.key w)
        ((adaptiveCodedSolution cfg p).states w la n).toState.due = some (.arrival q)
      ∧ ((adaptiveCodedSolution cfg p).states w la n).inFlight[q]? = some msg
      ∧ msg.destination = h ∧ msg.contents = ct
      ∧ br = ((adaptiveCodedSolution cfg p).states w la n).brought msg
      ∧ (adaptiveCodedSolution cfg p).eventTime w la n = msg.arrival := by
  set st := (adaptiveCodedSolution cfg p).states w la n with hst
  obtain ⟨e, he⟩ := earliest_exists (st.toState.key w) st.toState.due_ne_nil
  have hstep_eq : (adaptiveCodedSolution cfg p).states w la (n + 1)
      = st.step (adaptiveCodedSolution cfg p) w la := rfl
  unfold CodedState.step at hstep_eq
  rw [he] at hstep_eq
  cases e with
  | handed b_e =>
    have h1 := congrFun (congrArg (fun x => x.views) hstep_eq) h
    dsimp only at h1; rw [handle_views_eq] at h1; rw [hat, ← hst] at h1
    by_cases hw : h = w.sender
    · rw [hw, Function.update_self] at h1
      have h2 := (Event.mk.inj (List.singleton_injective (List.append_cancel_left h1))).2
      cases h2
    · rw [Function.update_of_ne hw] at h1
      have := congrArg List.length h1; simp at this
  | asked r_e =>
    have h1 := congrFun (congrArg (fun x => x.views) hstep_eq) h
    dsimp only at h1; rw [handle_views_eq] at h1; rw [hat, ← hst] at h1
    by_cases hw : h = w.host r_e
    · rw [hw, Function.update_self] at h1
      have h2 := (Event.mk.inj (List.singleton_injective (List.append_cancel_left h1))).2
      cases h2
    · rw [Function.update_of_ne hw] at h1
      have := congrArg List.length h1; simp at this
  | timer h_e =>
    dsimp only at hstep_eq
    cases ht_e : st.timers[h_e]? with
    | none =>
      rw [ht_e] at hstep_eq
      have h1 := congrFun (congrArg (fun x => x.views) hstep_eq) h
      rw [hat, ← hst] at h1
      have := congrArg List.length h1; simp at this
    | some u_t =>
      rw [ht_e] at hstep_eq
      have h1 := congrFun (congrArg (fun x => x.views) hstep_eq) h
      dsimp only at h1; rw [handle_views_eq] at h1; rw [hat, ← hst] at h1
      by_cases hw : h = u_t.host
      · rw [hw, Function.update_self] at h1
        have h2 := (Event.mk.inj (List.singleton_injective (List.append_cancel_left h1))).2
        cases h2
      · rw [Function.update_of_ne hw] at h1
        have := congrArg List.length h1; simp at this
  | arrival q_e =>
    dsimp only at hstep_eq
    cases hq_e : st.inFlight[q_e]? with
    | none =>
      rw [hq_e] at hstep_eq
      have h1 := congrFun (congrArg (fun x => x.views) hstep_eq) h
      rw [hat, ← hst] at h1
      have := congrArg List.length h1; simp at this
    | some msg_in =>
      rw [hq_e] at hstep_eq
      have h1 := congrFun (congrArg (fun x => x.views) hstep_eq) h
      dsimp only at h1; rw [handle_views_eq] at h1; rw [hat, ← hst] at h1
      by_cases hw : h = msg_in.destination
      · rw [hw, Function.update_self] at h1
        have h2 := Event.mk.inj (List.singleton_injective (List.append_cancel_left h1))
        obtain ⟨-, hct, hbr, -⟩ := Observation.received.inj h2.2
        have htime : (adaptiveCodedSolution cfg p).eventTime w la n = msg_in.arrival := by
          unfold CodedSolution.eventTime; rw [← hst, he]
          dsimp only [Unisono.Spec.State.key, CodedState.toState]; rw [hq_e]; rfl
        exact ⟨q_e, msg_in, he, hq_e, hw.symm, hct.symm, hbr, htime⟩
      · rw [Function.update_of_ne hw] at h1
        have := congrArg List.length h1; simp at this

/-- Every frame held by a non-sender host `j ≠ cfg.sender` at step `n` was brought by an
`.audio` arrival at some earlier step `n_arr < n`. -/
theorem mem_held_nonSender_imp_audio_brought (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (w : World H R) (la : ℕ+) (hs : w.sender = cfg.sender) {j : H} (hj : j ≠ cfg.sender)
    (n : ℕ) {x : ℕ} (hx : x ∈ ((adaptiveCodedSolution cfg p).states w la n).held j) :
    ∃ n_arr < n, ∃ orig seq first capRead tgtLat fresh info cs br stp,
      HandlesAt (adaptiveCodedSolution cfg p) w la n_arr j
        (.received orig (.audio seq first capRead tgtLat fresh info, cs) br stp)
      ∧ x ∈ br := by
  induction n with
  | zero =>
    simp [CodedSolution.states, CodedState.start, State.start] at hx
  | succ n ih =>
    obtain ⟨h, obs, st', hv, -, hh, -, -, hv', -, hheld', -, -, hhand, hnext, -, _⟩ :=
      coded_step (adaptiveCodedSolution cfg p) w la n
    have hheld_step : ((adaptiveCodedSolution cfg p).states w la (n + 1)).held j
        = Function.update ((adaptiveCodedSolution cfg p).states w la n).held h
            (((adaptiveCodedSolution cfg p).states w la n).held h ∪ obs.frames) j := by
      have h1 := congrFun hheld' j
      rw [CodedState.handle_held, hh] at h1
      by_cases hhj : j = h
      · simp only [hhj, ↓reduceIte] at h1
        rw [hhj, Function.update_self]; exact h1
      · simp only [hhj, ↓reduceIte] at h1
        rw [Function.update_of_ne hhj]; exact h1
    rw [hheld_step] at hx
    by_cases hhj : h = j
    · subst hhj
      rw [Function.update_self] at hx
      cases hobs : obs with
      | handed fr rep =>
        exfalso
        rcases hnext with ⟨c, hc_eq, -, -⟩ | ⟨-, hno⟩
        · exact hj ((hhand c hc_eq).1.trans hs)
        · exact hno fr rep hobs
      | asked _ _ _ =>
        simp only [hobs, Observation.frames, Finset.union_empty] at hx
        obtain ⟨n_a, hna, rest⟩ := ih hx
        exact ⟨n_a, Nat.lt_succ_of_lt hna, rest⟩
      | timer =>
        simp only [hobs, Observation.frames, Finset.union_empty] at hx
        obtain ⟨n_a, hna, rest⟩ := ih hx
        exact ⟨n_a, Nat.lt_succ_of_lt hna, rest⟩
      | received orig ct br stp =>
        simp only [hobs, Observation.frames] at hx
        rcases Finset.mem_union.1 hx with hx_old | hx_new
        · obtain ⟨n_a, hna, rest⟩ := ih hx_old
          exact ⟨n_a, Nat.lt_succ_of_lt hna, rest⟩
        · have hat : HandlesAt (adaptiveCodedSolution cfg p) w la n h
              (.received orig ct br stp) := by
            unfold HandlesAt
            rw [hv', handle_views_eq, hv, Function.update_self, hobs]
          cases hct1 : ct.1 with
          | audio seq first capRead tgtLat fresh info =>
            have hct_eq : ct = (.audio seq first capRead tgtLat fresh info, ct.2) :=
              Prod.ext hct1 rfl
            rw [hct_eq] at hat
            exact ⟨n, Nat.lt_succ_self n, orig, seq, first, capRead, tgtLat, fresh, info, ct.2,
              br, stp, hat, hx_new⟩
          | ping _ | pong _ _ _ | sync _ | edgeReport _ _ | feedback _ _ _ =>
            exfalso
            obtain ⟨q_e, msg_in, -, hq_e, -, hct_in, hbr_in, -⟩ :=
              handlesAt_received_imp_arrival hat
            have hmsg_mem : msg_in ∈ ((adaptiveCodedSolution cfg p).states w la n).inFlight :=
              List.mem_of_getElem? hq_e
            have hna : ∀ seq first cr tl fr inf,
                msg_in.contents.1 ≠ .audio seq first cr tl fr inf := by
              intro seq first cr tl fr inf heq
              rw [hct_in, hct1] at heq; cases heq
            have hraw := inFlight_nonAudio_raw_empty cfg p w la n msg_in hmsg_mem hna
            rw [hbr_in, CodedState.brought, hraw] at hx_new
            exact Finset.notMem_empty x hx_new
    · rw [Function.update_of_ne (Ne.symm hhj)] at hx
      obtain ⟨n_a, hna, rest⟩ := ih hx
      exact ⟨n_a, Nat.lt_succ_of_lt hna, rest⟩

/-- If block `s` is in `(hostAt n j).missing`, then `j` does NOT hold all frames of `s` at step `n`.
-/
theorem mem_missing_imp_not_held_step (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (w : World H R) (la : ℕ+) (hs : w.sender = cfg.sender) (hcb : 0 < cfg.capBlock)
    {j : H} (hj : j ≠ cfg.sender) (n : ℕ) {s : ℕ}
    (hmiss : s ∈ (hostAt cfg p w la n j).missing) :
    ¬ Finset.Ico (s * cfg.capBlock) ((s + 1) * cfg.capBlock)
        ⊆ ((adaptiveCodedSolution cfg p).states w la n).held j := by
  intro hsub
  have hx : s * cfg.capBlock ∈ ((adaptiveCodedSolution cfg p).states w la n).held j :=
    hsub (Finset.mem_Ico.2 ⟨le_rfl, by nlinarith⟩)
  obtain ⟨n_a, hna, orig, seq, first, cr, tl, fr, inf, cs, br, stp, hat, hbr⟩ :=
    mem_held_nonSender_imp_audio_brought cfg p w la hs hj n hx
  exact (receiver_not_missing_of_brought cfg p w la hj hcb hat hbr n hna).2 hmiss

/-- Forward episode-free condition at time `t` on link `(m.sender, j)`. -/
def FwdEpFree {m : Told H R} (f : Member m) (j : H) (d : Draw H R) (t : Time) : Prop :=
  backlogM (d.hostPaused m.sender) t = 0
    ∧ backlogM (d.linkPaused m.sender j) t = 0
    ∧ backlogM (d.mediumStorm m.sender) t = 0
    ∧ backlogM (d.outage m.sender j) t = 0
    ∧ backlogM d.channelStorm
        (t + d.split m.sender m.sender * f.roundTrip m.sender m.sender) = 0

/-- Reverse episode-free condition at time `t` on link `(j, m.sender)`. -/
def RevEpFree {m : Told H R} (f : Member m) (j : H) (d : Draw H R) (t : Time) : Prop :=
  backlogM (d.hostPaused j) t = 0
    ∧ backlogM (d.linkPaused j m.sender) t = 0
    ∧ backlogM (d.mediumStorm j) t = 0
    ∧ backlogM (d.outage j m.sender) t = 0
    ∧ backlogM d.channelStorm (t + d.split j m.sender * f.roundTrip j m.sender) = 0

omit [DecidableEq H] in
/-- Under `FwdEpFree f j d t` on a shaped draw, forward delivery at `t` collapses to pure additive
jitter and `dropped`. -/
theorem fwd_clean_delivery {m : Told H R} {f : Member m} {j : H} {d : Draw H R}
    (hsh : d.Shaped f) {t : Time} (hfree : FwdEpFree f j d t) (q : ℕ) :
    d.leaves m.sender t = t
      ∧ d.released m.sender j t = t
      ∧ (d.lost f m.sender j t q ↔ d.dropped m.sender j q = true)
      ∧ d.arrivesAtRx f m.sender j t q
          = t + d.txJitter m.sender t + d.split m.sender j * f.roundTrip m.sender j
            + d.jitter m.sender j t + d.pktJitter m.sender j q
      ∧ d.reaches f m.sender j t q
          = d.arrivesAtRx f m.sender j t q + d.rxJitter j (d.arrivesAtRx f m.sender j t q) := by
  obtain ⟨h_hp0, h_lp0, h_ms0, h_out0, h_cs⟩ := hfree
  have hhp0 : GenerativeWorld.backlog (d.hostPaused m.sender) t = 0 := by
    rwa [backlog_eq_backlogM (hsh.hostPaused_monotone m.sender) (hsh.hostPaused_right m.sender)]
  have hlv : d.leaves m.sender t = t := by unfold Draw.leaves; rw [hhp0, add_zero]
  have hlp0 : GenerativeWorld.backlog (d.linkPaused m.sender j) t = 0 := by
    rwa [backlog_eq_backlogM (hsh.linkPaused_monotone m.sender j)
      (hsh.linkPaused_right m.sender j)]
  have hrel : d.released m.sender j t = t := by unfold Draw.released; rw [hlv, hlp0, add_zero]
  have hct : d.channelTime f m.sender t
      = t + d.split m.sender m.sender * f.roundTrip m.sender m.sender := by
    unfold Draw.channelTime; rw [hlv]
  have hms0 : GenerativeWorld.backlog (d.mediumStorm m.sender) t = 0 := by
    rwa [backlog_eq_backlogM (hsh.mediumStorm_monotone m.sender) (hsh.mediumStorm_right m.sender)]
  have hout0 : GenerativeWorld.backlog (d.outage m.sender j) t = 0 := by
    rwa [backlog_eq_backlogM (hsh.outage_monotone m.sender j) (hsh.outage_right m.sender j)]
  have hcs0 : GenerativeWorld.backlog d.channelStorm
      (t + d.split m.sender m.sender * f.roundTrip m.sender m.sender) = 0 := by
    rwa [backlog_eq_backlogM hsh.channelStorm_monotone hsh.channelStorm_right]
  refine ⟨hlv, hrel, ?_, ?_, rfl⟩
  · unfold Draw.lost
    rw [hlv, hrel, hct, hout0, hms0, hcs0]
    simp
  · unfold Draw.arrivesAtRx; dsimp only
    rw [hlv, hrel, hct, hms0, hcs0]
    simp only [lt_irrefl, ↓reduceIte, mul_zero, add_zero, one_mul]

omit [DecidableEq H] in
/-- Under `RevEpFree f j d t` on a shaped draw, reverse delivery at `t` collapses to pure additive
jitter and `dropped`. -/
theorem rev_clean_delivery {m : Told H R} {f : Member m} {j : H} {d : Draw H R}
    (hsh : d.Shaped f) {t : Time} (hfree : RevEpFree f j d t) (q : ℕ) :
    d.leaves j t = t
      ∧ d.released j m.sender t = t
      ∧ (d.lost f j m.sender t q ↔ d.dropped j m.sender q = true)
      ∧ d.arrivesAtRx f j m.sender t q
          = t + d.txJitter j t + d.split j m.sender * f.roundTrip j m.sender
            + d.jitter j m.sender t + d.pktJitter j m.sender q
      ∧ d.reaches f j m.sender t q
          = d.arrivesAtRx f j m.sender t q
            + d.rxJitter m.sender (d.arrivesAtRx f j m.sender t q) := by
  obtain ⟨h_hpj, h_lpR, h_msj, h_outR, h_cs⟩ := hfree
  have hhpj : GenerativeWorld.backlog (d.hostPaused j) t = 0 := by
    rwa [backlog_eq_backlogM (hsh.hostPaused_monotone j) (hsh.hostPaused_right j)]
  have hlv : d.leaves j t = t := by unfold Draw.leaves; rw [hhpj, add_zero]
  have hlpR : GenerativeWorld.backlog (d.linkPaused j m.sender) t = 0 := by
    rwa [backlog_eq_backlogM (hsh.linkPaused_monotone j m.sender)
      (hsh.linkPaused_right j m.sender)]
  have hrel : d.released j m.sender t = t := by unfold Draw.released; rw [hlv, hlpR, add_zero]
  have hct : d.channelTime f j t
      = t + d.split j m.sender * f.roundTrip j m.sender := by
    unfold Draw.channelTime; rw [hlv]
  have hmsj : GenerativeWorld.backlog (d.mediumStorm j) t = 0 := by
    rwa [backlog_eq_backlogM (hsh.mediumStorm_monotone j) (hsh.mediumStorm_right j)]
  have houtR : GenerativeWorld.backlog (d.outage j m.sender) t = 0 := by
    rwa [backlog_eq_backlogM (hsh.outage_monotone j m.sender) (hsh.outage_right j m.sender)]
  have hcs0 : GenerativeWorld.backlog d.channelStorm
      (t + d.split j m.sender * f.roundTrip j m.sender) = 0 := by
    rwa [backlog_eq_backlogM hsh.channelStorm_monotone hsh.channelStorm_right]
  refine ⟨hlv, hrel, ?_, ?_, rfl⟩
  · unfold Draw.lost
    rw [hlv, hrel, hct, houtR, hmsj, hcs0]
    simp
  · unfold Draw.arrivesAtRx; dsimp only
    rw [hlv, hrel, hct, hmsj, hcs0]
    simp only [lt_irrefl, ↓reduceIte, mul_zero, add_zero, one_mul]

/-- The set of blocks `s < b` that are alive, unheld at `u_z`, handed over strictly before `u_z`,
strictly older than `sTrig(z)`, still within receiver grace `p.cacheCap - 1` up to `u_z`, and
cached & fresh at every step in `[u_z, u_z + D_rev]`. -/
def AliveAt {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (w : World H R) (la : ℕ+) (b : ℕ) (d : Draw H R)
    (z : ℤ) : Finset ℕ := by
  classical
  let cfg := ToldConfig.ofTold m
  let uz := d.timeOfM f j ((z : ℝ) * p.tick)
  exact (Finset.range b).filter fun s =>
    s < pl.sTrig b (z - pl.z0 b d) d
      ∧ w.source.handed s < uz
      ∧ ¬ blockHeldAt (adaptiveCodedSolution cfg p) w la (m.devBlockSize none) j uz s
      ∧ (∀ n_fb, (adaptiveCodedSolution cfg p).eventTime w la n_fb ≤ uz →
            ∀ M, (hostAt cfg p w la n_fb j).rxMax = some M → M < s + (p.cacheCap - 1))
      ∧ ∀ n, uz ≤ (adaptiveCodedSolution cfg p).eventTime w la n →
            (adaptiveCodedSolution cfg p).eventTime w la n ≤ uz + pl.D_rev →
            ∃ e ∈ (hostAt cfg p w la n m.sender).cache, e.1 = s
              ∧ (w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
                  - e.2.2.1 ≤ p.maxLat

/-- Unconditional existence of the busy-period start `z_* = z_0 - k_busy`: there is `k_busy : ℕ`
with `(AliveAt (z_0 - k_busy - 1)).card < pl.Q_th` and `pl.Q_th ≤ (AliveAt z).card` for every
`z ∈ [z_0 - k_busy, z_0)`. -/
theorem exists_busyStart_le {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (htick : 0 < p.tick) (hbatch : 0 < p.arqBatchCap)
    {w : World H R} {la : ℕ+} {b : ℕ} {d : Draw H R}
    (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d) :
    ∃ k_busy : ℕ,
      (AliveAt pl w la b d (pl.z0 b d - (k_busy : ℤ) - 1)).card < pl.Q_th
      ∧ ∀ z : ℤ, pl.z0 b d - (k_busy : ℤ) ≤ z → z < pl.z0 b d →
          pl.Q_th ≤ (AliveAt pl w la b d z).card := by
  classical
  have hd := hR.regular
  have hsh := hR.shaped
  have hQpos : 0 < pl.Q_th := by unfold WifiArqPlan.Q_th; omega
  have hsm : StrictMono (d.reading f j) := fun a c hac => by
    have := (WifiArqPlan.hostClock_diff_bounds (f := f) hd j hac.le).1
    linarith [mul_pos (Real.exp_pos (-m.clockTolerance)) (sub_pos.2 hac)]
  -- Choose `k_far` large enough that `u_{z_0 - k_far - 1} < d.captureAt f 0`.
  let z_lo : ℤ := ⌊d.reading f j (d.captureAt f 0) / p.tick⌋ - 1
  let k_far : ℕ := (max 0 (pl.z0 b d - 1 - z_lo)).toNat
  have hzk_le : pl.z0 b d - (k_far : ℤ) - 1 ≤ z_lo := by
    have : (k_far : ℤ) = max 0 (pl.z0 b d - 1 - z_lo) := Int.toNat_of_nonneg (le_max_left _ _)
    omega
  have hu_lt0 : d.timeOfM f j (((pl.z0 b d - (k_far : ℤ) - 1 : ℤ) : ℝ) * p.tick)
      < d.captureAt f 0 := by
    rw [Draw.timeOfM_eq hd]
    refine hsm.lt_iff_lt.1 ?_
    rw [hd.reading_timeOf]
    have hfl := Int.floor_le (d.reading f j (d.captureAt f 0) / p.tick)
    have hle_z : (((pl.z0 b d - (k_far : ℤ) - 1 : ℤ) : ℝ)) ≤ (z_lo : ℝ) := by exact_mod_cast hzk_le
    have hz_lt : (z_lo : ℝ) < d.reading f j (d.captureAt f 0) / p.tick := by
      dsimp only [z_lo]; push_cast; linarith
    exact (lt_div_iff₀ htick).1 (lt_of_le_of_lt hle_z hz_lt)
  have hempty : AliveAt pl w la b d (pl.z0 b d - (k_far : ℤ) - 1) = ∅ := by
    ext s; simp only [AliveAt, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro _ _ hhand
    have h0_le : d.captureAt f 0 ≤ w.source.handed s := by
      have hsm_d : StrictMono (d.deviceReading f none) :=
        clockAdvance_strictMono (hd.device_continuous none)
      have h1 : d.captureAt f 0 ≤ d.captureAt f ((s + 1) * m.devBlockSize none - 1) := by
        refine hsm_d.le_iff_le.1 ?_
        rw [deviceReading_captureAt hd, deviceReading_captureAt hd]
        have h0n : (0 : ℝ) ≤ (((s + 1) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate :=
          div_nonneg (Nat.cast_nonneg _) m.rate_pos.le
        simp only [Nat.cast_zero, zero_div, add_zero]
        linarith
      have h0 := captureAt_add_le_readyAtM hd hsh (b := s) le_rfl
      rw [sub_self, mul_zero, add_zero] at h0
      rw [hR.handed s]; exact (h1.trans h0).trans (readyAtM_le hsh s)
    linarith
  have hex : ∃ k : ℕ, (AliveAt pl w la b d (pl.z0 b d - (k : ℤ) - 1)).card < pl.Q_th :=
    ⟨k_far, by rw [hempty, Finset.card_empty]; exact hQpos⟩
  let k_busy := Nat.find hex
  refine ⟨k_busy, Nat.find_spec hex, fun z hz1 hz2 => ?_⟩
  let m' : ℕ := (pl.z0 b d - 1 - z).toNat
  have hm'_eq : pl.z0 b d - (m' : ℤ) - 1 = z := by
    have : (m' : ℤ) = pl.z0 b d - 1 - z := Int.toNat_of_nonneg (by omega)
    omega
  have hm'_lt : m' < k_busy := by omega
  have hnot := Nat.find_min hex hm'_lt
  rw [hm'_eq] at hnot
  exact not_lt.1 hnot

omit [DecidableEq H] in
/-- Helper: `sTrig b t d > b` for all `t ≥ -1`, and `1 ≤ blockCountAtM` for `t ≥ -1`. -/
theorem sTrig_gt_b_of_ge_neg_one {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} (pl : WifiArqPlan m f p j L) (htick : 0 < p.tick) {b : ℕ} {d : Draw H R}
    (hd : d.Regular f) {t : ℤ} (ht : -1 ≤ t) :
    b + 2 ≤ blockCountAtM f d (pl.gridTime b t d - pl.D_trig)
      ∧ b < pl.sTrig b t d := by
  have hsm : StrictMono (d.reading f j) := fun a c hac => by
    have := (WifiArqPlan.hostClock_diff_bounds (f := f) hd j hac.le).1
    linarith [mul_pos (Real.exp_pos (-m.clockTolerance)) (sub_pos.2 hac)]
  have hu_gt : d.captureAt f ((b + 2) * m.devBlockSize none) + pl.D_trig < pl.gridTime b t d := by
    unfold WifiArqPlan.gridTime
    rw [Draw.timeOfM_eq hd]
    refine hsm.lt_iff_lt.1 ?_
    rw [hd.reading_timeOf]
    unfold WifiArqPlan.z0
    rw [Draw.captureAtM_eq hd, Draw.readingAtM_eq hd]
    set q := d.reading f j (d.captureAt f ((b + 2) * m.devBlockSize none) + pl.D_trig) / p.tick
    have h1 : q < (⌊q⌋ : ℝ) + 1 := Int.lt_floor_add_one q
    have h2 : (⌊q⌋ : ℝ) + 1 ≤ ((⌊q⌋ + 2 + t : ℤ) : ℝ) := by
      have ht' : (-1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      push_cast; linarith
    exact (div_lt_iff₀ htick).1 (lt_of_lt_of_le h1 h2)
  have hle_bc : b + 2 ≤ blockCountAtM f d (pl.gridTime b t d - pl.D_trig) := by
    unfold blockCountAtM
    rw [Draw.deviceReadingAtM_eq hd, Draw.timeOfM_eq hd, Draw.deviceReadingAtM_eq hd]
    have hsm_d : StrictMono (d.deviceReading f none) :=
      clockAdvance_strictMono (hd.device_continuous none)
    have hdr_le : d.deviceReading f none (d.captureAt f ((b + 2) * m.devBlockSize none))
        ≤ d.deviceReading f none (pl.gridTime b t d - pl.D_trig) :=
      hsm_d.monotone (by linarith)
    rw [deviceReading_captureAt hd] at hdr_le
    have hbs : (0 : ℝ) < (m.devBlockSize none : ℝ) := by exact_mod_cast m.devBlockSize_pos none
    have hr := m.rate_pos
    have harg : ((b + 2 : ℕ) : ℝ)
        ≤ (d.deviceReading f none (pl.gridTime b t d - pl.D_trig)
            - d.deviceReading f none (d.timeOf f m.sender f.captureStart))
          * m.rate / (m.devBlockSize none : ℝ) := by
      rw [le_div_iff₀ hbs]
      have h1 : (((b + 2) * m.devBlockSize none : ℕ) : ℝ) / m.rate
          ≤ d.deviceReading f none (pl.gridTime b t d - pl.D_trig)
            - d.deviceReading f none (d.timeOf f m.sender f.captureStart) := by linarith
      have h2 := (div_le_iff₀ hr).1 h1
      push_cast at h2 ⊢; linarith
    exact Nat.le_floor harg
  exact ⟨hle_bc, by unfold WifiArqPlan.sTrig; omega⟩

omit [DecidableEq H] in
/-- Helper: `sTrig b t₁ d < sTrig b t₂ d` whenever `t₁ < t₂` and `1 ≤ blockCountAtM` at `t₁`. -/
theorem sTrig_strictMono_of_pos {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} (pl : WifiArqPlan m f p j L) (htick : 0 < p.tick) {b : ℕ} {d : Draw H R}
    (hd : d.Regular f) {t₁ t₂ : ℤ} (hlt : t₁ < t₂)
    (hpos : 1 ≤ blockCountAtM f d (pl.gridTime b t₁ d - pl.D_trig)) :
    pl.sTrig b t₁ d < pl.sTrig b t₂ d := by
  have hbs : (0 : ℝ) < (m.devBlockSize none : ℝ) := by exact_mod_cast m.devBlockSize_pos none
  have hr := m.rate_pos
  have hstep := (pl.gridTime_diff_bounds htick hd b hlt.le).1
  have h1z : (1 : ℝ) ≤ ((t₂ - t₁ : ℤ) : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ t₂ - t₁)
  have htk_pos : 0 < pl.tickLo := mul_pos (Real.exp_pos _) htick
  have hdt : pl.tickLo ≤ (pl.gridTime b t₂ d - pl.D_trig) - (pl.gridTime b t₁ d - pl.D_trig) := by
    nlinarith
  have hdr := (deviceReading_diff_bounds hd none (t₁ := pl.gridTime b t₁ d - pl.D_trig)
    (t₂ := pl.gridTime b t₂ d - pl.D_trig) (by linarith)).1
  -- Show the floor argument increases by strictly more than `1`.
  have h2blk := pl.h2blk_lt_tick
  have hexp_le : Real.exp (-m.clockTolerance) * Real.exp (-m.clockTolerance)
      ≤ Real.exp m.clockTolerance := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [m.clockTolerance_nonneg])
  have hmul : 1
      < Real.exp (-m.clockTolerance) * pl.tickLo * m.rate / (m.devBlockSize none : ℝ) := by
    rw [one_lt_div hbs]
    have hgt : 2 * (Real.exp m.clockTolerance * ((m.devBlockSize none : ℝ) / m.rate))
        < pl.tickLo := h2blk
    have hsc := mul_lt_mul_of_pos_left hgt (Real.exp_pos (-m.clockTolerance))
    have hexp1 : Real.exp (-m.clockTolerance) * Real.exp m.clockTolerance = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h2 : 2 * ((m.devBlockSize none : ℝ) / m.rate)
        < Real.exp (-m.clockTolerance) * pl.tickLo := by
      have : Real.exp (-m.clockTolerance)
            * (2 * (Real.exp m.clockTolerance * ((m.devBlockSize none : ℝ) / m.rate)))
          = 2 * ((m.devBlockSize none : ℝ) / m.rate) := by
        calc Real.exp (-m.clockTolerance)
              * (2 * (Real.exp m.clockTolerance * ((m.devBlockSize none : ℝ) / m.rate)))
            = 2 * ((Real.exp (-m.clockTolerance) * Real.exp m.clockTolerance)
                * ((m.devBlockSize none : ℝ) / m.rate)) := by ring
          _ = 2 * ((m.devBlockSize none : ℝ) / m.rate) := by rw [hexp1, one_mul]
      linarith
    have h3 := mul_lt_mul_of_pos_right h2 hr
    have h4 : 2 * ((m.devBlockSize none : ℝ) / m.rate) * m.rate
        = 2 * (m.devBlockSize none : ℝ) := by
      rw [mul_assoc, div_mul_cancel₀ _ hr.ne']
    linarith
  unfold WifiArqPlan.sTrig
  unfold blockCountAtM at hpos ⊢
  simp only [Draw.deviceReadingAtM_eq hd, Draw.timeOfM_eq hd] at hpos ⊢
  set φ₁ := (d.deviceReading f none (pl.gridTime b t₁ d - pl.D_trig)
    - d.deviceReading f none (d.timeOf f m.sender f.captureStart))
    * m.rate / (m.devBlockSize none : ℝ)
  set φ₂ := (d.deviceReading f none (pl.gridTime b t₂ d - pl.D_trig)
    - d.deviceReading f none (d.timeOf f m.sender f.captureStart))
    * m.rate / (m.devBlockSize none : ℝ)
  have hφ_diff : 1 < φ₂ - φ₁ := by
    have heq : φ₂ - φ₁ = (d.deviceReading f none (pl.gridTime b t₂ d - pl.D_trig)
        - d.deviceReading f none (pl.gridTime b t₁ d - pl.D_trig))
        * m.rate / (m.devBlockSize none : ℝ) := by dsimp only [φ₁, φ₂]; ring
    rw [heq]
    have h1 : Real.exp (-m.clockTolerance) * pl.tickLo
        ≤ d.deviceReading f none (pl.gridTime b t₂ d - pl.D_trig)
          - d.deviceReading f none (pl.gridTime b t₁ d - pl.D_trig) :=
      (mul_le_mul_of_nonneg_left hdt (Real.exp_pos _).le).trans hdr
    exact lt_of_lt_of_le hmul
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hr.le) hbs.le)
  have hpos1 : 1 ≤ Nat.floor φ₁ := by simpa [φ₁] using hpos
  have hnn₁ : 0 ≤ φ₁ := by
    by_contra hlt0; push Not at hlt0
    have : Nat.floor φ₁ = 0 := Nat.floor_of_nonpos hlt0.le
    omega
  have hfl_lt : Nat.floor φ₁ + 1 ≤ Nat.floor φ₂ := by
    rw [← Nat.floor_add_one hnn₁]
    exact Nat.floor_mono (by linarith)
  have h1 : Nat.floor φ₁ - 1 < Nat.floor φ₂ - 1 := by omega
  simpa [φ₁, φ₂] using h1

/-- **Uniqueness of clean feedback partner (`clean_fb_partner_eq`):** if tick `z`'s feedback arrives
at `m_z` within `[u_z, u_z + D_rev]` and `n ≤ m_z` is any feedback arrival within `3 * p.tick / 4`
of `m_z` on the sender's clock whose own feedback arrived within `[u_{z'}, u_{z'} + D_rev]`, then
`z' = z` and `n = m_z`. -/
theorem clean_fb_partner_eq [Countable H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L) (htick : 0 < p.tick) (hj : j ≠ m.sender)
    {w : World H R} {la : ℕ+} {b : ℕ} {d : Draw H R}
    (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    {z z' : ℤ} {m_z n n_fb m_fb l_z l_n : ℕ} {ep₁ ep₂ : ℕ} {miss₁ miss₂ : List ℕ}
    {st₁ st₂ : List (Fin R × SpeakerStats)}
    (hat_mfb : HandlesAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la m_fb j .timer)
    (hget_mfb : (sendsAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la m_fb j)[l_z]?
      = some (m.sender, Msg.feedback ep₁ miss₁ st₁, .raw ∅))
    (hread_mfb : (w.clock j).read
        ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la m_fb)
      = (z : ℝ) * p.tick)
    (hdel_mfb : w.network.deliver j m.sender
        ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la m_fb)
        (numberAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la j m.sender m_fb l_z)
      = some ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la m_z))
    (hat_nfb : HandlesAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la n_fb j .timer)
    (hget_nfb : (sendsAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la n_fb j)[l_n]?
      = some (m.sender, Msg.feedback ep₂ miss₂ st₂, .raw ∅))
    (hread_nfb : (w.clock j).read
        ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n_fb)
      = (z' : ℝ) * p.tick)
    (hdel_nfb : w.network.deliver j m.sender
        ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n_fb)
        (numberAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la j m.sender n_fb l_n)
      = some ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n))
    (hn_le : n ≤ m_z)
    (hwin : (w.clock m.sender).read
        ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la m_z) - 3 * p.tick / 4
      < (w.clock m.sender).read
        ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n))
    (hm_lo : d.timeOf f j ((z : ℝ) * p.tick)
      ≤ (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la m_z)
    (hm_hi : (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la m_z
      ≤ d.timeOf f j ((z : ℝ) * p.tick) + pl.D_rev)
    (hn_lo : d.timeOf f j ((z' : ℝ) * p.tick)
      ≤ (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n)
    (hn_hi : (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n
      ≤ d.timeOf f j ((z' : ℝ) * p.tick) + pl.D_rev)
    (hdiff_z : z' = z - 1 → Real.exp m.clockTolerance * (3 * p.tick / 4)
      < (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la m_z
        - (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n) :
    z' = z ∧ n_fb = m_fb ∧ l_n = l_z
      ∧ (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n
        = (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la m_z := by
  let cfg := ToldConfig.ofTold m
  have hd := hR.regular
  have hsurj : ∀ h c', ∃ t, (w.clock h).read t = c' := fun h c' =>
    ⟨d.timeOf f h c', by rw [hR.clock]; exact hd.reading_timeOf h c'⟩
  have hdt_n : (adaptiveCodedSolution cfg p).eventTime w la m_z
      - (adaptiveCodedSolution cfg p).eventTime w la n
      < Real.exp m.clockTolerance * (3 * p.tick / 4) := by
    have hle_t := CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la hn_le
    have hclk := (WifiArqPlan.hostClock_diff_bounds (f := f) hd m.sender hle_t).1
    rw [← hR.clock, ← hR.clock] at hclk
    have hsc := mul_lt_mul_of_pos_left (show (w.clock m.sender).read
          ((adaptiveCodedSolution cfg p).eventTime w la m_z)
        - (w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
        < 3 * p.tick / 4 by linarith) (Real.exp_pos m.clockTolerance)
    have hexp : Real.exp m.clockTolerance * Real.exp (-m.clockTolerance) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hsc2 := mul_le_mul_of_nonneg_left hclk (Real.exp_pos m.clockTolerance).le
    rw [← mul_assoc, hexp, one_mul] at hsc2; linarith
  have hgrid_step : ∀ a c : ℤ, a < c →
      pl.tickLo ≤ d.timeOf f j ((c : ℝ) * p.tick) - d.timeOf f j ((a : ℝ) * p.tick) := by
    intro a c hac
    have h1 := (pl.gridTime_diff_bounds htick hd b (k₁ := a - pl.z0 b d)
      (k₂ := c - pl.z0 b d) (by omega)).1
    unfold WifiArqPlan.gridTime at h1
    rw [Draw.timeOfM_eq hd, Draw.timeOfM_eq hd] at h1
    have hca : (1 : ℝ) ≤ (((c - pl.z0 b d) - (a - pl.z0 b d) : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (1 : ℤ) ≤ (c - pl.z0 b d) - (a - pl.z0 b d))
    have heq1 : pl.z0 b d + (a - pl.z0 b d) = a := by ring
    have heq2 : pl.z0 b d + (c - pl.z0 b d) = c := by ring
    rw [heq1, heq2] at h1
    have htk0 : 0 < pl.tickLo := mul_pos (Real.exp_pos _) htick
    nlinarith
  have hz_eq : z' = z := by
    rcases lt_trichotomy z' z with hlt | heq | hgt
    · by_cases hadj : z' = z - 1
      · have hgt34 := hdiff_z hadj
        linarith
      · have hs1 := hgrid_step z' (z - 1) (by omega)
        have hs2 := hgrid_step (z - 1) z (by omega)
        have hrev := pl.hrev_lt_tick
        have h34 := pl.h34_lt_tick
        unfold WifiArqPlan.tickLo at hs1 hs2
        linarith
    · exact heq
    · have hs := hgrid_step z z' hgt
      have hle_t := CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la hn_le
      have hrev := pl.hrev_lt_tick
      unfold WifiArqPlan.tickLo at hs
      linarith
  subst hz_eq
  have hnfb_eq : n_fb = m_fb := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := timer_reading_add_tick_le cfg p w la hsurj htick hlt hat_nfb hat_mfb; linarith
    · have := timer_reading_add_tick_le cfg p w la hsurj htick hgt hat_mfb hat_nfb; linarith
  subst hnfb_eq
  have hl_eq : l_n = l_z := by
    obtain ⟨-, huniq⟩ :=
      feedback_send_imp_timer_unique cfg p w la hj hget_mfb ⟨ep₁, miss₁, st₁, rfl⟩
    exact huniq l_n _ hget_nfb ⟨ep₂, miss₂, st₂, rfl⟩
  subst hl_eq
  rw [hdel_mfb] at hdel_nfb
  exact ⟨rfl, rfl, rfl, (Option.some.inj hdel_nfb).symm⟩

/-- `stepHost` preserves `rxMax` from `handlerOutcome`. -/
private theorem stepHost_rxMax_eq (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (e : HostEvent H R ℝ) :
    (stepHost Nat.floor Int.floor cfg p h st e).1.rxMax
      = (handlerOutcome cfg p h st e).state.rxMax := by
  rcases e with ⟨rd, ob⟩
  cases ob <;> rfl

/-- `stepHost` preserves `cache` from `handlerOutcome`. -/
private theorem stepHost_cache_eq (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (e : HostEvent H R ℝ) :
    (stepHost Nat.floor Int.floor cfg p h st e).1.cache
      = (handlerOutcome cfg p h st e).state.cache := by
  rcases e with ⟨rd, ob⟩
  cases ob <;> rfl

/-- Monotonicity of `rxMax` at any non-sender host `j ≠ cfg.sender`. -/
theorem rxMax_mono_nonSender (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R)
    (la : ℕ+) {j : H} (hj : j ≠ cfg.sender) {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) {M₁ : ℕ}
    (h1 : (hostAt cfg p w la n₁ j).rxMax = some M₁) :
    ∃ M₂, (hostAt cfg p w la n₂ j).rxMax = some M₂ ∧ M₁ ≤ M₂ := by
  induction n₂, hle using Nat.le_induction with
  | base => exact ⟨M₁, h1, le_rfl⟩
  | succ n _ ih =>
    obtain ⟨M, hM, hM1⟩ := ih
    obtain ⟨h, obs, st', hv, -, -, -, -, hv', -⟩ := coded_step (adaptiveCodedSolution cfg p) w la n
    have hviews : ((adaptiveCodedSolution cfg p).states w la (n + 1)).views
        = Function.update ((adaptiveCodedSolution cfg p).states w la n).views h
            (((adaptiveCodedSolution cfg p).states w la n).views h
              ++ [⟨(w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la n), obs⟩]) := by
      rw [hv', handle_views_eq, hv]
    by_cases hhj : h = j
    · subst hhj
      have hat : HandlesAt (adaptiveCodedSolution cfg p) w la n h obs := by
        unfold HandlesAt; rw [hviews, Function.update_self]
      rw [hostAt_succ cfg p w la hat]
      set st := hostAt cfg p w la n h
      set now := (w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la n)
      have haux : ∀ st0 : HostState H R ℝ, st0.rxMax = some M →
          ∃ M₂, (match toObs obs with
            | .handed frames rep => stepHanded cfg p h st0 now frames rep
            | .asked r outs rep => stepAsked Nat.floor cfg p h st0 now r outs rep
            | .received orig ct br stp => stepReceived Nat.floor cfg p h st0 now orig ct br stp
            | .timer => stepTimer cfg p h st0 now).state.rxMax = some M₂ ∧ M₁ ≤ M₂ := by
        intro st0 hst0
        cases obs with
        | handed frames rep => exact ⟨M, by simpa [toObs, stepHanded] using hst0, hM1⟩
        | asked r outs rep => exact ⟨M, by simpa [toObs, stepAsked] using hst0, hM1⟩
        | timer =>
          dsimp only [toObs, stepTimer]; simp only [hj, ↓reduceIte]; exact ⟨M, hst0, hM1⟩
        | received orig ct br stp =>
          dsimp only [toObs, stepReceived]
          cases ct.1 with
          | ping _ => refine ⟨M, ?_, hM1⟩; dsimp only; split_ifs <;> exact hst0
          | pong _ _ _ =>
            refine ⟨M, ?_, hM1⟩
            unfold receivePong; dsimp only; simp only [hj, ↓reduceIte]; exact hst0
          | edgeReport _ _ => refine ⟨M, ?_, hM1⟩; dsimp only; split_ifs <;> exact hst0
          | sync _ =>
            refine ⟨M, ?_, hM1⟩; dsimp only; simp only [hj, ↓reduceIte]
            unfold applySync; dsimp only; split_ifs <;> exact hst0
          | feedback _ _ _ =>
            refine ⟨M, ?_, hM1⟩; dsimp only; simp only [hj, ↓reduceIte]; exact hst0
          | audio seq first cr tl fr inf =>
            dsimp only; simp only [hj, ↓reduceIte]; dsimp only [receiveAudio]
            refine ⟨_, rfl, ?_⟩
            have hrx_app : (applySync
                { st0 with held := addHeld p.cacheCap st0.held (br.sort (· ≤ ·)) } inf).rxMax
                = some M := by unfold applySync; dsimp only; split_ifs <;> exact hst0
            rw [hrx_app]; exact hM1.trans (le_max_right _ _)
      have hst0 : (if st.ticking then st else { st with epochStart := now }).rxMax = some M := by
        split_ifs <;> exact hM
      have hres := haux (if st.ticking then st else { st with epochStart := now }) hst0
      rw [stepHost_rxMax_eq]; exact hres
    · have hnot : ¬ ∃ obs', HandlesAt (adaptiveCodedSolution cfg p) w la n j obs' := by
        rintro ⟨obs', hobs'⟩; unfold HandlesAt at hobs'
        rw [hviews, Function.update_of_ne (Ne.symm hhj)] at hobs'
        have := congrArg List.length hobs'; simp at this
      rw [hostAt_succ_of_not cfg p w la n j hnot]
      exact ⟨M, hM, hM1⟩

/-- Every block `s` in `missing` at a non-sender `j ≠ cfg.sender` satisfies
`∃ M, rxMax = some M ∧ s ≤ M ∧ M < s + (p.cacheCap - 1)`. -/
theorem missing_within_nonSender (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R)
    (la : ℕ+) {j : H} (hj : j ≠ cfg.sender) (n : ℕ) :
    ∀ s ∈ (hostAt cfg p w la n j).missing,
      ∃ M, (hostAt cfg p w la n j).rxMax = some M ∧ s ≤ M ∧ M < s + (p.cacheCap - 1) := by
  induction n with
  | zero => exact fun s hs => absurd hs List.not_mem_nil
  | succ n ih =>
    obtain ⟨h, obs, st', hv, -, -, -, -, hv', -⟩ := coded_step (adaptiveCodedSolution cfg p) w la n
    have hviews : ((adaptiveCodedSolution cfg p).states w la (n + 1)).views
        = Function.update ((adaptiveCodedSolution cfg p).states w la n).views h
            (((adaptiveCodedSolution cfg p).states w la n).views h
              ++ [⟨(w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la n), obs⟩]) := by
      rw [hv', handle_views_eq, hv]
    by_cases hhj : h = j
    · subst hhj
      have hat : HandlesAt (adaptiveCodedSolution cfg p) w la n h obs := by
        unfold HandlesAt; rw [hviews, Function.update_self]
      rw [hostAt_succ cfg p w la hat]
      set st := hostAt cfg p w la n h
      set now := (w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la n)
      have hmiss0 : (if st.ticking then st else { st with epochStart := now }).missing
          = st.missing := by split_ifs <;> rfl
      have hrx0 : (if st.ticking then st else { st with epochStart := now }).rxMax
          = st.rxMax := by split_ifs <;> rfl
      unfold stepHost; dsimp only
      cases obs with
      | handed frames rep =>
        simpa [toObs, stepHanded, gateSends, hmiss0, hrx0] using ih
      | asked r outs rep =>
        simpa [toObs, stepAsked, gateSends, hmiss0, hrx0] using ih
      | timer =>
        dsimp only [toObs, stepTimer, gateSends]; rw [ite_eq_right hj]
        simpa [hmiss0, hrx0] using ih
      | received orig ct br stp =>
        dsimp only [toObs, stepReceived, gateSends]
        cases ct.1 with
        | ping _ =>
          dsimp only; split_ifs <;> simpa [hmiss0, hrx0] using ih
        | pong _ _ _ =>
          dsimp only [receivePong]; rw [ite_eq_right hj]; simpa [hmiss0, hrx0] using ih
        | edgeReport _ _ =>
          dsimp only; split_ifs <;> simpa [hmiss0, hrx0] using ih
        | sync _ =>
          dsimp only; rw [ite_eq_right hj]; unfold applySync; dsimp only
          split_ifs <;> simpa [hmiss0, hrx0] using ih
        | feedback _ _ _ =>
          dsimp only; rw [ite_eq_right hj]; simpa [hmiss0, hrx0] using ih
        | audio seq first cr tl fr inf =>
          dsimp only; rw [ite_eq_right hj]; dsimp only [receiveAudio]
          set st0 := if st.ticking then st else { st with epochStart := now }
          set stA := applySync
            { st0 with held := addHeld p.cacheCap st0.held (br.sort (· ≤ ·)) } inf
          have hmissA : stA.missing = st.missing := by
            dsimp only [stA, applySync]; split_ifs <;> exact hmiss0
          have hrxA : stA.rxMax = st.rxMax := by
            dsimp only [stA, applySync]; split_ifs <;> exact hrx0
          intro s hs
          obtain ⟨hs_open, hs_age⟩ := List.mem_filter.1 hs
          have hs_open' := mem_sortNat.1 hs_open
          obtain ⟨hs_app, -⟩ := List.mem_filter.1 hs_open'
          refine ⟨_, rfl, ?_, of_decide_eq_true hs_age⟩
          rcases List.mem_append.1 hs_app with hs_old | hs_gap
          · rw [hmissA] at hs_old
            obtain ⟨M, hM, hsM, -⟩ := ih s hs_old
            rw [hrxA, hM]; exact hsM.trans (le_max_right _ _)
          · obtain ⟨hs_rng, -⟩ := List.mem_filter.1 hs_gap
            rw [List.mem_range'_1] at hs_rng
            omega
    · have hnot : ¬ ∃ obs', HandlesAt (adaptiveCodedSolution cfg p) w la n j obs' := by
        rintro ⟨obs', hobs'⟩; unfold HandlesAt at hobs'
        rw [hviews, Function.update_of_ne (Ne.symm hhj)] at hobs'
        have := congrArg List.length hobs'; simp at this
      rw [hostAt_succ_of_not cfg p w la n j hnot]
      exact ih

/-- Backward persistence of sender cache entries: if `e ∈ cache(n₂)` with `e.1 = s` and
`w.source.handed s < eventTime n₁` with `n₁ ≤ n₂`, then `e ∈ cache(n₁)`. -/
theorem mem_sender_cache_earlier_of_mem (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (w : World H R) (la : ℕ+) (hs : w.sender = cfg.sender) {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂)
    {s : ℕ} (hlo : w.source.handed s < (adaptiveCodedSolution cfg p).eventTime w la n₁)
    {e : ℕ × ℕ × ℝ × ℝ}
    (he : e ∈ (hostAt cfg p w la n₂ cfg.sender).cache) (he1 : e.1 = s) :
    e ∈ (hostAt cfg p w la n₁ cfg.sender).cache := by
  induction n₂, hle using Nat.le_induction with
  | base => exact he
  | succ n hle_n ih =>
    refine ih ?_
    obtain ⟨h, obs, st', hv, -, -, -, -, hv', -, -, -, -, hhand, hnext, -⟩ :=
      coded_step (adaptiveCodedSolution cfg p) w la n
    have hviews : ((adaptiveCodedSolution cfg p).states w la (n + 1)).views
        = Function.update ((adaptiveCodedSolution cfg p).states w la n).views h
            (((adaptiveCodedSolution cfg p).states w la n).views h
              ++ [⟨(w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la n), obs⟩]) := by
      rw [hv', handle_views_eq, hv]
    by_cases hhs : h = cfg.sender
    · subst hhs
      have hat : HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender obs := by
        unfold HandlesAt; rw [hviews, Function.update_self]
      rw [hostAt_succ cfg p w la hat] at he
      set st := hostAt cfg p w la n cfg.sender
      set now := (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
      have hcache0 : (if st.ticking then st else { st with epochStart := now }).cache
          = st.cache := by split_ifs <;> rfl
      have hcap0 : (if st.ticking then st else { st with epochStart := now }).capCount
          = st.capCount := by split_ifs <;> rfl
      have haux : ∀ st0 : HostState H R ℝ, st0.cache = st.cache → st0.capCount = st.capCount →
          e ∈ (match toObs obs with
            | .handed frames rep => stepHanded cfg p cfg.sender st0 now frames rep
            | .asked r outs rep => stepAsked Nat.floor cfg p cfg.sender st0 now r outs rep
            | .received orig ct br stp =>
                stepReceived Nat.floor cfg p cfg.sender st0 now orig ct br stp
            | .timer => stepTimer cfg p cfg.sender st0 now).state.cache →
          e ∈ st.cache := by
        intro st0 hc0 hcc0 hmem
        cases hobs : obs with
        | handed frames rep =>
          rw [hobs] at hmem; dsimp only [toObs, stepHanded] at hmem
          by_cases hemp : (frames.map fun x => x).isEmpty = true
          · have hemp' : frames.isEmpty = true := by simpa using hemp
            simp only [hemp', ↓reduceIte] at hmem; rwa [hc0] at hmem
          · have hemp' : frames.isEmpty = false := by
              cases hfr : frames <;> simp [hfr] at hemp ⊢
            simp only [hemp', Bool.false_eq_true, ↓reduceIte, pushBounded] at hmem
            have he_app := List.mem_of_mem_drop hmem
            rcases List.mem_append.1 he_app with h_old | h_new
            · rwa [hc0] at h_old
            · exfalso
              have he_eq := List.mem_singleton.1 h_new
              have hs_eq : s = st.capCount := by rw [← he1, he_eq, hcc0]
              rcases hnext with ⟨b_h, hb_h, -, hhn0⟩ | ⟨-, hno⟩
              · obtain ⟨-, -, hht⟩ := hhand b_h hb_h
                have hcc := (hostAt_sender cfg p w la hs n).1
                have hsb : s = b_h := by rw [hs_eq, hcc, hhn0]
                have hmono := CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la hle_n
                rw [hsb, ← hht] at hlo; linarith
              · exact hno _ _ hobs
        | asked _ _ _ =>
          rw [hobs] at hmem; dsimp only [toObs, stepAsked] at hmem; rwa [hc0] at hmem
        | timer =>
          rw [hobs] at hmem; dsimp only [toObs, stepTimer] at hmem
          simp only [↓reduceIte] at hmem; rwa [hc0] at hmem
        | received orig ct br stp =>
          rw [hobs] at hmem; rcases ct with ⟨ct1, ct2⟩
          dsimp only [toObs, stepReceived] at hmem
          cases ct1 with
          | ping _ => dsimp only at hmem; split_ifs at hmem <;> rwa [hc0] at hmem
          | pong _ _ _ =>
            dsimp only [receivePong] at hmem; simp only [↓reduceIte] at hmem
            split at hmem <;> rwa [hc0] at hmem
          | edgeReport _ _ => dsimp only at hmem; split_ifs at hmem <;> rwa [hc0] at hmem
          | sync _ => dsimp only at hmem; simp only [↓reduceIte] at hmem; rwa [hc0] at hmem
          | audio _ _ _ _ _ _ =>
            dsimp only at hmem; simp only [↓reduceIte] at hmem; rwa [hc0] at hmem
          | feedback _ _ _ =>
            dsimp only at hmem; simp only [↓reduceIte] at hmem
            dsimp only [receiveFeedback] at hmem; rwa [hc0] at hmem
      rw [stepHost_cache_eq] at he
      exact haux (if st.ticking then st else { st with epochStart := now }) hcache0 hcap0 he
    · have hnot : ¬ ∃ obs', HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender obs' := by
        rintro ⟨obs', hobs'⟩; unfold HandlesAt at hobs'
        rw [hviews, Function.update_of_ne (Ne.symm hhs)] at hobs'
        have := congrArg List.length hobs'; simp at this
      rw [hostAt_succ_of_not cfg p w la n cfg.sender hnot] at he
      exact he

/-- **Trigger arrival forces `b ∈ missing` (`trigger_arrived_imp_mem_missing`):** if block `s_trig`
(`b < s_trig`) is sent at handover and arrives at `j` strictly before `n_fb`
(`eventTime n_fb ≤ pl.tCap b d + L`), and `b` is not held at `pl.tCap b d + L`, then
`b ∈ (hostAt ... n_fb j).missing`. -/
theorem trigger_arrived_imp_mem_missing [Countable H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L) (hj : j ≠ m.sender)
    (hj_rem : j ∈ (ToldConfig.ofTold m).remotes) {w : World H R} {la : ℕ+} {b s_trig : ℕ}
    {d : Draw H R} (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (hnot_held : ¬ blockHeldAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la
        (m.devBlockSize none) j (pl.tCap b d + L) b)
    (hb_lt : b < s_trig) {n_fb : ℕ}
    (hfb_le : (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n_fb
        ≤ pl.tCap b d + L)
    (hcan : CanSend (ToldConfig.ofTold m) p w la j s_trig)
    (hnlost : ¬ d.lost f m.sender j (w.source.handed s_trig)
        (handoverNumber f p la j s_trig d))
    (harr : d.observed f m.sender j (w.source.handed s_trig)
        (handoverNumber f p la j s_trig d)
      < (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n_fb) :
    b ∈ (hostAt (ToldConfig.ofTold m) p w la n_fb j).missing := by
  let cfg := ToldConfig.ofTold m
  have hd := hR.regular
  have hsh := hR.shaped
  have hcb_pos : 0 < cfg.capBlock := (capBlock_ofTold m) ▸ m.devBlockSize_pos none
  obtain ⟨n_s, l_s, first, cr, tgt, info, -, hget, ht_s, hnum_s⟩ :=
    handoverNumber_spec_cs hR hj_rem hcan
  have hdel : w.network.deliver m.sender j
      ((adaptiveCodedSolution cfg p).eventTime w la n_s)
      (((adaptiveCodedSolution cfg p).states w la n_s).sentCount m.sender j
        + countTo (sendsAt (adaptiveCodedSolution cfg p) w la n_s m.sender) l_s j)
      = some (d.observed f m.sender j (w.source.handed s_trig)
          (handoverNumber f p la j s_trig d)) := by
    rw [ht_s, hR.deliver]
    have hnum_eq : ((adaptiveCodedSolution cfg p).states w la n_s).sentCount m.sender j
        + countTo (sendsAt (adaptiveCodedSolution cfg p) w la n_s m.sender) l_s j
        = handoverNumber f p la j s_trig d := hnum_s.symm
    rw [hnum_eq]
    unfold Draw.delivery; simp only [hnlost, ↓reduceIte]
  obtain ⟨msg, hmsg_in, hmsg_arr, -, hmsg_dest, hmsg_cont⟩ :=
    inFlight_of_sendsAt (adaptiveCodedSolution cfg p) w la hget hdel
  have hauth : (CodedSend.fec (fecGroup p.fecK cfg.capBlock (s_trig / (p.fecK : ℕ)))
      (s_trig % (p.fecK : ℕ))).authorize
      (((adaptiveCodedSolution cfg p).states w la (n_s + 1)).held m.sender)
      = .fec (fecGroup p.fecK cfg.capBlock (s_trig / (p.fecK : ℕ))) (s_trig % (p.fecK : ℕ)) := by
    have hneeds : (fecGroup p.fecK cfg.capBlock (s_trig / (p.fecK : ℕ))).needs
          (s_trig % (p.fecK : ℕ))
        ⊆ ((adaptiveCodedSolution cfg p).states w la (n_s + 1)).held m.sender :=
      symbol_needs_held cfg p w la hR.sender hR.first n_s (List.mem_of_getElem? hget)
    unfold CodedSend.authorize; simp only [hneeds, ↓reduceIte]
  rw [hauth] at hmsg_cont
  obtain ⟨n_a, q_a, -, he_a, hq_a, ht_a⟩ :=
    inFlight_handled (adaptiveCodedSolution cfg p) w la hR.passes hmsg_in
  have hna_lt : n_a < n_fb := by
    by_contra hge
    have := CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la (not_lt.1 hge)
    linarith
  obtain ⟨br, stp, hat_a, hbr_a⟩ :=
    handlesAt_of_arrival (adaptiveCodedSolution cfg p) w la he_a hq_a
  rw [hmsg_dest, hmsg_cont] at hat_a
  have hs_br : s_trig * cfg.capBlock ∈ br := hbr_a p.fecK cfg.capBlock s_trig hcb_pos (by
    rw [hmsg_cont])
  obtain ⟨M, hM, hMs⟩ :=
    (receiver_not_missing_of_brought cfg p w la hj hcb_pos hat_a hs_br n_fb hna_lt).1
  have hM_lt : M < b + (p.cacheCap - 1) := by
    by_contra hMge; push Not at hMge
    obtain ⟨n_sM, n_aM, -, -, h1M, h2M, hhand_M, -, -, -⟩ :=
      rxMax_imp_delivered_from_sender_ge cfg p w la hR.sender hR.passes hj n_fb M hM
    have hM_time : w.source.handed M ≤ pl.tCap b d + L :=
      hhand_M.trans ((CodedSolution.eventTime_mono _ w la (h1M.trans h2M).le).trans hfb_le)
    have hcap_M : d.captureAt f ((M + 1) * m.devBlockSize none - 1) ≤ w.source.handed M := by
      have h0 := captureAt_add_le_readyAtM hd hsh (b := M) le_rfl
      rw [sub_self, mul_zero, add_zero] at h0
      rw [hR.handed M]; exact h0.trans (readyAtM_le hsh M)
    have hbs := m.devBlockSize_pos none
    have hidx_le : b * m.devBlockSize none + (p.cacheCap - 1) * m.devBlockSize none
        ≤ (M + 1) * m.devBlockSize none - 1 := by
      have h2 := Nat.mul_le_mul_right (m.devBlockSize none) hMge
      have h3 : (M + 1) * m.devBlockSize none = M * m.devBlockSize none + m.devBlockSize none := by
        ring
      rw [Nat.add_mul] at h2; omega
    have hidx_le0 : b * m.devBlockSize none ≤ (M + 1) * m.devBlockSize none - 1 := by omega
    have hdev := (hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
      (div_le_div_of_nonneg_right (Nat.cast_le.2 hidx_le0) m.rate_pos.le)).1
    have hgap_ge : (((p.cacheCap - 1) * m.devBlockSize none : ℕ) : ℝ) / m.rate
        ≤ (((M + 1) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate
          - ((b * m.devBlockSize none : ℕ) : ℝ) / m.rate := by
      rw [← sub_div, ← Nat.cast_sub hidx_le0]
      exact div_le_div_of_nonneg_right (Nat.cast_le.2 (by omega)) m.rate_pos.le
    have hsc := mul_le_mul_of_nonneg_left hgap_ge (Real.exp_pos (-m.clockTolerance)).le
    have htcap_eq : pl.tCap b d = d.captureAt f (b * m.devBlockSize none) := by
      unfold WifiArqPlan.tCap; exact Draw.captureAtM_eq hd _
    unfold Draw.captureAt at hcap_M htcap_eq
    linarith [pl.hcache_cap, pl.hτ_can]
  have hnot_held_fb : ¬ Finset.Ico (b * cfg.capBlock) ((b + 1) * cfg.capBlock)
      ⊆ ((adaptiveCodedSolution cfg p).states w la n_fb).held j := fun hsub => by
    refine hnot_held fun x hx => ⟨n_fb, hfb_le, ?_⟩
    rw [← capBlock_ofTold m] at hx
    exact codedSolution_held_mono (adaptiveCodedSolution cfg p) w la j (Nat.le_succ n_fb)
      (hsub hx)
  exact mem_missing_of_not_held cfg p w la n_fb hj (Nat.sub_le _ _)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => le_rfl) hM (by omega) hM_lt hnot_held_fb

/-- **Block `b` cached and fresh throughout `[u_{z_0}, tCap b + L]` (`b_mem_cache_fresh_at`):**
when block `b` is kept (`brings b ≠ []`), `CaptureOrigin` holds at `b` with error `≤ pl.e_orig`,
`readyAtM f b d ≤ captureAt((b+1)*bs - 1) + pl.τ_can`, and `w.source.handed b < eventTime n ≤
pl.tCap b d + L`, then block `b` is in `m.sender`'s cache at step `n` with
`read(n) - capRead ≤ p.maxLat`. -/
theorem b_mem_cache_fresh_at {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L) (hcap : 0 < p.cacheCap)
    {d : Draw H R} {w : World H R} {la : ℕ+} {b : ℕ}
    (hB : Builds m f d w) (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (hkept : w.source.brings b ≠ []) (horig : CaptureOrigin m w p.devWin pl.e_orig b)
    {n : ℕ}
    (hlo : w.source.handed b < (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n)
    (hhi : (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n ≤ pl.tCap b d + L) :
    ∃ e ∈ (hostAt (ToldConfig.ofTold m) p w la n m.sender).cache,
      e.1 = b
      ∧ (w.clock m.sender).read ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n)
          - e.2.2.1 ≤ p.maxLat := by
  let cfg := ToldConfig.ofTold m
  have hd := hR.regular
  have hsh := hR.shaped
  have hb_lt_hn : b < ((adaptiveCodedSolution cfg p).states w la n).handedNext := by
    obtain ⟨n_hb, hat_hb, ht_hb, hcc_hb⟩ := handover_step cfg p w la hR.sender hR.passes b
    have hlt_n : n_hb < n := by
      by_contra hge
      have := CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la (not_lt.1 hge)
      linarith
    have hhn_eq : ((adaptiveCodedSolution cfg p).states w la n_hb).handedNext = b := by
      rw [← (hostAt_sender cfg p w la hR.sender n_hb).1, hcc_hb]
    obtain ⟨h_s, obs_s, st', hv, -, -, -, -, hv', -, -, -, -, -, hnext_s, -⟩ :=
      coded_step (adaptiveCodedSolution cfg p) w la n_hb
    have hviews : ((adaptiveCodedSolution cfg p).states w la (n_hb + 1)).views
        = Function.update ((adaptiveCodedSolution cfg p).states w la n_hb).views h_s
            (((adaptiveCodedSolution cfg p).states w la n_hb).views h_s
              ++ [⟨(w.clock h_s).read ((adaptiveCodedSolution cfg p).eventTime w la n_hb),
                obs_s⟩]) := by
      rw [hv', handle_views_eq, hv]
    have h1 := congrFun hviews cfg.sender
    rw [hat_hb] at h1
    have hhs : h_s = cfg.sender := by
      by_contra hne
      rw [Function.update_of_ne (Ne.symm hne)] at h1
      have := congrArg List.length h1; simp at this
    subst hhs; rw [Function.update_self] at h1
    have hobs_eq : obs_s = .handed ((w.source.brings b).map fun k => (k, w.target k))
        (w.source.reported b) :=
      (Event.mk.inj (List.singleton_injective (List.append_cancel_left h1))).2.symm
    have hhn_succ : ((adaptiveCodedSolution cfg p).states w la (n_hb + 1)).handedNext = b + 1 := by
      rcases hnext_s with ⟨c, -, hhn1, hhn0⟩ | ⟨-, hno⟩
      · omega
      · exact absurd hobs_eq (hno _ _)
    have hmono_b : b + 1 ≤ ((adaptiveCodedSolution cfg p).states w la n).handedNext := by
      rw [← hhn_succ]
      exact handedNext_mono (adaptiveCodedSolution cfg p) w la (Nat.succ_le_of_lt hlt_n)
    omega
  have hhn_le : ((adaptiveCodedSolution cfg p).states w la n).handedNext ≤ b + p.cacheCap := by
    by_contra hgt; push Not at hgt
    obtain ⟨n_hi, -, ht_hi, hcc_hi⟩ :=
      handover_step cfg p w la hR.sender hR.passes (b + (p.cacheCap - 1))
    have hnhi_lt : n_hi < n := by
      by_contra hge
      have h1 : ((adaptiveCodedSolution cfg p).states w la n).handedNext
          ≤ ((adaptiveCodedSolution cfg p).states w la n_hi).handedNext :=
        handedNext_mono (adaptiveCodedSolution cfg p) w la (not_lt.1 hge)
      have h2 : ((adaptiveCodedSolution cfg p).states w la n_hi).handedNext
          = b + (p.cacheCap - 1) := by
        rw [← (hostAt_sender cfg p w la hR.sender n_hi).1, hcc_hi]
      omega
    have hhand_le : w.source.handed (b + (p.cacheCap - 1))
        ≤ (adaptiveCodedSolution cfg p).eventTime w la n :=
      ht_hi ▸ CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la hnhi_lt.le
    have hcap_hi : d.captureAt f ((b + (p.cacheCap - 1) + 1) * m.devBlockSize none - 1)
        ≤ w.source.handed (b + (p.cacheCap - 1)) := by
      have h0 := captureAt_add_le_readyAtM hd hsh (b := b + (p.cacheCap - 1)) le_rfl
      rw [sub_self, mul_zero, add_zero] at h0
      rw [hR.handed]; exact h0.trans (readyAtM_le hsh _)
    have hbs := m.devBlockSize_pos none
    have hidx_le : b * m.devBlockSize none
        ≤ (b + (p.cacheCap - 1) + 1) * m.devBlockSize none - 1 := by
      have h1 : (b + (p.cacheCap - 1) + 1) * m.devBlockSize none
          = b * m.devBlockSize none + (p.cacheCap - 1 + 1) * m.devBlockSize none := by ring
      have : 1 ≤ (p.cacheCap - 1 + 1) * m.devBlockSize none := by nlinarith
      omega
    have hdev := (hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
      (div_le_div_of_nonneg_right (Nat.cast_le.2 hidx_le) m.rate_pos.le)).1
    have hgap_ge : (((p.cacheCap - 1) * m.devBlockSize none : ℕ) : ℝ) / m.rate
        ≤ (((b + (p.cacheCap - 1) + 1) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate
          - ((b * m.devBlockSize none : ℕ) : ℝ) / m.rate := by
      rw [← sub_div, ← Nat.cast_sub hidx_le]
      have h1 : (b + (p.cacheCap - 1) + 1) * m.devBlockSize none
          = b * m.devBlockSize none + (p.cacheCap - 1) * m.devBlockSize none
            + m.devBlockSize none := by ring
      exact div_le_div_of_nonneg_right (Nat.cast_le.2 (by omega)) m.rate_pos.le
    have hsc := mul_le_mul_of_nonneg_left hgap_ge (Real.exp_pos (-m.clockTolerance)).le
    have htcap_eq : pl.tCap b d = d.captureAt f (b * m.devBlockSize none) := by
      unfold WifiArqPlan.tCap; exact Draw.captureAtM_eq hd _
    unfold Draw.captureAt at hcap_hi htcap_eq
    linarith [pl.hcache_cap, pl.hτ_can]
  obtain ⟨e, he_mem, he1⟩ :=
    mem_sender_cache_of_handed cfg p w la hR.sender hcap hkept n hb_lt_hn hhn_le
  have herr := cache_capRead_of_captureOrigin hB p la horig n e he_mem he1
  have hcap_src : w.source.capture (w.source.first b)
      = d.captureAt f (b * m.devBlockSize none) := by
    rw [hB.toDevices.capture_first b]
    have hclk_inj : Function.Injective (d.reading f m.sender) := fun a c hac => by
      have hsm : StrictMono (d.reading f m.sender) := fun x y hxy => by
        have := (WifiArqPlan.hostClock_diff_bounds (f := f) hd m.sender hxy.le).1
        linarith [mul_pos (Real.exp_pos (-m.clockTolerance)) (sub_pos.2 hxy)]
      exact hsm.injective hac
    have hdev_inj : Function.Injective (d.deviceReading f none) :=
      (clockAdvance_strictMono (hd.device_continuous none)).injective
    have hcap0 : w.source.capture 0 = d.captureAt f 0 := by
      apply hclk_inj
      have h1 := hB.capture_start
      rw [hB.sender_eq, hB.clock] at h1
      have h2 : d.captureAt f 0 = d.timeOf f m.sender f.captureStart := by
        apply hdev_inj
        have h0 := deviceReading_captureAt hd 0
        simp only [Nat.cast_zero, zero_div, add_zero] at h0; exact h0
      rw [h2, hd.reading_timeOf]; exact h1
    apply hdev_inj
    have h1 := hB.capture (b * m.devBlockSize none)
    rw [hcap0] at h1
    have h2 := deviceReading_captureAt hd (b * m.devBlockSize none)
    have h0 := deviceReading_captureAt hd 0
    simp only [Nat.cast_zero, zero_div, add_zero] at h0
    linarith
  rw [hcap_src] at herr
  have htcap_eq : pl.tCap b d = d.captureAt f (b * m.devBlockSize none) := by
    unfold WifiArqPlan.tCap; exact Draw.captureAtM_eq hd _
  have hcap_le_hand : d.captureAt f (b * m.devBlockSize none) ≤ w.source.handed b := by
    have hbs := m.devBlockSize_pos none
    have hle_i : b * m.devBlockSize none ≤ (b + 1) * m.devBlockSize none - 1 := by
      have : (b + 1) * m.devBlockSize none = b * m.devBlockSize none + m.devBlockSize none := by
        ring
      omega
    have h1 : d.captureAt f (b * m.devBlockSize none)
        ≤ d.captureAt f ((b + 1) * m.devBlockSize none - 1) := by
      have hsm : StrictMono (d.deviceReading f none) :=
        clockAdvance_strictMono (hd.device_continuous none)
      refine hsm.le_iff_le.1 ?_
      rw [deviceReading_captureAt hd, deviceReading_captureAt hd]
      linarith [div_le_div_of_nonneg_right (Nat.cast_le.2 hle_i) m.rate_pos.le]
    have h0 := captureAt_add_le_readyAtM hd hsh (b := b) le_rfl
    rw [sub_self, mul_zero, add_zero] at h0
    rw [hR.handed]; exact (h1.trans h0).trans (readyAtM_le hsh b)
  have hclk := (WifiArqPlan.hostClock_diff_bounds (f := f) hd m.sender
    (hcap_le_hand.trans hlo.le)).2
  rw [← hR.clock, ← hR.clock] at hclk
  have hdt : (adaptiveCodedSolution cfg p).eventTime w la n
      - d.captureAt f (b * m.devBlockSize none) ≤ L := by rw [htcap_eq] at hhi; linarith
  have hsc := mul_le_mul_of_nonneg_left hdt (Real.exp_pos m.clockTolerance).le
  exact ⟨e, he_mem, he1, by linarith [(abs_le.1 herr).1, pl.hcache_lat]⟩

omit [DecidableEq H] in
/-- Propagation lower bound on any regular draw: `s + split i j * rtt i j ≤ observed f i j s q`. -/
theorem observed_ge_split {m : Told H R} {f : Member m} {d : Draw H R}
    (hd : d.Regular f) (i j : H) (s : Time) (q : ℕ) :
    s + d.split i j * f.roundTrip i j ≤ d.observed f i j s q := by
  have hlv : s ≤ d.leaves i s := by unfold Draw.leaves; linarith [backlog_nonneg (d.hostPaused i) s]
  have hrel : d.leaves i s ≤ d.released i j s := by
    unfold Draw.released; linarith [backlog_nonneg (d.linkPaused i j) (d.leaves i s)]
  have hjs_nn : 0 ≤ 1 + (if 0 < GenerativeWorld.backlog (d.mediumStorm i) (d.leaves i s)
        then f.stormJitterFactor i j else 0)
      + (if 0 < GenerativeWorld.backlog d.channelStorm (d.channelTime f i s)
        then f.channelJitterFactor i j else 0) := by
    have h1 : 0 ≤ if 0 < GenerativeWorld.backlog (d.mediumStorm i) (d.leaves i s)
        then f.stormJitterFactor i j else 0 := by
      split_ifs; exacts [f.stormJitterFactor_nonneg i j, le_rfl]
    have h2 : 0 ≤ if 0 < GenerativeWorld.backlog d.channelStorm (d.channelTime f i s)
        then f.channelJitterFactor i j else 0 := by
      split_ifs; exacts [f.channelJitterFactor_nonneg i j, le_rfl]
    linarith
  have hsm_nn : 0 ≤ f.stormCoupling i j
      * GenerativeWorld.backlog (d.mediumStorm i) (d.leaves i s) :=
    mul_nonneg (f.stormCoupling_nonneg i j) (backlog_nonneg _ _)
  have hcs_nn : 0 ≤ f.channelCoupling i j
      * GenerativeWorld.backlog d.channelStorm (d.channelTime f i s) :=
    mul_nonneg (f.channelCoupling_nonneg i j) (backlog_nonneg _ _)
  have hjm_nn : 0 ≤ (1 + (if 0 < GenerativeWorld.backlog (d.mediumStorm i) (d.leaves i s)
        then f.stormJitterFactor i j else 0)
      + (if 0 < GenerativeWorld.backlog d.channelStorm (d.channelTime f i s)
        then f.channelJitterFactor i j else 0)) * d.jitter i j (d.released i j s) :=
    mul_nonneg hjs_nn (by unfold Draw.jitter; exact hd.jitter_nonneg i j _)
  have htx_nn : 0 ≤ d.txJitter i (d.leaves i s) := by
    unfold Draw.txJitter; exact hd.txJitter_nonneg i _
  have hpkt_nn := hd.pktJitter_nonneg i j q
  have hrx_nn : 0 ≤ d.rxJitter j (d.arrivesAtRx f i j s q) := by
    unfold Draw.rxJitter; exact hd.rxJitter_nonneg j _
  have hhp_nn := backlog_nonneg (d.hostPaused j) (d.reaches f i j s q)
  have h1 : d.released i j s + d.split i j * f.roundTrip i j ≤ d.arrivesAtRx f i j s q := by
    unfold Draw.arrivesAtRx; dsimp only; linarith
  have h2 : d.arrivesAtRx f i j s q ≤ d.reaches f i j s q := by unfold Draw.reaches; linarith
  have h3 : d.reaches f i j s q ≤ d.observed f i j s q := by unfold Draw.observed; linarith
  linarith

/-- Strengthened `mem_coded_sendAll_inFlight` recording origin, destination, delivery, contents. -/
theorem mem_coded_sendAll_inFlight_full {Msg : Type} (w : World H R) (h : H) (t : Time)
    (held : Finset ℕ) :
    ∀ (sends : List (H × Msg × CodedSend)) (st : CodedState H R Msg)
      {msg : InFlight H (Msg × CodedSend)}, msg ∈ (st.sendAll w h t held sends).inFlight →
      msg ∈ st.inFlight
        ∨ ∃ s ∈ sends, msg.origin = h ∧ msg.destination = s.1
            ∧ (∃ q, w.network.deliver h s.1 t q = some msg.arrival)
            ∧ msg.contents = (s.2.1, s.2.2.authorize held)
  | [], _, _, hm => Or.inl hm
  | x :: l, st, msg, hm => by
    rcases mem_coded_sendAll_inFlight_full w h t held l
      (st.send w h t x.1 x.2.1 (x.2.2.authorize held)) hm with h1 | ⟨s, hs, hrest⟩
    · simp only [CodedState.send] at h1
      split at h1
      · rename_i a ha
        rcases List.mem_append.1 h1 with h1 | h1
        · exact Or.inl h1
        · rw [List.mem_singleton.1 h1]
          exact Or.inr ⟨x, List.mem_cons_self, rfl, rfl, ⟨_, ha⟩, rfl⟩
      · exact Or.inl h1
    · exact Or.inr ⟨s, List.mem_cons_of_mem _ hs, hrest⟩

/-- Control sends from `handlerOutcome` never carry `.audio` payloads. -/
theorem handlerOutcome_ctrl_not_audio (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (e : HostEvent H R ℝ) :
    ∀ c ∈ (handlerOutcome cfg p h st e).ctrl,
      ∀ seq first cr tl fr inf, c.2 ≠ .audio seq first cr tl fr inf := by
  intro c hc seq first cr tl fr inf
  unfold handlerOutcome at hc; dsimp only at hc
  set st0 := if st.ticking then st else { st with epochStart := e.reading }
  cases hobs : e.obs with
  | handed _ _ => simp [hobs, stepHanded] at hc
  | asked _ _ _ => simp [hobs, stepAsked] at hc
  | timer =>
    simp only [hobs, stepTimer] at hc
    by_cases hhs : h = cfg.sender
    · rw [ite_eq_left hhs] at hc
      rcases List.mem_append.1 hc with hc | hc
      · rcases List.mem_append.1 hc with hc | hc
        · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hc; intro h0; cases h0
        · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hc; intro h0; cases h0
      · obtain ⟨d', -, hx⟩ := List.mem_filterMap.1 hc
        cases hpd : st0.pend d' with
        | none => simp only [hpd, Option.map_none] at hx; cases hx
        | some x =>
          simp only [hpd, Option.map_some, Option.some.injEq] at hx
          rw [← hx]; intro h0; cases h0
    · rw [ite_eq_right hhs] at hc
      rcases List.mem_append.1 hc with hc | hc
      · rcases List.mem_append.1 hc with hc | hc
        · rcases List.mem_append.1 hc with hc | hc
          · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hc; intro h0; cases h0
          · by_cases hrdy : st0.ready = true
            · rw [ite_eq_left hrdy] at hc
              obtain ⟨d', -, hx⟩ := List.mem_filterMap.1 hc
              by_cases hds : d' = cfg.sender
              · rw [ite_eq_left hds] at hx; cases hx
              · rw [ite_eq_right hds] at hx
                cases hpe : peerEdge p e.reading (st0.probes d') with
                | none => simp only [hpe, Option.map_none] at hx; cases hx
                | some _ =>
                  simp only [hpe, Option.map_some, Option.some.injEq] at hx
                  rw [← hx]; intro h0; cases h0
            · rw [ite_eq_right hrdy] at hc; cases hc
        · split_ifs at hc
          · cases hc
          · rw [List.mem_singleton.1 hc]; intro h0; cases h0
      · obtain ⟨d', -, hx⟩ := List.mem_filterMap.1 hc
        cases hpd : st0.pend d' with
        | none => simp only [hpd, Option.map_none] at hx; cases hx
        | some x =>
          simp only [hpd, Option.map_some, Option.some.injEq] at hx
          rw [← hx]; intro h0; cases h0
  | received orig ct br stp =>
    simp only [hobs, stepReceived] at hc
    cases ct with
    | ping _ => simp at hc
    | pong _ _ _ =>
      unfold receivePong at hc; dsimp only at hc
      by_cases hhs : h = cfg.sender
      · simp only [hhs, ↓reduceIte] at hc
        cases hpe : peerEdge p e.reading _ with
        | none => rw [hpe] at hc; cases hc
        | some _ =>
          rw [hpe] at hc; dsimp only at hc
          split_ifs at hc
          · rw [List.mem_singleton.1 hc]; intro h0; cases h0
          · cases hc
      · simp only [hhs, ↓reduceIte] at hc; cases hc
    | edgeReport _ _ => dsimp only at hc; split_ifs at hc <;> cases hc
    | sync _ => simp at hc
    | audio _ _ _ _ _ _ =>
      dsimp only at hc; split_ifs at hc
      · cases hc
      · simp [receiveAudio] at hc
    | feedback _ _ _ => dsimp only at hc; split_ifs at hc <;> cases hc

/-- Sender-only `.audio` emission shape on a `RunOfDraw`: every `.audio` entry in `inFlight`
originates from `cfg.sender`, carries an authorized `.fec` symbol (either systematic `seq % k` or
parity `(seq + 1) % k = 0 ∧ k ≤ idx`), delivered from a send at time `t_send ≥ handed seq`. -/
theorem inFlight_audio_symbol_props {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {w : World H R} {la : ℕ+} {d : Draw H R}
    (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d) (n : ℕ) :
    ∀ msg ∈ ((adaptiveCodedSolution (ToldConfig.ofTold m) p).states w la n).inFlight,
      ∀ seq first cr tl fr inf, msg.contents.1 = .audio seq first cr tl fr inf →
        msg.origin = (ToldConfig.ofTold m).sender
        ∧ (∃ idx, msg.contents.2
              = .fec (fecGroup p.fecK (ToldConfig.ofTold m).capBlock (seq / (p.fecK : ℕ))) idx
            ∧ (idx = seq % (p.fecK : ℕ)
                ∨ ((seq + 1) % (p.fecK : ℕ) = 0 ∧ (p.fecK : ℕ) ≤ idx)))
        ∧ ∃ t_send q, w.source.handed seq ≤ t_send
            ∧ w.network.deliver (ToldConfig.ofTold m).sender msg.destination t_send q
                = some msg.arrival := by
  let cfg := ToldConfig.ofTold m
  change ∀ msg ∈ ((adaptiveCodedSolution cfg p).states w la n).inFlight,
      ∀ seq first cr tl fr inf, msg.contents.1 = .audio seq first cr tl fr inf →
        msg.origin = cfg.sender
        ∧ (∃ idx, msg.contents.2 = .fec (fecGroup p.fecK cfg.capBlock (seq / (p.fecK : ℕ))) idx
            ∧ (idx = seq % (p.fecK : ℕ)
                ∨ ((seq + 1) % (p.fecK : ℕ) = 0 ∧ (p.fecK : ℕ) ≤ idx)))
        ∧ ∃ t_send q, w.source.handed seq ≤ t_send
            ∧ w.network.deliver cfg.sender msg.destination t_send q = some msg.arrival
  induction n with
  | zero => exact fun msg hmsg => absurd hmsg List.not_mem_nil
  | succ n ih =>
    obtain ⟨h, obs, st', hv, -, -, -, -, hv', -, hh', -, hf, hhand, hnext, hsub, -⟩ :=
      coded_step (adaptiveCodedSolution cfg p) w la n
    have hviews : ((adaptiveCodedSolution cfg p).states w la (n + 1)).views
        = Function.update ((adaptiveCodedSolution cfg p).states w la n).views h
            (((adaptiveCodedSolution cfg p).states w la n).views h
              ++ [⟨(w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la n), obs⟩]) := by
      rw [hv', handle_views_eq, hv]
    intro msg hmsg seq first cr tl fr inf hcont1
    rw [hf] at hmsg
    rcases mem_coded_sendAll_inFlight_full w h _ _ _ _ hmsg with
      h1 | ⟨s, hs_s, horig, hdest, hdel, hc⟩
    · exact ih msg (hsub msg h1) seq first cr tl fr inf hcont1
    · rw [adaptiveCodedSolution_append] at hs_s
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs_s
      have hcand := mem_handlerCands_of_mem_sends hx
      unfold handlerCands at hcand
      have hhc1 : msg.contents.1 = x.2.1 := congrArg Prod.fst hc
      have hhc2 : msg.contents.2 = (codedSendOf p.fecK cfg.capBlock x.2.2).authorize _ :=
        congrArg Prod.snd hc
      rcases List.mem_append.1 hcand with h1 | h2
      · by_cases hhs : h = cfg.sender
        · subst hhs
          rw [ite_eq_left rfl] at h1
          obtain ⟨a, ha, ha_eq⟩ := List.mem_map.1 h1
          have hmsg_eq : a.2.1 = .audio seq first cr tl fr inf := by
            have : x.2.1 = a.2.1 := by rw [← ha_eq]
            exact this.symm.trans (hhc1.symm.trans hcont1)
          have hsym_a : (a.2.2.1 = seq / (p.fecK : ℕ)
              ∧ (a.2.2.2 = seq % (p.fecK : ℕ)
                  ∨ ((seq + 1) % (p.fecK : ℕ) = 0 ∧ (p.fecK : ℕ) ≤ a.2.2.2)))
              ∧ w.source.handed seq ≤ (adaptiveCodedSolution cfg p).eventTime w la n := by
            set e_ev : HostEvent H R ℝ :=
              ⟨(w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n),
                toObs obs⟩
            set st_s := runHost Nat.floor Int.floor cfg p cfg.sender
              ((st'.views cfg.sender).map toHostEvent)
            have hst_eq : st_s = hostAt cfg p w la n cfg.sender := by
              dsimp only [st_s, hostAt]; rw [hv]
            have hcap0 :
                (if st_s.ticking then st_s else { st_s with epochStart := e_ev.reading }).capCount
                = st_s.capCount := by split_ifs <;> rfl
            have hcache0 :
                (if st_s.ticking then st_s else { st_s with epochStart := e_ev.reading }).cache
                = st_s.cache := by split_ifs <;> rfl
            change a ∈ (handlerOutcome cfg p cfg.sender st_s e_ev).audio at ha
            unfold handlerOutcome at ha; dsimp only [e_ev] at ha
            generalize hst0_eq :
              (if st_s.ticking then st_s else { st_s with epochStart := e_ev.reading }) = st0
              at ha hcap0 hcache0
            cases hobs : obs with
            | handed frames rep =>
              rw [hobs] at ha; dsimp only [toObs, stepHanded] at ha
              obtain ⟨dst, -, hdst⟩ := List.mem_flatMap.1 ha
              by_cases hlost : (frames.map fun k => k).isEmpty = true
              · have hlost' : frames.isEmpty = true := by simpa using hlost
                simp only [hlost', ↓reduceIte] at hdst; cases hdst
              · have hlost' : frames.isEmpty = false := by simpa using hlost
                simp only [hlost', Bool.false_eq_true, ↓reduceIte] at hdst
                have hhand_seq : st0.capCount = seq →
                    w.source.handed seq ≤ (adaptiveCodedSolution cfg p).eventTime w la n := by
                  intro hseq
                  rcases hnext with ⟨b_h, hb_h, -, hhn0⟩ | ⟨-, hno⟩
                  · obtain ⟨-, -, hht⟩ := hhand b_h hb_h
                    have hcc : st_s.capCount
                        = ((adaptiveCodedSolution cfg p).states w la n).handedNext := by
                      rw [hst_eq]; exact (hostAt_sender cfg p w la hR.sender n).1
                    have hsb : seq = b_h := by rw [← hseq, hcap0, hcc, hhn0]
                    rw [hsb, hht]
                  · exact absurd hobs (hno _ _)
                rcases List.mem_cons.1 hdst with rfl | hpar
                · injection hmsg_eq with hseq
                  exact ⟨⟨by rw [hseq], Or.inl (by rw [hseq])⟩, hhand_seq hseq⟩
                · split_ifs at hpar with hgrp
                  · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hpar
                    injection hmsg_eq with hseq
                    exact ⟨⟨by rw [hseq], Or.inr ⟨by rw [← hseq]; exact hgrp.1,
                      Nat.le_add_right _ _⟩⟩, hhand_seq hseq⟩
                  · cases hpar
            | asked _ _ _ => rw [hobs] at ha; dsimp only [toObs, stepAsked] at ha; cases ha
            | timer =>
              rw [hobs] at ha; dsimp only [toObs, stepTimer] at ha
              simp only [↓reduceIte] at ha; cases ha
            | received orig contents br stp =>
              rw [hobs] at ha; rcases contents with ⟨ct1, ct2⟩
              dsimp only [toObs, stepReceived] at ha
              cases ct1 with
              | ping _ => split_ifs at ha <;> cases ha
              | pong _ _ _ => cases ha
              | sync _ => cases ha
              | edgeReport _ _ => dsimp only at ha; split_ifs at ha <;> cases ha
              | audio _ _ _ _ _ _ => simp only [↓reduceIte] at ha; cases ha
              | feedback ep miss stats =>
                simp only [↓reduceIte] at ha
                obtain ⟨e_c, he_c, info_c, heq_a⟩ :=
                  receiveFeedback_audio_mem cfg p orig _ e_ev.reading ep miss stats ha
                have hmsg_ec :
                    (Msg.audio e_c.1 e_c.2.1 e_c.2.2.1 e_c.2.2.2 false info_c : Msg H R ℝ)
                    = .audio seq first cr tl fr inf := by
                  rw [← hmsg_eq, heq_a]
                injection hmsg_ec with hbr_eq; subst hbr_eq
                refine ⟨⟨by rw [heq_a], Or.inl (by rw [heq_a])⟩, ?_⟩
                have he_c' : e_c ∈ (hostAt cfg p w la n cfg.sender).cache := by
                  rw [← hst_eq, ← hcache0]; exact he_c
                have hseq_lt : e_c.1
                    < ((adaptiveCodedSolution cfg p).states w la n).handedNext :=
                  (hostAt_sender cfg p w la hR.sender n).2 e_c he_c'
                obtain ⟨n_seq, -, ht_seq, hcc_seq⟩ :=
                  handover_step cfg p w la hR.sender hR.passes e_c.1
                have hnseq_le : n_seq ≤ n := by
                  by_contra hgt
                  have h1 : ((adaptiveCodedSolution cfg p).states w la n).handedNext
                      ≤ ((adaptiveCodedSolution cfg p).states w la n_seq).handedNext :=
                    handedNext_mono (adaptiveCodedSolution cfg p) w la (not_le.1 hgt).le
                  have h2 : ((adaptiveCodedSolution cfg p).states w la n_seq).handedNext
                      = e_c.1 := by
                    rw [← (hostAt_sender cfg p w la hR.sender n_seq).1, hcc_seq]
                  omega
                exact ht_seq ▸ CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la
                  hnseq_le
          -- Show `authorize` does not drop the symbol via `symbol_needs_held`.
          have hs_sendsAt : (x.1, x.2.1, codedSendOf p.fecK cfg.capBlock x.2.2)
              ∈ sendsAt (adaptiveCodedSolution cfg p) w la n cfg.sender := by
            have hsends_eq : sendsAt (adaptiveCodedSolution cfg p) w la n cfg.sender
                = ((adaptiveCodedSolution cfg p) cfg.sender
                    (st'.views cfg.sender ++ [⟨(w.clock cfg.sender).read
                      ((adaptiveCodedSolution cfg p).eventTime w la n), obs⟩])).sends := by
              simp only [sendsAt, hviews, Function.update_self, hv, List.length_append,
                List.length_singleton, Nat.add_eq_left, one_ne_zero, ↓reduceIte]
            rw [hsends_eq, adaptiveCodedSolution_append]
            exact List.mem_map.2 ⟨x, hx, rfl⟩
          have hneeds := symbol_needs_held cfg p w la hR.sender hR.first n hs_sendsAt
          have hheld_eq : ((adaptiveCodedSolution cfg p).states w la (n + 1)).held cfg.sender
              = st'.held cfg.sender ∪ obs.frames := by
            rw [hh', CodedState.handle_held]; simp
          rw [hheld_eq] at hneeds
          rw [← ha_eq] at hhc2 hneeds
          have hneeds' : (fecGroup p.fecK cfg.capBlock a.2.2.1).needs a.2.2.2
              ⊆ st'.held cfg.sender ∪ obs.frames := hneeds
          dsimp only [codedSendOf] at hhc2
          unfold CodedSend.authorize at hhc2
          simp only [hneeds', ↓reduceIte] at hhc2
          refine ⟨horig, ⟨a.2.2.2, ?_, hsym_a.1.2⟩,
            (adaptiveCodedSolution cfg p).eventTime w la n, ?_⟩
          · rw [hhc2, hsym_a.1.1]
          · obtain ⟨q, hq⟩ := hdel
            exact ⟨q, hsym_a.2, hdest ▸ hq⟩
        · rw [ite_eq_right hhs, List.map_nil] at h1; cases h1
      · obtain ⟨c, hc_mem, hc_eq⟩ := List.mem_map.1 h2
        have hmsg_eq : c.2 = .audio seq first cr tl fr inf := by
          have : x.2.1 = c.2 := by rw [← hc_eq]
          exact this.symm.trans (hhc1.symm.trans hcont1)
        exact absurd hmsg_eq
          (handlerOutcome_ctrl_not_audio cfg p h _ _ c hc_mem seq first cr tl fr inf)

/-- Any frame `x` in `(fecGroup k bs g).recovered S` implies its full block `x / bs` is contained
in `(fecGroup k bs g).recovered S`. -/
theorem fecGroup_recovered_block_subset (k : ℕ+) {bs g : ℕ} (_hbs : 0 < bs) (S : Finset ℕ)
    {x : ℕ} (hx : x ∈ (fecGroup k bs g).recovered S) :
    Finset.Ico ((x / bs) * bs) (((x / bs) + 1) * bs) ⊆ (fecGroup k bs g).recovered S := by
  have hdiv : ∀ b', x ∈ Finset.Ico (b' * bs) ((b' + 1) * bs) → x / bs = b' := fun b' hx' => by
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hx'
    exact Nat.div_eq_of_lt_le h1 (by linarith)
  unfold FecGroup.recovered at hx ⊢
  split_ifs at hx ⊢ with hk
  · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hx
    have hxd : x / bs = g * (k : ℕ) + (i : ℕ) := hdiv _ hi
    rw [hxd]
    exact Finset.subset_biUnion_of_mem (fecGroup k bs g).blockFrames (Finset.mem_univ i)
  · obtain ⟨i, hiS, hi⟩ := Finset.mem_biUnion.1 hx
    have hik : i < (k : ℕ) := (Finset.mem_filter.1 hiS).2
    simp only [FecGroup.needs, fecGroup, hik, ↓reduceDIte] at hi
    have hxd : x / bs = g * (k : ℕ) + i := hdiv _ hi
    rw [hxd]
    intro y hy
    refine Finset.mem_biUnion.2 ⟨i, hiS, ?_⟩
    simp only [FecGroup.needs, fecGroup, hik, ↓reduceDIte]
    exact hy

/-- **Parity-overtake extraction (`rxMax_eq_missing_imp_parity_arrived`):** if at step `n_fb`
receiver `j ≠ m.sender` has `rxMax = some s` AND `s ∈ missing`, then `(s + 1) % fecK = 0` and a
parity symbol `(s / fecK, idx_p)` (`fecK ≤ idx_p`) arrived at `j` at some step `n_p < n_fb` with
`capAt((s + 1) * bs - 1) + split * rtt ≤ eventTime n_p`. -/
theorem rxMax_eq_missing_imp_parity_arrived {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} (hj : j ≠ m.sender) {w : World H R} {la : ℕ+} {d : Draw H R}
    (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d) {n_fb s : ℕ}
    (hM : (hostAt (ToldConfig.ofTold m) p w la n_fb j).rxMax = some s)
    (hmiss : s ∈ (hostAt (ToldConfig.ofTold m) p w la n_fb j).missing) :
    (s + 1) % (p.fecK : ℕ) = 0 ∧ (p.fecK : ℕ) - 1 ≤ s
      ∧ ∃ n_p < n_fb, ∃ q_p msg_p idx_p,
          earliest (((adaptiveCodedSolution (ToldConfig.ofTold m) p).states w la n_p).toState.key w)
            ((adaptiveCodedSolution (ToldConfig.ofTold m) p).states w la n_p).toState.due
            = some (.arrival q_p)
          ∧ ((adaptiveCodedSolution (ToldConfig.ofTold m) p).states w la n_p).inFlight[q_p]?
              = some msg_p
          ∧ msg_p.destination = j
          ∧ msg_p.contents.2
              = .fec (fecGroup p.fecK (ToldConfig.ofTold m).capBlock (s / (p.fecK : ℕ))) idx_p
          ∧ (p.fecK : ℕ) ≤ idx_p
          ∧ d.captureAt f ((s + 1) * m.devBlockSize none - 1)
              + d.split m.sender j * f.roundTrip m.sender j
              ≤ (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n_p := by
  let cfg := ToldConfig.ofTold m
  have hd := hR.regular
  have hsh := hR.shaped
  have hcb_pos : 0 < cfg.capBlock := (capBlock_ofTold m) ▸ m.devBlockSize_pos none
  have hnot_held_fb : ¬ Finset.Ico (s * cfg.capBlock) ((s + 1) * cfg.capBlock)
      ⊆ ((adaptiveCodedSolution cfg p).states w la n_fb).held j :=
    mem_missing_imp_not_held_step cfg p w la hR.sender hcb_pos hj n_fb hmiss
  -- Find the first step `n_0 ≤ n_fb` where `rxMax = some s`.
  have hex : ∃ k, (hostAt cfg p w la k j).rxMax = some s := ⟨n_fb, hM⟩
  let n_0 := Nat.find hex
  have hn0_eq : (hostAt cfg p w la n_0 j).rxMax = some s := Nat.find_spec hex
  have hn0_le : n_0 ≤ n_fb := Nat.find_min' hex hM
  have hn0_pos : 0 < n_0 := by
    by_contra h0; push Not at h0
    have hz : n_0 = 0 := Nat.eq_zero_of_le_zero h0
    rw [hz] at hn0_eq; cases hn0_eq
  let n_p := n_0 - 1
  have hnp_succ : n_p + 1 = n_0 := Nat.sub_add_cancel hn0_pos
  have hnp_lt : n_p < n_fb := by omega
  have hnp_ne : (hostAt cfg p w la n_p j).rxMax ≠ some s :=
    Nat.find_min hex (by omega : n_p < n_0)
  obtain ⟨h, obs, st', hv, -, -, -, -, hv', -⟩ := coded_step (adaptiveCodedSolution cfg p) w la n_p
  have hviews : ((adaptiveCodedSolution cfg p).states w la (n_p + 1)).views
      = Function.update ((adaptiveCodedSolution cfg p).states w la n_p).views h
          (((adaptiveCodedSolution cfg p).states w la n_p).views h
            ++ [⟨(w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la n_p), obs⟩]) := by
    rw [hv', handle_views_eq, hv]
  have hhj : h = j := by
    by_contra hne
    have hnot : ¬ ∃ obs', HandlesAt (adaptiveCodedSolution cfg p) w la n_p j obs' := by
      rintro ⟨obs', hobs'⟩; unfold HandlesAt at hobs'
      rw [hviews, Function.update_of_ne (Ne.symm hne)] at hobs'
      have := congrArg List.length hobs'; simp at this
    rw [← hnp_succ, hostAt_succ_of_not cfg p w la n_p j hnot] at hn0_eq
    exact hnp_ne hn0_eq
  subst hhj
  have hat : HandlesAt (adaptiveCodedSolution cfg p) w la n_p h obs := by
    unfold HandlesAt; rw [hviews, Function.update_self]
  rw [← hnp_succ, hostAt_succ cfg p w la hat] at hn0_eq
  set st := hostAt cfg p w la n_p h
  set now := (w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la n_p)
  have hrx0 : (if st.ticking then st else { st with epochStart := now }).rxMax = st.rxMax := by
    split_ifs <;> rfl
  rw [stepHost_rxMax_eq] at hn0_eq
  unfold handlerOutcome at hn0_eq; dsimp only at hn0_eq
  generalize hst0_eq : (if st.ticking then st else { st with epochStart := now }) = st0
    at hrx0 hn0_eq
  have hj' : h ≠ cfg.sender := hj
  cases hobs : obs with
  | handed _ _ =>
    rw [hobs] at hn0_eq; dsimp only [toObs, stepHanded] at hn0_eq
    exact absurd (hrx0.symm.trans hn0_eq) hnp_ne
  | asked _ _ _ =>
    rw [hobs] at hn0_eq; dsimp only [toObs, stepAsked] at hn0_eq
    exact absurd (hrx0.symm.trans hn0_eq) hnp_ne
  | timer =>
    rw [hobs] at hn0_eq; dsimp only [toObs, stepTimer] at hn0_eq
    simp only [hj', ↓reduceIte] at hn0_eq
    exact absurd (hrx0.symm.trans hn0_eq) hnp_ne
  | received orig ct br stp =>
    rw [hobs] at hn0_eq hat
    dsimp only [toObs, stepReceived] at hn0_eq
    cases hct1 : ct.1 with
    | ping _ =>
      rw [hct1] at hn0_eq; dsimp only at hn0_eq
      split_ifs at hn0_eq <;> exact absurd (hrx0.symm.trans hn0_eq) hnp_ne
    | pong _ _ _ =>
      rw [hct1] at hn0_eq; unfold receivePong at hn0_eq; dsimp only at hn0_eq
      simp only [hj', ↓reduceIte] at hn0_eq; exact absurd (hrx0.symm.trans hn0_eq) hnp_ne
    | edgeReport _ _ =>
      rw [hct1] at hn0_eq; dsimp only at hn0_eq
      split_ifs at hn0_eq <;> exact absurd (hrx0.symm.trans hn0_eq) hnp_ne
    | sync _ =>
      rw [hct1] at hn0_eq; dsimp only at hn0_eq; simp only [hj', ↓reduceIte] at hn0_eq
      unfold applySync at hn0_eq; dsimp only at hn0_eq
      split_ifs at hn0_eq <;> exact absurd (hrx0.symm.trans hn0_eq) hnp_ne
    | feedback _ _ _ =>
      rw [hct1] at hn0_eq; dsimp only at hn0_eq; simp only [hj', ↓reduceIte] at hn0_eq
      exact absurd (hrx0.symm.trans hn0_eq) hnp_ne
    | audio seq first cr tl fr inf =>
      rw [hct1] at hn0_eq; dsimp only at hn0_eq; simp only [hj', ↓reduceIte] at hn0_eq
      dsimp only [receiveAudio] at hn0_eq
      have hrxA : (applySync
          { st0 with held := addHeld p.cacheCap st0.held (br.sort (· ≤ ·)) } inf).rxMax
          = st.rxMax := by
        unfold applySync; dsimp only; split_ifs <;> exact hrx0
      rw [hrxA] at hn0_eq
      have htop : max (((br.sort (· ≤ ·)).map fun n => n / cfg.capBlock).dedup.foldl max seq)
          (st.rxMax.getD (((br.sort (· ≤ ·)).map fun n => n / cfg.capBlock).dedup.foldl max seq))
          = s := Option.some.inj hn0_eq
      -- Extract the arrival message `msg_p` and its FEC properties.
      obtain ⟨q_p, msg_p, he_p, hq_p, hdest_p, hct_p, hbr_p, ht_p⟩ :=
        handlesAt_received_imp_arrival hat
      have hmsg_mem : msg_p ∈ ((adaptiveCodedSolution cfg p).states w la n_p).inFlight :=
        List.mem_of_getElem? hq_p
      have hct1_p : msg_p.contents.1 = .audio seq first cr tl fr inf := by rw [hct_p, hct1]
      obtain ⟨-, ⟨idx_p, hsym_p, hidx_cases⟩, t_send, q_del, hhand_le, hdel_p⟩ :=
        inFlight_audio_symbol_props hR n_p msg_p hmsg_mem seq first cr tl fr inf hct1_p
      -- Show `s ∉ broughtBlocks` (otherwise `msg_p` would bring the full block `s`).
      have hs_not_br : s ∉ ((br.sort (· ≤ ·)).map fun n => n / cfg.capBlock).dedup := by
        intro hs_mem
        obtain ⟨x, hx_sort, hx_div⟩ := List.mem_map.1 (List.mem_dedup.1 hs_mem)
        have hx_br : x ∈ br := (Finset.mem_sort _).1 hx_sort
        rw [hbr_p, CodedState.brought, hsym_p] at hx_br
        have hsub_br := fecGroup_recovered_block_subset p.fecK hcb_pos _ hx_br
        rw [hx_div] at hsub_br
        have hsub_step : Finset.Ico (s * cfg.capBlock) ((s + 1) * cfg.capBlock)
            ⊆ ((adaptiveCodedSolution cfg p).states w la (n_p + 1)).held h := by
          intro y hy
          have hy_obs : y ∈ (Observation.received (R := R) orig ct br stp).frames := by
            rw [hbr_p, CodedState.brought, hsym_p]; exact hsub_br hy
          obtain ⟨h', obs', st'', hv'', -, -, -, -, hv''', -, hh''', -⟩ :=
            coded_step (adaptiveCodedSolution cfg p) w la n_p
          have hvw : ((adaptiveCodedSolution cfg p).states w la (n_p + 1)).views
              = Function.update ((adaptiveCodedSolution cfg p).states w la n_p).views h'
                  (((adaptiveCodedSolution cfg p).states w la n_p).views h'
                    ++ [⟨(w.clock h').read ((adaptiveCodedSolution cfg p).eventTime w la n_p),
                      obs'⟩]) := by
            rw [hv''', handle_views_eq, hv'']
          have h1 := congrFun hvw h
          rw [hat] at h1
          have hh'h : h' = h := by
            by_contra hne
            rw [Function.update_of_ne (Ne.symm hne)] at h1
            have := congrArg List.length h1; simp at this
          subst hh'h; rw [Function.update_self] at h1
          have hobs_eq : obs' = .received orig ct br stp :=
            (Event.mk.inj (List.singleton_injective (List.append_cancel_left h1))).2.symm
          rw [hh''', CodedState.handle_held, hobs_eq]
          simp only [↓reduceIte]
          exact Finset.mem_union_right _ hy_obs
        exact hnot_held_fb (hsub_step.trans
          (codedSolution_held_mono (adaptiveCodedSolution cfg p) w la h (by omega)))
      -- Deduce `maxBrought = s` and therefore `seq = s`.
      set L_b := ((br.sort (· ≤ ·)).map fun n => n / cfg.capBlock).dedup
      have hmax_eq : L_b.foldl max seq = s := by
        cases hrx_p : st.rxMax with
        | none => rw [hrx_p] at htop; simpa using htop
        | some M_p =>
          rw [hrx_p] at htop; dsimp only [Option.getD] at htop
          have hMp_ne : M_p ≠ s := fun h0 => hnp_ne (hrx_p.trans (congrArg some h0))
          omega
      have hfold_mem : ∀ (l : List ℕ) (a : ℕ), l.foldl max a = a ∨ l.foldl max a ∈ l := by
        intro l; induction l with
        | nil => intro a; exact Or.inl rfl
        | cons y ys ihl =>
          intro a; rw [List.foldl_cons]
          rcases ihl (max a y) with h1 | h2
          · rw [h1]; rcases max_choice a y with h | h
            · exact Or.inl h
            · rw [h]; exact Or.inr List.mem_cons_self
          · exact Or.inr (List.mem_cons_of_mem y h2)
      have hseq_eq : seq = s := by
        rcases hfold_mem L_b seq with h1 | h2
        · exact h1.symm.trans hmax_eq
        · rw [hmax_eq] at h2; exact absurd h2 hs_not_br
      subst seq
      -- Rule out systematic `idx_p = s % k` (which would recover block `s`).
      have hpar : (s + 1) % (p.fecK : ℕ) = 0 ∧ (p.fecK : ℕ) ≤ idx_p := by
        rcases hidx_cases with hsys | hpar
        · exfalso
          have hsub := codedState_blockFrames_subset_held_of_arrival (adaptiveCodedSolution cfg p)
            w la p.fecK cfg.capBlock s n_p q_p msg_p (s % (p.fecK : ℕ)) he_p hq_p
            (by rw [hsym_p, hsys]) (Or.inl rfl) (N := n_fb) (by omega)
          rw [hdest_p] at hsub
          exact hnot_held_fb hsub
        · exact hpar
      -- Lower bound `eventTime n_p` from `w.source.handed s ≤ t_send` and `deliver`.
      have hcap_le : d.captureAt f ((s + 1) * m.devBlockSize none - 1)
          + d.split m.sender h * f.roundTrip m.sender h
          ≤ (adaptiveCodedSolution cfg p).eventTime w la n_p := by
        rw [hdest_p, hR.deliver] at hdel_p
        unfold Draw.delivery at hdel_p
        by_cases hlost : d.lost f (ToldConfig.ofTold m).sender h t_send q_del
        · simp only [hlost, ↓reduceIte] at hdel_p; cases hdel_p
        · simp only [hlost, ↓reduceIte] at hdel_p
          have harr_eq : msg_p.arrival = d.observed f m.sender h t_send q_del :=
            (Option.some.inj hdel_p).symm
          have hobs_ge := observed_ge_split hd m.sender h t_send q_del
          have hcap_hand : d.captureAt f ((s + 1) * m.devBlockSize none - 1)
              ≤ w.source.handed s := by
            have h0 := captureAt_add_le_readyAtM hd hsh (b := s) le_rfl
            rw [sub_self, mul_zero, add_zero] at h0
            rw [hR.handed s]; exact h0.trans (readyAtM_le hsh s)
          linarith
      have hkle : (p.fecK : ℕ) - 1 ≤ s := by
        have hkpos := p.fecK.pos
        have hdvd : (p.fecK : ℕ) ∣ s + 1 := Nat.dvd_of_mod_eq_zero hpar.1
        have hle1 : (p.fecK : ℕ) ≤ s + 1 := Nat.le_of_dvd (Nat.succ_pos s) hdvd
        omega
      exact ⟨hpar.1, hkle, n_p, hnp_lt, q_p, msg_p, idx_p, he_p, hq_p, hdest_p, hsym_p,
        hpar.2, hcap_le⟩

/-- **Complete `U` decomposition (`mem_U_cases`):** for any block `s < b` that appears in
`AliveCache(n, n_fb)` at some tick `z' ≥ z_*` (`eventTime n ∈ [u_{z'}, u_{z'} + D_rev]`),
EITHER `s ∈ AliveAt pl w la b d (z_* - 1)` (at most `pl.Q_th - 1` blocks total),
OR (`sTrig (-(k_busy : ℤ) - 1) ≤ s ∨ u_{z_* - 1} ≤ w.source.handed s`) AND either:
- (normal case) block `s` failed to arrive before `u_{nextGrid s}`, OR
- (MDS-FEC parity-overtake case) `(s + 1) % p.fecK = 0`, `p.fecK - 1 ≤ s`,
  `capAt(s) + split * rtt ≤ u_{nextGrid s - 1}`, AND at least one of the `p.fecK - 1` earlier
  blocks `s' = s - r` (`1 ≤ r < p.fecK`) failed to arrive before `u_{nextGrid s - 1}`. -/
theorem mem_U_cases [Countable H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L) (htick : 0 < p.tick) (hj : j ≠ m.sender)
    (hj_rem : j ∈ (ToldConfig.ofTold m).remotes)
    {w : World H R} {la : ℕ+} {b : ℕ} {d : Draw H R}
    (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    {k_busy : ℕ} {z' : ℤ} (hz' : pl.z0 b d - (k_busy : ℤ) ≤ z')
    {n n_fb : ℕ}
    (hfb_time : (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n_fb
      = d.timeOf f j ((z' : ℝ) * p.tick))
    (hn_lo : d.timeOf f j ((z' : ℝ) * p.tick)
      ≤ (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n)
    {s : ℕ} (hs_lt : s < b)
    (hs_miss : s ∈ (hostAt (ToldConfig.ofTold m) p w la n_fb j).missing)
    (hs_cache : ∃ e ∈ (hostAt (ToldConfig.ofTold m) p w la n m.sender).cache,
      e.1 = s
      ∧ (w.clock m.sender).read ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n)
          - e.2.2.1 ≤ p.maxLat) :
    s ∈ AliveAt pl w la b d (pl.z0 b d - (k_busy : ℤ) - 1)
      ∨ ((pl.sTrig b (-(k_busy : ℤ) - 1) d ≤ s
            ∨ pl.gridTime b (-(k_busy : ℤ) - 1) d ≤ w.source.handed s)
          ∧ ((¬ CanSend (ToldConfig.ofTold m) p w la j s
                ∨ d.lost f m.sender j (w.source.handed s) (handoverNumber f p la j s d)
                ∨ d.timeOf f j ((pl.nextGrid s d : ℝ) * p.tick)
                    ≤ d.observed f m.sender j (w.source.handed s)
                        (handoverNumber f p la j s d))
              ∨ ((s + 1) % (p.fecK : ℕ) = 0 ∧ (p.fecK : ℕ) - 1 ≤ s
                  ∧ d.captureAt f ((s + 1) * m.devBlockSize none - 1)
                      + d.split m.sender j * f.roundTrip m.sender j
                      ≤ d.timeOf f j (((pl.nextGrid s d - 1 : ℤ) : ℝ) * p.tick)
                  ∧ ∃ r, 1 ≤ r ∧ r < (p.fecK : ℕ)
                      ∧ (¬ CanSend (ToldConfig.ofTold m) p w la j (s - r)
                          ∨ d.lost f m.sender j (w.source.handed (s - r))
                              (handoverNumber f p la j (s - r) d)
                          ∨ d.timeOf f j (((pl.nextGrid s d - 1 : ℤ) : ℝ) * p.tick)
                              ≤ d.observed f m.sender j (w.source.handed (s - r))
                                  (handoverNumber f p la j (s - r) d))))) := by
  let cfg := ToldConfig.ofTold m
  have hd := hR.regular
  have hsh := hR.shaped
  have hcb_pos : 0 < cfg.capBlock := (capBlock_ofTold m) ▸ m.devBlockSize_pos none
  have hgrid_step : ∀ a c : ℤ, a < c →
      pl.tickLo ≤ d.timeOf f j ((c : ℝ) * p.tick) - d.timeOf f j ((a : ℝ) * p.tick) := by
    intro a c hac
    have h1 := (pl.gridTime_diff_bounds htick hd b (k₁ := a - pl.z0 b d)
      (k₂ := c - pl.z0 b d) (by omega)).1
    unfold WifiArqPlan.gridTime at h1
    rw [Draw.timeOfM_eq hd, Draw.timeOfM_eq hd] at h1
    have hca : (1 : ℝ) ≤ (((c - pl.z0 b d) - (a - pl.z0 b d) : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (1 : ℤ) ≤ (c - pl.z0 b d) - (a - pl.z0 b d))
    have heq1 : pl.z0 b d + (a - pl.z0 b d) = a := by ring
    have heq2 : pl.z0 b d + (c - pl.z0 b d) = c := by ring
    rw [heq1, heq2] at h1
    have htk0 : 0 < pl.tickLo := mul_pos (Real.exp_pos _) htick
    nlinarith
  have hgrid_mono : ∀ a c : ℤ, a ≤ c →
      d.timeOf f j ((a : ℝ) * p.tick) ≤ d.timeOf f j ((c : ℝ) * p.tick) := by
    intro a c hac
    rcases eq_or_lt_of_le hac with rfl | hlt
    · exact le_rfl
    · have := hgrid_step a c hlt
      have htk0 : 0 < pl.tickLo := mul_pos (Real.exp_pos _) htick
      linarith
  set z_prev : ℤ := pl.z0 b d - (k_busy : ℤ) - 1
  have hzprev_lt : z_prev < z' := by omega
  have huprev_eq : pl.gridTime b (-(k_busy : ℤ) - 1) d = d.timeOf f j ((z_prev : ℝ) * p.tick) := by
    unfold WifiArqPlan.gridTime
    rw [Draw.timeOfM_eq hd]
    have : pl.z0 b d + (-(k_busy : ℤ) - 1) = z_prev := by dsimp only [z_prev]; ring
    rw [this]
  have huprev_step : pl.tickLo
      ≤ d.timeOf f j ((z' : ℝ) * p.tick) - d.timeOf f j ((z_prev : ℝ) * p.tick) :=
    hgrid_step z_prev z' hzprev_lt
  have htk0 : 0 < pl.tickLo := mul_pos (Real.exp_pos _) htick
  -- Split on whether `s` was already old and handed over strictly before `u_{z_prev}`.
  by_cases hold : pl.sTrig b (-(k_busy : ℤ) - 1) d ≤ s
      ∨ pl.gridTime b (-(k_busy : ℤ) - 1) d ≤ w.source.handed s
  · right; refine ⟨hold, ?_⟩
    by_cases hnorm : ¬ CanSend cfg p w la j s
        ∨ d.lost f m.sender j (w.source.handed s) (handoverNumber f p la j s d)
        ∨ d.timeOf f j ((pl.nextGrid s d : ℝ) * p.tick)
            ≤ d.observed f m.sender j (w.source.handed s) (handoverNumber f p la j s d)
    · exact Or.inl hnorm
    · -- Block `s`'s systematic packet arrived before `u_{nextGrid s}`!
      right
      push Not at hnorm
      obtain ⟨hcan_s, hnlost_s, harr_s⟩ := hnorm
      -- Helper: any kept block `u` with `¬ lost` and `observed < T` arrives with systematic symbol
      -- at some step `n_a` with `eventTime n_a = observed`.
      have hsys_arr : ∀ u, CanSend cfg p w la j u →
          ¬ d.lost f m.sender j (w.source.handed u) (handoverNumber f p la j u d) →
          ∃ n_a q_a msg_a,
            earliest (((adaptiveCodedSolution cfg p).states w la n_a).toState.key w)
              ((adaptiveCodedSolution cfg p).states w la n_a).toState.due = some (.arrival q_a)
            ∧ ((adaptiveCodedSolution cfg p).states w la n_a).inFlight[q_a]? = some msg_a
            ∧ msg_a.destination = j
            ∧ msg_a.contents.2
                = .fec (fecGroup p.fecK cfg.capBlock (u / (p.fecK : ℕ))) (u % (p.fecK : ℕ))
            ∧ (adaptiveCodedSolution cfg p).eventTime w la n_a
                = d.observed f m.sender j (w.source.handed u) (handoverNumber f p la j u d) := by
        intro u hcan_u hnlost_u
        obtain ⟨n_u, l_u, first, cr, tgt, info, -, hget_u, ht_u, hnum_u⟩ :=
          handoverNumber_spec_cs hR hj_rem hcan_u
        have hdel_u : w.network.deliver m.sender j
            ((adaptiveCodedSolution cfg p).eventTime w la n_u)
            (((adaptiveCodedSolution cfg p).states w la n_u).sentCount m.sender j
              + countTo (sendsAt (adaptiveCodedSolution cfg p) w la n_u m.sender) l_u j)
            = some (d.observed f m.sender j (w.source.handed u)
                (handoverNumber f p la j u d)) := by
          rw [ht_u, hR.deliver]
          have : ((adaptiveCodedSolution cfg p).states w la n_u).sentCount m.sender j
              + countTo (sendsAt (adaptiveCodedSolution cfg p) w la n_u m.sender) l_u j
              = handoverNumber f p la j u d := hnum_u.symm
          rw [this]; unfold Draw.delivery; simp only [hnlost_u, ↓reduceIte]
        obtain ⟨msg_u, hmsg_in, hmsg_arr, -, hmsg_dest, hmsg_cont⟩ :=
          inFlight_of_sendsAt (adaptiveCodedSolution cfg p) w la hget_u hdel_u
        have hneeds : (fecGroup p.fecK cfg.capBlock (u / (p.fecK : ℕ))).needs (u % (p.fecK : ℕ))
            ⊆ ((adaptiveCodedSolution cfg p).states w la (n_u + 1)).held m.sender :=
          symbol_needs_held cfg p w la hR.sender hR.first n_u (List.mem_of_getElem? hget_u)
        have hauth : (CodedSend.fec (fecGroup p.fecK cfg.capBlock (u / (p.fecK : ℕ)))
            (u % (p.fecK : ℕ))).authorize
            (((adaptiveCodedSolution cfg p).states w la (n_u + 1)).held m.sender)
            = .fec (fecGroup p.fecK cfg.capBlock (u / (p.fecK : ℕ))) (u % (p.fecK : ℕ)) := by
          unfold CodedSend.authorize; simp only [hneeds, ↓reduceIte]
        rw [hauth] at hmsg_cont
        obtain ⟨n_a, q_a, -, he_a, hq_a, ht_a⟩ :=
          inFlight_handled (adaptiveCodedSolution cfg p) w la hR.passes hmsg_in
        exact ⟨n_a, q_a, msg_u, he_a, hq_a, hmsg_dest, congrArg Prod.snd hmsg_cont,
          ht_a.trans hmsg_arr⟩
      have hnot_held_fb : ¬ Finset.Ico (s * cfg.capBlock) ((s + 1) * cfg.capBlock)
          ⊆ ((adaptiveCodedSolution cfg p).states w la n_fb).held j :=
        mem_missing_imp_not_held_step cfg p w la hR.sender hcb_pos hj n_fb hs_miss
      -- Rule out `nextGrid s ≤ z'`, since then `s` itself arrived before `n_fb`!
      have hz'_lt : z' < pl.nextGrid s d := by
        by_contra hge; push Not at hge
        obtain ⟨n_a, q_a, msg_a, he_a, hq_a, hdest_a, hsym_a, ht_a⟩ := hsys_arr s hcan_s hnlost_s
        have hna_lt : n_a < n_fb := by
          by_contra hge_n
          have h1 := CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la
            (not_lt.1 hge_n)
          have h2 := hgrid_mono (pl.nextGrid s d) z' hge
          linarith
        have hsub := codedState_blockFrames_subset_held_of_arrival (adaptiveCodedSolution cfg p)
          w la p.fecK cfg.capBlock s n_a q_a msg_a (s % (p.fecK : ℕ)) he_a hq_a hsym_a
          (Or.inl rfl) (N := n_fb) (by omega)
        rw [hdest_a] at hsub
        exact hnot_held_fb hsub
      -- Extract `M` with `rxMax(n_fb) = some M` and `s ≤ M`, and rule out `s < M`.
      obtain ⟨M, hM, hsM, -⟩ := missing_within_nonSender cfg p w la hj n_fb s hs_miss
      have hM_eq : M = s := by
        by_contra hne
        have hs1M : s + 1 ≤ M := by omega
        obtain ⟨n_sM, n_aM, l_M, -, h1M, h2M, hhand_M, -, -, hdel_M⟩ :=
          rxMax_imp_delivered_from_sender_ge cfg p w la hR.sender hR.passes hj n_fb M hM
        have hcap_s1 : d.captureAt f ((s + 2) * m.devBlockSize none - 1) ≤ w.source.handed M := by
          have hbs := m.devBlockSize_pos none
          have hidx : (s + 2) * m.devBlockSize none - 1 ≤ (M + 1) * m.devBlockSize none - 1 := by
            have := Nat.mul_le_mul_right (m.devBlockSize none) (show s + 2 ≤ M + 1 by omega)
            omega
          have hsm_d : StrictMono (d.deviceReading f none) :=
            clockAdvance_strictMono (hd.device_continuous none)
          have h1 : d.captureAt f ((s + 2) * m.devBlockSize none - 1)
              ≤ d.captureAt f ((M + 1) * m.devBlockSize none - 1) := by
            refine hsm_d.le_iff_le.1 ?_
            rw [deviceReading_captureAt hd, deviceReading_captureAt hd]
            linarith [div_le_div_of_nonneg_right (Nat.cast_le.2 hidx) m.rate_pos.le]
          have h0 := captureAt_add_le_readyAtM hd hsh (b := M) le_rfl
          rw [sub_self, mul_zero, add_zero] at h0
          rw [hR.handed M]; exact (h1.trans h0).trans (readyAtM_le hsh M)
        rw [hR.deliver] at hdel_M; unfold Draw.delivery at hdel_M
        by_cases hlost_M : d.lost f cfg.sender j
            ((adaptiveCodedSolution cfg p).eventTime w la n_sM)
            (numberAt (adaptiveCodedSolution cfg p) w la cfg.sender j n_sM l_M)
        · simp only [hlost_M, ↓reduceIte] at hdel_M; cases hdel_M
        · simp only [hlost_M, ↓reduceIte] at hdel_M
          have harr_M : (adaptiveCodedSolution cfg p).eventTime w la n_aM
              = d.observed f m.sender j ((adaptiveCodedSolution cfg p).eventTime w la n_sM)
                  (numberAt (adaptiveCodedSolution cfg p) w la cfg.sender j n_sM l_M) :=
            (Option.some.inj hdel_M).symm
          have hobs_M := observed_ge_split hd m.sender j
            ((adaptiveCodedSolution cfg p).eventTime w la n_sM)
            (numberAt (adaptiveCodedSolution cfg p) w la cfg.sender j n_sM l_M)
          have hfb_ge : (adaptiveCodedSolution cfg p).eventTime w la n_aM
              ≤ d.timeOf f j ((z' : ℝ) * p.tick) :=
            hfb_time ▸ CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la h2M.le
          have hzm1 : d.timeOf f j ((z' : ℝ) * p.tick)
              ≤ d.timeOf f j (((pl.nextGrid s d - 1 : ℤ) : ℝ) * p.tick) :=
            hgrid_mono z' (pl.nextGrid s d - 1) (by omega)
          have hbr := (pl.nextGrid_bracket htick hj hd hsh s).1
          linarith
      subst M
      -- Apply parity-overtake extraction!
      obtain ⟨hmod, hkle, n_p, hnp_lt, q_p, msg_p, idx_p, he_p, hq_p, hdest_p, hsym_p, hidx_ge,
        hcap_np⟩ := rxMax_eq_missing_imp_parity_arrived hj hR hM hs_miss
      have hnp_le_fb : (adaptiveCodedSolution cfg p).eventTime w la n_p
          ≤ d.timeOf f j ((z' : ℝ) * p.tick) :=
        hfb_time ▸ CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la hnp_lt.le
      -- Force `z' = nextGrid s - 1` using `2 * blkHi < tickLo`!
      have hz'_eq : z' = pl.nextGrid s d - 1 := by
        by_contra hne
        have hle2 : z' < pl.nextGrid s d - 1 := by omega
        have hstep_z := hgrid_step z' (pl.nextGrid s d - 1) hle2
        have hblk_diff := (captureAt_blockEnd_diff_bounds hd (s₁ := s) (s₂ := s + 1) (by omega)).2
        have h2blk := pl.h2blk_lt_tick
        have hblk_pos : 0 < ((m.devBlockSize none : ℝ) / m.rate) :=
          div_pos (by exact_mod_cast m.devBlockSize_pos none) m.rate_pos
        have hexp_pos : 0 < Real.exp m.clockTolerance := Real.exp_pos _
        have hbr1 := (pl.nextGrid_bracket htick hj hd hsh s).1
        have h1blk : d.captureAt f ((s + 2) * m.devBlockSize none - 1)
            - d.captureAt f ((s + 1) * m.devBlockSize none - 1) < pl.tickLo := by
          unfold WifiArqPlan.tickLo
          have hs1 : s + 1 - s = 1 := by omega
          rw [hs1, Nat.cast_one, one_mul] at hblk_diff
          have : (s + 1 + 1) = s + 2 := by omega
          rw [this] at hblk_diff
          nlinarith
        linarith
      have hcap_le_u : d.captureAt f ((s + 1) * m.devBlockSize none - 1)
          + d.split m.sender j * f.roundTrip m.sender j
          ≤ d.timeOf f j (((pl.nextGrid s d - 1 : ℤ) : ℝ) * p.tick) := by
        rw [← hz'_eq]; exact hcap_np.trans hnp_le_fb
      refine ⟨hmod, hkle, hcap_le_u, ?_⟩
      -- If all `k - 1` earlier blocks `s - r` (`1 ≤ r < k`) arrived before `u_{nextGrid s - 1}`,
      -- MDS-FEC recovers `s` before `n_fb` via `block_held_of_arrivals`, contradiction!
      by_contra hall; push Not at hall
      let k : ℕ := p.fecK
      let S : Finset ℕ := insert idx_p (Finset.range (k - 1))
      have hidx_not_mem : idx_p ∉ Finset.range (k - 1) := by
        rw [Finset.mem_range]; omega
      have hScard : k ≤ S.card := by
        rw [Finset.card_insert_of_notMem hidx_not_mem, Finset.card_range]
        have := p.fecK.pos; omega
      have hgrp_eq : ∀ i < k - 1,
          let r := (k - 1) - i
          1 ≤ r ∧ r < k ∧ (s - r) / k = s / k ∧ (s - r) % k = i := by
        intro i hi
        have hkpos : 0 < k := p.fecK.pos
        obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
        have hq' : s + 1 = k * q := hq
        have hq0 : q ≠ 0 := fun h0 => by rw [h0] at hq'; omega
        obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq0
        have hs_eq : s = k * q' + (k - 1) := by rw [Nat.mul_succ] at hq'; omega
        have hsr : s - ((k - 1) - i) = k * q' + i := by omega
        have hsdiv : s / k = q' := by
          rw [hs_eq, Nat.mul_add_div hkpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
        refine ⟨by omega, by omega, ?_, ?_⟩
        · rw [hsr, hsdiv, Nat.mul_add_div hkpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
        · rw [hsr, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      -- Build the `n_arr, q_arr, msg_arr` witnesses on `S` via `Classical.choose`.
      have hwit : ∀ idx ∈ S, ∃ n_a q_a msg_a,
          n_a < n_fb
          ∧ earliest (((adaptiveCodedSolution cfg p).states w la n_a).toState.key w)
              ((adaptiveCodedSolution cfg p).states w la n_a).toState.due = some (.arrival q_a)
          ∧ ((adaptiveCodedSolution cfg p).states w la n_a).inFlight[q_a]? = some msg_a
          ∧ msg_a.destination = j
          ∧ msg_a.contents.2 = .fec (fecGroup p.fecK cfg.capBlock (s / (p.fecK : ℕ))) idx := by
        intro idx hidx
        rcases Finset.mem_insert.1 hidx with rfl | hmem
        · exact ⟨n_p, q_p, msg_p, hnp_lt, he_p, hq_p, hdest_p, hsym_p⟩
        · have hi : idx < k - 1 := Finset.mem_range.1 hmem
          obtain ⟨hr1, hrk, hdiv, hmod_i⟩ := hgrp_eq idx hi
          obtain ⟨hcan_r, hnlost_r, harr_r⟩ := hall ((k - 1) - idx) hr1 hrk
          obtain ⟨n_a, q_a, msg_a, he_a, hq_a, hdest_a, hsym_a, ht_a⟩ :=
            hsys_arr (s - ((k - 1) - idx)) hcan_r hnlost_r
          have hna_lt : n_a < n_fb := by
            by_contra hge
            have := CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la (not_lt.1 hge)
            rw [hfb_time, hz'_eq] at this; linarith
          refine ⟨n_a, q_a, msg_a, hna_lt, he_a, hq_a, hdest_a, ?_⟩
          rw [hsym_a, hdiv, hmod_i]
      classical
      let nFn : ℕ → ℕ := fun idx => if h : idx ∈ S then (hwit idx h).choose else 0
      let qFn : ℕ → ℕ := fun idx => if h : idx ∈ S then (hwit idx h).choose_spec.choose else 0
      let msgFn : ℕ → InFlight H (Msg H R ℝ × CodedSend) := fun idx =>
        if h : idx ∈ S then (hwit idx h).choose_spec.choose_spec.choose else msg_p
      obtain ⟨idx0, hidx0, hsub0⟩ := block_held_of_arrivals (adaptiveCodedSolution cfg p) w la
        p.fecK cfg.capBlock s hScard (n := nFn) (q := qFn) (msg := msgFn)
        (fun idx h => by
          dsimp only [nFn, qFn]; simp only [h, ↓reduceDIte]
          exact (hwit idx h).choose_spec.choose_spec.choose_spec.2.1)
        (fun idx h => by
          dsimp only [nFn, qFn, msgFn]; simp only [h, ↓reduceDIte]
          exact (hwit idx h).choose_spec.choose_spec.choose_spec.2.2.1)
        (fun idx h => by
          dsimp only [msgFn]; simp only [h, ↓reduceDIte]
          exact (hwit idx h).choose_spec.choose_spec.choose_spec.2.2.2.1)
        (fun idx h => by
          dsimp only [msgFn]; simp only [h, ↓reduceDIte]
          exact (hwit idx h).choose_spec.choose_spec.choose_spec.2.2.2.2)
      have hn0_lt : nFn idx0 < n_fb := by
        dsimp only [nFn]; simp only [hidx0, ↓reduceDIte]
        exact (hwit idx0 hidx0).choose_spec.choose_spec.choose_spec.1
      exact hnot_held_fb (hsub0.trans
        (codedSolution_held_mono (adaptiveCodedSolution cfg p) w la j (by omega)))
  · -- `s` was ALREADY strictly before `sTrig(z_prev)` and handed over strictly before `u_{z_prev}`,
    -- so `s ∈ AliveAt (z_prev)`!
    left
    push Not at hold
    obtain ⟨hs_trig, hs_hand⟩ := hold
    have hzprev_diff : z_prev - pl.z0 b d = -(k_busy : ℤ) - 1 := by dsimp only [z_prev]; ring
    have huz_eq : d.timeOfM f j ((z_prev : ℝ) * p.tick) = d.timeOf f j ((z_prev : ℝ) * p.tick) :=
      Draw.timeOfM_eq hd j ((z_prev : ℝ) * p.tick)
    simp only [AliveAt, Finset.mem_filter, Finset.mem_range]
    rw [hzprev_diff, huz_eq]
    refine ⟨hs_lt, hs_trig, huprev_eq ▸ hs_hand, ?_, ?_, ?_⟩
    · -- `¬ blockHeldAt ... u_{z_prev} s`
      intro hheld
      have hx_mem : s * m.devBlockSize none ∈ heldAt (adaptiveCodedSolution cfg p) w la j
          (d.timeOf f j ((z_prev : ℝ) * p.tick)) :=
        hheld (Finset.mem_Ico.2 ⟨le_rfl, by nlinarith [m.devBlockSize_pos none]⟩)
      obtain ⟨n0, hn0_le, hmem0⟩ := hx_mem
      have hn0_lt : n0 < n_fb := by
        by_contra hge
        have := CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la (not_lt.1 hge)
        linarith
      have hmem_fb : s * cfg.capBlock
          ∈ ((adaptiveCodedSolution cfg p).states w la n_fb).held j := by
        rw [capBlock_ofTold m]
        exact codedSolution_held_mono (adaptiveCodedSolution cfg p) w la j (by omega) hmem0
      obtain ⟨n_a, hna, orig, seq, first, cr, tl, fr, inf, cs, br, stp, hat, hbr⟩ :=
        mem_held_nonSender_imp_audio_brought cfg p w la hR.sender hj n_fb hmem_fb
      exact (receiver_not_missing_of_brought cfg p w la hj hcb_pos hat hbr n_fb hna).2 hs_miss
    · -- `∀ n0, eventTime n0 ≤ u_{z_prev} → rxMax(n0) = some M → M < s + (p.cacheCap - 1)`
      intro n0 hn0_le M0 hM0
      have hn0_lt : n0 < n_fb := by
        by_contra hge
        have := CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la (not_lt.1 hge)
        linarith
      obtain ⟨M_fb, hM_fb, hM_le⟩ := rxMax_mono_nonSender cfg p w la hj hn0_lt.le hM0
      obtain ⟨M_fb', hM_fb', -, hage⟩ := missing_within_nonSender cfg p w la hj n_fb s hs_miss
      rw [hM_fb] at hM_fb'; injection hM_fb' with heq; subst heq
      omega
    · -- `∀ n0 ∈ [u_{z_prev}, u_{z_prev} + D_rev], cached & fresh`
      intro n0 hn0_lo hn0_hi
      have hn0_lt : n0 < n := by
        by_contra hge
        have h1 := CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la (not_lt.1 hge)
        have hrev := pl.hrev_lt_tick
        unfold WifiArqPlan.tickLo at huprev_step
        linarith
      obtain ⟨e, he_mem, he1, he_lat⟩ := hs_cache
      have he_n0 := mem_sender_cache_earlier_of_mem cfg p w la hR.sender hn0_lt.le
        (lt_of_lt_of_le (huprev_eq ▸ hs_hand) hn0_lo) he_mem he1
      have hread_le : (w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n0)
          ≤ (w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n) :=
        (w.clock m.sender).strictMono.monotone
          (CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la hn0_lt.le)
      exact ⟨e, he_n0, he1, by linarith⟩

end BusyPeriodStart

end Unisono.Solutions.Adaptive
