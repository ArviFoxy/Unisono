/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.AlgorithmArqBridge

/-!
# Attempts at the timer events of the receiver

The receivers of the adaptive algorithm request missing blocks at their timer events, whenever their
clock reads a multiple of `tick`. The times of these events do not depend on the messages, so the
windows of the bound `streaming_algo_block_not_held_le` can be placed at them.

* `multipleTime`: the true times at which a clock reads the next multiples after a time, with bounds
  on a regular draw (`lt_multipleTime`, `multipleTime_le`, `multipleTime_add_le`).
* `AttemptPlan.ofTicks`: the plan with the first transmission and one round at each of the next `K -
  1` multiples.
* `asksRegular_ofTicks`: the timer events at the planned multiples take place, and the receiver asks
  as planned when it knows of a newer block that is not too new, and its control lane has room.
* `streaming_algo_block_not_held_ticks_le`: the bound at a deadline `L` after the capture of the
  block.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Unisono.Spec Unisono.Spec.StreamingWorld Unisono.Spec.CodedTransport
open Unisono.Solutions.Optimal.V2

/-! ## The times of the timer events -/

section TickTimes

variable {H : Type} {R : ℕ} {m : Told H R}

/-- The true time at which the clock of host `h` reads its `a`-th multiple of `tick` after the time
`t₀`. -/
def multipleTime (f : Member m) (tick : ℝ) (h : H) (t₀ : Draw H R → Time) (a : ℕ) (d : Draw H R) :
    Time :=
  d.timeOfM f h (((⌊d.readingAtM f h (t₀ d) / tick⌋ + (a : ℤ) : ℤ) : ℝ) * tick)

/-- The times of the multiples do not depend on what loses messages if the time after which they are
counted does not. -/
theorem onSchedule_multipleTime [DecidableEq H] {i j : H} (f : Member m) (tick : ℝ) (h : H)
    {t₀ : Draw H R → Time} (ht : OnSchedule i j t₀) (a : ℕ) :
    OnSchedule i j (multipleTime f tick h t₀ a) := by
  have hg : Measurable fun x : ℝ => ((⌊x / tick⌋ + (a : ℤ) : ℤ) : ℝ) * tick :=
    ((Measurable.of_discrete (f := fun k : ℤ => ((k + (a : ℤ) : ℤ) : ℝ))).comp
      (Int.measurable_floor.comp (measurable_id.div_const tick))).mul_const tick
  exact ((ht.readingAtM f h).map hg).timeOfM f h

variable {f : Member m} {d : Draw H R}

/-- On a regular draw, a clock advances between two times by at least `e^(-clockTolerance)` and at
most `e^clockTolerance` times their distance. -/
theorem reading_sub_bounds (hd : d.Regular f) (h : H) {s t : Time} (hst : s ≤ t) :
    Real.exp (-m.clockTolerance) * (t - s) ≤ d.reading f h t - d.reading f h s
      ∧ d.reading f h t - d.reading f h s ≤ Real.exp m.clockTolerance * (t - s) := by
  have hb := clockAdvance_sub_bounds (hd.clock_continuous h) (hd.abs_logRateAt_le h) hst
  simp only [Draw.reading_eq]
  constructor <;> linarith [hb.1, hb.2]

/-- On a regular draw, a clock reads a later value at a later time. -/
theorem reading_strictMono (hd : d.Regular f) (h : H) : StrictMono (d.reading f h) := by
  intro x y hxy
  have := clockAdvance_strictMono (hd.clock_continuous h) hxy
  rw [Draw.reading_eq, Draw.reading_eq]
  linarith

/-- The reading at the time of a multiple. -/
theorem reading_multipleTime (hd : d.Regular f) (tick : ℝ) (h : H) (t₀ : Draw H R → Time) (a : ℕ) :
    d.reading f h (multipleTime f tick h t₀ a d)
      = ((⌊d.reading f h (t₀ d) / tick⌋ + (a : ℤ) : ℤ) : ℝ) * tick := by
  unfold multipleTime
  rw [Draw.timeOfM_eq hd, hd.reading_timeOf, Draw.readingAtM_eq hd]

/-- The multiples are read after the time from which they are counted. -/
theorem lt_multipleTime (hd : d.Regular f) {tick : ℝ} (htick : 0 < tick) (h : H)
    (t₀ : Draw H R → Time) {a : ℕ} (ha : 1 ≤ a) : t₀ d < multipleTime f tick h t₀ a d := by
  refine (reading_strictMono hd h).lt_iff_lt.1 ?_
  rw [reading_multipleTime hd]
  have h1 : d.reading f h (t₀ d) / tick < ((⌊d.reading f h (t₀ d) / tick⌋ + 1 : ℤ) : ℝ) := by
    push_cast
    exact Int.lt_floor_add_one _
  have h2 : ((⌊d.reading f h (t₀ d) / tick⌋ + 1 : ℤ) : ℝ)
      ≤ ((⌊d.reading f h (t₀ d) / tick⌋ + (a : ℤ) : ℤ) : ℝ) := by
    have ha' : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
    exact_mod_cast Int.add_le_add_left ha' _
  exact (div_lt_iff₀ htick).1 (h1.trans_le h2)

/-- **The `a`-th multiple is read at most `e^clockTolerance · a · tick` after the time from which
they are counted.** -/
theorem multipleTime_le (hd : d.Regular f) {tick : ℝ} (htick : 0 < tick) (h : H)
    (t₀ : Draw H R → Time) {a : ℕ} (ha : 1 ≤ a) :
    multipleTime f tick h t₀ a d ≤ t₀ d + Real.exp m.clockTolerance * (a * tick) := by
  have hle := (lt_multipleTime hd htick h t₀ ha).le
  have h1 := (reading_sub_bounds hd h hle).1
  have h2 : d.reading f h (multipleTime f tick h t₀ a d) - d.reading f h (t₀ d) ≤ a * tick := by
    rw [reading_multipleTime hd]
    have h3 := (le_div_iff₀ htick).1 (Int.floor_le (d.reading f h (t₀ d) / tick))
    push_cast
    linarith
  have h4 : Real.exp m.clockTolerance * Real.exp (-m.clockTolerance) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h5 := mul_le_mul_of_nonneg_left (h1.trans h2) (Real.exp_pos m.clockTolerance).le
  rw [← mul_assoc, h4, one_mul] at h5
  linarith

/-- Two multiples in a row are read at least `δ` apart, when a clock advances by at most `tick` in
`δ`. -/
theorem multipleTime_add_le (hd : d.Regular f) {tick δ : ℝ} (htick : 0 < tick) (hδ : 0 ≤ δ)
    (hδtick : Real.exp m.clockTolerance * δ ≤ tick) (h : H) (t₀ : Draw H R → Time) (a : ℕ) :
    multipleTime f tick h t₀ a d + δ ≤ multipleTime f tick h t₀ (a + 1) d := by
  refine (reading_strictMono hd h).le_iff_le.1 ?_
  have h1 := (reading_sub_bounds hd h (le_add_of_nonneg_right hδ :
    multipleTime f tick h t₀ a d ≤ multipleTime f tick h t₀ a d + δ)).2
  rw [add_sub_cancel_left] at h1
  rw [reading_multipleTime hd] at h1 ⊢
  have h2 : ((⌊d.reading f h (t₀ d) / tick⌋ + ((a + 1 : ℕ) : ℤ) : ℤ) : ℝ) * tick
      = ((⌊d.reading f h (t₀ d) / tick⌋ + (a : ℤ) : ℤ) : ℝ) * tick + tick := by
    push_cast
    ring
  rw [h2]
  have := htick
  linarith

end TickTimes

/-! ## Attempts at the timer events of the receiver -/

section TickPlan

variable {H : Type} {R : ℕ} [DecidableEq H] {m : Told H R}

/-- The boundaries of the windows of attempts at the timer events of host `j`: the first
transmission from `lo` to before `mid`, and attempt `a ≥ 1` for a duration `δ` from the `a`-th
multiple of `tick` that the clock of `j` reads after `mid`. -/
def tickBound (f : Member m) (tick : ℝ) (j : H) (lo mid : Draw H R → Time) (δ : ℝ) :
    ℕ → Draw H R → Time
  | 0 => lo
  | 1 => mid
  | k + 2 => fun d => multipleTime f tick j mid (k / 2 + 1) d + if k % 2 = 0 then 0 else δ

omit [DecidableEq H] in
/-- The start of the window of attempt `a ≥ 1`. -/
theorem tickBound_even (f : Member m) (tick : ℝ) (j : H) (lo mid : Draw H R → Time) (δ : ℝ) {a : ℕ}
    (ha : 1 ≤ a) (d : Draw H R) :
    tickBound f tick j lo mid δ (2 * a) d = multipleTime f tick j mid a d := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 ha)
  have h1 : 2 * (a' + 1) = 2 * a' + 2 := by ring
  have h2 : 2 * a' / 2 + 1 = a' + 1 := by omega
  have h3 : 2 * a' % 2 = 0 := by omega
  simp only [Nat.succ_eq_add_one, h1, tickBound, h2, h3, ↓reduceIte, add_zero]

omit [DecidableEq H] in
/-- The end of the window of attempt `a ≥ 1`. -/
theorem tickBound_odd (f : Member m) (tick : ℝ) (j : H) (lo mid : Draw H R → Time) (δ : ℝ) {a : ℕ}
    (ha : 1 ≤ a) (d : Draw H R) :
    tickBound f tick j lo mid δ (2 * a + 1) d = multipleTime f tick j mid a d + δ := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 ha)
  have h1 : 2 * (a' + 1) + 1 = 2 * a' + 1 + 2 := by ring
  have h2 : (2 * a' + 1) / 2 + 1 = a' + 1 := by omega
  have h3 : (2 * a' + 1) % 2 = 1 := by omega
  simp only [Nat.succ_eq_add_one, h1, tickBound, h2, h3, one_ne_zero, ↓reduceIte]

omit [DecidableEq H] in
/-- On a regular draw, the boundaries are in order when a window ends before the next multiple. -/
theorem tickBound_mono {f : Member m} {d : Draw H R} (hd : d.Regular f) {tick δ : ℝ}
    (htick : 0 < tick) (hδ : 0 ≤ δ) (hδtick : Real.exp m.clockTolerance * δ ≤ tick) (j : H)
    {lo mid : Draw H R → Time} (hlo : lo d ≤ mid d) :
    Monotone fun k => tickBound f tick j lo mid δ k d := by
  refine monotone_nat_of_le_succ fun k => ?_
  match k with
  | 0 => exact hlo
  | 1 =>
    have h := (lt_multipleTime hd htick j mid (le_refl 1)).le
    simpa [tickBound] using h
  | k + 2 =>
    rcases Nat.even_or_odd' k with ⟨a, rfl | rfl⟩
    · have h1 := tickBound_even f tick j lo mid δ (a := a + 1) (by omega) d
      have h2 := tickBound_odd f tick j lo mid δ (a := a + 1) (by omega) d
      rw [show 2 * (a + 1) = 2 * a + 2 by ring] at h1 h2
      rw [h1, h2]
      exact le_add_of_nonneg_right hδ
    · have h1 := tickBound_odd f tick j lo mid δ (a := a + 1) (by omega) d
      have h2 := tickBound_even f tick j lo mid δ (a := a + 2) (by omega) d
      rw [show 2 * (a + 1) + 1 = 2 * a + 1 + 2 by ring] at h1
      rw [show 2 * (a + 2) = 2 * a + 1 + 2 + 1 by ring] at h2
      rw [h1, h2]
      exact multipleTime_add_le hd htick hδ hδtick j mid (a + 1)

/-- The boundaries do not depend on what loses messages if `lo` and `mid` do not. -/
theorem onSchedule_tickBound (f : Member m) (tick : ℝ) {i j : H} {lo mid : Draw H R → Time}
    (hlo : OnSchedule i j lo) (hmid : OnSchedule i j mid) (δ : ℝ) (k : ℕ) :
    OnSchedule i j (tickBound f tick j lo mid δ k) := by
  match k with
  | 0 => exact hlo
  | 1 => exact hmid
  | k + 2 => exact (onSchedule_multipleTime f tick j hmid (k / 2 + 1)).add_const _

/-- **The plan of attempts at the timer events of the receiver** (`AttemptPlan.ofTicks`): the first
transmission from `lo` to before `mid`, and attempt `a ≥ 1` for a duration `δ` from the `a`-th
multiple of `tick` that the clock of `j` reads after `mid`; the windows of the message times have
length `β` and start at the times of messages that are sent at the multiple. -/
def AttemptPlan.ofTicks (f : Member m) (j : H) (tick : ℝ) {K : ℕ} (hK : 0 < K)
    {lo mid : Draw H R → Time} (hlo : OnSchedule m.sender j lo) (hmid : OnSchedule m.sender j mid)
    (δ : ℝ) {β : ℝ} (hβ : 0 ≤ β) {gap : ℕ → ℝ} (hgap : ∀ s, 0 ≤ gap s) :
    AttemptPlan H R m.sender j where
  attempts := K
  attempts_pos := hK
  bound k d := fifoMax (fun k' => tickBound f tick j lo mid δ k' d) k
  bound_schedule k := OnSchedule.fifoMax (fun k' => onSchedule_tickBound f tick hlo hmid δ k') k
  bound_mono d := fifoMax_mono _
  length := β
  length_nonneg := hβ
  round a side d := if side = true
    then streamingMsgTimesM f d m.sender j (multipleTime f tick j mid a d)
    else streamingMsgTimesM f d j m.sender (multipleTime f tick j mid a d)
  round_schedule a side := by
    cases side
    · exact (onSchedule_multipleTime f tick j hmid a).streamingMsgTimesM f j m.sender
    · exact (onSchedule_multipleTime f tick j hmid a).streamingMsgTimesM f m.sender j
  gap := gap
  gap_nonneg := hgap

omit [DecidableEq H] in
/-- The last boundary of the plan is at most `e^clockTolerance · (K - 1) · tick + δ` after `mid`. -/
theorem tickBound_last_le {f : Member m} {d : Draw H R} (hd : d.Regular f) {tick δ : ℝ}
    (htick : 0 < tick) (hδ : 0 ≤ δ) (j : H) (lo mid : Draw H R → Time) {K : ℕ} (hK : 0 < K) :
    tickBound f tick j lo mid δ (2 * K - 1) d
      ≤ mid d + Real.exp m.clockTolerance * ((K - 1 : ℕ) * tick) + δ := by
  rcases Nat.lt_or_eq_of_le (show 1 ≤ K from hK) with h | rfl
  · rw [show 2 * K - 1 = 2 * (K - 1) + 1 by omega, tickBound_odd f tick j lo mid δ (by omega) d]
    linarith [multipleTime_le hd htick j mid (show 1 ≤ K - 1 by omega)]
  · have hone : tickBound f tick j lo mid δ (2 * 1 - 1) d = mid d := rfl
    rw [hone]
    simp only [le_refl, Nat.sub_eq_zero_of_le, CharP.cast_eq_zero, zero_mul, mul_zero, add_zero]
    linarith

/-- **The receiver asks at its timer events** (`asksRegular_ofTicks`): on the run of the adaptive
algorithm in a world built from a regular draw, when the receiver `j` has handled an event by `mid`,
and at each of its timer events at the planned multiples it holds the block, or it has kept asking
for at least `G` blocks, the newest block that it knows of is `b` or newer by less than `G` blocks,
and its dedicated `.timerFeedback` lane to the sender has room for its feedback message, then the
receiver asks as planned. The timer events themselves take place in every run. -/
theorem asksRegular_ofTicks [Fintype H] {f : Member m} {d : Draw H R} {w : World H R}
    (hB : Builds m f d w) (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (hd : d.Regular f)
    (lookahead : ℕ+) (c : Weights) (u : ℝ) {adaptTime : ℝ} (hadapt : 0 < adaptTime) (la : ℕ+)
    {j : H} (b : ℕ) {K : ℕ} (hK : 0 < K) {lo mid : Draw H R → Time}
    (hlo : OnSchedule m.sender j lo) (hmid : OnSchedule m.sender j mid) (hlomid : lo d ≤ mid d)
    {δ : ℝ} (hδ : 0 < δ)
    (hδtick : Real.exp m.clockTolerance * δ ≤ (paramsOfTold m lookahead c u adaptTime).tick)
    {β : ℝ} (hβ : 0 ≤ β) {gap : ℕ → ℝ} (hgap : ∀ s, 0 ≤ gap s) {n₀ : ℕ}
    {obs : Observation H R (Msg H R ℝ × CodedSend)}
    (hat : HandlesAt (adaptiveCodedSolutionOfTold m lookahead c u adaptTime) w la n₀ j obs)
    (hn₀ : (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).eventTime w la n₀ ≤ mid d)
    (hknow : ∀ a, 1 ≤ a → a < K → ∀ n,
      HandlesAt (adaptiveCodedSolutionOfTold m lookahead c u adaptTime) w la n j .timer →
      (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).eventTime w la n
        = multipleTime f (paramsOfTold m lookahead c u adaptTime).tick j mid a d →
      Finset.Ico (b * (ToldConfig.ofTold m).capBlock) ((b + 1) * (ToldConfig.ofTold m).capBlock)
          ⊆ ((adaptiveCodedSolutionOfTold m lookahead c u adaptTime).states w la n).held j
        ∨ (∃ G M, G ≤ (paramsOfTold m lookahead c u adaptTime).cacheCap
            ∧ GraceAtLeast (ToldConfig.ofTold m) (paramsOfTold m lookahead c u adaptTime) w la j G n
            ∧ (hostAt (ToldConfig.ofTold m) (paramsOfTold m lookahead c u adaptTime) w la n j).rxMax
              = some M ∧ b ≤ M ∧ M < b + G)
          ∧ HasRoom (ToldConfig.ofTold m) (paramsOfTold m lookahead c u adaptTime)
            (hostAt (ToldConfig.ofTold m) (paramsOfTold m lookahead c u adaptTime) w la n j).log
            ((w.clock j).read
              ((adaptiveCodedSolutionOfTold m lookahead c u adaptTime).eventTime w la n))
            .timerFeedback m.sender 1 0) :
    AsksRegular (ToldConfig.ofTold m) (paramsOfTold m lookahead c u adaptTime) b
      (AttemptPlan.ofTicks f j (paramsOfTold m lookahead c u adaptTime).tick hK hlo hmid δ hβ hgap)
      w la d := by
  set p := paramsOfTold m lookahead c u adaptTime with hp
  have htick : 0 < p.tick := deriveProtocolParams_tick_pos Nat.floor Real.sqrt
    (ToldConfig.ofTold m) lookahead (ObjectiveWeights.ofWeights c) u adaptTime (Real.exp_pos _)
    hadapt
  have hbound : ∀ k, (AttemptPlan.ofTicks f j p.tick hK hlo hmid δ hβ hgap).bound k d
      = tickBound f p.tick j lo mid δ k d := fun k =>
    fifoMax_eq_of_mono (tickBound_mono hd htick hδ.le hδtick j hlomid) k
  intro a ha haK
  have heven := tickBound_even f p.tick j lo mid δ ha d
  have hodd := tickBound_odd f p.tick j lo mid δ ha d
  have htt : multipleTime f p.tick j mid a d = d.timeOf f j
      (((⌊d.readingAtM f j (mid d) / p.tick⌋ + (a : ℤ) : ℤ) : ℝ) * p.tick) :=
    Draw.timeOfM_eq hd j _
  obtain ⟨n, hn, ht⟩ := adaptive_timer_at hB hex hd lookahead c u hadapt la hat
    (z := ⌊d.readingAtM f j (mid d) / p.tick⌋ + (a : ℤ))
    (by rw [← hp, ← htt]; exact hn₀.trans_lt (lt_multipleTime hd htick j mid ha))
  rw [← hp, ← htt] at ht
  have hlt : (adaptiveCodedSolutionOfTold m lookahead c u adaptTime).eventTime w la n
      < (AttemptPlan.ofTicks f j p.tick hK hlo hmid δ hβ hgap).bound (2 * a + 1) d := by
    rw [hbound, hodd, ht]
    linarith
  rcases hknow a ha haK n hn ht with hheld | ⟨hG, hroom⟩
  · exact Or.inl ⟨n, hlt, hheld⟩
  · refine Or.inr ⟨n, ?_, hlt, ⟨hn, hG, hroom⟩⟩
    rw [hbound, heven]
    exact ht.ge

variable {f : Member m} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R}
  {world : Ω → World H R}

/-- **A block is missed `L` after its capture, with requests at the timer events of the receiver**
(`streaming_algo_block_not_held_ticks_le`): the bound `streaming_algo_block_not_held_le` at the
deadline `captureAt f (b * bs) + L`, where `bs` is the number of frames of a block of the capture
device, for the first transmission from the capture of the group's first frame until `Δ` after the
capture of block `b`, and `K - 1` rounds, each within `δ` of one of the next multiples of `p.tick`
that the clock of the receiver reads, which fit when `Δ + e^clockTolerance · (K - 1) · p.tick + δ ≤
L`. -/
theorem streaming_algo_block_not_held_ticks_le [Fintype H] (hD : Prior m f P D)
    (hB : ∀ ω, Builds m f (D ω) (world ω)) (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h)
    (lookahead : ℕ+) (c : Weights) (u : ℝ) {adaptTime : ℝ} (hadapt : 0 < adaptTime) (la : ℕ+)
    {r : Fin R} (hr : m.host r ≠ m.sender) (b : ℕ)
    (sF : TwoPhaseLinkEpisodes m f m.sender (m.host r))
    (sR : TwoPhaseLinkEpisodes m f (m.host r) m.sender) {E : ℝ → ℝ}
    (hE : ∀ x, 0 ≤ x → Real.exp (-x) ≤ E x) {K : ℕ} (hK : 0 < K) {Δ δ : ℝ} (hΔ : 0 ≤ Δ)
    (hδ : 0 ≤ δ)
    (hδtick : Real.exp m.clockTolerance * δ ≤ (paramsOfTold m lookahead c u adaptTime).tick)
    {β : ℝ} (hβ : 0 ≤ β) {gap : ℕ → ℝ} (hgap : ∀ s, 0 ≤ gap s) {L : ℝ}
    (hL : Δ + Real.exp m.clockTolerance
      * ((K - 1 : ℕ) * (paramsOfTold m lookahead c u adaptTime).tick) + δ ≤ L) :
    let p := paramsOfTold m lookahead c u adaptTime
    let cfg := ToldConfig.ofTold m
    let pl : AttemptPlan H R m.sender (m.host r) :=
      AttemptPlan.ofTicks f (m.host r) p.tick hK
        (onSchedule_captureAtM f m.sender (m.host r)
          (b / (p.fecK : ℕ) * p.fecK * m.devBlockSize none))
        ((onSchedule_captureAtM f m.sender (m.host r) (b * m.devBlockSize none)).add_const Δ)
        δ hβ hgap
    P {ω | ¬ (Finset.Ico (b * m.devBlockSize none) ((b + 1) * m.devBlockSize none) : Set ℕ)
        ⊆ heldAt (adaptiveCodedSolutionOfTold m lookahead c u adaptTime) (world ω) la (m.host r)
          ((D ω).captureAt f (b * m.devBlockSize none) + L)}
      ≤ ENNReal.ofReal (attemptsBound K (p.fecK + p.fecParities - 1) p.fecParities
          (f.lossProbability m.sender (m.host r) + f.lossProbability (m.host r) m.sender)
          (roundLoss E (LossProc.episodes sF sR) β gap))
        + P {ω | AnyLate f cfg p b pl (world ω) la (D ω)
            ((D ω).captureAt f (b * m.devBlockSize none) + L)}
        + (P {ω | ¬ HandoversRegular cfg p b pl (world ω) la (D ω)}
          + P {ω | ¬ AsksRegular cfg p b pl (world ω) la (D ω)}
          + P {ω | ¬ AnswersRegular cfg p b pl (world ω) la (D ω)}
          + P {ω | ¬ TimesRegular f cfg p b pl (world ω) la (D ω)}
          + P {ω | ¬ SpacedRegular f b pl (D ω)}) := by
  intro p cfg pl
  have htick : 0 < p.tick := deriveProtocolParams_tick_pos Nat.floor Real.sqrt
    (ToldConfig.ofTold m) lookahead (ObjectiveWeights.ofWeights c) u adaptTime (Real.exp_pos _)
    hadapt
  have hdead : ∀ᵐ ω ∂P, pl.bound (2 * pl.attempts - 1) (D ω)
      ≤ (D ω).captureAt f (b * m.devBlockSize none) + L := by
    filter_upwards [hD.ae_regular] with ω hd
    have hle : (D ω).captureAtM f (b / (p.fecK : ℕ) * p.fecK * m.devBlockSize none)
        ≤ (D ω).captureAtM f (b * m.devBlockSize none) + Δ := by
      rw [Draw.captureAtM_eq hd, Draw.captureAtM_eq hd]
      have hidx : b / (p.fecK : ℕ) * p.fecK * m.devBlockSize none ≤ b * m.devBlockSize none :=
        Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      have hmono : (D ω).captureAt f (b / (p.fecK : ℕ) * p.fecK * m.devBlockSize none)
          ≤ (D ω).captureAt f (b * m.devBlockSize none) :=
        (hd.deviceTime_strict none _).monotone
          (div_le_div_of_nonneg_right (Nat.cast_le.2 hidx) m.rate_pos.le)
      linarith
    have hbound : pl.bound (2 * pl.attempts - 1) (D ω)
        = tickBound f p.tick (m.host r) _ _ δ (2 * K - 1) (D ω) :=
      fifoMax_eq_of_mono (tickBound_mono hd htick hδ hδtick (m.host r) hle) _
    rw [hbound]
    refine (tickBound_last_le hd htick hδ (m.host r) _ _ hK).trans ?_
    rw [Draw.captureAtM_eq hd]
    linarith
  exact (streaming_algo_block_not_held_le hD hB hex lookahead c u hadapt la hr b sF sR hE pl
    (fun ω => (D ω).captureAt f (b * m.devBlockSize none) + L) hdead).trans
    (add_le_add le_rfl (measure_not_attemptsRegular_le P D world cfg p b pl la))

end TickPlan

end Unisono.Solutions.Adaptive

end
