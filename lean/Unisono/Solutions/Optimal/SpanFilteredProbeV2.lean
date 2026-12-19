/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Optimal.JointCleanProbeV2
public import Unisono.Solutions.Optimal.CleanProbeTailV2
public import Unisono.Solutions.Optimal.ClockDeviceStreamingBridge
public import Unisono.Spec.Models.StreamingWorld

/-!
# The span-filtered two-window clock estimator

The two-window clock estimator keeps, in each window, the exchange of least measured round-trip
time. Its error bound (`Draw.offsetAt_error_le`) needs every exchange of both windows to be well
formed with a short span, which a pause or an outage in a long window breaks. The span filter
discards, before the selection, every exchange that host `i` waited longer than `spanCap` for on
its own clock, or that host `j` stamped as replied before the probe arrived; both are read off
the stamps.

* `passesSpan`, `spanFilter`, `spanFilteredMinRttSelect`, `TwoWindowClockEst.ofSpanFilteredWindows`:
  the filter and the estimator, computable over any linearly ordered field.
* `wellFormed_of_passesSpan`: an exchange that passes the filter, with nonnegative one-way delays,
  is well formed with span `spanCap / (1 - κ)` for clocks whose rates stay within `κ < 1` of one.
  `passesSpan_of_span_le`: an exchange in which `j` replies after the probe arrives and whose span
  times `1 + κ` is at most `spanCap` passes the filter.
* `spanFiltered_offsetAt_error_le`: the error bound of the filtered estimator in the streaming
  model needs only one clean exchange per window and timing conditions on the send times.
* `probeExchange_clean_of_quiet`: an exchange of the streaming model is clean, delivered, causal
  and short when the host-pause, link-pause, outage, and shared-medium storm backlogs between the
  two hosts are zero at the send times, the backlog of the channel storm is zero at the times at
  which the two messages access the wireless channel (`Draw.channelTime`), no message is dropped,
  and every jitter is at most `ε / 4`; `redrawn_eq_of_floor_eq` and `arrivesAtRx_eq_of_quiet`
  handle the receive jitter at the arrival time.
* `measure_few_successes_le_of_indep`: for trials whose eligibility the past decides, at most `m`
  eligible successes among at least `n` eligible trials has probability at most
  `c ^ n / z ^ m` (a bound of Chernoff type).
* `measure_le_of_indep_countable`: conditioning on a variable with countably many values that is
  independent of the events that are bounded.
* `le_measure_inc_ge_one`: a Poisson count with rate `rate` jumps in a window of length `τ` with
  probability at least `1 - exp (-rate τ)`.
-/

@[expose] public section

namespace Unisono.Solutions.Optimal.V2

open Unisono.Spec Unisono.Spec.StreamingWorld MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ## The span filter -/

section SpanFilter

variable {K : Type*} [Field K] [LinearOrder K]

/-- Whether the stamps of an exchange pass the span filter with cap `spanCap`: host `i` waited at
most `spanCap` on its own clock for the reply, `a₂ - s₁ ≤ spanCap`, and host `j` stamped its reply
no earlier than the probe's arrival, `a₁ ≤ s₂`. Both are read off the stamps. -/
def passesSpan (spanCap : K) (x : ExchangeStamps K) : Bool :=
  decide (x.a₂ - x.s₁ ≤ spanCap ∧ x.a₁ ≤ x.s₂)

/-- The exchanges of a window that pass the span filter. -/
def spanFilter (spanCap : K) (window : List (ExchangeStamps K)) : List (ExchangeStamps K) :=
  window.filter (passesSpan spanCap)

/-- **The span-filtered selection** (`spanFilteredMinRttSelect`): the exchange of least measured
round-trip time among the exchanges of the window that pass the span filter. -/
def spanFilteredMinRttSelect (spanCap : K) (window : List (ExchangeStamps K)) :
    Option (ExchangeStamps K) :=
  minRttSelect (spanFilter spanCap window)

/-- **The span-filtered two-window estimator** (`TwoWindowClockEst.ofSpanFilteredWindows`): the
two-window state of the exchanges of least round-trip time among those of each window that pass
the span filter. -/
def TwoWindowClockEst.ofSpanFilteredWindows (spanCap : K)
    (oldWindow newWindow : List (ExchangeStamps K)) : Option (TwoWindowClockEst K) :=
  TwoWindowClockEst.ofWindows (spanFilter spanCap oldWindow) (spanFilter spanCap newWindow)

end SpanFilter

/-- **The filter makes an exchange well formed** (`wellFormed_of_passesSpan`): an exchange with
nonnegative one-way delays whose stamps, given by clocks with `i`'s rate within `κ < 1` of one,
pass the span filter with cap `spanCap` is well formed with span `spanCap / (1 - κ)`. -/
theorem wellFormed_of_passesSpan {Ci Cj : Clock} {ρ : ℝ → ℝ} {κ L : ℝ}
    (hi : RateBounds Ci ρ κ L) (hκ : κ < 1) {x : ProbeExchange} (hf : 0 ≤ x.fwd)
    (hb : 0 ≤ x.bwd) {spanCap : ℝ} (hpass : passesSpan spanCap (x.stamps Ci Cj) = true) :
    x.WellFormed (spanCap / (1 - κ)) := by
  have hp : Ci.read (x.sendJ + x.bwd) - Ci.read x.sendI ≤ spanCap
      ∧ Cj.read (x.sendI + x.fwd) ≤ Cj.read x.sendJ := by
    simpa [passesSpan, ProbeExchange.stamps] using hpass
  obtain ⟨hspan, hcaus⟩ := hp
  have hra : x.sendI + x.fwd ≤ x.sendJ := Cj.strictMono.le_iff_le.1 hcaus
  have hT : 0 ≤ x.sendJ + x.bwd - x.sendI := by linarith
  have h1 := hi.abs_read_sub_sub_le (x.sendJ + x.bwd) x.sendI
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ x.sendJ + x.bwd - x.sendI)] at h1
  have h2 := (abs_le.1 h1).1
  refine ⟨hf, hb, hra, ?_⟩
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- **A short exchange passes the filter** (`passesSpan_of_span_le`): an exchange in which `j`
replies after the probe arrives and whose true span times `1 + κ` is at most `spanCap` passes the
span filter, for clocks with `i`'s rate within `κ` of one. -/
theorem passesSpan_of_span_le {Ci Cj : Clock} {ρ : ℝ → ℝ} {κ L : ℝ}
    (hi : RateBounds Ci ρ κ L) {x : ProbeExchange} (hra : x.sendI + x.fwd ≤ x.sendJ)
    (hT : 0 ≤ x.sendJ + x.bwd - x.sendI) {spanCap : ℝ}
    (hspan : (1 + κ) * (x.sendJ + x.bwd - x.sendI) ≤ spanCap) :
    passesSpan spanCap (x.stamps Ci Cj) = true := by
  have h1 := hi.abs_read_sub_sub_le (x.sendJ + x.bwd) x.sendI
  rw [abs_of_nonneg hT] at h1
  have h2 := (abs_le.1 h1).2
  unfold passesSpan
  refine decide_eq_true ⟨?_, Cj.strictMono.monotone hra⟩
  show Ci.read (x.sendJ + x.bwd) - Ci.read x.sendI ≤ spanCap
  nlinarith

section Model

variable {H : Type} {R : ℕ} {m : Told H R} {f : Member m} {d : Draw H R}

/-- **Span-filtered two-window tracking in the streaming model**
(`spanFiltered_offsetAt_error_le`). In a world built from a shaped draw with
`κ = exp m.clockTolerance - 1 ≤ 1/100`, let each of the two windows of exchanges between `i`
and `j` contain one exchange that is `ε`-clean, in which `j` replies after the probe arrives,
and whose true span times `1 + κ` is at most `spanCap`. Then the span-filtered estimator is
within `6 ε + 3 κ |bF - bB| + 12 κ δ + 3 L δ² + (21/5) L W²` of
`C_j(t) - C_i(t) - asymOffset`, with `δ = spanCap / (1 - κ)`, `L = exp m.clockTolerance *
m.driftBound` and `bF`, `bB` the least delays of the two directions. The other exchanges of the
windows need not be well formed: the timing conditions concern only send times, and the filter
discards every exchange longer than `δ`. -/
theorem spanFiltered_offsetAt_error_le {w : World H R} (hw : Devices m f d w)
    (hd : d.Shaped f) (hκ : Real.exp m.clockTolerance - 1 ≤ 1 / 100) {i j : H}
    {w₁ w₂ : List ProbeExchange} {spanCap ε W t : ℝ}
    (hleast : ∀ x ∈ w₁ ++ w₂, Draw.leastDelay d f i j ≤ x.fwd ∧ Draw.leastDelay d f j i ≤ x.bwd)
    (hclean₁ : ∃ k ∈ w₁, k.Clean (Draw.leastDelay d f i j) (Draw.leastDelay d f j i) ε
      ∧ k.sendI + k.fwd ≤ k.sendJ
      ∧ (1 + (Real.exp m.clockTolerance - 1)) * (k.sendJ + k.bwd - k.sendI) ≤ spanCap)
    (hclean₂ : ∃ k ∈ w₂, k.Clean (Draw.leastDelay d f i j) (Draw.leastDelay d f j i) ε
      ∧ k.sendI + k.fwd ≤ k.sendJ
      ∧ (1 + (Real.exp m.clockTolerance - 1)) * (k.sendJ + k.bwd - k.sendI) ≤ spanCap)
    (hW : 0 < W) (h₁ : ∀ x ∈ w₁, t - 2 * W ≤ x.sendI)
    (hsep : ∀ x ∈ w₁, ∀ y ∈ w₂,
      x.sendI + spanCap / (1 - (Real.exp m.clockTolerance - 1)) + W / 2 ≤ y.sendI)
    (h₂ : ∀ y ∈ w₂, t - W ≤ y.sendI
      ∧ y.sendI + spanCap / (1 - (Real.exp m.clockTolerance - 1)) ≤ t)
    {e : TwoWindowClockEst ℝ}
    (he : TwoWindowClockEst.ofSpanFilteredWindows spanCap
      (w₁.map (·.stamps (w.clock i) (w.clock j))) (w₂.map (·.stamps (w.clock i) (w.clock j)))
      = some e) :
    |e.offsetAt ((w.clock i).read t)
        - ((w.clock j).read t - (w.clock i).read t
          - asymOffset (Draw.leastDelay d f i j) (Draw.leastDelay d f j i))|
      ≤ 6 * ε + 3 * (Real.exp m.clockTolerance - 1)
          * |Draw.leastDelay d f i j - Draw.leastDelay d f j i|
        + 12 * (Real.exp m.clockTolerance - 1)
          * (spanCap / (1 - (Real.exp m.clockTolerance - 1)))
        + 3 * (Real.exp m.clockTolerance * m.driftBound)
          * (spanCap / (1 - (Real.exp m.clockTolerance - 1))) ^ 2
        + 21 / 5 * (Real.exp m.clockTolerance * m.driftBound) * W ^ 2 := by
  have hiR := Draw.hostRateBounds hw hd i
  have hκ1 : Real.exp m.clockTolerance - 1 < 1 := by linarith
  set p : ProbeExchange → Bool := fun x => passesSpan spanCap (x.stamps (w.clock i) (w.clock j))
    with hp_def
  have hmap : ∀ wl : List ProbeExchange,
      spanFilter spanCap (wl.map (·.stamps (w.clock i) (w.clock j)))
        = (wl.filter p).map (·.stamps (w.clock i) (w.clock j)) := fun wl => by
    unfold spanFilter
    rw [List.filter_map]
    rfl
  rw [TwoWindowClockEst.ofSpanFilteredWindows, hmap, hmap] at he
  have hmem : ∀ x ∈ w₁.filter p ++ w₂.filter p, x ∈ w₁ ++ w₂ ∧ p x = true := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact ⟨List.mem_append_left _ (List.mem_of_mem_filter hx), (List.mem_filter.1 hx).2⟩
    · exact ⟨List.mem_append_right _ (List.mem_of_mem_filter hx), (List.mem_filter.1 hx).2⟩
  have hwf : ∀ x ∈ w₁.filter p ++ w₂.filter p,
      x.WellFormed (spanCap / (1 - (Real.exp m.clockTolerance - 1))) := by
    intro x hx
    obtain ⟨hx', hpx⟩ := hmem x hx
    have hl := hleast x hx'
    exact wellFormed_of_passesSpan hiR hκ1 ((Draw.leastDelay_nonneg hd i j).trans hl.1)
      ((Draw.leastDelay_nonneg hd j i).trans hl.2) hpx
  have hleast' : ∀ x ∈ w₁.filter p ++ w₂.filter p,
      Draw.leastDelay d f i j ≤ x.fwd ∧ Draw.leastDelay d f j i ≤ x.bwd := fun x hx =>
    hleast x (hmem x hx).1
  have hclean : ∀ wl : List ProbeExchange, (∀ x ∈ wl, x ∈ w₁ ++ w₂) →
      (∃ k ∈ wl, k.Clean (Draw.leastDelay d f i j) (Draw.leastDelay d f j i) ε
        ∧ k.sendI + k.fwd ≤ k.sendJ
        ∧ (1 + (Real.exp m.clockTolerance - 1)) * (k.sendJ + k.bwd - k.sendI) ≤ spanCap) →
      ∃ k ∈ wl.filter p, k.Clean (Draw.leastDelay d f i j) (Draw.leastDelay d f j i) ε := by
    rintro wl hsub ⟨k, hk, hc, hra, hspan⟩
    have hl := hleast k (hsub k hk)
    have hT : 0 ≤ k.sendJ + k.bwd - k.sendI := by
      linarith [Draw.leastDelay_nonneg hd i j, Draw.leastDelay_nonneg hd j i]
    exact ⟨k, List.mem_filter.2 ⟨hk, passesSpan_of_span_le hiR hra hT hspan⟩, hc⟩
  have hclean₁' := hclean w₁ (fun x hx => List.mem_append_left _ hx) hclean₁
  have hclean₂' := hclean w₂ (fun x hx => List.mem_append_right _ hx) hclean₂
  have h₁' : ∀ x ∈ w₁.filter p, t - 2 * W ≤ x.sendI := fun x hx =>
    h₁ x (List.mem_of_mem_filter hx)
  have hsep' : ∀ x ∈ w₁.filter p, ∀ y ∈ w₂.filter p, x.sendJ + x.bwd + W / 2 ≤ y.sendI := by
    intro x hx y hy
    have hwx := (hwf x (List.mem_append_left _ hx)).span_le
    have := hsep x (List.mem_of_mem_filter hx) y (List.mem_of_mem_filter hy)
    linarith
  have h₂' : ∀ y ∈ w₂.filter p, t - W ≤ y.sendI ∧ y.sendJ + y.bwd ≤ t := by
    intro y hy
    have hwy := (hwf y (List.mem_append_right _ hy)).span_le
    have := h₂ y (List.mem_of_mem_filter hy)
    exact ⟨this.1, by linarith [this.2]⟩
  exact Draw.offsetAt_error_le hw hd hκ hwf hleast' hclean₁' hclean₂' hW h₁' hsep' h₂' he

end Model

/-! ## When a probe exchange of the streaming model is clean -/

section QuietExchange

variable {H : Type} {R : ℕ} {m : Told H R} {f : Member m} {d : Draw H R}

/-- A value redrawn at the jumps of a nondecreasing count takes one value over a window in which
the integer part of the count does not change. -/
theorem redrawn_eq_of_floor_eq {count : ℝ → ℝ} (hmono : Monotone count) (level : ℤ → ℝ)
    {u g τ : ℝ} (hg : ⌊count (u + g)⌋ = ⌊count u⌋) (hτ₁ : u ≤ τ) (hτ₂ : τ ≤ u + g) :
    redrawn count level τ = level ⌊count u⌋ := by
  unfold redrawn
  congr 1
  have h1 : ⌊count u⌋ ≤ ⌊count τ⌋ := Int.floor_mono (hmono hτ₁)
  have h2 : ⌊count τ⌋ ≤ ⌊count (u + g)⌋ := Int.floor_mono (hmono hτ₂)
  omega

/-- With no backlog of host `i`'s pauses, of the link's pauses, or of host `i`'s shared-medium
storm at `s`, and no backlog of the channel storm when the message accesses the wireless channel
(`Draw.channelTime`), a message from `i` to `j` sent at `s` reaches `j`'s interface at
`s + split i j * roundTrip i j` plus the transmit, link and packet jitters at `s`. -/
theorem arrivesAtRx_eq_of_quiet {i j : H} {s : ℝ} {q : ℕ}
    (hb₁ : GenerativeWorld.backlog (d.hostPaused i) s = 0)
    (hb₂ : GenerativeWorld.backlog (d.linkPaused i j) s = 0)
    (hb₃ : GenerativeWorld.backlog (d.mediumStorm i) s = 0)
    (hb₄ : GenerativeWorld.backlog d.channelStorm (d.channelTime f i s) = 0) :
    d.arrivesAtRx f i j s q = s + d.txJitter i s + d.split i j * f.roundTrip i j
      + d.jitter i j s + d.pktJitter i j q := by
  have hl : d.leaves i s = s := by
    unfold Draw.leaves
    rw [hb₁, add_zero]
  have hr : d.released i j s = s := by
    unfold Draw.released
    rw [hl, hb₂, add_zero]
  unfold Draw.arrivesAtRx
  dsimp only
  rw [hr, hl, hb₃, hb₄]
  simp

/-- **A quiet probe exchange is clean** (`probeExchange_clean_of_quiet`). In a shaped draw, let
the backlogs of the pauses of `i`, of the pauses of the link `(i, j)`, of its outages, and of `i`'s
shared-medium storm be zero at the probe's send time `s₁`, and those of `j`, of `(j, i)`, of its
outages, and of `j`'s shared-medium storm be zero at the reply's send time `s₂`; let the backlog
of the channel storm be zero when the probe and when the reply access the wireless channel
(`Draw.channelTime`); let neither message be dropped; and let the transmit, link and packet
jitters at the send times and the receive jitters at the arrivals all be at most `ε / 4`. If
`roundTrip i j + ε ≤ s₂ - s₁`, the exchange is `ε`-clean, neither message is lost, `j` replies
after the probe arrives, and the exchange lasts at most `s₂ - s₁ + roundTrip j i + ε`. -/
theorem probeExchange_clean_of_quiet (hd : d.Shaped f) {i j : H} {s₁ s₂ : ℝ} {q₁ q₂ : ℕ}
    {ε : ℝ} (hb₁ : GenerativeWorld.backlog (d.hostPaused i) s₁ = 0)
    (hb₂ : GenerativeWorld.backlog (d.linkPaused i j) s₁ = 0)
    (hb₃ : GenerativeWorld.backlog (d.outage i j) s₁ = 0)
    (hb₄ : GenerativeWorld.backlog (d.hostPaused j) s₂ = 0)
    (hb₅ : GenerativeWorld.backlog (d.linkPaused j i) s₂ = 0)
    (hb₆ : GenerativeWorld.backlog (d.outage j i) s₂ = 0)
    (hb₇ : GenerativeWorld.backlog (d.mediumStorm i) s₁ = 0)
    (hb₈ : GenerativeWorld.backlog (d.mediumStorm j) s₂ = 0)
    (hb₉ : GenerativeWorld.backlog d.channelStorm (d.channelTime f i s₁) = 0)
    (hb₁₀ : GenerativeWorld.backlog d.channelStorm (d.channelTime f j s₂) = 0)
    (hdr₁ : d.dropped i j q₁ = false) (hdr₂ : d.dropped j i q₂ = false)
    (htx₁ : d.txJitter i s₁ ≤ ε / 4) (hlk₁ : d.jitter i j s₁ ≤ ε / 4)
    (hpk₁ : d.pktJitter i j q₁ ≤ ε / 4) (hrx₁ : d.rxJitter j (d.arrivesAtRx f i j s₁ q₁) ≤ ε / 4)
    (htx₂ : d.txJitter j s₂ ≤ ε / 4) (hlk₂ : d.jitter j i s₂ ≤ ε / 4)
    (hpk₂ : d.pktJitter j i q₂ ≤ ε / 4) (hrx₂ : d.rxJitter i (d.arrivesAtRx f j i s₂ q₂) ≤ ε / 4)
    (hgap : f.roundTrip i j + ε ≤ s₂ - s₁) :
    (Draw.probeExchange d f i j s₁ q₁ s₂ q₂).Clean (Draw.leastDelay d f i j)
        (Draw.leastDelay d f j i) ε
      ∧ ¬ d.lost f i j s₁ q₁ ∧ ¬ d.lost f j i s₂ q₂
      ∧ s₁ + (Draw.probeExchange d f i j s₁ q₁ s₂ q₂).fwd ≤ s₂
      ∧ s₂ + (Draw.probeExchange d f i j s₁ q₁ s₂ q₂).bwd - s₁
        ≤ s₂ - s₁ + f.roundTrip j i + ε := by
  have hl₁ : d.leaves i s₁ = s₁ := by
    unfold Draw.leaves
    rw [hb₁, add_zero]
  have hr₁ : d.released i j s₁ = s₁ := by
    unfold Draw.released
    rw [hl₁, hb₂, add_zero]
  have hl₂ : d.leaves j s₂ = s₂ := by
    unfold Draw.leaves
    rw [hb₄, add_zero]
  have hr₂ : d.released j i s₂ = s₂ := by
    unfold Draw.released
    rw [hl₂, hb₅, add_zero]
  have harr₁ := arrivesAtRx_eq_of_quiet (f := f) (q := q₁) hb₁ hb₂ hb₇ hb₉
  have harr₂ := arrivesAtRx_eq_of_quiet (f := f) (q := q₂) hb₄ hb₅ hb₈ hb₁₀
  have hreach₁ : d.reaches f i j s₁ q₁
      = d.arrivesAtRx f i j s₁ q₁ + d.rxJitter j (d.arrivesAtRx f i j s₁ q₁) := rfl
  have hreach₂ : d.reaches f j i s₂ q₂
      = d.arrivesAtRx f j i s₂ q₂ + d.rxJitter i (d.arrivesAtRx f j i s₂ q₂) := rfl
  have h0tx₁ := Draw.txJitter_nonneg hd i s₁
  have h0lk₁ := Draw.jitter_nonneg hd i j s₁
  have h0pk₁ := hd.pktJitter_nonneg i j q₁
  have h0rx₁ := Draw.rxJitter_nonneg hd j (d.arrivesAtRx f i j s₁ q₁)
  have h0tx₂ := Draw.txJitter_nonneg hd j s₂
  have h0lk₂ := Draw.jitter_nonneg hd j i s₂
  have h0pk₂ := hd.pktJitter_nonneg j i q₂
  have h0rx₂ := Draw.rxJitter_nonneg hd i (d.arrivesAtRx f j i s₂ q₂)
  have hsplit₁ := hd.split_mem i j
  have hsplit₂ := hd.split_mem j i
  have hRT₁ := f.roundTrip_pos i j
  have hRT₂ := f.roundTrip_pos j i
  have hfwd : (Draw.probeExchange d f i j s₁ q₁ s₂ q₂).fwd
      = Draw.leastDelay d f i j + (d.txJitter i s₁ + d.jitter i j s₁ + d.pktJitter i j q₁
        + d.rxJitter j (d.arrivesAtRx f i j s₁ q₁)) := by
    show d.reaches f i j s₁ q₁ - s₁ = _
    rw [hreach₁, Draw.leastDelay]
    nth_rewrite 1 [harr₁]
    ring
  have hbwd : (Draw.probeExchange d f i j s₁ q₁ s₂ q₂).bwd
      = Draw.leastDelay d f j i + (d.txJitter j s₂ + d.jitter j i s₂ + d.pktJitter j i q₂
        + d.rxJitter i (d.arrivesAtRx f j i s₂ q₂)) := by
    show d.reaches f j i s₂ q₂ - s₂ = _
    rw [hreach₂, Draw.leastDelay]
    nth_rewrite 1 [harr₂]
    ring
  have hℓ₁ : Draw.leastDelay d f i j ≤ f.roundTrip i j := by
    unfold Draw.leastDelay
    nlinarith [hsplit₁.2]
  have hℓ₂ : Draw.leastDelay d f j i ≤ f.roundTrip j i := by
    unfold Draw.leastDelay
    nlinarith [hsplit₂.2]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [hfwd]
    linarith
  · rw [hfwd]
    linarith
  · rw [hbwd]
    linarith
  · rw [hbwd]
    linarith
  · rintro (h | h | ⟨h | h, _⟩)
    · rw [hr₁, hb₃] at h
      exact lt_irrefl 0 h
    · rw [hdr₁] at h
      exact Bool.false_ne_true h
    · rw [hl₁, hb₇] at h
      exact lt_irrefl 0 h
    · rw [hb₉] at h
      exact lt_irrefl 0 h
  · rintro (h | h | ⟨h | h, _⟩)
    · rw [hr₂, hb₆] at h
      exact lt_irrefl 0 h
    · rw [hdr₂] at h
      exact Bool.false_ne_true h
    · rw [hl₂, hb₈] at h
      exact lt_irrefl 0 h
    · rw [hb₁₀] at h
      exact lt_irrefl 0 h
  · rw [hfwd]
    linarith
  · rw [hbwd]
    linarith

end QuietExchange

/-! ## Few successes among trials whose eligibility the past decides -/

section FewSuccesses

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The weight for counting successes after `k` trials: `z` raised to the number of eligible
trials that succeeded, times `c⁻¹` raised to the number of eligible trials (`successWeight_eq`). -/
noncomputable def successWeight (succ elig : ℕ → Set Ω) (z c : ℝ≥0∞) : ℕ → Ω → ℝ≥0∞
  | 0 => fun _ => 1
  | k + 1 => fun ω => successWeight succ elig z c k ω
      * ((elig k)ᶜ.indicator 1 ω + (elig k).indicator (fun _ => c⁻¹) ω
        * ((succ k).indicator (fun _ => z) ω + (succ k)ᶜ.indicator 1 ω))

omit mΩ in
/-- The weight in closed form. -/
theorem successWeight_eq (succ elig : ℕ → Set Ω) (z c : ℝ≥0∞) (k : ℕ) (ω : Ω) :
    successWeight succ elig z c k ω
      = z ^ (∑ j ∈ Finset.range k, (elig j ∩ succ j).indicator (fun _ => (1 : ℕ)) ω)
        * c⁻¹ ^ (∑ j ∈ Finset.range k, (elig j).indicator (fun _ => (1 : ℕ)) ω) := by
  induction k with
  | zero => simp [successWeight]
  | succ k ih =>
    show successWeight succ elig z c k ω
        * ((elig k)ᶜ.indicator 1 ω + (elig k).indicator (fun _ => c⁻¹) ω
          * ((succ k).indicator (fun _ => z) ω + (succ k)ᶜ.indicator 1 ω)) = _
    rw [ih, Finset.sum_range_succ, Finset.sum_range_succ]
    by_cases h1 : ω ∈ elig k
    · by_cases h2 : ω ∈ succ k
      · simp [Set.indicator, h1, h2, pow_succ]
        ring
      · simp [Set.indicator, h1, h2, pow_succ]
        ring
    · simp [Set.indicator, h1]

/-- The weight after `k` trials is measurable with respect to the past `F k`. -/
theorem measurable_successWeight {F G : ℕ → MeasurableSpace Ω} (hFmono : Monotone F)
    (hGF : ∀ k, G k ≤ F (k + 1)) {succ elig : ℕ → Set Ω}
    (hsucc : ∀ k, MeasurableSet[G k] (succ k)) (helig : ∀ k, MeasurableSet[F k] (elig k))
    (z c : ℝ≥0∞) (k : ℕ) : Measurable[F k] (successWeight succ elig z c k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have h1 : MeasurableSet[F (k + 1)] (elig k) := hFmono (Nat.le_succ k) _ (helig k)
    have h2 : MeasurableSet[F (k + 1)] (succ k) := hGF k _ (hsucc k)
    have ih' : Measurable[F (k + 1)] (successWeight succ elig z c k) :=
      ih.mono (hFmono (Nat.le_succ k)) le_rfl
    exact ih'.mul ((measurable_const.indicator h1.compl).add
      ((measurable_const.indicator h1).mul
        ((measurable_const.indicator h2).add (measurable_const.indicator h2.compl))))

/-- One more trial does not raise the mean weight, when every trial's `z`-weighted success
probability plus its failure probability is at most `c`. -/
theorem lintegral_successWeight_succ_le {P : Measure Ω} {F G : ℕ → MeasurableSpace Ω}
    (hF : ∀ k, F k ≤ mΩ) (hG : ∀ k, G k ≤ mΩ) (hFmono : Monotone F)
    (hGF : ∀ k, G k ≤ F (k + 1)) (hind : ∀ k, Indep (F k) (G k) P) {succ elig : ℕ → Set Ω}
    (hsucc : ∀ k, MeasurableSet[G k] (succ k)) (helig : ∀ k, MeasurableSet[F k] (elig k))
    {z c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤) (hc : ∀ k, z * P (succ k) + P (succ k)ᶜ ≤ c)
    (k : ℕ) :
    ∫⁻ ω, successWeight succ elig z c (k + 1) ω ∂P
      ≤ ∫⁻ ω, successWeight succ elig z c k ω ∂P := by
  set V := successWeight succ elig z c k with hV_def
  have hVm : Measurable[F k] V := measurable_successWeight hFmono hGF hsucc helig z c k
  have hV : Measurable V := hVm.mono (hF k) le_rfl
  have hE : MeasurableSet (elig k) := hF k _ (helig k)
  have hS : MeasurableSet (succ k) := hG k _ (hsucc k)
  have hsplit : ∀ ω, successWeight succ elig z c (k + 1) ω
      = (elig k)ᶜ.indicator V ω
        + (elig k).indicator (fun ω => V ω * c⁻¹) ω
          * ((succ k).indicator (fun _ => z) ω + (succ k)ᶜ.indicator 1 ω) := by
    intro ω
    show V ω * ((elig k)ᶜ.indicator 1 ω + (elig k).indicator (fun _ => c⁻¹) ω
        * ((succ k).indicator (fun _ => z) ω + (succ k)ᶜ.indicator 1 ω)) = _
    by_cases h1 : ω ∈ elig k
    · simp [Set.indicator, h1, mul_assoc]
    · simp [Set.indicator, h1]
  have hgm : Measurable[G k] fun ω => (succ k).indicator (fun _ => z) ω
      + (succ k)ᶜ.indicator 1 ω :=
    (measurable_const.indicator (hsucc k)).add (measurable_const.indicator (hsucc k).compl)
  rw [lintegral_congr hsplit, lintegral_add_left (hV.indicator hE.compl),
    lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace (hF k) (hG k)
      (hind k) ((hVm.mul_const _).indicator (helig k)) hgm,
    lintegral_add_left (measurable_const.indicator hS), lintegral_indicator_const hS,
    lintegral_indicator_one hS.compl]
  calc ∫⁻ ω, (elig k)ᶜ.indicator V ω ∂P
        + (∫⁻ ω, (elig k).indicator (fun ω => V ω * c⁻¹) ω ∂P) * (z * P (succ k) + P (succ k)ᶜ)
      ≤ ∫⁻ ω, (elig k)ᶜ.indicator V ω ∂P
        + (∫⁻ ω, (elig k).indicator (fun ω => V ω * c⁻¹) ω ∂P) * c := by
        gcongr
        exact hc k
    _ = ∫⁻ ω, (elig k)ᶜ.indicator V ω ∂P + ∫⁻ ω, (elig k).indicator V ω ∂P := by
        rw [lintegral_indicator hE, lintegral_indicator hE,
          lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hc0), mul_assoc,
          ENNReal.inv_mul_cancel hc0 hctop, mul_one]
    _ = ∫⁻ ω, V ω ∂P := by
        rw [← lintegral_add_left (hV.indicator hE.compl)]
        exact lintegral_congr fun ω => Set.indicator_compl_add_self_apply _ _ _

/-- **Few successes among trials whose eligibility the past decides**
(`measure_few_successes_le_of_indep`). Under the hypotheses of `measure_no_success_le_of_indep`,
let `0 < z ≤ 1` and `0 < c ≤ 1` with `z P (succ k) + P (succ k)ᶜ ≤ c` for every trial; for a
success probability of at least `p` this holds with `c = 1 - p (1 - z)`. Then the probability that
at most `m` eligible trials among the first `N` succeed while at least `n` of them are eligible is
at most `c ^ n / z ^ m`. -/
theorem measure_few_successes_le_of_indep {P : Measure Ω} [IsProbabilityMeasure P]
    {F G : ℕ → MeasurableSpace Ω} (hF : ∀ k, F k ≤ mΩ) (hG : ∀ k, G k ≤ mΩ)
    (hFmono : Monotone F) (hGF : ∀ k, G k ≤ F (k + 1)) (hind : ∀ k, Indep (F k) (G k) P)
    {succ elig : ℕ → Set Ω} (hsucc : ∀ k, MeasurableSet[G k] (succ k))
    (helig : ∀ k, MeasurableSet[F k] (elig k)) {z c : ℝ≥0∞} (hz0 : z ≠ 0) (hz1 : z ≤ 1)
    (hc0 : c ≠ 0) (hc1 : c ≤ 1) (hc : ∀ k, z * P (succ k) + P (succ k)ᶜ ≤ c) (N m n : ℕ) :
    P {ω | ∑ k ∈ Finset.range N, (elig k ∩ succ k).indicator (fun _ => (1 : ℕ)) ω ≤ m
        ∧ n ≤ ∑ k ∈ Finset.range N, (elig k).indicator (fun _ => (1 : ℕ)) ω}
      ≤ c ^ n * (z ^ m)⁻¹ := by
  have hctop : c ≠ ⊤ := (hc1.trans_lt ENNReal.one_lt_top).ne
  have hztop : z ≠ ⊤ := (hz1.trans_lt ENNReal.one_lt_top).ne
  have hint : ∀ k, ∫⁻ ω, successWeight succ elig z c k ω ∂P ≤ 1 := by
    intro k
    induction k with
    | zero => simp [successWeight]
    | succ k ih =>
      exact (lintegral_successWeight_succ_le hF hG hFmono hGF hind hsucc helig hc0 hctop hc
        k).trans ih
  have hVm : Measurable (successWeight succ elig z c N) :=
    (measurable_successWeight hFmono hGF hsucc helig z c N).mono (hF N) le_rfl
  set ε₀ : ℝ≥0∞ := z ^ m * c⁻¹ ^ n with hε₀
  have hε₀0 : ε₀ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hz0) (pow_ne_zero _ (ENNReal.inv_ne_zero.2 hctop))
  have hε₀top : ε₀ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top hztop) (ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 hc0))
  have hsub : {ω | ∑ k ∈ Finset.range N, (elig k ∩ succ k).indicator (fun _ => (1 : ℕ)) ω ≤ m
        ∧ n ≤ ∑ k ∈ Finset.range N, (elig k).indicator (fun _ => (1 : ℕ)) ω}
      ⊆ {ω | ε₀ ≤ successWeight succ elig z c N ω} := by
    rintro ω ⟨h1, h2⟩
    show ε₀ ≤ successWeight succ elig z c N ω
    rw [successWeight_eq]
    exact mul_le_mul' (pow_le_pow_of_le_one zero_le hz1 h1)
      (pow_le_pow_right₀ (ENNReal.one_le_inv.2 hc1) h2)
  calc P {ω | ∑ k ∈ Finset.range N, (elig k ∩ succ k).indicator (fun _ => (1 : ℕ)) ω ≤ m
        ∧ n ≤ ∑ k ∈ Finset.range N, (elig k).indicator (fun _ => (1 : ℕ)) ω}
      ≤ P {ω | ε₀ ≤ successWeight succ elig z c N ω} := measure_mono hsub
    _ ≤ (∫⁻ ω, successWeight succ elig z c N ω ∂P) / ε₀ :=
        meas_ge_le_lintegral_div hVm.aemeasurable hε₀0 hε₀top
    _ ≤ 1 / ε₀ := by gcongr; exact hint N
    _ = c ^ n * (z ^ m)⁻¹ := by
        rw [hε₀, one_div, ENNReal.mul_inv (Or.inr (ENNReal.pow_ne_top
          (ENNReal.inv_ne_top.2 hc0))) (Or.inl (ENNReal.pow_ne_top hztop)), ← ENNReal.inv_pow,
          inv_inv, mul_comm]

end FewSuccesses

/-! ## Conditioning on a variable with countably many values -/

/-- **Conditioning on a variable with countably many values** (`measure_le_of_indep_countable`).
Let `C` be measurable with countably many values, with `σ(C)` independent of a sub-σ-algebra
`m'`, and let every point of the event `E` either have `C` in a set `B` or lie in the event
`Ea (C ω) ∈ m'`. If every `Ea a` with `a ∉ B` has probability at most `c`, then
`P E ≤ P (C ⁻¹' B) + c`. -/
theorem measure_le_of_indep_countable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α] {P : Measure Ω} [IsProbabilityMeasure P]
    {C : Ω → α} (hC : Measurable C) {m' : MeasurableSpace Ω}
    (hind : Indep (MeasurableSpace.comap C inferInstance) m' P) {E : Set Ω} {B : Set α}
    {Ea : α → Set Ω} (hEa : ∀ a, MeasurableSet[m'] (Ea a))
    (hcover : ∀ ω ∈ E, C ω ∈ B ∨ ω ∈ Ea (C ω)) {c : ℝ≥0∞} (hc : ∀ a ∉ B, P (Ea a) ≤ c) :
    P E ≤ P (C ⁻¹' B) + c := by
  classical
  have hsub : E ⊆ C ⁻¹' B ∪ ⋃ a, (if a ∈ B then ∅ else C ⁻¹' {a} ∩ Ea a) := by
    intro ω hω
    rcases hcover ω hω with h | h
    · exact Or.inl h
    · by_cases hB : C ω ∈ B
      · exact Or.inl hB
      · refine Or.inr (Set.mem_iUnion.2 ⟨C ω, ?_⟩)
        rw [ite_eq_right hB]
        exact ⟨rfl, h⟩
  have hpiece : ∀ a, P (if a ∈ B then ∅ else C ⁻¹' {a} ∩ Ea a) ≤ P (C ⁻¹' {a}) * c := by
    intro a
    by_cases hB : a ∈ B
    · rw [ite_eq_left hB]
      simp
    · rw [ite_eq_right hB, (Indep_iff _ _ P).1 hind _ _ ⟨{a}, measurableSet_singleton a, rfl⟩
        (hEa a)]
      gcongr
      exact hc a hB
  have hsum : ∑' a, P (C ⁻¹' {a}) ≤ 1 := by
    rw [← measure_iUnion (f := fun a => C ⁻¹' {a})
      (fun a b hab => Set.disjoint_left.2 fun ω h1 h2 =>
      hab ((Set.mem_singleton_iff.1 h1).symm.trans (Set.mem_singleton_iff.1 h2)))
      fun a => hC (measurableSet_singleton a)]
    exact prob_le_one
  calc P E ≤ P (C ⁻¹' B) + P (⋃ a, (if a ∈ B then ∅ else C ⁻¹' {a} ∩ Ea a)) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ P (C ⁻¹' B) + ∑' a, P (C ⁻¹' {a}) * c := by
        gcongr
        exact (measure_iUnion_le _).trans (tsum_le_tsum hpiece)
    _ = P (C ⁻¹' B) + (∑' a, P (C ⁻¹' {a})) * c := by rw [ENNReal.tsum_mul_right]
    _ ≤ P (C ⁻¹' B) + 1 * c := by gcongr
    _ = P (C ⁻¹' B) + c := by rw [one_mul]

/-! ## Jumps of a unit-jump count -/

/-- The law of the sum of `n` lengths equal to one is the point mass at `n`. -/
theorem sumLaw_dirac_one (n : ℕ) :
    GenerativeWorld.sumLaw (Measure.dirac (1 : ℝ)) n = Measure.dirac (n : ℝ) := by
  induction n with
  | zero => simp [GenerativeWorld.sumLaw]
  | succ n ih =>
    show GenerativeWorld.sumLaw (Measure.dirac 1) n ∗ Measure.dirac 1
      = Measure.dirac ((n + 1 : ℕ) : ℝ)
    rw [ih, Measure.dirac_conv_dirac]
    push_cast
    rfl

/-- **A count jumps in a window with the Poisson probability** (`le_measure_inc_ge_one`). For an
episode process with unit lengths (a Poisson count) and rate `rate`, the increment over a window
of length `τ ≥ 0` is at least one with probability at least `1 - exp (-rate τ)`. -/
theorem le_measure_inc_ge_one {Ω : Type*} [MeasurableSpace Ω] {rate : ℝ} {X : Ω → ℝ → ℝ}
    {P : Measure Ω} (hX : EpisodeProcess rate (Measure.dirac 1) X P) (t : ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) :
    1 - ENNReal.ofReal (Real.exp (-(rate * τ)))
      ≤ (P.map fun ω => X ω (t + τ) - X ω t) (Set.Ici 1) := by
  have _ := hX.prob
  have hlaw := hX.law t (t + τ) (by linarith)
  have _ : IsProbabilityMeasure (P.map fun ω => X ω (t + τ) - X ω t) :=
    (Measure.isProbabilityMeasure_map_iff hlaw.aemeasurable).2 inferInstance
  have hIio : (P.map fun ω => X ω (t + τ) - X ω t) (Set.Iio 1)
      = ENNReal.ofReal (Real.exp (-(rate * τ))) := by
    rw [hlaw.map_eq]
    have e : rate * (t + τ - t) = rate * τ := by ring
    rw [e, GenerativeWorld.pauseLaw, Measure.sum_apply _ measurableSet_Iio]
    have hterm : ∀ n : ℕ, (poissonMeasure (Real.toNNReal (rate * τ)) {n}
        • GenerativeWorld.sumLaw (Measure.dirac 1) n) (Set.Iio 1)
        = if n = 0 then poissonMeasure (Real.toNNReal (rate * τ)) {0} else 0 := by
      intro n
      rw [smul_apply, sumLaw_dirac_one, Measure.dirac_apply' _ measurableSet_Iio]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have : ¬ ((n : ℝ) < 1) := by
          have : (1 : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        simp [Set.indicator, this, hn.ne']
    rw [tsum_congr hterm, tsum_ite_eq, poissonMeasure_singleton,
      Real.coe_toNNReal _ (mul_nonneg hX.rate_nonneg hτ)]
    simp
  have hcompl : (Set.Iio (1 : ℝ))ᶜ = Set.Ici 1 := by
    ext x
    simp
  rw [← hcompl, prob_compl_eq_one_sub measurableSet_Iio, hIio]

end Unisono.Solutions.Optimal.V2
