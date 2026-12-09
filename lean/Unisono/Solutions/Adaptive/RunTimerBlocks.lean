/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunLags
public import Unisono.Solutions.Adaptive.AlgorithmProbeRun

/-!
# The capture blocks handed over between two timer events of the sender

The sender ends a round at a timer event, so a round can run over its length by the capture blocks
handed over since the last timer event, `timerBlocks` of `Unisono.Solutions.Adaptive.RoundEnds`.
This file bounds that count in a world built from a regular draw.

The timer of a host is on a grid of its clock with spacing `tick` (`algo_timer_grid`). The pending
timer of the sender is therefore at most one `tick` of its clock after its last timer event, or
after its first event if it has handled no timer event. No event is handled after a pending timer
is due, so every block handed over since then is handed over within `e^κ tick` of true time, for
the clock tolerance `κ`. The capture device fills a block in at least `capBlock e^(-κ) / rate`,
and the first block of the span waited at most its handover lag.

* `exists_handlesAt_of_mem_views`: an event in the view of a host was handled at an earlier step,
  with the reading of its clock at that step.
* `views_prefix`: the view of a host only grows.
* `read_eventTime_le_add_tick`: the clock of a host reads at most one `tick` more at a step than
  at its last timer event before the step.
* `timerBlocks_le`: the blocks handed over since the last timer event of the sender are at most
  `1 + (e^κ tick + V) rate e^κ / capBlock`, where `V` bounds the handover lag of the blocks
  handed over so far.

What this file does not show: a bound of the handover lag.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld

variable {H : Type} {R : ℕ} [DecidableEq H]

/-! ## The views of a run -/

/-- **An event in the view of a host was handled at an earlier step**
(`exists_handlesAt_of_mem_views`), and its reading is that of the clock of the host at the time
of that step. -/
theorem exists_handlesAt_of_mem_views {Msg : Type} (σ : CodedSolution H R Msg) (w : World H R)
    (la : ℕ+) {n : ℕ} {h : H} {ev : Event H R (Msg × CodedSend)}
    (hev : ev ∈ (σ.states w la n).views h) :
    ∃ j < n, ev.reading = (w.clock h).read (σ.eventTime w la j)
      ∧ HandlesAt σ w la j h ev.observation := by
  induction n with
  | zero => simp [CodedSolution.states, CodedState.start, State.start] at hev
  | succ n ih =>
    obtain ⟨h₀, obs, hv, -⟩ := states_succ_cases σ w la n
    rw [hv] at hev
    by_cases hh : h = h₀
    · subst hh
      rw [Function.update_self, List.mem_append, List.mem_singleton] at hev
      rcases hev with h1 | rfl
      · obtain ⟨j, hj, h2⟩ := ih h1
        exact ⟨j, Nat.lt_succ_of_lt hj, h2⟩
      · exact ⟨n, Nat.lt_succ_self n, rfl, by rw [HandlesAt, hv, Function.update_self]⟩
    · rw [Function.update_of_ne hh] at hev
      obtain ⟨j, hj, h2⟩ := ih hev
      exact ⟨j, Nat.lt_succ_of_lt hj, h2⟩

/-- **The view of a host only grows** (`views_prefix`): its view at a step starts with its view
at every earlier step. -/
theorem views_prefix {Msg : Type} (σ : CodedSolution H R Msg) (w : World H R) (la : ℕ+) (h : H)
    {n n' : ℕ} (hn : n ≤ n') : (σ.states w la n).views h <+: (σ.states w la n').views h := by
  induction hn with
  | refl => exact List.prefix_refl _
  | @step k _ ih =>
    obtain ⟨h₀, obs, hv, -⟩ := states_succ_cases σ w la k
    rw [hv]
    by_cases hh : h = h₀
    · subst hh
      rw [Function.update_self]
      exact ih.trans (List.prefix_append _ _)
    · rwa [Function.update_of_ne hh]

/-! ## One tick of the clock since the last timer event -/

variable {cfg : ToldConfig H R ℝ} {p : ProtocolParams ℝ} {w : World H R} {la : ℕ+}

/-- **The clock of a host reads at most one `tick` more than at its last timer event**
(`read_eventTime_le_add_tick`). Let host `h` handle an event at step `j < n`, and let every step
before `n` at which `h` handles a timer event be `j` or earlier. Then the clock of `h` reads at
step `n` at most `tick` more than at step `j`: the pending timer of `h` is one grid point after
its last timer event, or after its first event, and no step is later than a pending timer. -/
theorem read_eventTime_le_add_tick (hsurj : ∀ h c, ∃ t, (w.clock h).read t = c)
    (htick : 0 < p.tick) (h : H) {j n : ℕ} (hjn : j < n)
    {obs : Observation H R (Msg H R ℝ × CodedSend)}
    (hj : HandlesAt (adaptiveCodedSolution cfg p) w la j h obs)
    (hlast : ∀ j' < n, HandlesAt (adaptiveCodedSolution cfg p) w la j' h .timer → j' ≤ j) :
    (w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la n)
      ≤ (w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la j) + p.tick := by
  have hmono := (w.clock h).strictMono.monotone
  have hpre := views_prefix (adaptiveCodedSolution cfg p) w la h (Nat.succ_le_of_lt hjn)
  rcases algo_timer_grid (cfg := cfg) (lookahead := la) hsurj htick n h with
    ⟨hv, -⟩ | ⟨e, rest, u, N, hv, hread, hu, -, hur⟩
  · exact absurd hv (views_ne_nil_of_handlesAt hj hjn)
  have hmem : u ∈ ((adaptiveCodedSolution cfg p).states w la n).timers.filter
      (fun u => decide (u.host = h)) := by
    rw [hu]
    exact List.mem_singleton_self u
  have hdue := ((adaptiveCodedSolution cfg p).eventTime_dueFrom w la n).2.2.2 u
    (List.mem_filter.1 hmem).1
  have h1 := hmono hdue
  rw [hur] at h1
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have he : e ∈ ((adaptiveCodedSolution cfg p).states w la (j + 1)).views h := by
      obtain ⟨t, ht⟩ := hpre
      rw [hv] at ht
      cases hc : ((adaptiveCodedSolution cfg p).states w la (j + 1)).views h with
      | nil => exact absurd hc (views_ne_nil_of_handlesAt hj (Nat.lt_succ_self j))
      | cons a l =>
        rw [hc, List.cons_append] at ht
        rw [(List.cons.inj ht).1]
        exact List.mem_cons_self
    obtain ⟨j₁, hj₁, hr, -⟩ := exists_handlesAt_of_mem_views _ w la he
    have h2 : e.reading ≤ (w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la j) := by
      rw [hr]
      exact hmono ((adaptiveCodedSolution cfg p).eventTime_mono w la (Nat.lt_succ_iff.1 hj₁))
    have h3 : (⌊e.reading / p.tick⌋ : ℝ) * p.tick ≤ e.reading :=
      (le_div_iff₀ htick).1 (Int.floor_le _)
    push_cast at h1
    linarith
  · have hin : ((⌊e.reading / p.tick⌋ + 1 + ((N - 1 : ℕ) : ℤ) : ℤ) : ℝ) * p.tick
        ∈ timerEventReadings (((adaptiveCodedSolution cfg p).states w la n).views h) := by
      rw [hread]
      exact List.mem_map.2 ⟨N - 1, List.mem_range.2 (by omega), rfl⟩
    unfold timerEventReadings at hin
    obtain ⟨ev, hev, hsome⟩ := List.mem_filterMap.1 hin
    obtain ⟨j', hj', hr, hat⟩ := exists_handlesAt_of_mem_views _ w la hev
    have hobs : ev.observation = .timer
        ∧ ev.reading = ((⌊e.reading / p.tick⌋ + 1 + ((N - 1 : ℕ) : ℤ) : ℤ) : ℝ) * p.tick := by
      cases ho : ev.observation <;> simp [ho] at hsome
      exact ⟨rfl, by push_cast; exact hsome⟩
    rw [hobs.1] at hat
    have h2 := hmono ((adaptiveCodedSolution cfg p).eventTime_mono w la (hlast j' hj' hat))
    rw [← hr, hobs.2] at h2
    have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub hN, Nat.cast_one]
    push_cast at h1 h2
    rw [hN1] at h2
    linarith

/-! ## The blocks handed over since the last timer event -/

variable {m : Told H R} {f : Member m} {d : Draw H R}

omit [DecidableEq H] in
/-- In a world built from a draw, the capture of the first frame of a block is before the
handover of the block. -/
theorem devices_capture_first_le_handed {w : World H R} (hw : Devices m f d w) (b : ℕ) :
    w.source.capture (w.source.first b) ≤ w.source.handed b := by
  refine le_trans (w.source.capture_strictMono.monotone ?_) (w.source.handed_after b)
  rw [hw.capture_first, hw.capture_first, Nat.add_mul, Nat.one_mul]
  have := m.devBlockSize_pos none
  omega

/-- **The handovers since the last timer event of the sender span at most one tick**
(`handed_sub_handed_lastTimer_le`): a block `b` that the sender has counted at step `s` and had
not counted at its last timer event before `s` is handed over at most `e^κ tick` after the first
block that it had not counted then. -/
theorem handed_sub_handed_lastTimer_le {w : World H R} (hw : Devices m f d w) (hd : d.Regular f)
    (p : ProtocolParams ℝ) (la : ℕ+) (htick : 0 < p.tick)
    (hpass : ∀ T : Time, ∃ n,
      T < (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n) {s b : ℕ}
    (hb1 : (hostAt (ToldConfig.ofTold m) p w la
      (lastTimer (ToldConfig.ofTold m) p w la s) (ToldConfig.ofTold m).sender).capCount < b)
    (hb2 : b < (hostAt (ToldConfig.ofTold m) p w la s (ToldConfig.ofTold m).sender).capCount) :
    w.source.handed b - w.source.handed (hostAt (ToldConfig.ofTold m) p w la
        (lastTimer (ToldConfig.ofTold m) p w la s) (ToldConfig.ofTold m).sender).capCount
      ≤ Real.exp m.clockTolerance * p.tick := by
  set cfg := ToldConfig.ofTold m with hcfg
  set σ := adaptiveCodedSolution cfg p with hσ
  set ℓ := lastTimer cfg p w la s with hℓ
  have hs : w.sender = cfg.sender := hw.sender_eq
  have hsurj : ∀ h c, ∃ t, (w.clock h).read t = c := fun h c =>
    ⟨d.timeOf f h c, by rw [hw.clock h]; exact hd.reading_timeOf h c⟩
  have hcm := sender_capCount_mono cfg p w la
  obtain ⟨n, hat, htime, hcount⟩ := handover_step cfg p w la hs hpass b
  have hns : n < s := by
    by_contra hge
    have := hcm (not_lt.1 hge)
    simp only [hcount] at this
    omega
  have hℓn : ℓ < n := by
    by_contra hge
    have := hcm (not_lt.1 hge)
    simp only [hcount] at this
    omega
  -- the clock of the sender reads at most one tick more at step `n` than at a step `j₀` at or
  -- before which the first uncounted block is not yet handed over
  obtain ⟨j₀, hj₀, hread⟩ : ∃ j₀, σ.eventTime w la j₀
        ≤ w.source.handed (hostAt cfg p w la ℓ cfg.sender).capCount
      ∧ (w.clock cfg.sender).read (σ.eventTime w la n)
        ≤ (w.clock cfg.sender).read (σ.eventTime w la j₀) + p.tick := by
    by_cases hex : ∃ j, j < s ∧ HandlesAt σ w la j cfg.sender .timer
    · have hbdd : BddAbove {j | j < s ∧ HandlesAt σ w la j cfg.sender .timer} :=
        ⟨s, fun j hj => hj.1.le⟩
      have hmem : ℓ ∈ {j | j < s ∧ HandlesAt σ w la j cfg.sender .timer} :=
        Nat.sSup_mem hex hbdd
      refine ⟨ℓ, ?_, read_eventTime_le_add_tick hsurj htick cfg.sender hℓn hmem.2
        fun j' hj' hat' => le_csSup hbdd ⟨hj'.trans hns, hat'⟩⟩
      have h1 := (σ.eventTime_dueFrom w la ℓ).1
      rwa [← (hostAt_sender cfg p w la hs ℓ).1] at h1
    · have hemp : {j | j < s ∧ HandlesAt σ w la j cfg.sender .timer} = ∅ :=
        Set.eq_empty_of_forall_notMem fun j hj => hex ⟨j, hj⟩
      have hℓ0 : ℓ = 0 := (congrArg sSup hemp).trans csSup_empty
      have hc0 : (hostAt cfg p w la ℓ cfg.sender).capCount = 0 := by
        rw [hℓ0]
        exact (hostAt_sender cfg p w la hs 0).1
      obtain ⟨n₀, hat₀, htime₀, hcount₀⟩ := handover_step cfg p w la hs hpass 0
      have hn₀ : n₀ < n := by
        by_contra hge
        have := hcm (not_lt.1 hge)
        simp only [hcount, hcount₀] at this
        omega
      refine ⟨n₀, by rw [hc0, htime₀], read_eventTime_le_add_tick hsurj htick cfg.sender hn₀ hat₀
        fun j' hj' hat' => absurd ⟨j', hj'.trans hns, hat'⟩ hex⟩
  have hle : σ.eventTime w la j₀ ≤ σ.eventTime w la n := by
    rw [htime]
    exact hj₀.trans (w.source.handed_mono hb1.le)
  have hlow := (reading_sub_bounds hd cfg.sender hle).1
  rw [← hw.clock, ← hw.clock, htime] at hlow
  rw [htime] at hread
  have hexp : Real.exp m.clockTolerance * Real.exp (-m.clockTolerance) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h5 : w.source.handed b - σ.eventTime w la j₀
      = Real.exp m.clockTolerance
        * (Real.exp (-m.clockTolerance) * (w.source.handed b - σ.eventTime w la j₀)) := by
    rw [← mul_assoc, hexp, one_mul]
  have h6 : Real.exp (-m.clockTolerance) * (w.source.handed b - σ.eventTime w la j₀)
      ≤ p.tick := by linarith
  have h7 := mul_le_mul_of_nonneg_left h6 (Real.exp_pos m.clockTolerance).le
  linarith

/-- **The blocks handed over since the last timer event of the sender** (`timerBlocks_le`): at
most `1 + (e^κ tick + V) rate e^κ / capBlock`, where `V` bounds the time from the capture of the
first frame to the handover of every block that the sender has counted. -/
theorem timerBlocks_le {w : World H R} (hw : Devices m f d w) (hd : d.Regular f)
    (p : ProtocolParams ℝ) (la : ℕ+) (htick : 0 < p.tick)
    (hpass : ∀ T : Time, ∃ n,
      T < (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n) {s : ℕ} {V : ℝ}
    (hV0 : 0 ≤ V)
    (hV : ∀ j < (hostAt (ToldConfig.ofTold m) p w la s (ToldConfig.ofTold m).sender).capCount,
      w.source.handed j - w.source.capture (w.source.first j) ≤ V) :
    (timerBlocks (ToldConfig.ofTold m) p w la s : ℝ)
      ≤ 1 + (Real.exp m.clockTolerance * p.tick + V)
        * (m.rate * Real.exp m.clockTolerance / (ToldConfig.ofTold m).capBlock) := by
  have hbs : (0 : ℝ) < (m.devBlockSize none : ℝ) := by exact_mod_cast m.devBlockSize_pos none
  have hcb : ((ToldConfig.ofTold m).capBlock : ℝ) = (m.devBlockSize none : ℝ) := by
    rw [capBlock_ofTold]
  have ha0 : 0 ≤ (Real.exp m.clockTolerance * p.tick + V)
      * (m.rate * Real.exp m.clockTolerance / (ToldConfig.ofTold m).capBlock) := by
    rw [hcb]
    have := Real.exp_pos m.clockTolerance
    have := m.rate_pos
    positivity
  rw [timerBlocks_cast]
  set n₁ := (hostAt (ToldConfig.ofTold m) p w la (lastTimer (ToldConfig.ofTold m) p w la s)
    (ToldConfig.ofTold m).sender).capCount with hn₁
  set n₂ := (hostAt (ToldConfig.ofTold m) p w la s (ToldConfig.ofTold m).sender).capCount
    with hn₂
  rcases Nat.lt_or_ge (n₁ + 1) n₂ with hlt | hge
  · have hb1 : n₁ < n₂ - 1 := by omega
    have hb2 : n₂ - 1 < n₂ := by omega
    have h1 : w.source.handed (n₂ - 1) - w.source.handed n₁
        ≤ Real.exp m.clockTolerance * p.tick :=
      handed_sub_handed_lastTimer_le hw hd p la htick hpass hb1 hb2
    have h2 := devices_capture_first_le_handed hw (n₂ - 1)
    have h3 := hV n₁ (by omega)
    have h4 := (devices_capture_add_bounds hw hd (n₁ * m.devBlockSize none)
      ((n₂ - 1 - n₁) * m.devBlockSize none)).1
    have hidx : n₁ * m.devBlockSize none + (n₂ - 1 - n₁) * m.devBlockSize none
        = (n₂ - 1) * m.devBlockSize none := by
      rw [← Nat.add_mul]
      congr 1
      omega
    have hcast : (((n₂ - 1 - n₁) * m.devBlockSize none : ℕ) : ℝ)
        = ((n₂ : ℝ) - 1 - n₁) * (m.devBlockSize none : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [hidx, hcast] at h4
    rw [← hw.capture_first, ← hw.capture_first] at h4
    have h5 : ((n₂ : ℝ) - 1 - n₁) * (m.devBlockSize none : ℝ)
        * (Real.exp (-m.clockTolerance) / m.rate) ≤ Real.exp m.clockTolerance * p.tick + V := by
      linarith
    have hexp : Real.exp (-m.clockTolerance) * Real.exp m.clockTolerance = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hfac : 0 ≤ m.rate * Real.exp m.clockTolerance / (m.devBlockSize none : ℝ) :=
      div_nonneg (mul_nonneg m.rate_pos.le (Real.exp_pos _).le) hbs.le
    have h6 := mul_le_mul_of_nonneg_right h5 hfac
    have h7 : ((n₂ : ℝ) - 1 - n₁) * (m.devBlockSize none : ℝ)
          * (Real.exp (-m.clockTolerance) / m.rate)
          * (m.rate * Real.exp m.clockTolerance / (m.devBlockSize none : ℝ))
        = ((n₂ : ℝ) - 1 - n₁) * (Real.exp (-m.clockTolerance) * Real.exp m.clockTolerance) := by
      field_simp [m.rate_pos.ne']
    rw [h7, hexp, mul_one] at h6
    rw [hcb]
    linarith
  · have h1 : (n₂ : ℝ) ≤ (n₁ : ℝ) + 1 := by exact_mod_cast hge
    linarith

/-! ## The bound up to a time, and its growth -/

/-- **The largest value of a sequence up to an index** (`runMax`). -/
def runMax (A : ℕ → ℝ) (n : ℕ) : ℝ :=
  (Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.2 n.succ_pos⟩ A

theorem le_runMax (A : ℕ → ℝ) {j n : ℕ} (h : j ≤ n) : A j ≤ runMax A n :=
  Finset.le_sup' A (Finset.mem_range.2 (Nat.lt_succ_of_le h))

/-- The largest value so far of a sequence that grows slower than linearly grows slower than
linearly. -/
theorem growthRateLe_runMax {A : ℕ → ℝ} (h : GrowthRateLe A 0) : GrowthRateLe (runMax A) 0 :=
  fun η hη => by
    obtain ⟨b, hb⟩ := h η hη
    refine ⟨b, fun n => Finset.sup'_le _ _ fun j hj => (hb j).trans ?_⟩
    have hjn : (j : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have h1 := mul_le_mul_of_nonneg_left hjn (by linarith : (0 : ℝ) ≤ 0 + η)
    linarith

/-- **An index past the capture blocks that start by time `T`** (`blocksBy`): the time from the
capture of frame `0` to `T`, in blocks at the fastest clock, rounded up. -/
def blocksBy (m : Told H R) (w : World H R) (T : ℝ) : ℕ :=
  ⌈max 0 (T - w.source.capture 0)
    * (m.rate * Real.exp m.clockTolerance / (m.devBlockSize none : ℝ))⌉₊

omit [DecidableEq H] in
/-- A block whose first frame is captured by time `T` has index at most `blocksBy`. -/
theorem le_blocksBy {w : World H R} (hw : Devices m f d w) (hd : d.Regular f) {j : ℕ} {T : ℝ}
    (h : w.source.capture (w.source.first j) ≤ T) : j ≤ blocksBy m w T := by
  have hbs : (0 : ℝ) < (m.devBlockSize none : ℝ) := by exact_mod_cast m.devBlockSize_pos none
  have hfac : 0 ≤ m.rate * Real.exp m.clockTolerance / (m.devBlockSize none : ℝ) :=
    div_nonneg (mul_nonneg m.rate_pos.le (Real.exp_pos _).le) hbs.le
  have h1 := (devices_capture_sub_zero_bounds hw hd (w.source.first j)).1
  rw [hw.capture_first, Nat.cast_mul] at h1
  have h2 : (j : ℝ) * (m.devBlockSize none : ℝ) * (Real.exp (-m.clockTolerance) / m.rate)
      ≤ max 0 (T - w.source.capture 0) := by
    rw [hw.capture_first] at h
    exact le_max_of_le_right (by linarith)
  have h3 := mul_le_mul_of_nonneg_right h2 hfac
  have hexp : Real.exp (-m.clockTolerance) * Real.exp m.clockTolerance = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h4 : (j : ℝ) * (m.devBlockSize none : ℝ) * (Real.exp (-m.clockTolerance) / m.rate)
        * (m.rate * Real.exp m.clockTolerance / (m.devBlockSize none : ℝ))
      = (j : ℝ) * (Real.exp (-m.clockTolerance) * Real.exp m.clockTolerance) := by
    field_simp [m.rate_pos.ne']
  rw [h4, hexp, mul_one] at h3
  exact Nat.cast_le.1 (h3.trans (Nat.le_ceil _))

/-- **The bound of the blocks handed over since the last timer event, up to the time `τ N`**
(`timerBlockBound`): `timerBlocks_le` at the largest handover lag of the capture blocks that
start by `τ N`. -/
def timerBlockBound (m : Told H R) (w : World H R) (p : ProtocolParams ℝ) (τ : ℕ → ℝ) (N : ℕ) :
    ℝ :=
  1 + (Real.exp m.clockTolerance * p.tick
      + Real.sqrt (runMax
        (fun j => (w.source.handed j - w.source.capture (w.source.first j)) ^ 2)
        (blocksBy m w (τ N))))
    * (m.rate * Real.exp m.clockTolerance / (ToldConfig.ofTold m).capBlock)

/-- **The blocks handed over since the last timer event, at the steps up to the step after
`τ N`** (`timerBlocks_le_timerBlockBound`), are at most `timerBlockBound`. -/
theorem timerBlocks_le_timerBlockBound {w : World H R} (hw : Devices m f d w)
    (hd : d.Regular f) (p : ProtocolParams ℝ) (la : ℕ+) (htick : 0 < p.tick)
    (hpass : ∀ T : Time, ∃ n,
      T < (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n)
    (τ : ℕ → ℝ) (N : ℕ) {s' : ℕ}
    (hs' : s' ≤ stepAfter (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la hpass (τ N)) :
    (timerBlocks (ToldConfig.ofTold m) p w la s' : ℝ) ≤ timerBlockBound m w p τ N := by
  refine timerBlocks_le hw hd p la htick hpass (Real.sqrt_nonneg _) fun j hj => ?_
  have hs : w.sender = (ToldConfig.ofTold m).sender := hw.sender_eq
  have h1 : (hostAt (ToldConfig.ofTold m) p w la s' (ToldConfig.ofTold m).sender).capCount
      ≤ (hostAt (ToldConfig.ofTold m) p w la
        (stepAfter (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la hpass (τ N))
        (ToldConfig.ofTold m).sender).capCount :=
    sender_capCount_mono (ToldConfig.ofTold m) p w la hs'
  have h2 := (hostAt_sender (ToldConfig.ofTold m) p w la hs
    (stepAfter (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la hpass (τ N))).1
  have h3 := handed_le_of_lt_handedNext_stepAfter (ToldConfig.ofTold m) p w la hpass hs
    (lt_of_lt_of_le hj (h1.trans h2.le))
  have h5 := le_blocksBy hw hd ((devices_capture_first_le_handed hw j).trans h3)
  have h6 := le_runMax
    (fun j => (w.source.handed j - w.source.capture (w.source.first j)) ^ 2) h5
  calc w.source.handed j - w.source.capture (w.source.first j)
      ≤ |w.source.handed j - w.source.capture (w.source.first j)| := le_abs_self _
    _ = Real.sqrt ((w.source.handed j - w.source.capture (w.source.first j)) ^ 2) :=
        (Real.sqrt_sq_eq_abs _).symm
    _ ≤ _ := Real.sqrt_le_sqrt h6

omit [DecidableEq H] in
/-- **The square of the bound grows slower than linearly** (`growthRateLe_timerBlockBound_sq`),
if `τ` grows at most linearly and the square of the handover lag grows slower than linearly in
the block. -/
theorem growthRateLe_timerBlockBound_sq (m : Told H R) (w : World H R) (p : ProtocolParams ℝ)
    {τ : ℕ → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hτ : GrowthRateLe τ ρ)
    (hV2 : GrowthRateLe
      (fun j => (w.source.handed j - w.source.capture (w.source.first j)) ^ 2) 0) :
    GrowthRateLe (fun N => timerBlockBound m w p τ N ^ 2) 0 := by
  have hbs : (0 : ℝ) < (m.devBlockSize none : ℝ) := by exact_mod_cast m.devBlockSize_pos none
  have ha : 0 ≤ m.rate * Real.exp m.clockTolerance / (m.devBlockSize none : ℝ) :=
    div_nonneg (mul_nonneg m.rate_pos.le (Real.exp_pos _).le) hbs.le
  have h0 : GrowthRateLe (fun N => τ N - w.source.capture 0) ρ :=
    ((hτ.add (GrowthRateLe.const (-w.source.capture 0))).mono (add_zero ρ).le).mono_fun
      fun N => le_of_eq (sub_eq_add_neg _ _)
  have hJ : GrowthRateLe (fun N => (blocksBy m w (τ N) : ℝ))
      (m.rate * Real.exp m.clockTolerance / (m.devBlockSize none : ℝ) * ρ) := by
    refine ((((h0.max_zero hρ).const_mul ha).add (GrowthRateLe.const 1)).mono
      (add_zero _).le).mono_fun fun N => ?_
    have h1 := (Nat.ceil_lt_add_one (mul_nonneg (le_max_left 0 (τ N - w.source.capture 0))
      ha)).le
    unfold blocksBy
    linarith
  have hMJ := GrowthRateLe.comp le_rfl (mul_nonneg ha hρ) (growthRateLe_runMax hV2) hJ
  set a := m.rate * Real.exp m.clockTolerance / ((ToldConfig.ofTold m).capBlock : ℝ) with haa
  set t := Real.exp m.clockTolerance * p.tick with ht
  refine (((GrowthRateLe.const (2 + 4 * a ^ 2 * t ^ 2)).add
    (hMJ.const_mul (by positivity : (0 : ℝ) ≤ 4 * a ^ 2))).mono (by simp)).mono_fun fun N => ?_
  have hM0 : 0 ≤ runMax
      (fun j => (w.source.handed j - w.source.capture (w.source.first j)) ^ 2)
      (blocksBy m w (τ N)) :=
    (sq_nonneg _).trans (le_runMax
      (fun j => (w.source.handed j - w.source.capture (w.source.first j)) ^ 2)
      (Nat.zero_le _))
  have hq := Real.sq_sqrt hM0
  unfold timerBlockBound
  rw [← haa, ← ht]
  set q := Real.sqrt (runMax
    (fun j => (w.source.handed j - w.source.capture (w.source.first j)) ^ 2)
    (blocksBy m w (τ N))) with hqd
  nlinarith [sq_nonneg (1 - (t + q) * a), sq_nonneg ((t - q) * a)]

end Unisono.Solutions.Adaptive
