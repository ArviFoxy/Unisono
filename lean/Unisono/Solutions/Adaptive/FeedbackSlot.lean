/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.FeedbackKnown
public import Unisono.Solutions.Adaptive.LaneIdle

/-!
# A feedback message in an idle slot

In a slot of time in which the five processes of episodes at a host `a` and on its link to a host
`b` are idle (`IdleSlot`), a message from `a` to `b` is not held back at `a` or on the link and
is lost only when it is dropped. What remains of its delay are the jitters and the pauses of `b`
when it arrives.

* `IdleSlot.backlogM_eq_zero`: the backlog of every process is zero from the fixed time of the
  slot to its end.
* `LimitsHold`: the jitters that the messages from `a` to `b` share and the backlog of the pauses
  of `b` are at most `ℓ` over a stretch of time.
* `idle_message_delay`: in an idle slot in which these limits hold, a message that is not dropped
  and has a jitter of at most `J` is not lost and is observed at most `4 ℓ` plus the round trip
  plus `J` after it is sent.
* `exists_multiple_in_window`: the clock of a host reads a multiple of a period in every window
  that is long enough.
* `feedback_slot_known`: what such a slot gives the sender of the records of a speaker
  (`feedback_window_known`), when the first feedback message of the host of the speaker in the
  slot is neither dropped nor late.

What this file does not show: how often such a slot occurs.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open MeasureTheory ProbabilityTheory Filter
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost
open scoped ENNReal NNReal Topology

/-- **The backlog of a process is zero from the fixed time of an idle slot to its end**
(`IdleSlot.backlogM_eq_zero`). -/
theorem IdleSlot.backlogM_eq_zero {ι : Type*} {X : ι → ℝ → ℝ} {t₀ Wd Wu : ℝ} {j : ℕ}
    (h : IdleSlot X t₀ Wd Wu j) (hWd : 0 ≤ Wd) {i : ι} (hmono : Monotone (X i))
    (hright : ∀ t, ContinuousWithinAt (X i) (Set.Ici t) t) {τ : ℝ}
    (h₁ : t₀ + (j : ℝ) * (Wd + Wu) + Wd ≤ τ) (h₂ : τ ≤ t₀ + (j : ℝ) * (Wd + Wu) + Wd + Wu) :
    backlogM (X i) τ = 0 := by
  obtain ⟨hb, hinc⟩ := h i
  refine le_antisymm ?_ (backlogM_nonneg hright τ)
  refine (backlogM_le_waitIn hmono hright h₁ h₂).trans ?_
  rw [waitIn, valueAfter_eq (hright _), valueAfter_eq (hright _), hb, zero_add]
  have e : t₀ + (j : ℝ) * (Wd + Wu) + Wd + Wu = t₀ + ((j + 1 : ℕ) : ℝ) * (Wd + Wu) := by
    push_cast
    ring
  rw [e]
  have := hmono (show t₀ + (j : ℝ) * (Wd + Wu) ≤ t₀ + (j : ℝ) * (Wd + Wu) + Wd by linarith)
  linarith

section Message

variable {H : Type} {R : ℕ} {m : Told H R} {f : Member m} {d : Draw H R}

/-- The paths of the processes at a host and on its link are nondecreasing. -/
theorem LaneQueue.path_monotone (hd : d.Shaped f) (a b : H) (x : LaneQueue) :
    Monotone (LaneQueue.path a b d x) := by
  cases x
  exacts [hd.outage_monotone _ _, hd.mediumStorm_monotone _, hd.channelStorm_monotone,
    hd.hostPaused_monotone _, hd.linkPaused_monotone _ _]

/-- The paths of the processes at a host and on its link are right-continuous. -/
theorem LaneQueue.path_right (hd : d.Shaped f) (a b : H) (x : LaneQueue) (t : Time) :
    ContinuousWithinAt (LaneQueue.path a b d x) (Set.Ici t) t := by
  cases x
  exacts [hd.outage_right _ _ t, hd.mediumStorm_right _ t, hd.channelStorm_right t,
    hd.hostPaused_right _ t, hd.linkPaused_right _ _ t]

/-- **The limits hold over a stretch of time** (`LimitsHold`): from `t₀` to `t₁`, the jitter that
the outgoing messages of `a` share, the jitter of the link from `a` to `b`, the jitter that the
incoming messages of `b` share and the backlog of the pauses of `b` are at most `ℓ`. -/
def LimitsHold (d : Draw H R) (a b : H) (ℓ t₀ t₁ : ℝ) : Prop :=
  ∀ τ, t₀ ≤ τ → τ ≤ t₁ → d.txJitter a τ ≤ ℓ ∧ d.jitter a b τ ≤ ℓ ∧ d.rxJitter b τ ≤ ℓ
    ∧ GenerativeWorld.backlog (d.hostPaused b) τ ≤ ℓ

/-- The limits hold over every shorter stretch. -/
theorem LimitsHold.mono {a b : H} {ℓ t₀ t₁ t₀' t₁' : ℝ} (h : LimitsHold d a b ℓ t₀ t₁)
    (h₀ : t₀ ≤ t₀') (h₁ : t₁' ≤ t₁) : LimitsHold d a b ℓ t₀' t₁' :=
  fun τ hτ₀ hτ₁ => h τ (h₀.trans hτ₀) (hτ₁.trans h₁)

/-- **A message in an idle slot** (`idle_message_delay`): when the processes at `a` and on its
link to `b` are idle in a slot, and the limits hold from the fixed time `T` of the slot on, a
message from `a` to `b` that is sent at most `σ` after `T`, is not dropped and has a jitter of at
most `J` is not lost, and `b` observes it at most `4 ℓ` plus the round trip plus `J` after it is
sent. -/
theorem idle_message_delay (hd : d.Shaped f) {a b : H} {s Wd Wu σ ℓ J T : ℝ} {k : ℕ}
    (hT : T = s + (k : ℝ) * (Wd + Wu) + Wd) (hWd : 0 ≤ Wd) (hℓ : 0 ≤ ℓ) (hJ0 : 0 ≤ J)
    (hWu : σ + f.roundTrip a m.sender ≤ Wu)
    (hidle : IdleSlot (LaneQueue.path a b d) s Wd Wu k)
    (hlim : LimitsHold d a b ℓ T (T + σ + (3 * ℓ + f.roundTrip a b + J)))
    {t : Time} {q : ℕ} (h₁ : T ≤ t) (h₂ : t ≤ T + σ) (hdrop : d.dropped a b q = false)
    (hJ : d.pktJitter a b q ≤ J) :
    ¬ d.lost f a b t q ∧ d.observed f a b t q ≤ t + (4 * ℓ + f.roundTrip a b + J) := by
  subst hT
  set T := s + (k : ℝ) * (Wd + Wu) + Wd with hT
  have hrt := f.roundTrip_pos a m.sender
  have hrt' := f.roundTrip_pos a b
  have hsp := hd.split_mem a m.sender
  have hsp' := hd.split_mem a b
  have hz : ∀ (x : LaneQueue) τ, T ≤ τ → τ ≤ T + Wu →
      GenerativeWorld.backlog (LaneQueue.path a b d x) τ = 0 := fun x τ hτ₁ hτ₂ => by
    rw [backlog_eq_backlogM (LaneQueue.path_monotone hd a b x) (LaneQueue.path_right hd a b x)]
    exact hidle.backlogM_eq_zero hWd (LaneQueue.path_monotone hd a b x)
      (LaneQueue.path_right hd a b x) hτ₁ hτ₂
  have hlv : d.leaves a t = t := by
    have h0 : GenerativeWorld.backlog (d.hostPaused a) t = 0 := hz .host t h₁ (by linarith)
    rw [show d.leaves a t = t + GenerativeWorld.backlog (d.hostPaused a) t from rfl, h0, add_zero]
  have hrel : d.released a b t = t := by
    have h0 : GenerativeWorld.backlog (d.linkPaused a b) t = 0 := hz .link t h₁ (by linarith)
    rw [show d.released a b t = d.leaves a t
      + GenerativeWorld.backlog (d.linkPaused a b) (d.leaves a t) from rfl, hlv, h0, add_zero]
  have hct : d.channelTime f a t = t + d.split a m.sender * f.roundTrip a m.sender := by
    rw [show d.channelTime f a t = d.leaves a t + d.split a m.sender * f.roundTrip a m.sender
      from rfl, hlv]
  have hct₁ : T ≤ d.channelTime f a t := by
    rw [hct]
    linarith [mul_nonneg hsp.1.le hrt.le]
  have hct₂ : d.channelTime f a t ≤ T + Wu := by
    rw [hct]
    linarith [mul_le_of_le_one_left hrt.le hsp.2.le]
  have hmed : GenerativeWorld.backlog (d.mediumStorm a) (d.leaves a t) = 0 := by
    rw [hlv]
    exact hz .med t h₁ (by linarith)
  have hch : GenerativeWorld.backlog d.channelStorm (d.channelTime f a t) = 0 :=
    hz .chan _ hct₁ hct₂
  have hout : GenerativeWorld.backlog (d.outage a b) (d.released a b t) = 0 := by
    rw [hrel]
    exact hz .out t h₁ (by linarith)
  have hnl : ¬ d.lost f a b t q := by
    rintro (h | h | ⟨h | h, -⟩)
    · rw [hout] at h
      exact lt_irrefl _ h
    · exact absurd (h.symm.trans hdrop) nofun
    · rw [hmed] at h
      exact lt_irrefl _ h
    · rw [hch] at h
      exact lt_irrefl _ h
  refine ⟨hnl, ?_⟩
  have harr : d.arrivesAtRx f a b t q = t + d.txJitter a t + d.split a b * f.roundTrip a b
      + d.jitter a b t + d.pktJitter a b q := by
    have e : d.arrivesAtRx f a b t q = d.released a b t
        + f.stormCoupling a b * GenerativeWorld.backlog (d.mediumStorm a) (d.leaves a t)
        + f.channelCoupling a b * GenerativeWorld.backlog d.channelStorm (d.channelTime f a t)
        + d.txJitter a (d.leaves a t) + d.split a b * f.roundTrip a b
        + (1 + (if 0 < GenerativeWorld.backlog (d.mediumStorm a) (d.leaves a t)
            then f.stormJitterFactor a b else 0)
          + (if 0 < GenerativeWorld.backlog d.channelStorm (d.channelTime f a t)
            then f.channelJitterFactor a b else 0)) * d.jitter a b (d.released a b t)
        + d.pktJitter a b q := rfl
    rw [e, hmed, hch, hrel, hlv, ite_eq_right (lt_irrefl (0 : ℝ)),
      ite_eq_right (lt_irrefl (0 : ℝ))]
    ring
  obtain ⟨htx, hown, -, -⟩ := hlim t h₁ (by linarith)
  have htx0 : 0 ≤ d.txJitter a t := hd.txJitterLevel_nonneg a _
  have hown0 : 0 ≤ d.jitter a b t := hd.jitterLevel_nonneg a b _
  have hpk0 := hd.pktJitter_nonneg a b q
  have e₃ := mul_nonneg hsp'.1.le hrt'.le
  have b₃ := mul_le_of_le_one_left hrt'.le hsp'.2.le
  have harr₁ : T ≤ d.arrivesAtRx f a b t q := by
    rw [harr]
    linarith
  have harr₂ : d.arrivesAtRx f a b t q ≤ t + (2 * ℓ + f.roundTrip a b + J) := by
    rw [harr]
    linarith
  obtain ⟨-, -, hrxl, -⟩ := hlim _ harr₁ (by linarith)
  have hrx0 : 0 ≤ d.rxJitter b (d.arrivesAtRx f a b t q) := hd.rxJitterLevel_nonneg b _
  have hreach : d.reaches f a b t q
      = d.arrivesAtRx f a b t q + d.rxJitter b (d.arrivesAtRx f a b t q) := rfl
  obtain ⟨-, -, -, hB⟩ := hlim (d.reaches f a b t q) (by rw [hreach]; linarith)
    (by rw [hreach]; linarith)
  have hobs : d.observed f a b t q = d.reaches f a b t q
      + GenerativeWorld.backlog (d.hostPaused b) (d.reaches f a b t q) := rfl
  rw [hobs]
  linarith

/-- **The clock of a host reads a multiple of a period in every window that is long enough**
(`exists_multiple_in_window`). -/
theorem exists_multiple_in_window (hd : d.Regular f) (h : H) {tick σ : ℝ} (htick : 0 < tick)
    (hσ0 : 0 ≤ σ) (hσ : tick ≤ Real.exp (-m.clockTolerance) * σ) (T : Time) :
    ∃ z : ℤ, d.reading f h T ≤ z * tick ∧ z * tick < d.reading f h (T + σ) := by
  have hb := (reading_sub_bounds hd h (le_add_of_nonneg_right hσ0 : T ≤ T + σ)).1
  rw [add_sub_cancel_left] at hb
  refine ⟨⌈d.reading f h T / tick⌉, (div_le_iff₀ htick).1 (Int.le_ceil _), ?_⟩
  have h1 := Int.ceil_lt_add_one (d.reading f h T / tick)
  have h2 : (⌈d.reading f h T / tick⌉ : ℝ) * tick < (d.reading f h T / tick + 1) * tick :=
    mul_lt_mul_of_pos_right h1 htick
  have h3 : (d.reading f h T / tick + 1) * tick = d.reading f h T + tick := by
    field_simp
  linarith

end Message

section Run

variable {H : Type} {R : ℕ} [DecidableEq H] {cfg : ToldConfig H R ℝ} {p : ProtocolParams ℝ}
  {w : World H R} {la : ℕ+} {m : Told H R} {f : Member m} {d : Draw H R}

/-- **What an idle slot gives the sender** (`feedback_slot_known`). Suppose that the processes at
the host of speaker `r`, which is not the sender, and on its link to the sender are idle in a
slot, that the limits `ℓ` hold from the fixed time `T` of the slot on, that the window of `σ`
after `T` is long enough for a timer event and ends in the slot, and that the first feedback
message that the host sends to the sender in the window is neither dropped nor has a jitter above
`J`. Then there is a step `ν` before every step from `T + σ` on such that the host knows at `ν`
of every block that it knew of before `T`, and the sender holds every outcome that the host had
recorded at `ν` at every step after `T + σ` plus `4 ℓ`, the round trip and `J`. -/
theorem feedback_slot_known (hR : RunOfDraw f cfg p w la d) (htick : 0 < p.tick) {r : Fin R}
    (hh : cfg.host r ≠ cfg.sender) (hroom : ⌊cfg.rateBound / p.tick⌋₊ + 1 ≤ p.fbMsgs)
    (hmax : 0 ≤ p.maxLat) {s Wd Wu σ ℓ J T : ℝ} {k : ℕ}
    (hT : T = s + (k : ℝ) * (Wd + Wu) + Wd) (hWd : 0 ≤ Wd) (hℓ : 0 ≤ ℓ) (hJ0 : 0 ≤ J)
    (hσ0 : 0 ≤ σ) (hσ : p.tick ≤ Real.exp (-m.clockTolerance) * σ)
    (hWu : σ + f.roundTrip (cfg.host r) m.sender ≤ Wu)
    (hidle : IdleSlot (LaneQueue.path (cfg.host r) cfg.sender d) s Wd Wu k)
    (hlim : LimitsHold d (cfg.host r) cfg.sender ℓ T
      (T + σ + (3 * ℓ + f.roundTrip (cfg.host r) cfg.sender + J)))
    (hbad : ¬ FirstBad cfg p w la d J (cfg.host r) cfg.sender feedbackContent T (T + σ)) :
    ∃ ν, (∀ n, T + σ ≤ (adaptiveCodedSolution cfg p).eventTime w la n → ν ≤ n)
      ∧ (∀ n', (adaptiveCodedSolution cfg p).eventTime w la n' < T →
        nextBlock (hostAt cfg p w la n' (cfg.host r))
          ≤ nextBlock (hostAt cfg p w la ν (cfg.host r)))
      ∧ ∀ n, T + σ + (4 * ℓ + f.roundTrip (cfg.host r) cfg.sender + J)
          < (adaptiveCodedSolution cfg p).eventTime w la n →
        (netList cfg p w la ν r).length
          ≤ ((hostAt cfg p w la n cfg.sender).epochStats r).total := by
  obtain ⟨z, hz₀, hz₁⟩ := exists_multiple_in_window hR.regular (cfg.host r) htick hσ0 hσ T
  rw [← hR.clock] at hz₀ hz₁
  exact feedback_window_known hR htick hh hroom hmax hz₀ hz₁ hbad fun t q h₁ h₂ hdrop hJ =>
    idle_message_delay hR.shaped hT hWd hℓ hJ0 hWu hidle hlim h₁ h₂ hdrop hJ

end Run

end Unisono.Solutions.Adaptive
