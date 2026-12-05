/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.FeedbackSlotsProb

/-!
# A message of a kind gets through within a run of slots

`Unisono.Solutions.Adaptive.FeedbackSlotsProb` shows that the sender learns the records of a
receiver within a run of slots of time. The same holds for every kind of message on every link:
this file states it for the messages from a host `a` to a host `b` with a content in a
measurable set `C`.

* `SlotDelivers`: one of the first `L` slots is idle for the processes at `a` and on its link to
  `b`, and the first message of the kind that `a` sends in the window of the slot is neither
  dropped nor has a jitter above `J`; and the limits `ℓ` hold over a stretch from the first slot.
* `measure_not_slotDelivers_le`: this fails with probability at most
  `2 γ ^ L + K (1 + Γ) e^(-α ℓ)`, with `γ < 1` and `Γ` the length of the stretch.
* `SlotDelivers.handled`: when `a` sends a message of the kind in the window of every slot, `b`
  handles one of them at most `4 ℓ`, the round trip and `J` after it is sent.

What this file does not show: that a host sends a message of a kind in a window. That depends on
the kind.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open MeasureTheory ProbabilityTheory Filter
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost
open scoped ENNReal NNReal Topology Unisono.Spec.StreamingWorld.RunMeasurable

variable {H : Type} {R : ℕ} [DecidableEq H] [Fintype H] {m : Told H R} {f : Member m}

/-- **A message of a kind gets through within a run of slots** (`SlotDelivers`). Slot `k` has the
fixed time `s + k (Wd + Wu) + Wd`. One of the first `L` slots is idle for the processes at `a` and
on its link to `b`, and the first message from `a` to `b` with a content in `C` that `a` sends
within `σ` after the fixed time of that slot is neither dropped nor has a jitter above `J`.
Moreover the limits `ℓ` hold from `s` for the length `Γ`. -/
def SlotDelivers (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R) (la : ℕ+)
    (d : Draw H R) (a b : H) (C : Set (Msg H R ℝ × CodedSend)) (J s Wd Wu σ ℓ Γ : ℝ) (L : ℕ) :
    Prop :=
  (∃ k < L, IdleSlot (LaneQueue.path a b d) s Wd Wu k
      ∧ ¬ FirstBad cfg p w la d J a b C (s + (k : ℝ) * (Wd + Wu) + Wd)
        (s + (k : ℝ) * (Wd + Wu) + Wd + σ))
    ∧ LimitsHold d a b ℓ s (s + Γ)

section Probability

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : Ω → Draw H R}
  {world : Ω → World H R}

/-- **A message of a kind fails to get through within `L` slots with a small probability**
(`measure_not_slotDelivers_le`). For the messages from `a` to `b` with a content in a measurable
set `C`, with `q < 1` a bound of the probability that a message is dropped or has a jitter above
`J`: there are a length `Wd` and constants `K` and `α > 0` such that `SlotDelivers` fails with
probability at most `2 γ ^ L + K (1 + Γ) e^(-α ℓ)`, where `γ < 1`. -/
theorem measure_not_slotDelivers_le (hD : Prior m f P D) (hB : ∀ ω, Builds m f (D ω) (world ω))
    (hex : ∀ h, h = m.sender ∨ ∃ r, m.host r = h) (lookahead : ℕ+) (c : Weights) (u : ℝ)
    {adaptTime : ℝ} (hadapt : 0 < adaptTime) (la : ℕ+) {θ M θj Mj : ℝ}
    (hsub : MemberSubExp f θ M) (hst : MemberStable f θ M)
    (hsubS : ∀ h, SubExpLaw (f.stormLaw h) θ M) (hstS : ∀ h, f.stormRate h * (M - 1) ≤ θ)
    (hsubC : SubExpLaw f.channelStormLaw θ M) (hstC : f.channelStormRate * (M - 1) ≤ θ)
    (hjit : JitterSubExp f θj Mj) (a b : H) {C : Set (Msg H R ℝ × CodedSend)}
    (hC : ∀ [MeasurableSpace H] [DiscreteMeasurableSpace H], MeasurableSet C) {J ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : f.pktJitterLaw a b (Set.Ioi J) ≤ ENNReal.ofReal ρ)
    (hq1 : f.lossProbability a b + ρ < 1) :
    ∃ Wd K α : ℝ, 1 ≤ Wd ∧ 0 ≤ K ∧ 0 < α ∧ ∀ (Wu σ : ℝ), 0 ≤ Wu → 0 ≤ σ → σ ≤ Wd + Wu →
      ∀ (s : Time) (L : ℕ) (ℓ Γ : ℝ), 0 ≤ ℓ → 0 ≤ Γ →
      P {ω | ¬ SlotDelivers (ToldConfig.ofTold m) (paramsOfTold m lookahead c u adaptTime)
          (world ω) la (D ω) a b C J s Wd Wu σ ℓ Γ L}
        ≤ 2 * ENNReal.ofReal (1 - (1 - (f.lossProbability a b + ρ))
            * (idleProb (LaneQueue.rate f a b) (Wd + Wu) / 8)) ^ L
          + ENNReal.ofReal (K * (1 + Γ) * Real.exp (-α * ℓ)) := by
  obtain ⟨Wd, hWd, hidle⟩ := lintegral_prod_laneIdle_le hD hsub hst hsubS hstS hsubC hstC a b
  obtain ⟨K, α, hK, hα, hlim⟩ := measure_not_limitsHold_le hD hsub hst hjit a b
  refine ⟨Wd, K, α, hWd, hK, hα, fun Wu σ hWu0 hσ0 hσW s L ℓ Γ hℓ hΓ => ?_⟩
  have hq0 : 0 ≤ f.lossProbability a b + ρ := add_nonneg (f.lossProbability_nonneg _ _) hρ0
  have h1 := (measure_idle_or_firstBad_le hD hB hex lookahead c u hadapt la a b hC
    (s := s) (J := J) hσ0 hσW hρ0 hρ L).trans (hidle Wu hWu0 s _ hq0 hq1 L)
  have h2 := hlim s Γ ℓ hΓ hℓ
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add h1 h2))
  intro ω hω
  by_contra hnot
  rw [Set.mem_union, not_or] at hnot
  obtain ⟨hA, hL⟩ := hnot
  have hA' : ¬ ∀ k ∈ Finset.range L,
      ¬ IdleSlot (LaneQueue.path a b (D ω)) s Wd Wu k
        ∨ FirstBad (ToldConfig.ofTold m) (paramsOfTold m lookahead c u adaptTime) (world ω) la
          (D ω) J a b C (s + (k : ℝ) * (Wd + Wu) + Wd)
          (s + (k : ℝ) * (Wd + Wu) + Wd + σ) := hA
  have hL' : LimitsHold (D ω) a b ℓ s (s + Γ) := not_not.1 hL
  push Not at hA'
  obtain ⟨k, hk, hidlek, hbadk⟩ := hA'
  exact hω ⟨⟨k, Finset.mem_range.1 hk, hidlek, hbadk⟩, hL'⟩

end Probability

section Run

variable {cfg : ToldConfig H R ℝ} {p : ProtocolParams ℝ} {w : World H R} {la : ℕ+}
  {d : Draw H R}

omit [Fintype H] in
/-- **The message that gets through is handled soon** (`SlotDelivers.handled`). When `a` sends a
message of the kind within `σ` after the fixed time of each of the first `L` slots, then for one
of these slots the first such message is handled by `b` at most `4 ℓ`, the round trip and `J`
after `a` sends it. The stretch over which the limits hold must reach to there, and the part of
a slot after its fixed time must hold the window and the round trip to the sender. -/
theorem SlotDelivers.handled [Countable H] (hR : RunOfDraw f cfg p w la d) {a b : H}
    {C : Set (Msg H R ℝ × CodedSend)} {J s Wd Wu σ ℓ Γ : ℝ} {L : ℕ}
    (h : SlotDelivers cfg p w la d a b C J s Wd Wu σ ℓ Γ L) (hWd : 0 ≤ Wd) (hℓ : 0 ≤ ℓ)
    (hJ0 : 0 ≤ J) (hσ0 : 0 ≤ σ) (hWu : σ + f.roundTrip a m.sender ≤ Wu)
    (hΓ : (L : ℝ) * (Wd + Wu) + (3 * ℓ + f.roundTrip a b + J) ≤ Γ)
    (hsent : ∀ k < L, ∃ n l, SentIn (adaptiveCodedSolution cfg p) w la a b C
      (s + (k : ℝ) * (Wd + Wu) + Wd) (s + (k : ℝ) * (Wd + Wu) + Wd + σ) n l) :
    ∃ k < L, ∃ (n₁ l₁ : ℕ) (msg : H × Msg H R ℝ × CodedSend) (n' : ℕ) (cs : CodedSend),
      ∃ fr stamp,
      (sendsAt (adaptiveCodedSolution cfg p) w la n₁ a)[l₁]? = some msg ∧ msg.1 = b ∧ msg.2 ∈ C
      ∧ s + (k : ℝ) * (Wd + Wu) + Wd ≤ (adaptiveCodedSolution cfg p).eventTime w la n₁
      ∧ (adaptiveCodedSolution cfg p).eventTime w la n₁ < s + (k : ℝ) * (Wd + Wu) + Wd + σ
      ∧ n₁ < n' ∧ HandlesAt (adaptiveCodedSolution cfg p) w la n' b
        (.received a (msg.2.1, cs) fr stamp)
      ∧ (adaptiveCodedSolution cfg p).eventTime w la n'
        ≤ (adaptiveCodedSolution cfg p).eventTime w la n₁ + (4 * ℓ + f.roundTrip a b + J) := by
  obtain ⟨⟨k, hk, hidle, hbad⟩, hlim⟩ := h
  obtain ⟨n, l, hs⟩ := hsent k hk
  have hrt := f.roundTrip_pos a m.sender
  have hW0 : 0 ≤ Wd + Wu := by linarith
  have hkL : (k : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast hk
  have hkW := mul_le_mul_of_nonneg_right hkL hW0
  have hk0 : 0 ≤ (k : ℝ) * (Wd + Wu) := mul_nonneg (Nat.cast_nonneg k) hW0
  obtain ⟨n₁, l₁, msg, hmsg, hdest, hC, hn₁, hT₁, hdrop, hjit⟩ := first_of_sentIn hs hbad
  have hle : (adaptiveCodedSolution cfg p).eventTime w la n₁
      ≤ (adaptiveCodedSolution cfg p).eventTime w la n :=
    CodedSolution.eventTime_mono _ w la hn₁
  have hT₂ : (adaptiveCodedSolution cfg p).eventTime w la n₁
      < s + (k : ℝ) * (Wd + Wu) + Wd + σ := lt_of_le_of_lt hle hs.2.2
  obtain ⟨hnl, hobs⟩ := idle_message_delay hR.shaped rfl hWd hℓ hJ0 hWu hidle
    (hlim.mono (by linarith) (by linarith)) hT₁ hT₂.le hdrop hjit
  obtain ⟨n', cs, fr, stamp, hlt, hat, ht⟩ := handled_of_not_lost hR hmsg hdest hnl
  exact ⟨k, hk, n₁, l₁, msg, n', cs, fr, stamp, hmsg, hdest, hC, hT₁, hT₂, hlt, hat,
    by rw [ht]; exact hobs⟩

end Run

end Unisono.Solutions.Adaptive
