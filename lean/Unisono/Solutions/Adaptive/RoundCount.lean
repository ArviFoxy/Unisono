/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunLevels

/-!
# How many rounds the sender has ended, and how long they are

The sender ends round `e` at the first of its timer events at which the blocks captured since
the round began last `(e + 1) * adaptTime` at the nominal rate. The rounds therefore get longer
one by one, the number of rounds ended grows like the square root of the audio captured, and a
round is longer than `(e + 1) * adaptTime` only by the blocks handed over between two timer
events of the sender.

* `stepHost_sender_roundCap`: what one event does to the round and to the number of blocks at
  which the round began.
* `sender_round_cap`, `sender_round_mul_le`: `adaptTime * (e * (e + 1) / 2)` is at most the
  nominal duration of the blocks captured when round `e` began.
* `sender_round_sq_le`, `sender_round_le_sqrt`: the round number is at most the square root of
  twice the nominal duration of the blocks captured, over `adaptTime`.
* `sender_round_blocks_ge`: a round that ends holds at least `(e + 1) * adaptTime` of audio.
* `sender_round_blocks_le`: the blocks of a round last at most `(e + 1) * adaptTime` plus the
  blocks handed over since any timer event of the sender within the round.
* `card_runLevel_change_le_sqrt`: among the first `N` output samples of a speaker, the level
  changes at most about the square root of the audio captured often.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

section Event

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- A pong keeps the number of blocks at which the round began. -/
theorem receivePong_epochCap (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h origin : H)
    (st : HostState H R ℝ) (now : ℝ) (x) :
    (receivePong cfg p h origin st now x).1.epochCap = st.epochCap := by
  by_cases hh : h = cfg.sender
  · simp only [receivePong, hh, ↓reduceIte]
    cases peerEdge p now _ <;> rfl
  · simp only [receivePong, hh, ↓reduceIte]

/-- **The round of the sender and the blocks at which it began, at one event**: both stay, or the
blocks captured since the round began last `(epochId + 1) * adaptTime`, the round ends, and the
next begins at the blocks captured so far. -/
theorem stepHost_sender_roundCap (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (st : HostState H R ℝ) (e : HostEvent H R ℝ) :
    ((stepHost Nat.floor Int.floor cfg p cfg.sender st e).1.epochId = st.epochId
        ∧ (stepHost Nat.floor Int.floor cfg p cfg.sender st e).1.epochCap = st.epochCap)
      ∨ ((stepHost Nat.floor Int.floor cfg p cfg.sender st e).1.epochId = st.epochId + 1
        ∧ ((st.epochId + 1 : ℕ) : ℝ) * p.adaptTime
          ≤ ((st.capCount - st.epochCap : ℕ) : ℝ) * cfg.blockDur
        ∧ (stepHost Nat.floor Int.floor cfg p cfg.sender st e).1.epochCap = st.capCount
        ∧ e.obs = .timer) := by
  have hstep : (stepHost Nat.floor Int.floor cfg p cfg.sender st e).1.epochId
        = (handlerOutcome cfg p cfg.sender st e).state.epochId
      ∧ (stepHost Nat.floor Int.floor cfg p cfg.sender st e).1.epochCap
        = (handlerOutcome cfg p cfg.sender st e).state.epochCap := by
    rcases e with ⟨now, obs⟩
    cases obs <;> exact ⟨rfl, rfl⟩
  rw [hstep.1, hstep.2]
  rcases e with ⟨now, obs⟩
  unfold handlerOutcome
  dsimp only
  set st0 := (if st.ticking then st else { st with epochStart := now }) with hst0
  have h0 : st0.epochId = st.epochId ∧ st0.epochCap = st.epochCap
      ∧ st0.capCount = st.capCount := by
    rw [hst0]
    split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  rw [← h0.1, ← h0.2.1, ← h0.2.2]
  cases obs with
  | handed frames rep => exact Or.inl ⟨rfl, rfl⟩
  | asked r outs rep => exact Or.inl ⟨rfl, rfl⟩
  | timer =>
    unfold stepTimer
    dsimp only
    rw [ite_eq_left rfl]
    dsimp only
    by_cases hd : 0 < st0.capCount
        ∧ ((st0.epochId + 1 : ℕ) : ℝ) * p.adaptTime
          ≤ ((st0.capCount - st0.epochCap : ℕ) : ℝ) * cfg.blockDur
    · rw [decide_eq_true hd]
      exact Or.inr ⟨rfl, hd.2, rfl, rfl⟩
    · rw [decide_eq_false hd]
      exact Or.inl ⟨rfl, rfl⟩
  | received origin contents brought stamp =>
    unfold stepReceived
    cases contents with
    | ping t1 => dsimp only; split_ifs <;> exact Or.inl ⟨rfl, rfl⟩
    | pong t1 t2 t3 =>
      dsimp only
      exact Or.inl ⟨(receivePong_round cfg p cfg.sender origin _ now _).1,
        receivePong_epochCap cfg p cfg.sender origin _ now _⟩
    | edgeReport peer e' => dsimp only; split_ifs <;> exact Or.inl ⟨rfl, rfl⟩
    | sync info =>
      dsimp only
      rw [ite_eq_left rfl]
      exact Or.inl ⟨rfl, rfl⟩
    | audio seq first capRead tgtLat fresh info =>
      dsimp only
      rw [ite_eq_left rfl]
      exact Or.inl ⟨rfl, rfl⟩
    | feedback fbEpoch missing stats =>
      dsimp only
      rw [ite_eq_left rfl]
      exact Or.inl ⟨rfl, rfl⟩

/-- **A timer event of the sender ends the round when it can**: when a block has been captured
and the blocks captured since the round began last `(epochId + 1) * adaptTime`, a timer event
ends the round. -/
theorem stepHost_sender_timer_round (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (st : HostState H R ℝ) (now : ℝ) (hpos : 0 < st.capCount)
    (hd : ((st.epochId + 1 : ℕ) : ℝ) * p.adaptTime
      ≤ ((st.capCount - st.epochCap : ℕ) : ℝ) * cfg.blockDur) :
    (stepHost Nat.floor Int.floor cfg p cfg.sender st ⟨now, .timer⟩).1.epochId
      = st.epochId + 1 := by
  have hstep : (stepHost Nat.floor Int.floor cfg p cfg.sender st ⟨now, .timer⟩).1.epochId
      = (handlerOutcome cfg p cfg.sender st ⟨now, .timer⟩).state.epochId := rfl
  rw [hstep]
  unfold handlerOutcome
  dsimp only
  set st0 := (if st.ticking then st else { st with epochStart := now }) with hst0
  have h0 : st0.epochId = st.epochId ∧ st0.epochCap = st.epochCap
      ∧ st0.capCount = st.capCount := by
    rw [hst0]
    split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  rw [← h0.1, ← h0.2.1, ← h0.2.2] at hd
  rw [← h0.2.2] at hpos
  rw [← h0.1]
  unfold stepTimer
  dsimp only
  rw [ite_eq_left rfl]
  dsimp only
  rw [decide_eq_true (⟨hpos, hd⟩ : 0 < st0.capCount
    ∧ ((st0.epochId + 1 : ℕ) : ℝ) * p.adaptTime
      ≤ ((st0.capCount - st0.epochCap : ℕ) : ℝ) * cfg.blockDur)]
  rfl

end Event

section Run

variable {H : Type} {R : ℕ} [DecidableEq H] (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
  (w : World H R) (la : ℕ+)

/-- **The round of the sender and the blocks at which it began, over one step**
(`sender_roundCap_step`): both stay, or the sender handles a timer event, the blocks captured
since the round began last `(epochId + 1) * adaptTime`, the round ends, and the next begins at
the blocks captured. -/
theorem sender_roundCap_step (n : ℕ) :
    ((hostAt cfg p w la (n + 1) cfg.sender).epochId = (hostAt cfg p w la n cfg.sender).epochId
        ∧ (hostAt cfg p w la (n + 1) cfg.sender).epochCap
          = (hostAt cfg p w la n cfg.sender).epochCap)
      ∨ ((hostAt cfg p w la (n + 1) cfg.sender).epochId
          = (hostAt cfg p w la n cfg.sender).epochId + 1
        ∧ (((hostAt cfg p w la n cfg.sender).epochId + 1 : ℕ) : ℝ) * p.adaptTime
          ≤ (((hostAt cfg p w la n cfg.sender).capCount
              - (hostAt cfg p w la n cfg.sender).epochCap : ℕ) : ℝ) * cfg.blockDur
        ∧ (hostAt cfg p w la (n + 1) cfg.sender).epochCap
          = (hostAt cfg p w la n cfg.sender).capCount
        ∧ HandlesAt (adaptiveCodedSolution cfg p) w la n cfg.sender .timer) := by
  obtain ⟨h', obs, hat, hother⟩ := hostAt_step cfg p w la n
  by_cases hh : cfg.sender = h'
  · subst hh
    rw [hostAt_succ cfg p w la hat]
    rcases stepHost_sender_roundCap cfg p (hostAt cfg p w la n cfg.sender)
      ⟨(w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n), toObs obs⟩
      with h | ⟨h1, h2, h3, h4⟩
    · exact Or.inl h
    · refine Or.inr ⟨h1, h2, h3, ?_⟩
      have hobs : obs = .timer := by
        cases obs with
        | timer => rfl
        | handed frames rep => simp [toObs] at h4
        | asked r outs rep => simp [toObs] at h4
        | received origin contents brought stamp => simp [toObs] at h4
      rw [← hobs]
      exact hat
  · rw [hother _ hh]
    exact Or.inl ⟨rfl, rfl⟩

/-- The round of the sender began at no more blocks than have been captured. -/
theorem sender_epochCap_le (n : ℕ) :
    (hostAt cfg p w la n cfg.sender).epochCap ≤ (hostAt cfg p w la n cfg.sender).capCount := by
  induction n with
  | zero => exact le_of_eq rfl
  | succ n ih =>
    have hmono := sender_capCount_mono cfg p w la (Nat.le_succ n)
    rcases sender_roundCap_step cfg p w la n with ⟨-, hc⟩ | ⟨-, -, hc, -⟩
    · rw [hc]
      exact ih.trans hmono
    · rw [hc]
      exact hmono

/-- The blocks at which the round of the sender began stay within the round. -/
theorem sender_epochCap_of_epochId_eq {m m' : ℕ} (hm : m ≤ m')
    (he : (hostAt cfg p w la m cfg.sender).epochId = (hostAt cfg p w la m' cfg.sender).epochId) :
    (hostAt cfg p w la m' cfg.sender).epochCap = (hostAt cfg p w la m cfg.sender).epochCap := by
  induction m', hm using Nat.le_induction with
  | base => rfl
  | succ m' hm ih =>
    have h1 := sender_epochId_mono cfg p w la hm
    have h2 := sender_epochId_mono cfg p w la (Nat.le_add_right m' 1)
    dsimp only at h1 h2
    rcases sender_roundCap_step cfg p w la m' with ⟨-, hc⟩ | ⟨hid, -, -, -⟩
    · rw [hc]
      exact ih (by omega)
    · omega

/-- **The blocks at which the current round of the sender began** (`sender_round_cap`): with `e`
the round of the sender at step `n`, the nominal duration of the blocks captured when round `e`
began is at least `adaptTime * (e * (e + 1) / 2)`. -/
theorem sender_round_cap (n : ℕ) :
    p.adaptTime * (((hostAt cfg p w la n cfg.sender).epochId : ℝ)
        * ((hostAt cfg p w la n cfg.sender).epochId + 1) / 2)
      ≤ (hostAt cfg p w la n cfg.sender).epochCap * cfg.blockDur := by
  induction n with
  | zero =>
    have h1 : (hostAt cfg p w la 0 cfg.sender).epochId = 0 := rfl
    have h2 : (hostAt cfg p w la 0 cfg.sender).epochCap = 0 := rfl
    rw [h1, h2]
    simp
  | succ n ih =>
    rcases sender_roundCap_step cfg p w la n with ⟨he, hc⟩ | ⟨he, hd, hc, -⟩
    · rw [he, hc]
      exact ih
    · rw [he, hc]
      rw [Nat.cast_sub (sender_epochCap_le cfg p w la n)] at hd
      push_cast at hd ⊢
      nlinarith [ih, hd]

/-- **The rounds ended against the audio captured** (`sender_round_mul_le`): with `e` the round
of the sender at step `n`, `adaptTime * (e * (e + 1) / 2)` is at most the nominal duration of the
blocks captured by step `n`. -/
theorem sender_round_mul_le (hbd : 0 ≤ cfg.blockDur) (n : ℕ) :
    p.adaptTime * (((hostAt cfg p w la n cfg.sender).epochId : ℝ)
        * ((hostAt cfg p w la n cfg.sender).epochId + 1) / 2)
      ≤ (hostAt cfg p w la n cfg.sender).capCount * cfg.blockDur :=
  (sender_round_cap cfg p w la n).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (sender_epochCap_le cfg p w la n)) hbd)

/-- The square of the round of the sender at step `n` is at most twice the nominal duration of
the blocks captured, over `adaptTime`. -/
theorem sender_round_sq_le (hT : 0 < p.adaptTime) (hbd : 0 ≤ cfg.blockDur) (n : ℕ) :
    ((hostAt cfg p w la n cfg.sender).epochId : ℝ) ^ 2
      ≤ 2 * ((hostAt cfg p w la n cfg.sender).capCount * cfg.blockDur) / p.adaptTime := by
  have h := sender_round_mul_le cfg p w la hbd n
  have he : (0 : ℝ) ≤ ((hostAt cfg p w la n cfg.sender).epochId : ℝ) := Nat.cast_nonneg _
  rw [le_div_iff₀ hT]
  nlinarith [mul_nonneg hT.le he]

/-- **The number of rounds grows like the square root of the audio captured**
(`sender_round_le_sqrt`): the round of the sender at step `n` is at most the square root of twice
the nominal duration of the blocks captured, over `adaptTime`. -/
theorem sender_round_le_sqrt (hT : 0 < p.adaptTime) (hbd : 0 ≤ cfg.blockDur) (n : ℕ) :
    ((hostAt cfg p w la n cfg.sender).epochId : ℝ)
      ≤ Real.sqrt (2 * ((hostAt cfg p w la n cfg.sender).capCount * cfg.blockDur)
        / p.adaptTime) :=
  Real.le_sqrt_of_sq_le (sender_round_sq_le cfg p w la hT hbd n)

/-- The round that any host holds at step `n` obeys the same bound. -/
theorem host_round_le_sqrt (hT : 0 < p.adaptTime) (hbd : 0 ≤ cfg.blockDur) (n : ℕ) (h : H) :
    ((hostAt cfg p w la n h).epochId : ℝ)
      ≤ Real.sqrt (2 * ((hostAt cfg p w la n cfg.sender).capCount * cfg.blockDur)
        / p.adaptTime) :=
  (Nat.cast_le.2 (host_epochId_le_sender cfg p w la n h)).trans
    (sender_round_le_sqrt cfg p w la hT hbd n)

/-! ### How long a round is -/

/-- **A round that ends holds its length of audio** (`sender_round_blocks_ge`): when round `e` of
the sender ends at step `s`, the blocks captured in it last at least `(e + 1) * adaptTime`. -/
theorem sender_round_blocks_ge {s : ℕ}
    (he : (hostAt cfg p w la (s + 1) cfg.sender).epochId
      = (hostAt cfg p w la s cfg.sender).epochId + 1) :
    (((hostAt cfg p w la s cfg.sender).epochId + 1 : ℕ) : ℝ) * p.adaptTime
      ≤ (((hostAt cfg p w la s cfg.sender).capCount : ℝ)
        - (hostAt cfg p w la s cfg.sender).epochCap) * cfg.blockDur := by
  rcases sender_roundCap_step cfg p w la s with ⟨h1, -⟩ | ⟨-, hd, -, -⟩
  · omega
  · rwa [Nat.cast_sub (sender_epochCap_le cfg p w la s)] at hd

/-- When round `e` of the sender ends at step `s`, the next round begins at the blocks captured
by step `s`. -/
theorem sender_round_end_epochCap {s : ℕ}
    (he : (hostAt cfg p w la (s + 1) cfg.sender).epochId
      = (hostAt cfg p w la s cfg.sender).epochId + 1) :
    (hostAt cfg p w la (s + 1) cfg.sender).epochCap
      = (hostAt cfg p w la s cfg.sender).capCount := by
  rcases sender_roundCap_step cfg p w la s with ⟨h1, -⟩ | ⟨-, -, hc, -⟩
  · omega
  · exact hc

/-- **A round is longer than its length only by the blocks handed over since a timer event**
(`sender_round_blocks_le`): let the sender handle a timer event at step `j`, after which its
round is the same as at a later step `s`. Then the blocks captured in that round by step `s`
last at most `(e + 1) * adaptTime`, for the number `e` of the round, plus the blocks handed over
from step `j` to step `s`. -/
theorem sender_round_blocks_le (hT : 0 ≤ p.adaptTime) {j s : ℕ} (hjs : j < s)
    (htimer : HandlesAt (adaptiveCodedSolution cfg p) w la j cfg.sender .timer)
    (he : (hostAt cfg p w la (j + 1) cfg.sender).epochId
      = (hostAt cfg p w la s cfg.sender).epochId) :
    (((hostAt cfg p w la s cfg.sender).capCount : ℝ)
        - (hostAt cfg p w la s cfg.sender).epochCap) * cfg.blockDur
      ≤ (((hostAt cfg p w la s cfg.sender).epochId + 1 : ℕ) : ℝ) * p.adaptTime
        + (((hostAt cfg p w la s cfg.sender).capCount : ℝ)
          - (hostAt cfg p w la j cfg.sender).capCount) * cfg.blockDur := by
  have hcap : (hostAt cfg p w la s cfg.sender).epochCap
      = (hostAt cfg p w la (j + 1) cfg.sender).epochCap :=
    sender_epochCap_of_epochId_eq cfg p w la hjs he
  have hround : (0 : ℝ) ≤ (((hostAt cfg p w la s cfg.sender).epochId + 1 : ℕ) : ℝ)
      * p.adaptTime := mul_nonneg (Nat.cast_nonneg _) hT
  have hle := sender_epochCap_le cfg p w la j
  rcases sender_roundCap_step cfg p w la j with ⟨hid, hc⟩ | ⟨-, -, hc, -⟩
  · -- the round stays at the timer event: the round could not end there
    rw [hcap, hc]
    rw [← he, hid] at hround ⊢
    by_cases hd : 0 < (hostAt cfg p w la j cfg.sender).capCount
        ∧ (((hostAt cfg p w la j cfg.sender).epochId + 1 : ℕ) : ℝ) * p.adaptTime
          ≤ (((hostAt cfg p w la j cfg.sender).capCount
            - (hostAt cfg p w la j cfg.sender).epochCap : ℕ) : ℝ) * cfg.blockDur
    · exfalso
      have h1 := stepHost_sender_timer_round cfg p (hostAt cfg p w la j cfg.sender)
        ((w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la j)) hd.1 hd.2
      have h2 := hostAt_succ cfg p w la htimer
      have h3 : (hostAt cfg p w la (j + 1) cfg.sender).epochId
          = (hostAt cfg p w la j cfg.sender).epochId + 1 := by
        rw [h2]
        exact h1
      omega
    · by_cases hpos : 0 < (hostAt cfg p w la j cfg.sender).capCount
      · have hlt : ¬ (((hostAt cfg p w la j cfg.sender).epochId + 1 : ℕ) : ℝ) * p.adaptTime
            ≤ (((hostAt cfg p w la j cfg.sender).capCount
              - (hostAt cfg p w la j cfg.sender).epochCap : ℕ) : ℝ) * cfg.blockDur :=
          fun h => hd ⟨hpos, h⟩
        rw [Nat.cast_sub hle] at hlt
        linarith
      · have h0 : (hostAt cfg p w la j cfg.sender).capCount = 0 := by omega
        have h0' : (hostAt cfg p w la j cfg.sender).epochCap = 0 := by omega
        rw [h0, h0']
        linarith
  · -- the round begins at the timer event
    rw [hcap, hc]
    linarith

end Run

variable {H : Type} {R : ℕ} [DecidableEq H] {m : Told H R} {w : World H R} {la : ℕ+}
  {c : Weights} {u adaptTime : ℝ} {r : Fin R} {B n : ℕ → ℕ}

/-- **The level of a speaker changes at most about the square root of time often**
(`card_runLevel_change_le_sqrt`): among the first `N` output samples of a speaker, the number at
which the level changes is at most the square root of twice the nominal duration of the blocks
captured by the step that handles the request of sample `N`, over `adaptTime`. -/
theorem card_runLevel_change_le_sqrt (hreq : RunRequests m w la c u adaptTime r B n)
    (hT : 0 < (paramsOfTold m la c u adaptTime).adaptTime)
    (hbd : 0 ≤ (ToldConfig.ofTold m).blockDur) (N : ℕ) :
    (((Finset.range N).filter fun k =>
        runLevel m w la c u adaptTime r n (k + 1) ≠ runLevel m w la c u adaptTime r n k).card : ℝ)
      ≤ Real.sqrt (2 * ((hostAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la (n N)
            (ToldConfig.ofTold m).sender).capCount * (ToldConfig.ofTold m).blockDur)
        / (paramsOfTold m la c u adaptTime).adaptTime) := by
  have h1 := card_runLevel_change_le hreq N
  have h2 : ((Finset.range N).filter fun k =>
      runLevel m w la c u adaptTime r n (k + 1) ≠ runLevel m w la c u adaptTime r n k).card
      ≤ runRound m w la c u adaptTime r n N := le_trans (Nat.le_add_right _ _) h1
  exact (Nat.cast_le.2 h2).trans
    (host_round_le_sqrt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la hT hbd (n N)
      (w.host r))

end Unisono.Solutions.Adaptive
