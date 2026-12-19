/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RoundCount
public import Unisono.Solutions.Adaptive.RunRounds
public import Unisono.Solutions.Adaptive.LateRecordsPaid

/-!
# The steps at which the rounds of the sender end

The bounds on a run of the adaptive algorithm are stated for steps `k 0 ≤ k 1 ≤ …` at which the
rounds of the sender end. This file gives these steps for every run and every step `s` up to
which the run is considered, and bounds how much longer each round is than the round before.

* `roundEnd`: the step whose event ends round `e`, and `s` for the rounds not ended by step `s`.
* `roundEnd_spec`, `roundEnd_mono`, `roundEnd_epochId_le`, `roundEnd_capCount_pos`: the
  hypotheses on the steps that the bounds on a run ask for.
* `stepBlocks_roundEnd`: the blocks counted before round `e` are those at which round `e` began.
* `timerBlocks`: the blocks handed over to the sender since its last timer event.
* `roundEnd_blocks_ge`, `roundEnd_blocks_le`: round `e` holds at least `(e + 1) * adaptTime` of
  audio, and at most that plus the blocks handed over since the last timer event.
* `roundEnd_growth_le`, `roundEnd_growth_sum_le`: a round is longer than the round before by at
  most `adaptTime` of audio plus the blocks handed over since the last timer event.
* `stepKnown_le_length`: the outcomes that the sender holds at a step are among the records made
  before any later step.

What this file does not show: how many blocks are handed over between two timer events.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

variable {H : Type} {R : ℕ} [DecidableEq H] (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
  (w : World H R) (la : ℕ+)

/-- Every round before the current round of the sender has ended at an earlier step. -/
theorem exists_round_end {s e : ℕ} (he : e < (hostAt cfg p w la s cfg.sender).epochId) :
    ∃ j, j < s ∧ (hostAt cfg p w la j cfg.sender).epochId = e
      ∧ (hostAt cfg p w la (j + 1) cfg.sender).epochId = e + 1 := by
  induction s with
  | zero =>
    have h0 : (hostAt cfg p w la 0 cfg.sender).epochId = 0 := rfl
    omega
  | succ s ih =>
    rcases sender_roundCap_step cfg p w la s with ⟨h1, -⟩ | ⟨h1, -, -, -⟩
    · obtain ⟨j, hj, h⟩ := ih (by omega)
      exact ⟨j, by omega, h⟩
    · by_cases hlt : e < (hostAt cfg p w la s cfg.sender).epochId
      · obtain ⟨j, hj, h⟩ := ih hlt
        exact ⟨j, by omega, h⟩
      · exact ⟨s, Nat.lt_succ_self s, by omega, by omega⟩

/-- **The step at which round `e` of the sender ends, seen from step `s`** (`roundEnd`): the
first step whose event ends round `e` when the sender is past round `e` at step `s`, and `s`
otherwise. -/
def roundEnd (s e : ℕ) : ℕ := by
  classical
  exact if h : ∃ j, j < s ∧ (hostAt cfg p w la j cfg.sender).epochId = e
      ∧ (hostAt cfg p w la (j + 1) cfg.sender).epochId = e + 1 then Nat.find h else s

/-- A round that the sender is past at step `s` ends at a step before `s`. -/
theorem roundEnd_spec {s e : ℕ} (he : e < (hostAt cfg p w la s cfg.sender).epochId) :
    roundEnd cfg p w la s e < s
      ∧ (hostAt cfg p w la (roundEnd cfg p w la s e) cfg.sender).epochId = e
      ∧ (hostAt cfg p w la (roundEnd cfg p w la s e + 1) cfg.sender).epochId = e + 1 := by
  classical
  have h := exists_round_end cfg p w la he
  unfold roundEnd
  split_ifs
  exact Nat.find_spec h

/-- For a round that the sender is not past at step `s`, the step is `s`. -/
theorem roundEnd_of_le {s e : ℕ} (he : (hostAt cfg p w la s cfg.sender).epochId ≤ e) :
    roundEnd cfg p w la s e = s := by
  classical
  unfold roundEnd
  split_ifs with h
  · exfalso
    obtain ⟨j, hj, -, h2⟩ := h
    have h3 := sender_epochId_mono cfg p w la (show j + 1 ≤ s by omega)
    dsimp only at h3
    omega
  · rfl

theorem roundEnd_le (s e : ℕ) : roundEnd cfg p w la s e ≤ s := by
  rcases Nat.lt_or_ge e (hostAt cfg p w la s cfg.sender).epochId with h | h
  · exact (roundEnd_spec cfg p w la h).1.le
  · exact (roundEnd_of_le cfg p w la h).le

/-- The round of the sender at the step of round `e` is `e`, for the rounds up to the round at
step `s`. -/
theorem roundEnd_epochId {s e : ℕ} (he : e ≤ (hostAt cfg p w la s cfg.sender).epochId) :
    (hostAt cfg p w la (roundEnd cfg p w la s e) cfg.sender).epochId = e := by
  rcases Nat.lt_or_ge e (hostAt cfg p w la s cfg.sender).epochId with h | h
  · exact (roundEnd_spec cfg p w la h).2.1
  · rw [roundEnd_of_le cfg p w la h]
    omega

/-- The round of the sender at the step of round `e` is at most `e`. -/
theorem roundEnd_epochId_le (s e : ℕ) :
    (hostAt cfg p w la (roundEnd cfg p w la s e) cfg.sender).epochId ≤ e := by
  rcases Nat.lt_or_ge e (hostAt cfg p w la s cfg.sender).epochId with h | h
  · exact (roundEnd_spec cfg p w la h).2.1.le
  · rw [roundEnd_of_le cfg p w la h]
    exact h

/-- The steps at which the rounds end do not go back. -/
theorem roundEnd_mono (s : ℕ) : Monotone (roundEnd cfg p w la s) := by
  intro e e' hee
  by_cases h' : e' < (hostAt cfg p w la s cfg.sender).epochId
  · have h1 := roundEnd_spec cfg p w la (show e < (hostAt cfg p w la s cfg.sender).epochId by omega)
    have h2 := roundEnd_spec cfg p w la h'
    by_contra hlt
    have h3 := sender_epochId_mono cfg p w la
      (show roundEnd cfg p w la s e' + 1 ≤ roundEnd cfg p w la s e by omega)
    dsimp only at h3
    omega
  · rw [roundEnd_of_le cfg p w la (e := e') (by omega)]
    exact roundEnd_le cfg p w la s e

/-- When a block has been captured by step `s`, one has been captured by the step of round `0`. -/
theorem roundEnd_capCount_pos {s : ℕ} (hpos : 0 < (hostAt cfg p w la s cfg.sender).capCount) :
    0 < (hostAt cfg p w la (roundEnd cfg p w la s 0) cfg.sender).capCount := by
  by_cases h : 0 < (hostAt cfg p w la s cfg.sender).epochId
  · have h1 := roundEnd_spec cfg p w la h
    rcases sender_round_step cfg p w la (roundEnd cfg p w la s 0) with h2 | h2
    · omega
    · exact h2.2.1
  · rw [roundEnd_of_le cfg p w la (by omega)]
    exact hpos

/-- **The blocks counted before round `e` are those at which round `e` began**
(`stepBlocks_roundEnd`), for the rounds up to the round at step `s`. -/
theorem stepBlocks_roundEnd {s e : ℕ} (he : e ≤ (hostAt cfg p w la s cfg.sender).epochId) :
    stepBlocks cfg p w la (roundEnd cfg p w la s) e
      = (hostAt cfg p w la (roundEnd cfg p w la s e) cfg.sender).epochCap := by
  have hid := roundEnd_epochId cfg p w la he
  cases e with
  | zero =>
    have h0 : (hostAt cfg p w la 0 cfg.sender).epochId
        = (hostAt cfg p w la (roundEnd cfg p w la s 0) cfg.sender).epochId := by
      rw [hid]
      rfl
    rw [sender_epochCap_of_epochId_eq cfg p w la (Nat.zero_le _) h0]
    rfl
  | succ e =>
    have hs := roundEnd_spec cfg p w la
      (show e < (hostAt cfg p w la s cfg.sender).epochId by omega)
    have hlt : roundEnd cfg p w la s e + 1 ≤ roundEnd cfg p w la s (e + 1) := by
      by_contra hc
      have h3 := sender_epochId_mono cfg p w la
        (show roundEnd cfg p w la s (e + 1) ≤ roundEnd cfg p w la s e by omega)
      dsimp only at h3
      omega
    rw [sender_epochCap_of_epochId_eq cfg p w la hlt (by rw [hs.2.2, hid])]
    exact (sender_round_end_epochCap cfg p w la (by rw [hs.2.2, hs.2.1])).symm

/-- **A round that has ended holds its length of audio** (`roundEnd_blocks_ge`). -/
theorem roundEnd_blocks_ge {s e : ℕ} (he : e < (hostAt cfg p w la s cfg.sender).epochId) :
    ((e + 1 : ℕ) : ℝ) * p.adaptTime
      ≤ ((stepBlocks cfg p w la (roundEnd cfg p w la s) (e + 1) : ℝ)
        - stepBlocks cfg p w la (roundEnd cfg p w la s) e) * cfg.blockDur := by
  have hs := roundEnd_spec cfg p w la he
  have h := sender_round_blocks_ge cfg p w la (s := roundEnd cfg p w la s e)
    (by rw [hs.2.2, hs.2.1])
  rw [hs.2.1] at h
  rw [stepBlocks_roundEnd cfg p w la he.le]
  exact h

/-! ### The blocks handed over since the last timer event -/

/-- The last step before `s` at which the sender handles a timer event; `0` if there is none. -/
def lastTimer (s : ℕ) : ℕ :=
  sSup {j | j < s ∧ HandlesAt (adaptiveCodedSolution cfg p) w la j cfg.sender .timer}

/-- **The blocks handed over to the sender since its last timer event** (`timerBlocks`): those
handed over from the last step before `s` at which the sender handles a timer event to step `s`;
all those handed over before step `s` when there is no such step. -/
def timerBlocks (s : ℕ) : ℕ :=
  (hostAt cfg p w la s cfg.sender).capCount
    - (hostAt cfg p w la (lastTimer cfg p w la s) cfg.sender).capCount

theorem lastTimer_le (s : ℕ) : lastTimer cfg p w la s ≤ s :=
  csSup_le' fun _ hj => hj.1.le

theorem timerBlocks_cast (s : ℕ) :
    (timerBlocks cfg p w la s : ℝ) = ((hostAt cfg p w la s cfg.sender).capCount : ℝ)
      - (hostAt cfg p w la (lastTimer cfg p w la s) cfg.sender).capCount := by
  unfold timerBlocks
  rw [Nat.cast_sub (sender_capCount_mono cfg p w la (lastTimer_le cfg p w la s))]

/-- **The blocks of the current round against the blocks handed over since the last timer event**
(`sender_blocks_le_timerBlocks`): at every step, the blocks captured in the current round `e` of
the sender last at most `(e + 1) * adaptTime` plus the blocks handed over since the last timer
event of the sender. -/
theorem sender_blocks_le_timerBlocks (hT : 0 ≤ p.adaptTime) (s : ℕ) :
    (((hostAt cfg p w la s cfg.sender).capCount : ℝ)
        - (hostAt cfg p w la s cfg.sender).epochCap) * cfg.blockDur
      ≤ (((hostAt cfg p w la s cfg.sender).epochId + 1 : ℕ) : ℝ) * p.adaptTime
        + timerBlocks cfg p w la s * cfg.blockDur := by
  have hbdd : BddAbove {j | j < s
      ∧ HandlesAt (adaptiveCodedSolution cfg p) w la j cfg.sender .timer} :=
    ⟨s, fun j hj => hj.1.le⟩
  rw [timerBlocks_cast]
  by_cases hne : {j | j < s
      ∧ HandlesAt (adaptiveCodedSolution cfg p) w la j cfg.sender .timer}.Nonempty
  · obtain ⟨hjs, htimer⟩ := Nat.sSup_mem hne hbdd
    refine sender_round_blocks_le cfg p w la hT hjs htimer ?_
    by_contra hneq
    have hmono := sender_epochId_mono cfg p w la (show lastTimer cfg p w la s + 1 ≤ s from hjs)
    dsimp only at hmono
    obtain ⟨j', hj', h1, h2⟩ := exists_round_end cfg p w la
      (lt_of_le_of_ne hmono hneq)
    have hj'timer : HandlesAt (adaptiveCodedSolution cfg p) w la j' cfg.sender .timer := by
      rcases sender_roundCap_step cfg p w la j' with ⟨h3, -⟩ | ⟨-, -, -, h3⟩
      · omega
      · exact h3
    have hle : j' ≤ lastTimer cfg p w la s := le_csSup hbdd ⟨hj', hj'timer⟩
    have h4 := sender_epochId_mono cfg p w la (show j' + 1 ≤ lastTimer cfg p w la s + 1 by omega)
    dsimp only at h4
    omega
  · have hround : (0 : ℝ) ≤ (((hostAt cfg p w la s cfg.sender).epochId + 1 : ℕ) : ℝ)
        * p.adaptTime := mul_nonneg (Nat.cast_nonneg _) hT
    have hl0 : lastTimer cfg p w la s = 0 := by
      unfold lastTimer
      rw [Set.not_nonempty_iff_eq_empty.1 hne]
      exact csSup_empty
    have hid : (hostAt cfg p w la s cfg.sender).epochId = 0 := by
      by_contra h0
      obtain ⟨j', hj', h1, h2⟩ := exists_round_end cfg p w la (Nat.pos_of_ne_zero h0)
      rcases sender_roundCap_step cfg p w la j' with ⟨h3, -⟩ | ⟨-, -, -, h3⟩
      · omega
      · exact hne ⟨j', hj', h3⟩
    have hcap : (hostAt cfg p w la s cfg.sender).epochCap
        = (hostAt cfg p w la 0 cfg.sender).epochCap :=
      sender_epochCap_of_epochId_eq cfg p w la (Nat.zero_le s) (by rw [hid]; rfl)
    have hcap0 : (hostAt cfg p w la 0 cfg.sender).epochCap = 0 := rfl
    have hcnt0 : (hostAt cfg p w la 0 cfg.sender).capCount = 0 := rfl
    rw [hl0, hcap, hcap0, hcnt0]
    linarith

/-- **A round holds at most its length of audio plus the blocks handed over since the last timer
event** (`roundEnd_blocks_le`), for the rounds up to the round at step `s`. -/
theorem roundEnd_blocks_le (hT : 0 ≤ p.adaptTime) {s e : ℕ}
    (he : e ≤ (hostAt cfg p w la s cfg.sender).epochId) :
    ((stepBlocks cfg p w la (roundEnd cfg p w la s) (e + 1) : ℝ)
        - stepBlocks cfg p w la (roundEnd cfg p w la s) e) * cfg.blockDur
      ≤ ((e + 1 : ℕ) : ℝ) * p.adaptTime
        + timerBlocks cfg p w la (roundEnd cfg p w la s e) * cfg.blockDur := by
  have h := sender_blocks_le_timerBlocks cfg p w la hT (roundEnd cfg p w la s e)
  rw [roundEnd_epochId cfg p w la he] at h
  rw [stepBlocks_roundEnd cfg p w la he]
  exact h

/-- **How much longer a round is than the round before** (`roundEnd_growth_le`): by at most
`adaptTime` of audio plus the blocks handed over since the last timer event before its end, for
the rounds up to the round at step `s`; later rounds have no blocks. -/
theorem roundEnd_growth_le (hT : 0 ≤ p.adaptTime) (hbd : 0 < cfg.blockDur) (s e : ℕ) :
    max 0 (((stepBlocks cfg p w la (roundEnd cfg p w la s) (e + 2) : ℝ)
          - stepBlocks cfg p w la (roundEnd cfg p w la s) (e + 1))
        - ((stepBlocks cfg p w la (roundEnd cfg p w la s) (e + 1) : ℝ)
          - stepBlocks cfg p w la (roundEnd cfg p w la s) e))
      ≤ if e < (hostAt cfg p w la s cfg.sender).epochId
        then p.adaptTime / cfg.blockDur + timerBlocks cfg p w la (roundEnd cfg p w la s (e + 1))
        else 0 := by
  by_cases he : e < (hostAt cfg p w la s cfg.sender).epochId
  · rw [ite_eq_left he]
    have h1 := roundEnd_blocks_ge cfg p w la he
    have h2 := roundEnd_blocks_le cfg p w la hT (show e + 1 ≤ _ from he)
    have htb : (0 : ℝ) ≤ timerBlocks cfg p w la (roundEnd cfg p w la s (e + 1)) :=
      Nat.cast_nonneg _
    refine max_le (add_nonneg (div_nonneg hT hbd.le) htb) ?_
    refine le_of_mul_le_mul_right ?_ hbd
    rw [add_mul, div_mul_cancel₀ _ hbd.ne']
    push_cast at h1 h2
    linarith
  · rw [ite_eq_right he]
    have e1 : stepBlocks cfg p w la (roundEnd cfg p w la s) (e + 2)
        = stepBlocks cfg p w la (roundEnd cfg p w la s) (e + 1) := by
      show (hostAt cfg p w la (roundEnd cfg p w la s (e + 1)) cfg.sender).capCount
        = (hostAt cfg p w la (roundEnd cfg p w la s e) cfg.sender).capCount
      rw [roundEnd_of_le cfg p w la (by omega), roundEnd_of_le cfg p w la (by omega)]
    have h3 : (stepBlocks cfg p w la (roundEnd cfg p w la s) e : ℝ)
        ≤ stepBlocks cfg p w la (roundEnd cfg p w la s) (e + 1) :=
      Nat.cast_le.2 (stepBlocks_mono cfg p w la (roundEnd_mono cfg p w la s) (Nat.le_succ e))
    rw [e1]
    exact max_le le_rfl (by linarith)

/-- **What the growth of the rounds costs** (`roundEnd_growth_sum_le`): the cost of holding the
decision of each round for as long as its round is longer than the round before is at most the
largest cost of holding times `adaptTime` of audio for each round ended, plus the blocks handed
over since the last timer event before the end of each round. -/
theorem roundEnd_growth_sum_le (hT : 0 ≤ p.adaptTime) (hbd : 0 < cfg.blockDur) (s : ℕ)
    {cmax : ℝ} (hc0 : ∀ z, 0 ≤ holdCost cfg p z) (hcmax : ∀ z, holdCost cfg p z ≤ cmax) :
    ∑ e ∈ Finset.range ((hostAt cfg p w la s cfg.sender).epochId + 1),
        holdCost cfg p (stepDecision cfg p w la (roundEnd cfg p w la s) (e + 1)) * max 0
          (((stepBlocks cfg p w la (roundEnd cfg p w la s) (e + 2) : ℝ)
              - stepBlocks cfg p w la (roundEnd cfg p w la s) (e + 1))
            - ((stepBlocks cfg p w la (roundEnd cfg p w la s) (e + 1) : ℝ)
              - stepBlocks cfg p w la (roundEnd cfg p w la s) e))
      ≤ cmax * ((hostAt cfg p w la s cfg.sender).epochId * (p.adaptTime / cfg.blockDur)
        + ∑ e ∈ Finset.range (hostAt cfg p w la s cfg.sender).epochId,
          (timerBlocks cfg p w la (roundEnd cfg p w la s (e + 1)) : ℝ)) := by
  have hcm : 0 ≤ cmax := (hc0 fun _ => 0).trans (hcmax _)
  rw [Finset.sum_range_succ]
  have hlast := roundEnd_growth_le cfg p w la hT hbd s (hostAt cfg p w la s cfg.sender).epochId
  rw [ite_eq_right (lt_irrefl _)] at hlast
  have hlast' : holdCost cfg p (stepDecision cfg p w la (roundEnd cfg p w la s)
        ((hostAt cfg p w la s cfg.sender).epochId + 1)) * max 0
      (((stepBlocks cfg p w la (roundEnd cfg p w la s)
            ((hostAt cfg p w la s cfg.sender).epochId + 2) : ℝ)
          - stepBlocks cfg p w la (roundEnd cfg p w la s)
            ((hostAt cfg p w la s cfg.sender).epochId + 1))
        - ((stepBlocks cfg p w la (roundEnd cfg p w la s)
            ((hostAt cfg p w la s cfg.sender).epochId + 1) : ℝ)
          - stepBlocks cfg p w la (roundEnd cfg p w la s)
            (hostAt cfg p w la s cfg.sender).epochId)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (hc0 _) hlast
  have hsum : ∑ e ∈ Finset.range (hostAt cfg p w la s cfg.sender).epochId,
        holdCost cfg p (stepDecision cfg p w la (roundEnd cfg p w la s) (e + 1)) * max 0
          (((stepBlocks cfg p w la (roundEnd cfg p w la s) (e + 2) : ℝ)
              - stepBlocks cfg p w la (roundEnd cfg p w la s) (e + 1))
            - ((stepBlocks cfg p w la (roundEnd cfg p w la s) (e + 1) : ℝ)
              - stepBlocks cfg p w la (roundEnd cfg p w la s) e))
      ≤ ∑ e ∈ Finset.range (hostAt cfg p w la s cfg.sender).epochId,
        cmax * (p.adaptTime / cfg.blockDur
          + timerBlocks cfg p w la (roundEnd cfg p w la s (e + 1))) := by
    refine Finset.sum_le_sum fun e he => ?_
    have h := roundEnd_growth_le cfg p w la hT hbd s e
    rw [ite_eq_left (Finset.mem_range.1 he)] at h
    exact mul_le_mul (hcmax _) h (le_max_left _ _) hcm
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hsum
  linarith

/-! ### The outcomes that the sender holds -/

/-- **The outcomes that the sender holds at a step are among the records made before any later
step** (`stepKnown_le_length`). -/
theorem stepKnown_le_length (hmax : 0 ≤ p.maxLat) {k : ℕ → ℕ} {M : ℕ} (hk : ∀ e, k e ≤ M)
    (e : ℕ) (r : Fin R) :
    stepKnown cfg p w la k e r ≤ (netList cfg p w la M r).length := by
  cases e with
  | zero => exact Nat.zero_le _
  | succ e =>
    show ((hostAt cfg p w la (k e) cfg.sender).epochStats r).total ≤ _
    obtain ⟨k', hk', h⟩ := sender_stats_eq_ownStats cfg p w la (k e) r
    rw [h, ownStats_eq, epochStatsOfList_total hmax]
    unfold obsList
    rw [List.length_map]
    exact (netList_prefix cfg p w la (hk'.trans (hk e)) r).length_le

end Unisono.Solutions.Adaptive
