/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RecordedMisses

/-!
# The records that are late at their own level, against every fixed decision

Each record of a block carries the level that its host held for the speaker when it made the
record. This file counts the records that are late at their own level and compares the count,
together with the cost of holding the levels of the rounds, with the cost of any fixed decision
on the same records. It holds in every run of the adaptive algorithm, in every world.

* `recSeq`, `map_range_recSeq`, `obsSeq_eq_outcome`: the sequence of the records of a speaker,
  whose outcomes are the sequence `obsSeq`.
* `roundLevels_zero`, `roundLevels_succ`: the levels of round `0` are the target latency, and
  those of a later round are the grid levels of the decision of least cumulative cost.
* `heldAndLate`, `heldAndLate_le_paid`: the cost of holding the decisions of the first `n`
  rounds plus the weight of the records of these rounds that are late at their own level is at
  most what the decisions pay on the records (`FollowLeader.Records.paid`).
* `fixedCost`, `cum_le_fixedCost`: the cumulative cost of a fixed decision is at most the cost
  of holding it for the blocks captured plus the weight of the records that are late at it.
* `heldAndLate_le_two_mul_fixedCost`: the first is at most twice the second for every fixed
  decision, up to the terms of `run_paid_le`.

What this file does not show: how the records that are late at a fixed decision relate to the
delays of the network, how many records are in flight, and what the samples cost.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.StreamingWorld Unisono.Spec.CodedTransport
open Unisono.Solutions.Adaptive.FollowLeader

section Run

variable {H : Type} {R : ℕ} [DecidableEq H] (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
  (w : World H R) (la : ℕ+)

/-! ## The sequence of the records of a speaker -/

/-- **The sequence of the records made for speaker `r`**: record `i` in the order in which the
host of `r` makes them, and a record without a delay beyond the last. -/
def recSeq (r : Fin R) (i : ℕ) : BlockRec :=
  (netList cfg p w la (sInf {n | i < (netList cfg p w la n r).length}) r).getD i ⟨0, none, 0, 0, 0⟩

theorem recSeq_eq {n : ℕ} {r : Fin R} {i : ℕ} (hi : i < (netList cfg p w la n r).length) :
    recSeq cfg p w la r i = (netList cfg p w la n r)[i] := by
  have hlen : i < (netList cfg p w la (sInf {n | i < (netList cfg p w la n r).length}) r).length :=
    Nat.sInf_mem (s := {n | i < (netList cfg p w la n r).length}) ⟨n, hi⟩
  unfold recSeq
  rw [List.getD_eq_getElem _ _ hlen]
  rcases le_total (sInf {n | i < (netList cfg p w la n r).length}) n with hle | hle
  · exact (netList_prefix cfg p w la hle r).getElem hlen
  · exact ((netList_prefix cfg p w la hle r).getElem hi).symm

theorem map_range_recSeq (n : ℕ) (r : Fin R) :
    (List.range (netList cfg p w la n r).length).map (recSeq cfg p w la r)
      = netList cfg p w la n r := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  rw [List.getElem_map, List.getElem_range]
  exact recSeq_eq cfg p w la h₂

theorem recSeq_mem {n : ℕ} {r : Fin R} {i : ℕ} (hi : i < (netList cfg p w la n r).length) :
    recSeq cfg p w la r i ∈ netList cfg p w la n r := by
  rw [recSeq_eq cfg p w la hi]
  exact List.getElem_mem hi

/-- The outcomes of the sequence of the records are the sequence of the outcomes. -/
theorem obsSeq_eq_outcome {n : ℕ} {r : Fin R} {i : ℕ}
    (hi : i < (netList cfg p w la n r).length) :
    obsSeq cfg p w la r i = (recSeq cfg p w la r i).outcome cfg p r := by
  have hi' : i < (obsList cfg p w la n r).length := by
    unfold obsList
    rwa [List.length_map]
  rw [obsSeq_eq cfg p w la hi', recSeq_eq cfg p w la hi]
  exact List.getElem_map (BlockRec.outcome cfg p r)

/-! ## The levels of the rounds -/

/-- The levels of round `0` are the target latency. -/
theorem roundLevels_zero : roundLevels cfg p w la 0 = fun _ => cfg.targetLatency :=
  (sender_levels_eq_roundLevels cfg p w la 0).symm

/-- **The levels of a later round are the grid levels of the decision of least cumulative
cost** (`roundLevels_succ`), when round `e` ends at step `k e`. -/
theorem roundLevels_succ (hmax : 0 ≤ p.maxLat) {k : ℕ → ℕ} {e : ℕ}
    (hk : (hostAt cfg p w la (k e) cfg.sender).epochId = e)
    (hk1 : (hostAt cfg p w la (k e + 1) cfg.sender).epochId = e + 1) :
    roundLevels cfg p w la (e + 1)
      = fun r => latencyGrid p.maxLat (stepDecision cfg p w la k (e + 1) (some r)) := by
  have h := sender_levels_eq_roundLevels cfg p w la (k e + 1)
  rw [hk1] at h
  rw [← h]
  exact sender_levels_eq_stepDecision cfg p w la hmax hk hk1 (Nat.lt_succ_self _) hk1

/-- **A record that is late at its own level is late at the decision of its round.** -/
theorem late_stepDecision (hmax : 0 ≤ p.maxLat) (htl : 0 ≤ cfg.targetLatency) {k : ℕ → ℕ}
    {n : ℕ} (hk : ∀ e, e + 1 < n → (hostAt cfg p w la (k e) cfg.sender).epochId = e
      ∧ (hostAt cfg p w la (k e + 1) cfg.sender).epochId = e + 1)
    {N : ℕ} {r : Fin R} {x : BlockRec} (hx : x ∈ netList cfg p w la N r) (hn : x.round < n)
    (hl : blockLateAt x.level (x.outcome cfg p r) = true) :
    blockLateAt (latencyGrid p.maxLat (stepDecision cfg p w la k x.round (some r)))
      (x.outcome cfg p r) = true := by
  have hlev := netList_level cfg p w la r N x hx
  rw [hlev] at hl
  rcases Nat.eq_zero_or_pos x.round with h0 | hpos
  · rw [h0] at hl ⊢
    rw [roundLevels_zero] at hl
    refine blockLateAt_anti ?_ hl
    show latencyGrid p.maxLat 0 ≤ cfg.targetLatency
    rw [latencyGrid_zero]
    exact htl
  · obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [he] at hl hn ⊢
    rw [roundLevels_succ cfg p w la hmax (hk e hn).1 (hk e hn).2] at hl
    exact hl

/-! ## What the rounds cost on the records, and what a fixed decision costs -/

/-- **The cost of holding the decisions of the first `n` rounds, plus the weight of the records
of these rounds that are late at their own level**, among the records made before step `M`.
The unit is the cost of one second times the number of capture blocks. -/
def heldAndLate (k : ℕ → ℕ) (M n : ℕ) : ℝ :=
  ∑ e ∈ Finset.range n,
      (((stepBlocks cfg p w la k (e + 1) : ℕ) : ℝ) - stepBlocks cfg p w la k e)
        * holdCost cfg p (stepDecision cfg p w la k e)
    + (p.weights.missed + p.weights.discontinuities)
      * ∑ r : Fin R, (((netList cfg p w la M r).filter fun x =>
          decide (x.round < n) && blockLateAt x.level (x.outcome cfg p r)).length : ℝ)

/-- **The cost of a fixed decision on the records made before step `M`**: holding it for
`blocks` capture blocks, plus the weight of the records that are late at it. -/
def fixedCost (M blocks : ℕ) (y : Decision R) : ℝ :=
  blocks * holdCost cfg p y
    + (p.weights.missed + p.weights.discontinuities)
      * ∑ r : Fin R, (((netList cfg p w la M r).filter fun x =>
          blockLateAt (latencyGrid p.maxLat (y (some r))) (x.outcome cfg p r)).length : ℝ)

/-- The records of the run made before step `M`, as records of `FollowLeader`: each used in
the round in which its host made it. -/
def runObsRecords (k : ℕ → ℕ) (M n : ℕ) :
    Records (Option (Fin R)) ((_ : Fin R) × ℕ) gridSteps :=
  obsRecords cfg p (fun r => (netList cfg p w la M r).length) (obsSeq cfg p w la)
    (stepKnown cfg p w la k) (fun r i => (recSeq cfg p w la r i).round)
    (stepBlocks cfg p w la k) n

/-- **What the rounds cost is at most what their decisions pay on the records**
(`heldAndLate_le_paid`). -/
theorem heldAndLate_le_paid (hmax : 0 ≤ p.maxLat) (htl : 0 ≤ cfg.targetLatency)
    (hlate : 0 ≤ p.weights.missed + p.weights.discontinuities) {k : ℕ → ℕ} {n : ℕ}
    (hk : ∀ e, e + 1 < n → (hostAt cfg p w la (k e) cfg.sender).epochId = e
      ∧ (hostAt cfg p w la (k e + 1) cfg.sender).epochId = e + 1) (M : ℕ) :
    heldAndLate cfg p w la k M n
      ≤ (runObsRecords cfg p w la k M n).paid (stepDecision cfg p w la k) n := by
  unfold heldAndLate Records.paid
  refine add_le_add (le_of_eq rfl) ?_
  have hsig : ∑ ρ ∈ (runObsRecords cfg p w la k M n).recs,
      (if (runObsRecords cfg p w la k M n).use ρ < n
          ∧ (runObsRecords cfg p w la k M n).Late
            (stepDecision cfg p w la k ((runObsRecords cfg p w la k M n).use ρ)) ρ
        then (runObsRecords cfg p w la k M n).weight ρ else 0)
      = ∑ r : Fin R, ∑ i ∈ Finset.range (netList cfg p w la M r).length,
        (if (runObsRecords cfg p w la k M n).use ⟨r, i⟩ < n
          ∧ (runObsRecords cfg p w la k M n).Late
            (stepDecision cfg p w la k ((runObsRecords cfg p w la k M n).use ⟨r, i⟩)) ⟨r, i⟩
        then p.weights.missed + p.weights.discontinuities else 0) :=
    Finset.sum_sigma _ _ _
  rw [hsig, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  have hlist := map_range_recSeq cfg p w la M r
  have hcount : (((netList cfg p w la M r).filter fun x =>
        decide (x.round < n) && blockLateAt x.level (x.outcome cfg p r)).length : ℝ)
      = (((Finset.range (netList cfg p w la M r).length).filter fun i =>
          (decide ((recSeq cfg p w la r i).round < n)
            && blockLateAt (recSeq cfg p w la r i).level
              ((recSeq cfg p w la r i).outcome cfg p r)) = true).card : ℝ) := by
    conv_lhs => rw [← hlist]
    rw [length_filter_map_range]
  rw [hcount, ← nsmul_eq_mul', ← Finset.sum_const, Finset.sum_filter]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i < (netList cfg p w la M r).length := Finset.mem_range.1 hi
  by_cases hq : (decide ((recSeq cfg p w la r i).round < n)
      && blockLateAt (recSeq cfg p w la r i).level
        ((recSeq cfg p w la r i).outcome cfg p r)) = true
  · rw [ite_eq_left hq]
    rw [Bool.and_eq_true, decide_eq_true_eq] at hq
    have hL := late_stepDecision cfg p w la hmax htl hk (recSeq_mem cfg p w la hi') hq.1 hq.2
    rw [← obsSeq_eq_outcome cfg p w la hi'] at hL
    have hLate : (runObsRecords cfg p w la k M n).Late
        (stepDecision cfg p w la k ((runObsRecords cfg p w la k M n).use ⟨r, i⟩)) ⟨r, i⟩ :=
      (lt_obsBucket_iff hmax _ _).2 hL
    have huse : (runObsRecords cfg p w la k M n).use ⟨r, i⟩ < n := hq.1
    rw [ite_eq_left (And.intro huse hLate)]
  · rw [ite_eq_right hq]
    split_ifs
    · exact hlate
    · exact le_rfl

/-- **The cumulative cost of a fixed decision is at most its cost on all records**
(`cum_le_fixedCost`). -/
theorem cum_le_fixedCost (hmax : 0 ≤ p.maxLat)
    (hlate : 0 ≤ p.weights.missed + p.weights.discontinuities) (k : ℕ → ℕ) (M n : ℕ)
    (y : Decision R) :
    (runObsRecords cfg p w la k M n).cum n y
      ≤ fixedCost cfg p w la M (stepBlocks cfg p w la k n) y := by
  unfold Records.cum fixedCost
  refine add_le_add (le_of_eq rfl) ?_
  have hknown := runRecords_known cfg p
    (obsRecs fun r => (netList cfg p w la M r).length) Sigma.fst
    (fun ρ => obsBucket p.maxLat (obsSeq cfg p w la ρ.1 ρ.2))
    (fun ρ => (recSeq cfg p w la ρ.1 ρ.2).round)
    (obsStat (stepKnown cfg p w la k) n) (stepBlocks cfg p w la k) n y
  have hk' : (runObsRecords cfg p w la k M n).known n y = _ := hknown
  rw [hk']
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) hlate
  have hlist := map_range_recSeq cfg p w la M r
  have hcount : (((netList cfg p w la M r).filter fun x =>
        blockLateAt (latencyGrid p.maxLat (y (some r))) (x.outcome cfg p r)).length : ℝ)
      = (((Finset.range (netList cfg p w la M r).length).filter fun i =>
          blockLateAt (latencyGrid p.maxLat (y (some r)))
            ((recSeq cfg p w la r i).outcome cfg p r) = true).card : ℝ) := by
    conv_lhs => rw [← hlist]
    rw [length_filter_map_range]
  rw [hcount]
  refine Nat.cast_le.2 (Finset.card_le_card_of_injOn (fun ρ => ρ.2) ?_ ?_)
  · rintro ⟨s, i⟩ hρ
    rw [Finset.mem_coe, Finset.mem_filter] at hρ
    obtain ⟨hmem, hs, -, hb⟩ := hρ
    dsimp only at hs hb
    subst hs
    simp only [obsRecs, Finset.mem_sigma, Finset.mem_univ, Finset.mem_range, true_and] at hmem
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    refine ⟨hmem, ?_⟩
    rw [← obsSeq_eq_outcome cfg p w la hmem]
    exact (lt_obsBucket_iff hmax _ _).1 hb
  · rintro ⟨s, i⟩ hρ ⟨s', i'⟩ hρ' h
    rw [Finset.mem_coe, Finset.mem_filter] at hρ hρ'
    have h1 : s = r := hρ.2.1
    have h2 : s' = r := hρ'.2.1
    have h3 : i = i' := h
    rw [h1, h2, h3]

/-- **What the rounds cost is at most twice what any fixed decision costs on the records**
(`heldAndLate_le_two_mul_fixedCost`). Let the sender's round `e` end at step `k e` for every
round before the last of the first `n`, with a block captured before step `k 0`. Then the cost
of holding the decisions of the first `n` rounds, plus the weight of the records of these rounds
that are late at their own level, plus the least cost of holding for the blocks captured, is at
most twice the cost of any fixed decision `y` on the records made before step `M`, plus the
cost of the first round, the cost of holding the decision of each later round for as many blocks
as its round is longer than the round before, and `((R + 1) * gridSteps + 1)` times the largest
weight in flight. -/
theorem heldAndLate_le_two_mul_fixedCost (hsync : 0 ≤ p.weights.sync) (hmax : 0 ≤ p.maxLat)
    (htl : 0 ≤ cfg.targetLatency)
    (hlate : 0 ≤ p.weights.missed + p.weights.discontinuities) {k : ℕ → ℕ} (hkm : Monotone k)
    (hpos : 0 < (hostAt cfg p w la (k 0) cfg.sender).capCount) {n : ℕ}
    (hk : ∀ e, e + 1 < n → (hostAt cfg p w la (k e) cfg.sender).epochId = e
      ∧ (hostAt cfg p w la (k e + 1) cfg.sender).epochId = e + 1) {M : ℕ}
    (hN : ∀ e ≤ n, ∀ s, stepKnown cfg p w la k e s ≤ (netList cfg p w la M s).length)
    {amin F : ℝ} (hamin0 : 0 ≤ amin) (hamin : ∀ z, amin ≤ holdCost cfg p z)
    (hF : ∀ t ≤ n, (runObsRecords cfg p w la k M n).inFlight t ≤ F) (y : Decision R) :
    heldAndLate cfg p w la k M n + stepBlocks cfg p w la k n * amin
      ≤ 2 * fixedCost cfg p w la M (stepBlocks cfg p w la k n) y
        + ((stepBlocks cfg p w la k 1 : ℝ) - stepBlocks cfg p w la k 0)
          * holdCost cfg p (stepDecision cfg p w la k 0)
        + ∑ e ∈ Finset.range n, holdCost cfg p (stepDecision cfg p w la k (e + 1)) * max 0
            (((stepBlocks cfg p w la k (e + 2) : ℝ) - stepBlocks cfg p w la k (e + 1))
              - ((stepBlocks cfg p w la k (e + 1) : ℝ) - stepBlocks cfg p w la k e))
        + (((R + 1) * gridSteps : ℕ) + 1) * F := by
  have h1 := heldAndLate_le_paid cfg p w la hmax htl hlate hk M
  have h2 := run_paid_le cfg p w la hsync hmax hlate hkm hpos
    (fun r => (netList cfg p w la M r).length) (fun r i => (recSeq cfg p w la r i).round) hN
    hamin0 hamin hF y
  have h3 := cum_le_fixedCost cfg p w la hmax hlate k M n y
  have h2' : (runObsRecords cfg p w la k M n).paid (stepDecision cfg p w la k) n
        + stepBlocks cfg p w la k n * amin
      ≤ 2 * (runObsRecords cfg p w la k M n).cum n y
        + ((stepBlocks cfg p w la k 1 : ℝ) - stepBlocks cfg p w la k 0)
          * holdCost cfg p (stepDecision cfg p w la k 0)
        + ∑ e ∈ Finset.range n, holdCost cfg p (stepDecision cfg p w la k (e + 1)) * max 0
            (((stepBlocks cfg p w la k (e + 2) : ℝ) - stepBlocks cfg p w la k (e + 1))
              - ((stepBlocks cfg p w la k (e + 1) : ℝ) - stepBlocks cfg p w la k e))
        + (((R + 1) * gridSteps : ℕ) + 1) * F := h2
  linarith

end Run

end Unisono.Solutions.Adaptive
