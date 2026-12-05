/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.CumulativeLevels
public import Unisono.Solutions.Adaptive.AlgorithmCodedDelivery

/-!
# Levels chosen from prefixes of the observed delays

Each speaker `s` has a sequence `obs s i` of observations, one for each block recorded for it:
the delay of a recovered block, or `none` for a block that was not recovered. Before round `e`
the sender knows the first `known e s` of them, and its statistics are those of this prefix
(`epochStatsOfList`). This file shows that decisions chosen by `cumDecision` from such
statistics follow the leader, for the records `obsRecords` made of the first `N s`
observations of each speaker.

* `obsBucket`: the number of grid levels at which an observation is late; an observation is
  late at exactly the grid indices below it (`lt_obsBucket_iff`).
* `obsStat`: the last round before which an observation is not known
  (`obsStat_lt_iff`: it is known before round `e` if and only if its index is below
  `known e s`).
* `obsRecords_paid_le`: what the decisions pay, by `runRecords_paid_le`.

What this file does not show: that the statistics of the sender in a run are those of prefixes
of the observations of the receivers, and what the playback of a run costs.
-/

@[expose] public section

namespace Unisono.Solutions.Adaptive

open Unisono.Solutions.Adaptive.FollowLeader Finset

variable {H : Type} {R : ℕ}

/-- **The number of grid levels at which an observation is late.** -/
noncomputable def obsBucket (maxLat : ℝ) (o : Option ℝ) : ℕ :=
  ((Finset.univ : Finset (Fin (gridSteps + 1))).filter fun j =>
    blockLateAt (latencyGrid maxLat j) o = true).card

/-- An observation late at a level is late at every lower level. -/
theorem blockLateAt_anti {L L' : ℝ} (h : L ≤ L') {o : Option ℝ}
    (hl : blockLateAt L' o = true) : blockLateAt L o = true := by
  cases o with
  | none => rfl
  | some d =>
    simp only [blockLateAt, decide_eq_true_eq] at hl ⊢
    exact lt_of_le_of_lt h hl

/-- **An observation is late at exactly the grid indices below `obsBucket`.** -/
theorem lt_obsBucket_iff {maxLat : ℝ} (hmax : 0 ≤ maxLat) (o : Option ℝ)
    (j : Fin (gridSteps + 1)) :
    (j : ℕ) < obsBucket maxLat o ↔ blockLateAt (latencyGrid maxLat j) o = true := by
  unfold obsBucket
  constructor
  · intro h
    by_contra hj
    have hsub : ((Finset.univ : Finset (Fin (gridSteps + 1))).filter fun i =>
        blockLateAt (latencyGrid maxLat i) o = true) ⊆ Finset.Iio j := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_Iio]
      by_contra hij
      exact hj (blockLateAt_anti (latencyGrid_mono hmax (not_lt.1 hij)) hi.2)
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    omega
  · intro h
    have hsub : Finset.Iic j ⊆ ((Finset.univ : Finset (Fin (gridSteps + 1))).filter fun i =>
        blockLateAt (latencyGrid maxLat i) o = true) := by
      intro i hi
      rw [Finset.mem_Iic] at hi
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, blockLateAt_anti (latencyGrid_mono hmax hi) h⟩
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    omega

/-- **The last round before which an observation is not known**, among the rounds up to `n`:
one less than the number of rounds `e ≤ n` with `known e s ≤ i`. -/
noncomputable def obsStat (known : ℕ → Fin R → ℕ) (n : ℕ) (r : (_ : Fin R) × ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter fun e => known e r.1 ≤ r.2).card - 1

/-- **An observation is known before round `e` if and only if its index is below
`known e s`**, when nothing is known before round `0` and what is known does not shrink. -/
theorem obsStat_lt_iff {known : ℕ → Fin R → ℕ} (hk0 : ∀ s, known 0 s = 0)
    (hkmono : ∀ e s, known e s ≤ known (e + 1) s) {n e : ℕ} (he : e ≤ n)
    (r : (_ : Fin R) × ℕ) : obsStat known n r < e ↔ r.2 < known e r.1 := by
  have hmono : Monotone fun e => known e r.1 := monotone_nat_of_le_succ fun e => hkmono e r.1
  have h0 : 0 ∈ (Finset.range (n + 1)).filter fun e => known e r.1 ≤ r.2 := by
    simp [hk0]
  have hpos : 0 < ((Finset.range (n + 1)).filter fun e => known e r.1 ≤ r.2).card :=
    Finset.card_pos.2 ⟨0, h0⟩
  unfold obsStat
  constructor
  · intro h
    by_contra hk
    have hsub : Finset.range (e + 1)
        ⊆ (Finset.range (n + 1)).filter fun e => known e r.1 ≤ r.2 := by
      intro e' he'
      rw [Finset.mem_range] at he'
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, (hmono (by omega : e' ≤ e)).trans (not_lt.1 hk)⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    omega
  · intro h
    have hsub : ((Finset.range (n + 1)).filter fun e => known e r.1 ≤ r.2) ⊆ Finset.range e := by
      intro e' he'
      rw [Finset.mem_filter] at he'
      rw [Finset.mem_range]
      by_contra hcon
      have := hmono (not_lt.1 hcon)
      dsimp only at this
      omega
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    omega

/-- The entries of a prefix of a sequence that satisfy a test, counted. -/
theorem length_filter_map_range {α : Type*} (f : ℕ → α) (q : α → Bool) (k : ℕ) :
    (((List.range k).map f).filter q).length
      = ((Finset.range k).filter fun i => q (f i) = true).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.filter_append, List.length_append, ih,
      Finset.range_add_one, Finset.filter_insert]
    by_cases hq : q (f k) = true
    · simp only [hq, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (by simp)]
      simp [hq]
    · simp [hq]

/-- The index set of the first `N s` observations of each speaker `s`. -/
def obsRecs (N : Fin R → ℕ) : Finset ((_ : Fin R) × ℕ) :=
  (Finset.univ : Finset (Fin R)).sigma fun s => Finset.range (N s)

/-- **The records of the observations**: the first `N s` observations of each speaker `s`,
each late at the grid indices below its `obsBucket`, used in round `use s i`, and known
before round `e` when its index is below `known e s`. -/
noncomputable def obsRecords (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (N : Fin R → ℕ)
    (obs : Fin R → ℕ → Option ℝ) (known : ℕ → Fin R → ℕ) (use : Fin R → ℕ → ℕ)
    (blocks : ℕ → ℕ) (n : ℕ) : Records (Option (Fin R)) ((_ : Fin R) × ℕ) gridSteps :=
  runRecords cfg p (obsRecs N) Sigma.fst (fun r => obsBucket p.maxLat (obs r.1 r.2))
    (fun r => use r.1 r.2) (obsStat known n) blocks

/-- The late counts of the statistics of a prefix are the numbers of records known. -/
theorem obs_lateCount_eq (p : ProtocolParams ℝ) (hmax : 0 ≤ p.maxLat) (N : Fin R → ℕ)
    (obs : Fin R → ℕ → Option ℝ) {known : ℕ → Fin R → ℕ} (hk0 : ∀ s, known 0 s = 0)
    (hkmono : ∀ e s, known e s ≤ known (e + 1) s) {n e : ℕ} (he : e ≤ n)
    (hkN : ∀ s, known e s ≤ N s) (s : Fin R) (j : Fin (gridSteps + 1)) :
    (epochStatsOfList p.maxLat ((List.range (known e s)).map (obs s))).lateCount j
      = ((obsRecs N).filter fun r => r.1 = s ∧ obsStat known n r < e
          ∧ (j : ℕ) < obsBucket p.maxLat (obs r.1 r.2)).card := by
  rw [epochStatsOfList_lateCount hmax, length_filter_map_range]
  refine Finset.card_bij (fun i _ => (⟨s, i⟩ : (_ : Fin R) × ℕ)) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    rw [Finset.mem_filter]
    refine ⟨?_, rfl, (obsStat_lt_iff hk0 hkmono he ⟨s, i⟩).2 hi.1,
      (lt_obsBucket_iff hmax _ j).2 hi.2⟩
    simp only [obsRecs, Finset.mem_sigma, Finset.mem_univ, Finset.mem_range, true_and]
    exact lt_of_lt_of_le hi.1 (hkN s)
  · intro i _ i' _ h
    exact eq_of_heq (Sigma.mk.inj h).2
  · rintro ⟨s', i⟩ hr
    rw [Finset.mem_filter] at hr
    obtain ⟨-, hs, hst, hb⟩ := hr
    dsimp only at hs
    subst hs
    refine ⟨i, ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨(obsStat_lt_iff hk0 hkmono he ⟨s', i⟩).1 hst, (lt_obsBucket_iff hmax _ j).1 hb⟩

/-- **What decisions chosen from prefixes of the observations pay.** Let no block precede
round `0`, let the numbers of blocks be positive from round `1` on and not decrease, let
nothing be known before round `0` and what is known not shrink, and let the decision of
every round `e` from `1` to `n` be `cumDecision` for the blocks before it and the statistics
of the first `known e s ≤ N s` observations of each speaker `s`. Then for weights that are not
negative, a cost of holding of at least `amin ≥ 0`, and a weight in flight of at most
`F`, the decisions pay in the first `n` rounds at most twice the cumulative cost of any fixed
decision `y`, less `blocks n * amin`, plus the cost of the first round, the cost of holding the
decision of each later round for as long as its round is longer than the round before, and
`((R + 1) * gridSteps + 1) * F`. -/
theorem obsRecords_paid_le (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (hsync : 0 ≤ p.weights.sync) (hmax : 0 ≤ p.maxLat)
    (hlate : 0 ≤ p.weights.missed + p.weights.discontinuities) (N : Fin R → ℕ)
    (obs : Fin R → ℕ → Option ℝ) (known : ℕ → Fin R → ℕ) (use : Fin R → ℕ → ℕ)
    (blocks : ℕ → ℕ) (x : ℕ → Decision R) {n : ℕ} (hb0 : blocks 0 = 0)
    (hb : ∀ e, 1 ≤ e → e ≤ n → 0 < blocks e) (hmono : ∀ e ≤ n, blocks e ≤ blocks (e + 1))
    (hk0 : ∀ s, known 0 s = 0) (hkmono : ∀ e s, known e s ≤ known (e + 1) s)
    (hkN : ∀ e ≤ n, ∀ s, known e s ≤ N s)
    (hx : ∀ e, 1 ≤ e → e ≤ n → x e = cumDecision cfg p (blocks e)
      fun s => epochStatsOfList p.maxLat ((List.range (known e s)).map (obs s)))
    {amin F : ℝ} (hamin0 : 0 ≤ amin) (hamin : ∀ z, amin ≤ holdCost cfg p z)
    (hF : ∀ t ≤ n, (obsRecords cfg p N obs known use blocks n).inFlight t ≤ F)
    (y : Decision R) :
    (obsRecords cfg p N obs known use blocks n).paid x n + blocks n * amin
      ≤ 2 * (obsRecords cfg p N obs known use blocks n).cum n y
        + ((blocks 1 : ℝ) - blocks 0) * holdCost cfg p (x 0)
        + ∑ e ∈ range n, holdCost cfg p (x (e + 1)) * max 0
            (((blocks (e + 2) : ℝ) - blocks (e + 1)) - ((blocks (e + 1) : ℝ) - blocks e))
        + (((R + 1) * gridSteps : ℕ) + 1) * F :=
  runRecords_paid_le cfg p hsync hmax hlate (obsRecs N) Sigma.fst
    (fun r => obsBucket p.maxLat (obs r.1 r.2)) (fun r => use r.1 r.2) (obsStat known n) blocks
    (fun e s => epochStatsOfList p.maxLat ((List.range (known e s)).map (obs s))) x hb0 hb hmono
    (fun e _ he s j => obs_lateCount_eq p hmax N obs hk0 hkmono he (hkN e he) s j) hx
    hamin0 hamin hF y

end Unisono.Solutions.Adaptive
