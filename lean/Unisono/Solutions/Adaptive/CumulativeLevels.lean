/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.Algorithm
public import Unisono.Solutions.Adaptive.FollowLeader

/-!
# The level choice of the algorithm follows the leader

The sender of `Unisono.Solutions.Adaptive.Algorithm` chooses levels by `chooseCumLevels`. This
file shows that the choice is a decision that minimises a cumulative cost of the form of
`Unisono.Solutions.Adaptive.FollowLeader`, for every vector of weights, so that
`FollowLeader.Records.paid_le_two_mul_cum` applies to it.

A decision (`Decision`) gives a grid index to the centre (`none`) and to each speaker
(`some r`).

* `holdCost`: the cost per second of holding a decision, the synchronization cost of the
  speakers' levels around the centre plus the latency and tracking costs of the levels. It is
  the part of `epochLevelCost` that does not depend on the statistics.
* `holdCost_submodular`: this cost is submodular when the synchronization weight is not
  negative.
* `cumDecision`: the decision behind `chooseCumLevels` (`chooseCumLevels_eq`).
* `cumDecision_le`: it minimises `blocks * holdCost x` plus the weight of the recorded blocks
  late at `x`.
* `runRecords`: the records of `FollowLeader` for blocks recorded with a speaker and a grid
  bucket, with `blocks e` capture blocks before round `e`.
* `runRecords_lead`: decisions chosen by `cumDecision` from statistics that count exactly the
  records known follow the leader.
* `runRecords_paid_le`: what such decisions pay, by `FollowLeader.Records.paid_le_two_mul_cum`.

The unit of the costs here is the cost of one second times the number of capture blocks; times
the length of a block it is a cost. What this file does not show: that the statistics of a run
count the records of the run, and what the playback of a run costs.
-/

@[expose] public section

namespace Unisono.Solutions.Adaptive

open Unisono.Solutions.Optimal.V2 Unisono.Solutions.Adaptive.FollowLeader Finset

variable {H : Type} {R : ℕ}

/-- A grid index for the centre (`none`) and for each speaker. -/
abbrev Decision (R : ℕ) : Type := Option (Fin R) → Fin (gridSteps + 1)

/-- **The cost per second of holding a decision**: for each speaker the synchronization cost of
its level around the centre, and the latency and tracking costs of its level. -/
noncomputable def holdCost (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (x : Decision R) : ℝ :=
  ∑ r : Fin R,
    (p.weights.sync * (latencyGrid p.maxLat (x (some r)) - latencyGrid p.maxLat (x none)) ^ 2
      + (p.weights.latency * latencyGrid p.maxLat (x (some r))
        + p.weights.tracking * (latencyGrid p.maxLat (x (some r)) - cfg.targetLatency) ^ 2))

/-- A squared distance of two levels, plus a function of the first, is submodular in the pair
of indices when the levels increase with the index. -/
private theorem pair_submodular {K : ℕ} {G : Fin (K + 1) → ℝ} (hG : Monotone G) {s : ℝ}
    (hs : 0 ≤ s) (h : Fin (K + 1) → ℝ) (a a' b b' : Fin (K + 1)) :
    (s * (G (a ⊔ a') - G (b ⊔ b')) ^ 2 + h (a ⊔ a'))
        + (s * (G (a ⊓ a') - G (b ⊓ b')) ^ 2 + h (a ⊓ a'))
      ≤ (s * (G a - G b) ^ 2 + h a) + (s * (G a' - G b') ^ 2 + h a') := by
  rcases le_total a a' with ha | ha <;> rcases le_total b b' with hb | hb
  · rw [sup_eq_right.2 ha, sup_eq_right.2 hb, inf_eq_left.2 ha, inf_eq_left.2 hb]
    linarith
  · rw [sup_eq_right.2 ha, sup_eq_left.2 hb, inf_eq_left.2 ha, inf_eq_right.2 hb]
    have h1 := hG ha
    have h2 := hG hb
    nlinarith [mul_nonneg hs (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2))]
  · rw [sup_eq_left.2 ha, sup_eq_right.2 hb, inf_eq_right.2 ha, inf_eq_left.2 hb]
    have h1 := hG ha
    have h2 := hG hb
    nlinarith [mul_nonneg hs (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2))]
  · rw [sup_eq_left.2 ha, sup_eq_left.2 hb, inf_eq_right.2 ha, inf_eq_right.2 hb]

/-- **The cost of holding is submodular**, for a synchronization weight that is not negative. -/
theorem holdCost_submodular (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (hsync : 0 ≤ p.weights.sync) (hmax : 0 ≤ p.maxLat) (x y : Decision R) :
    holdCost cfg p (x ⊔ y) + holdCost cfg p (x ⊓ y) ≤ holdCost cfg p x + holdCost cfg p y := by
  unfold holdCost
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ => ?_
  exact pair_submodular (latencyGrid_mono hmax) hsync
    (fun j => p.weights.latency * latencyGrid p.maxLat j
      + p.weights.tracking * (latencyGrid p.maxLat j - cfg.targetLatency) ^ 2)
    (x (some r)) (y (some r)) (x none) (y none)

/-- The cost table of `chooseCumLevels`: `epochLevelCost` with `blocks` as the number of blocks
of every speaker. -/
noncomputable def cumLevelCost (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (blocks : ℕ)
    (stats : Fin R → SpeakerStats) : Fin R → Fin (gridSteps + 1) → Fin (gridSteps + 1) → ℝ :=
  epochLevelCost cfg p fun r => { stats r with total := blocks }

/-- **The decision of `chooseCumLevels`**: the centre and the levels of least cost. -/
noncomputable def cumDecision (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (blocks : ℕ)
    (stats : Fin R → SpeakerStats) : Decision R
  | none => bestCentreIdx (cumLevelCost cfg p blocks stats)
  | some r => coupledIdx (cumLevelCost cfg p blocks stats) r

/-- `chooseCumLevels` gives each speaker the level of `cumDecision`. -/
theorem chooseCumLevels_eq (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (blocks : ℕ)
    (stats : Fin R → SpeakerStats) (hlen : ∀ r, (stats r).counts.length = gridSteps + 1) :
    chooseCumLevels cfg p blocks stats
      = fun r => latencyGrid p.maxLat (cumDecision cfg p blocks stats (some r)) := by
  have h := chooseEpochLevels_eq_coupledIdx cfg p (fun r => { stats r with total := blocks }) hlen
  exact h

/-- The cost table of `chooseCumLevels`, summed over the speakers at a decision: the cost of
holding it, plus the weight of the late blocks over the number of blocks. -/
theorem sum_cumLevelCost (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) {blocks : ℕ}
    (hb : 0 < blocks) (stats : Fin R → SpeakerStats) (x : Decision R) :
    ∑ r, cumLevelCost cfg p blocks stats r (x none) (x (some r))
      = holdCost cfg p x + (p.weights.missed + p.weights.discontinuities)
          * (∑ r, ((stats r).lateCount (x (some r)) : ℝ)) / blocks := by
  have hb' : blocks ≠ 0 := hb.ne'
  unfold holdCost cumLevelCost
  rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hra : ∀ (s : SpeakerStats) (n : ℕ) (j : Fin (gridSteps + 1)),
      ({ s with total := n } : SpeakerStats).recoveredAbove j = s.recoveredAbove j :=
    fun _ _ _ => rfl
  simp only [epochLevelCost, epochDelayCost, SpeakerStats.empMissRate, SpeakerStats.lateCount,
    hb', ↓reduceIte, hra]
  ring

/-- **The decision of `chooseCumLevels` minimises the cumulative cost**: the cost of holding a
decision for `blocks` blocks, plus the weight of the recorded blocks that are late at it. -/
theorem cumDecision_le (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) {blocks : ℕ}
    (hb : 0 < blocks) (stats : Fin R → SpeakerStats) (y : Decision R) :
    blocks * holdCost cfg p (cumDecision cfg p blocks stats)
        + (p.weights.missed + p.weights.discontinuities)
          * ∑ r, ((stats r).lateCount (cumDecision cfg p blocks stats (some r)) : ℝ)
      ≤ blocks * holdCost cfg p y
        + (p.weights.missed + p.weights.discontinuities)
          * ∑ r, ((stats r).lateCount (y (some r)) : ℝ) := by
  have hbR : (0 : ℝ) < blocks := by exact_mod_cast hb
  have h := coupledIdx_le (cumLevelCost cfg p blocks stats) (y none) fun r => y (some r)
  have e1 := sum_cumLevelCost cfg p hb stats (cumDecision cfg p blocks stats)
  have e2 := sum_cumLevelCost cfg p hb stats y
  simp only [cumDecision] at e1
  rw [e1, e2] at h
  have h2 := mul_le_mul_of_nonneg_left h hbR.le
  have e3 : ∀ a b : ℝ, (blocks : ℝ) * (a + b / blocks) = blocks * a + b := fun a b => by
    field_simp
  rw [e3, e3] at h2
  exact h2

/-- **The records of blocks recorded with a speaker and a grid bucket.** Record `ρ` is of
speaker `spk ρ`; it is late at the grid indices below `bucket ρ`, costs the weight of a late
block where it is late, is used in round `use ρ` and known before round `stat ρ + 1`; and
`blocks e` capture blocks precede round `e`. -/
noncomputable def runRecords {ρ : Type*} (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (recs : Finset ρ) (spk : ρ → Fin R) (bucket use stat : ρ → ℕ) (blocks : ℕ → ℕ) :
    Records (Option (Fin R)) ρ gridSteps where
  cost := holdCost cfg p
  el := fun e => blocks e
  recs := recs
  use := use
  stat := stat
  coord := fun r => some (spk r)
  bucket := bucket
  weight := fun _ => p.weights.missed + p.weights.discontinuities

/-- The weight of the records known before a round that are late at a decision, from the
numbers of such records of each speaker. -/
theorem runRecords_known {ρ : Type*} (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (recs : Finset ρ) (spk : ρ → Fin R) (bucket use stat : ρ → ℕ) (blocks : ℕ → ℕ) (e : ℕ)
    (x : Decision R) :
    (runRecords cfg p recs spk bucket use stat blocks).known e x
      = (p.weights.missed + p.weights.discontinuities)
        * ∑ s : Fin R, ((recs.filter fun r =>
            spk r = s ∧ stat r < e ∧ (x (some s) : ℕ) < bucket r).card : ℝ) := by
  have h1 : (runRecords cfg p recs spk bucket use stat blocks).known e x
      = ∑ r ∈ recs, if stat r < e ∧ (x (some (spk r)) : ℕ) < bucket r
          then p.weights.missed + p.weights.discontinuities else 0 := by
    unfold Records.known
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h : stat r < e ∧ (x (some (spk r)) : ℕ) < bucket r
    · exact (ite_eq_left (show (runRecords cfg p recs spk bucket use stat blocks).stat r < e
        ∧ (runRecords cfg p recs spk bucket use stat blocks).Late x r from h)).trans
          (ite_eq_left h).symm
    · exact (ite_eq_right (show ¬ ((runRecords cfg p recs spk bucket use stat blocks).stat r < e
        ∧ (runRecords cfg p recs spk bucket use stat blocks).Late x r) from h)).trans
          (ite_eq_right h).symm
  rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_comm]
  congr 1
  rw [Finset.card_eq_sum_card_fiberwise (f := spk) (t := Finset.univ) fun _ _ => Finset.mem_univ _]
  push_cast
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 2
  ext r
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨hr, h1, h2⟩, rfl⟩
    exact ⟨hr, rfl, h1, h2⟩
  · rintro ⟨hr, rfl, h1, h2⟩
    exact ⟨⟨hr, h1, h2⟩, rfl⟩

/-- **Decisions chosen by `cumDecision` follow the leader.** If no block precedes round `0`,
and from round `1` on the decision of round `e` is `cumDecision` for the `blocks e > 0` blocks
that precede it and for statistics whose late counts are the numbers of records known before
round `e`, then the decision of every round minimises the cumulative cost of the round. -/
theorem runRecords_lead {ρ : Type*} (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (recs : Finset ρ) (spk : ρ → Fin R) (bucket use stat : ρ → ℕ) (blocks : ℕ → ℕ)
    (stats : ℕ → Fin R → SpeakerStats) (x : ℕ → Decision R) {n : ℕ} (hb0 : blocks 0 = 0)
    (hb : ∀ e, 1 ≤ e → e ≤ n → 0 < blocks e)
    (hstats : ∀ e, 1 ≤ e → e ≤ n → ∀ s (j : Fin (gridSteps + 1)), (stats e s).lateCount j
      = (recs.filter fun r => spk r = s ∧ stat r < e ∧ (j : ℕ) < bucket r).card)
    (hx : ∀ e, 1 ≤ e → e ≤ n → x e = cumDecision cfg p (blocks e) (stats e)) :
    ∀ e ≤ n, ∀ y, (runRecords cfg p recs spk bucket use stat blocks).cum e (x e)
      ≤ (runRecords cfg p recs spk bucket use stat blocks).cum e y := by
  intro e he y
  show ((blocks e : ℕ) : ℝ) * holdCost cfg p (x e)
      + (runRecords cfg p recs spk bucket use stat blocks).known e (x e)
    ≤ ((blocks e : ℕ) : ℝ) * holdCost cfg p y
      + (runRecords cfg p recs spk bucket use stat blocks).known e y
  rw [runRecords_known, runRecords_known]
  rcases Nat.eq_zero_or_pos e with rfl | hpos
  · simp [hb0]
  · have h := cumDecision_le cfg p (hb e hpos he) (stats e) y
    rw [hx e hpos he]
    simp only [hstats e hpos he] at h
    exact h

/-- **What decisions chosen by `cumDecision` pay.** Under the hypotheses of `runRecords_lead`,
for weights that are not negative, numbers of blocks that do not decrease, a cost of holding
of at least `amin ≥ 0`, and a weight in flight of at most `F`, the decisions pay in the
first `n` rounds at most twice the cumulative cost of any fixed decision `y`, less
`blocks n * amin`, plus the cost of the first round, the cost of holding the decision of each
later round for as long as its round is longer than the round before, and
`((R + 1) * gridSteps + 1) * F`. -/
theorem runRecords_paid_le {ρ : Type*} (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (hsync : 0 ≤ p.weights.sync) (hmax : 0 ≤ p.maxLat)
    (hlate : 0 ≤ p.weights.missed + p.weights.discontinuities)
    (recs : Finset ρ) (spk : ρ → Fin R) (bucket use stat : ρ → ℕ) (blocks : ℕ → ℕ)
    (stats : ℕ → Fin R → SpeakerStats) (x : ℕ → Decision R) {n : ℕ} (hb0 : blocks 0 = 0)
    (hb : ∀ e, 1 ≤ e → e ≤ n → 0 < blocks e) (hmono : ∀ e ≤ n, blocks e ≤ blocks (e + 1))
    (hstats : ∀ e, 1 ≤ e → e ≤ n → ∀ s (j : Fin (gridSteps + 1)), (stats e s).lateCount j
      = (recs.filter fun r => spk r = s ∧ stat r < e ∧ (j : ℕ) < bucket r).card)
    (hx : ∀ e, 1 ≤ e → e ≤ n → x e = cumDecision cfg p (blocks e) (stats e))
    {amin F : ℝ} (hamin0 : 0 ≤ amin) (hamin : ∀ z, amin ≤ holdCost cfg p z)
    (hF : ∀ t ≤ n, (runRecords cfg p recs spk bucket use stat blocks).inFlight t ≤ F)
    (y : Decision R) :
    (runRecords cfg p recs spk bucket use stat blocks).paid x n + blocks n * amin
      ≤ 2 * (runRecords cfg p recs spk bucket use stat blocks).cum n y
        + ((blocks 1 : ℝ) - blocks 0) * holdCost cfg p (x 0)
        + ∑ e ∈ range n, holdCost cfg p (x (e + 1)) * max 0
            (((blocks (e + 2) : ℝ) - blocks (e + 1)) - ((blocks (e + 1) : ℝ) - blocks e))
        + (((R + 1) * gridSteps : ℕ) + 1) * F := by
  have h := (runRecords cfg p recs spk bucket use stat blocks).paid_le_two_mul_cum
    (fun _ => hlate) (holdCost_submodular cfg p hsync hmax) hamin
    (fun z => hamin0.trans (hamin z)) (by simp [runRecords]) x
    (fun e he => by simpa [runRecords] using hmono e he)
    (runRecords_lead cfg p recs spk bucket use stat blocks stats x hb0 hb hstats hx) hF y
  simpa [runRecords, Fintype.card_option] using h

end Unisono.Solutions.Adaptive
