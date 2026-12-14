/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedTightWindowScore
public import Unisono.Solutions.Adaptive.UnifiedTightEpochCore

/-!
# Delivery comparisons at actual sender transitions

Recover the exact feedback passed into the controller from the two endpoint
states. In particular a rollover uses the new bounded history. A target change
or a first RTT uses the old, still-open round.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel
open Unisono.Solutions.Adaptive (states_succ_cases)
open MeasureTheory

variable {H : Type} {R : ℕ} [DecidableEq H]

private def LevelUpdate (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (s : AlgState H R ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ) (hist : List (List (Fin R × AlgSpeakerStats ℝ)))
    (lv : List (Fin R × ℝ)) (sw : ℕ) : Prop :=
  (lv = s.levels ∧ sw = s.switchFrame) ∨ lv = computeLevelList cfg p edges tgt hist s.levels

private theorem update_levels (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (s : AlgState H R ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ) (hist : List (List (Fin R × AlgSpeakerStats ℝ))) :
    let u := updateSenderLevels cfg p s edges tgt hist
    LevelUpdate cfg p s edges tgt hist u.2.1 u.2.2 := by
  dsimp only [updateSenderLevels]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inl ⟨rfl, rfl⟩

private def SenderStep (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (s t : AlgState H R ℝ) : Prop :=
  LevelUpdate cfg p s t.edges t.lastTarget (decisionHistory s t) t.levels t.switchFrame

private theorem sender_update (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (s : AlgState H R ℝ) (ev : AlgEvent H R ℝ) :
    SenderStep cfg p s (stepHost cfg p cfg.sender s ev).1 := by
  obtain ⟨now, obs⟩ := ev
  cases obs with
  | asked => exact Or.inl ⟨rfl, rfl⟩
  | handed frames reported =>
    dsimp only [SenderStep, stepHost, stepHanded, decisionHistory]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · exact update_levels cfg p s _ _ _
    · exact Or.inl ⟨rfl, rfl⟩
  | timer =>
    dsimp only [SenderStep, stepHost, stepTimer, decisionHistory]
    simp only [↓reduceIte]
    split_ifs
    · exact update_levels cfg p s _ _ _
    · next h => exact (h (by simp)).elim
    all_goals exact Or.inl ⟨rfl, rfl⟩
  | received origin msg brought stamp =>
    cases msg with
    | ping =>
      dsimp only [SenderStep, stepHost, stepReceived]
      split_ifs <;> exact Or.inl ⟨rfl, rfl⟩
    | audio | sync | feedback =>
      simp only [SenderStep, stepHost, stepReceived, ↓reduceIte, decide_true, Bool.true_or]
      exact Or.inl ⟨rfl, rfl⟩
    | pong =>
      dsimp only [SenderStep, stepHost, stepReceived]
      simp only [↓reduceIte]
      split
      · dsimp only [decisionHistory]
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        split_ifs
        · exact update_levels cfg p s _ _ _
        · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩

/-- Recover the actual reported window without choosing arbitrary observations
that would happen to reproduce the same delay. -/
theorem sender_commit_eq (dep : Deployment H R) (la : ℕ+) (c : Weights) (kn : TightKnobs ℝ)
    (w : World H R) (n : ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let s := tightHostStateAt dep la c kn w la dep.sender n
    let t := tightHostStateAt dep la c kn w la dep.sender (n+1)
    committed s t = true →
      (fun r => assocGet t.levels r 0) =
        chooseLevelsHyst cfg p t.edges t.lastTarget (decisionStats p s t) s.levels := by
  intro cfg p s t hcommit
  have hstep : SenderStep cfg p s t := by
    obtain ⟨h, obs, hv, _⟩ := states_succ_cases (unifiedTightSolution dep la c kn) w la n
    unfold t tightHostStateAt
    rw [hv]
    by_cases hh : dep.sender = h
    · subst h
      rw [Function.update_self, List.map_append, List.map_singleton, runTightHost_concat]
      exact sender_update cfg p s _
    · rw [Function.update_of_ne hh]
      exact Or.inl ⟨rfl, rfl⟩
  rcases hstep with ⟨hl, hf⟩ | heq
  · simp [committed, hl, hf] at hcommit
  funext r
  rw [heq]
  exact assocGet_computeLevelList _ _ _ _ _ _ _

open scoped ENNReal

/-- Score a sender commitment using its actual stored levels. In particular,
the initial levels and the pre-rollover history are taken from the run. -/
def storedTerms (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (s t : AlgState H R ℝ)
    (past future : Fin R → AlgSpeakerStats ℝ) (alt : Fin R → ℝ) : WindowTerms ℝ :=
  let rs := List.finRange R
  let win := decisionStats p s t
  let table := fun xs : Fin R → AlgSpeakerStats ℝ => rs.map fun r => rawTable p.knobs.latGrid (xs r)
  compareWindow cfg p t.lastTarget
    (rs.map fun r => speakerCombMissProb cfg p t.edges t.lastTarget r (win r))
    (table win) (table past) (table future)
    (rs.map fun r => assocGet t.levels r 0)
    (rs.map (chooseBayesErm cfg p t.edges t.lastTarget win)) (rs.map alt)

/-- Directly price the change in interval mass using the same histograms
as the evaluator, independently of the realized delivery scores. -/
def movementCost (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (before after : Fin R → AlgSpeakerStats ℝ) (x y : Fin R → ℝ) : ℝ :=
  let idx := gridFloorIdx (max 1 p.knobs.latGrid) p.knobs.maxLat
  ∑ r, intervalMovement cfg p (rawTable p.knobs.latGrid (before r))
    (rawTable p.knobs.latGrid (after r)) (idx (x r)) (idx (y r))

omit [DecidableEq H] in
private theorem movementCost_eq (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (before after : Fin R → AlgSpeakerStats ℝ) (x y : Fin R → ℝ) {i j : Fin R → ℕ}
    (hi : ∀ r, x r = gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat (i r) ∧
      i r ≤ max 1 p.knobs.latGrid)
    (hj : ∀ r, y r = gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat (j r) ∧
      j r ≤ max 1 p.knobs.latGrid) (hmax : 0 < p.knobs.maxLat) :
    movementCost cfg p before after x y =
      ∑ r, gridPenalty cfg p * intervalChange (before r) (after r) (i r) (j r) := by
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [(hi r).1, (hj r).1, gridFloorIdx_gridPoint hmax (hi r).2,
    gridFloorIdx_gridPoint hmax (hj r).2]
  change gridPenalty cfg p * (((rawTable _ (after r)).getD (i r) 1 -
      (rawTable _ (after r)).getD (j r) 1) - ((rawTable _ (before r)).getD (i r) 1 -
      (rawTable _ (before r)).getD (j r) 1)) = _
  rw [rawTable_getD _ _ (hi r).2, rawTable_getD _ _ (hj r).2,
    rawTable_getD _ _ (hi r).2, rawTable_getD _ _ (hj r).2]
  rfl

section Run
variable (dep : Deployment H R) (la : ℕ+) (c : Weights) (kn : TightKnobs ℝ)
  (w : World H R)

/-- Time of first authorization of the source block in the coded transport,
including parity recovery. The controller's cache and clock estimate play no
role in reading this time. -/
def blockReceipt (r : Fin R) (b : ℕ) : Option Time := by
  classical
  let σ := unifiedTightSolution dep la c kn
  let k := b * (AlgConfig.ofDeployment dep).capBlock
  exact if h : ∃ n, k ∈ (σ.states w la (n+1)).held (dep.host r) then
    some (σ.eventTime w la (Nat.find h)) else none

def deliveredWindow (lo hi : ℕ) (r : Fin R) : AlgSpeakerStats ℝ :=
  let cfg := AlgConfig.ofDeployment dep
  let p := tightParamsOfDeployment dep la c kn
  (List.range' lo (hi-lo)).foldl (fun acc b =>
    physicalBlock cfg p r (w.source.capture (b * cfg.capBlock))
      (blockReceipt dep la c kn w r b) acc) (AlgSpeakerStats.empty kn.latGrid)

def senderAt (n : ℕ) := tightHostStateAt dep la c kn w la dep.sender n

/-- Source index of the oldest completed round still used in the current
decision. Mirror the sender's queue of completed rounds with one extra
boundary, starting at source block zero. -/
def feedbackStart (n : ℕ) : ℕ :=
  let s := senderAt dep la c kn w
  let starts := (List.range (n+1)).foldl (fun acc j =>
    if (s j).epochId != (s (j+1)).epochId then
      pushBounded (max 1 kn.ermWindow + 1) (s (j+1)).epochCap acc
    else acc) [0]
  starts.head?.getD 0

/-- Price a commitment from the speed bound and the actual additional
delay imposed on each speaker. No future deliveries enter this term. -/
def senderHysteresisCap (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (s t : AlgState H R ℝ) : ℝ :=
  let raw := chooseLevelsHystRaw cfg p t.edges t.lastTarget (decisionStats p s t) s.levels
  (max 1 R : ℝ) * p.weights.missed * cfg.rate * p.knobs.speedBound +
    ∑ r, floorPrice p t.lastTarget (raw r) (assocGet t.levels r 0)

theorem storedTerms_hysteresis_le (hk : TightKnobsValid kn) (n : ℕ)
    (past future : Fin R → AlgSpeakerStats ℝ) (alt : Fin R → ℝ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let s := senderAt dep la c kn w n
    let t := senderAt dep la c kn w (n+1)
    committed s t = true →
      (storedTerms cfg p s t past future alt).hysteresis ≤ senderHysteresisCap cfg p s t := by
  intro cfg p s t hc
  have hs : 0 ≤ (max 1 R : ℝ) * p.weights.missed * cfg.rate * p.knobs.speedBound :=
    mul_nonneg (mul_nonneg (mul_nonneg (le_max_of_le_left zero_le_one)
      c.missed.coe_nonneg) dep.rate_pos.le) hk.speedBound_nonneg
  have hp : 0 ≤ gridPenalty cfg p :=
    add_nonneg (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)
      (mul_nonneg c.discontinuities.coe_nonneg (div_nonneg dep.rate_pos.le (Nat.cast_nonneg _)))
  have hr := chooseLevelsHystRaw_score_le cfg p t.edges t.lastTarget (decisionStats p s t) s.levels hs
  have hf := (chooseLevelsHyst_floor_le cfg p t.edges t.lastTarget (decisionStats p s t) s.levels
    hk.maxLat_pos c.sync.coe_nonneg c.latency.coe_nonneg c.tracking.coe_nonneg hp).1
  have heq : (fun r => assocGet t.levels r 0) =
      chooseLevelsHyst cfg p t.edges t.lastTarget (decisionStats p s t) s.levels :=
    sender_commit_eq dep la c kn w n hc
  dsimp only [storedTerms, compareWindow, senderHysteresisCap]
  rw [evalBayesErmScoreList_eq, evalBayesErmScoreList_eq, heq]
  simp only [show ∀ r, assocGet t.levels r 0 = _ from fun r => congrFun heq r]
  exact sub_le_iff_le_add'.mpr (hf.trans ((add_le_add hr le_rfl).trans_eq (add_assoc _ _ _)))

structure DeliveryComparison where
  terms : WindowTerms ℝ
  hysteresisCap : ℝ
  priorCap : ℝ
  reportingCost : ℝ
  driftCost : ℝ
  weight : ℝ

/-- Contribution at event n, scored on the intersection of its active
source blocks with [lo,hi). The event horizon N controls which commitments
are observed. Physical receipts use the complete transport trajectory.
Blocks without a decision have zero decision cost, never zero playback cost
by convention. -/
def deliveryComparison (lo hi N n : ℕ) (j : Fin R → ℕ) : DeliveryComparison :=
  let cfg := AlgConfig.ofDeployment dep
  let p := tightParamsOfDeployment dep la c kn
  let s := senderAt dep la c kn w
  let changed := fun m => committed (s m) (s (m+1))
  if changed n then
    let start := max lo (s n).capCount
    let next := (List.range' (n+1) (N-(n+1))).find? changed
    let stop := min hi ((next.map fun m => (s m).capCount).getD hi)
    let past := deliveredWindow dep la c kn w (feedbackStart dep la c kn w n) (s n).capCount
    let future := deliveredWindow dep la c kn w start stop
    let alt := fun r => gridPoint (max 1 kn.latGrid) kn.maxLat (min (j r) (max 1 kn.latGrid))
    ⟨storedTerms cfg p (s n) (s (n+1)) past future alt,
      senderHysteresisCap cfg p (s n) (s (n+1)),
      decisionCharge cfg p (s (n+1)).edges (s (n+1)).lastTarget (decisionStats p (s n) (s (n+1)))
        (fun r => assocGet (s (n+1)).levels r 0) alt,
      movementCost cfg p (decisionStats p (s n) (s (n+1))) past
        (fun r => assocGet (s (n+1)).levels r 0) alt,
      movementCost cfg p past future (fun r => assocGet (s (n+1)).levels r 0) alt,
      ((stop-start : ℕ) : ℝ) / (((hi-lo)*R : ℕ) : ℝ)⟩
  else ⟨⟨0,0,0,0,0,0,0⟩,0,0,0,0,0⟩

def DeliveryComparison.gap (d : DeliveryComparison) : ℝ :=
  d.weight * (d.terms.applied - d.terms.alternative)

def DeliveryComparison.bound (d : DeliveryComparison) : ℝ :=
  d.weight * (d.terms.hysteresis + d.priorCap + d.reportingCost +
    d.driftCost - d.terms.rejected)

/-- A pathwise bound for the delivery-grid component at any sender step,
including unchanged states, cold starts and arbitrary outages. -/
theorem deliveryComparison_le (hk : TightKnobsValid kn) (lo hi N n : ℕ) (j : Fin R → ℕ) :
    let d := deliveryComparison dep la c kn w lo hi N n j
    d.gap ≤ d.bound := by
  let cfg := AlgConfig.ofDeployment dep
  let p := tightParamsOfDeployment dep la c kn
  let s := senderAt dep la c kn w
  have hpen : 0 ≤ gridPenalty cfg p :=
    add_nonneg (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)
      (mul_nonneg c.discontinuities.coe_nonneg (div_nonneg dep.rate_pos.le (Nat.cast_nonneg _)))
  have hrun : ∀ (past future : Fin R → AlgSpeakerStats ℝ),
      committed (s n) (s (n+1)) = true →
      let alt := fun r => gridPoint (max 1 kn.latGrid) kn.maxLat (min (j r) (max 1 kn.latGrid))
      let v := storedTerms cfg p (s n) (s (n+1)) past future alt
      v.applied - v.alternative ≤ v.hysteresis +
        decisionCharge cfg p (s (n+1)).edges (s (n+1)).lastTarget (decisionStats p (s n) (s (n+1)))
          (fun r => assocGet (s (n+1)).levels r 0) alt +
        movementCost cfg p (decisionStats p (s n) (s (n+1))) past
          (fun r => assocGet (s (n+1)).levels r 0) alt +
        movementCost cfg p past future (fun r => assocGet (s (n+1)).levels r 0) alt - v.rejected := by
    intro past future hcommit alt v
    have heq : v = decisionTerms cfg p (s (n+1)).edges (s (n+1)).lastTarget
        (decisionStats p (s n) (s (n+1))) past future (s n).levels alt := by
      unfold v storedTerms
      rw [show (fun r => assocGet (s (n+1)).levels r 0) = _ from
        sender_commit_eq dep la c kn w n hcommit]
      rfl
    rw [heq, show (fun r => assocGet (s (n+1)).levels r 0) = _ from
      sender_commit_eq dep la c kn w n hcommit]
    have hj : ∀ r, alt r = gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat
        (min (j r) (max 1 kn.latGrid)) ∧ min (j r) (max 1 kn.latGrid) ≤ max 1 p.knobs.latGrid :=
      fun _ => ⟨rfl, Nat.min_le_right _ _⟩
    obtain ⟨hbal, _, _, hu, i, hi, hr, hd⟩ := decisionTerms_spec cfg p (s (n+1)).edges (s (n+1)).lastTarget
      (decisionStats p (s n) (s (n+1))) past future (s n).levels alt hj
      hk.maxLat_pos c.sync.coe_nonneg hpen
    rw [hbal, hr, hd, ← movementCost_eq cfg p (decisionStats p (s n) (s (n+1))) past _ _ hi hj hk.maxLat_pos,
      ← movementCost_eq cfg p past future _ _ hi hj hk.maxLat_pos]
    exact sub_le_sub (add_le_add (add_le_add (add_le_add le_rfl hu) le_rfl) le_rfl) le_rfl
  dsimp only [deliveryComparison]
  split
  next hc =>
    exact mul_le_mul_of_nonneg_left (hrun _ _ hc)
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · simp only [DeliveryComparison.gap, DeliveryComparison.bound, zero_mul, le_refl]

/-- Replace the realized difference of two forecast scores by the
speed allowance and signed per-speaker floor prices. -/
def DeliveryComparison.pricedBound (d : DeliveryComparison) : ℝ :=
  d.weight * (d.hysteresisCap + d.priorCap + d.reportingCost + d.driftCost - d.terms.rejected)

theorem deliveryComparison_bound_le_priced (hk : TightKnobsValid kn) (lo hi N n : ℕ) (j : Fin R → ℕ) :
    let d := deliveryComparison dep la c kn w lo hi N n j
    d.bound ≤ d.pricedBound := by
  dsimp only [deliveryComparison]
  split
  next hc =>
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    exact sub_le_sub (add_le_add (add_le_add (add_le_add
      (storedTerms_hysteresis_le dep la c kn w hk n _ _ _ hc) le_rfl) le_rfl) le_rfl) le_rfl
  · exact le_rfl

end Run

/-- Full-prior lower-integral comparison of the positive part of the cumulative
delivery-score gap. Event and source bounds may depend on the trajectory, as
may the alternative grid indices. No restriction to favorable feedback, clocks
or link conditions is imposed. The right side still contains physical changes
in delivery and reporting, not a closed-form bound on the playback objective. -/
theorem unified_deliveryComparison_lintegral_le (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (lo hi N : UnifiedSpace H R → ℕ)
    (j : UnifiedSpace H R → ℕ → Fin R → ℕ) :
    let row := fun (ω : UnifiedSpace H R) (n : ℕ) =>
      deliveryComparison dep la c kn (unifiedWorld dep ω) (lo ω) (hi ω) (N ω) n (j ω n)
    (∫⁻ ω, ENNReal.ofReal (∑ n ∈ Finset.range (N ω), (row ω n).gap) ∂unifiedMeasure) ≤
       ∫⁻ ω, ENNReal.ofReal (∑ n ∈ Finset.range (N ω), (row ω n).bound) ∂unifiedMeasure := by
  intro row
  exact lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun n _ =>
    deliveryComparison_le dep la c kn (unifiedWorld dep ω) hk (lo ω) (hi ω) (N ω) n (j ω n))

/-- Full-prior delivery comparison with the sender hysteresis term
bounded before future blocks arrive. Reporting and drift still depend
on the actual network trajectory. -/
theorem unified_deliveryComparison_priced_le (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (lo hi N : UnifiedSpace H R → ℕ)
    (j : UnifiedSpace H R → ℕ → Fin R → ℕ) :
    let row := fun (ω : UnifiedSpace H R) (n : ℕ) =>
      deliveryComparison dep la c kn (unifiedWorld dep ω) (lo ω) (hi ω) (N ω) n (j ω n)
    (∫⁻ ω, ENNReal.ofReal (∑ n ∈ Finset.range (N ω), (row ω n).gap) ∂unifiedMeasure) ≤
       ∫⁻ ω, ENNReal.ofReal (∑ n ∈ Finset.range (N ω), (row ω n).pricedBound) ∂unifiedMeasure := by
  intro row
  refine (unified_deliveryComparison_lintegral_le dep la c hk lo hi N j).trans ?_
  exact lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun n _ =>
    deliveryComparison_bound_le_priced dep la c kn (unifiedWorld dep ω) hk (lo ω) (hi ω) (N ω) n (j ω n))

end Unisono.Solutions.Tight
