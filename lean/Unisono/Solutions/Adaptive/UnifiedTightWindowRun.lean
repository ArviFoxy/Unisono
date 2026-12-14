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

/-- Exact signed decrease at a sender commitment with the smooth limit
enabled. A positive request below the previous maximum spends the smaller
of the requested decrease and the available budget, even between bins. -/
theorem sender_drain_eq (dep : Deployment H R) (la : ℕ+) (c : Weights) (kn : TightKnobs ℝ)
    (w : World H R) (hk : TightKnobsValid kn) (n : ℕ) (r : Fin R) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let s := tightHostStateAt dep la c kn w la dep.sender n
    let t := tightHostStateAt dep la c kn w la dep.sender (n+1)
    let old := (List.finRange R).foldl (fun acc q =>
      max acc (min (assocGet s.levels q 0) kn.maxLat)) 0
    let raw := chooseLevelsHystRaw cfg p t.edges t.lastTarget (decisionStats p s t) s.levels
    committed s t = true → s.levels.isEmpty = false → allowDownwardJump cfg p = false →
      old - assocGet t.levels r 0 = min (old - raw r) (drainStep p) := by
  intro cfg p s t old raw hc hn hj
  have hold : old ≤ kn.maxLat := by
    have h (ls : List (Fin R)) (init : ℝ) (hi : init ≤ kn.maxLat) :
        ls.foldl (fun acc q => max acc (min (assocGet s.levels q 0) kn.maxLat)) init ≤ kn.maxLat := by
      induction ls generalizing init with
      | nil => exact hi
      | cons q qs ih => exact ih _ (max_le hi (min_le_right _ _))
    exact h _ _ hk.maxLat_pos.le
  have hstep : 0 ≤ drainStep p := by
    have hhalf : (0 : ℝ) ≤ sQ 1 2 := by
      change (0 : ℝ) ≤ ((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ)
      norm_num
    exact le_min (mul_nonneg hhalf (mul_nonneg hk.lqrGateFrac_pos.le
      (tightParams_syncErrGate_nonneg dep la c hk)))
      (mul_nonneg (mul_nonneg hhalf hk.speedBound_nonneg) hk.ermRoundDur_pos.le)
  have hraw : 0 ≤ raw r := by
    obtain ⟨j, h⟩ := chooseLevelsHystRaw_grid_mem cfg p t.edges t.lastTarget
      (decisionStats p s t) s.levels c.sync.coe_nonneg
    unfold raw
    rw [(h r).1]
    exact mul_nonneg hk.maxLat_pos.le (mul_self_nonneg _)
  rw [show assocGet t.levels r 0 = _ from congrFun (sender_commit_eq dep la c kn w n hc) r]
  change old - chooseLevelsHyst cfg p t.edges t.lastTarget (decisionStats p s t) s.levels r = _
  simp only [chooseLevelsHyst, hn, hj, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  change old - max (raw r) (max 0 (min kn.maxLat (old - drainStep p))) = _
  rw [min_eq_right ((sub_le_self _ hstep).trans hold), ← max_assoc, max_eq_left hraw]
  rcases le_total (raw r) (old - drainStep p) with h | h
  · rw [max_eq_right h, sub_sub_cancel, min_eq_right (by linarith only [h])]
  · rw [max_eq_left h, min_eq_left (by linarith only [h])]

/-- Last fully covered deadline for each actual command. -/
def storedGrid (p : DerivedParams ℝ) (t : AlgState H R ℝ) (r : Fin R) : ℝ :=
  gridSnap p (assocGet t.levels r 0)

/-- Restore the exact latency and tracking price after scoring delivery
at the lower bin. The synchronization price stays conservative. -/
def commandAdjustment (p : DerivedParams ℝ) (t : AlgState H R ℝ) : ℝ :=
  ∑ r, floorPrice p t.lastTarget (storedGrid p t r) (assocGet t.levels r 0)

private theorem sender_grid_eq (dep : Deployment H R) (la : ℕ+) (c : Weights) (kn : TightKnobs ℝ)
    (w : World H R) (hk : TightKnobsValid kn) (n : ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let s := tightHostStateAt dep la c kn w la dep.sender n
    let t := tightHostStateAt dep la c kn w la dep.sender (n+1)
    committed s t = true →
      storedGrid p t = chooseLevelsGrid cfg p t.edges t.lastTarget (decisionStats p s t) s.levels := by
  intro cfg p s t hc
  funext r
  unfold storedGrid
  rw [show assocGet t.levels r 0 = _ from congrFun (sender_commit_eq dep la c kn w n hc) r]
  exact chooseLevelsGrid_eq cfg p _ _ _ _ hk.maxLat_pos c.sync.coe_nonneg r

/-- The actual commands are obtained by raising all lower grid deadlines
to the same floor. Consequently the grid comparison cannot undercharge
synchronization, even if some speakers are already above the floor. -/
theorem sender_command_score_le (dep : Deployment H R) (la : ℕ+) (c : Weights) (kn : TightKnobs ℝ)
    (w : World H R) (hk : TightKnobsValid kn) (n : ℕ) (anchor : ℝ) :
    let p := tightParamsOfDeployment dep la c kn
    let s := tightHostStateAt dep la c kn w la dep.sender n
    let t := tightHostStateAt dep la c kn w la dep.sender (n+1)
    let cost := fun x a : ℝ => p.weights.sync * (x-a)^2 + p.weights.latency * x +
      p.weights.tracking * (x-t.lastTarget)^2
    committed s t = true →
      ∃ a : ℝ, (∑ r : Fin R, cost (assocGet t.levels r 0) a) ≤
        (∑ r : Fin R, cost (storedGrid p t r) anchor) + commandAdjustment p t := by
  intro p s t cost hc
  let cfg := AlgConfig.ofDeployment dep
  let win := decisionStats p s t
  let floor := drainFloor p s.levels
  have hf : gridSnap p floor ≤ floor :=
    (gridSnap_spec p hk.maxLat_pos (x := floor) (le_max_left _ _)
      (max_le hk.maxLat_pos.le (min_le_left _ _))).1
  let raise := fun x : ℝ =>
    if s.levels.isEmpty || allowDownwardJump cfg p then x else max x floor
  have he (r : Fin R) : assocGet t.levels r 0 = raise (storedGrid p t r) := by
    have heq : storedGrid p t = chooseLevelsGrid cfg p t.edges t.lastTarget win s.levels :=
      sender_grid_eq dep la c kn w hk n hc
    rw [show assocGet t.levels r 0 = _ from congrFun (sender_commit_eq dep la c kn w n hc) r, heq]
    change chooseLevelsHyst cfg p t.edges t.lastTarget win s.levels r = _
    unfold chooseLevelsHyst chooseLevelsGrid raise
    dsimp only
    split
    · rfl
    · change max _ floor = max (max _ (gridSnap p floor)) floor
      rw [max_assoc, max_eq_right hf]
  refine ⟨raise anchor, ?_⟩
  unfold commandAdjustment
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ => ?_
  have hs : |raise (storedGrid p t r) - raise anchor| ≤ |storedGrid p t r - anchor| := by
    unfold raise
    split
    · exact le_rfl
    · exact abs_max_sub_max_le_abs _ _ _
  have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hs 2)
    (show 0 ≤ p.weights.sync from c.sync.coe_nonneg)
  rw [sq_abs, sq_abs] at hsq
  rw [he]
  have hprice (x y : ℝ) : floorPrice p t.lastTarget x y =
      p.weights.latency*y + p.weights.tracking*(y-t.lastTarget)^2 -
        (p.weights.latency*x + p.weights.tracking*(x-t.lastTarget)^2) := by
    change (y-x) * (p.weights.latency + p.weights.tracking * (y+x-(t.lastTarget+t.lastTarget))) = _
    ring
  rw [hprice]
  unfold cost
  linarith only [hsq]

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
    (rs.map (storedGrid p t))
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
      (storedTerms cfg p s t past future alt).hysteresis + commandAdjustment p t ≤ senderHysteresisCap cfg p s t := by
  intro cfg p s t hc
  have hs : 0 ≤ (max 1 R : ℝ) * p.weights.missed * cfg.rate * p.knobs.speedBound :=
    mul_nonneg (mul_nonneg (mul_nonneg (le_max_of_le_left zero_le_one)
      c.missed.coe_nonneg) dep.rate_pos.le) hk.speedBound_nonneg
  have hp : 0 ≤ gridPenalty cfg p :=
    add_nonneg (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)
      (mul_nonneg c.discontinuities.coe_nonneg (div_nonneg dep.rate_pos.le (Nat.cast_nonneg _)))
  have hr := chooseLevelsHystRaw_score_le cfg p t.edges t.lastTarget (decisionStats p s t) s.levels hs
  have hf := (chooseLevelsGrid_floor_le cfg p t.edges t.lastTarget (decisionStats p s t) s.levels
    hk.maxLat_pos c.sync.coe_nonneg c.latency.coe_nonneg c.tracking.coe_nonneg hp).1
  have heq : storedGrid p t =
      chooseLevelsGrid cfg p t.edges t.lastTarget (decisionStats p s t) s.levels :=
    sender_grid_eq dep la c kn w hk n hc
  dsimp only [storedTerms, compareWindow, senderHysteresisCap, commandAdjustment]
  rw [evalBayesErmScoreList_eq, evalBayesErmScoreList_eq, heq]
  refine (add_le_add (sub_le_iff_le_add'.mpr (hf.trans
    ((add_le_add hr le_rfl).trans_eq (add_assoc _ _ _)))) le_rfl).trans_eq ?_
  rw [add_assoc, ← Finset.sum_add_distrib]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun r _ => ?_)
  have h (a b c : ℝ) : floorPrice p t.lastTarget a b + floorPrice p t.lastTarget b c =
      floorPrice p t.lastTarget a c := by
    let cost := fun x y : ℝ => (y-x) * (p.weights.latency + p.weights.tracking *
      (y+x-(t.lastTarget+t.lastTarget)))
    change cost a b + cost b c = cost a c
    unfold cost
    ring
  exact h _ _ _

structure DeliveryComparison where
  terms : WindowTerms ℝ
  adjustment : ℝ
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
      commandAdjustment p (s (n+1)), senderHysteresisCap cfg p (s n) (s (n+1)),
      decisionCharge cfg p (s (n+1)).edges (s (n+1)).lastTarget (decisionStats p (s n) (s (n+1)))
        (storedGrid p (s (n+1))) alt,
      movementCost cfg p (decisionStats p (s n) (s (n+1))) past
        (storedGrid p (s (n+1))) alt,
      movementCost cfg p past future (storedGrid p (s (n+1))) alt,
      ((stop-start : ℕ) : ℝ) / (((hi-lo)*R : ℕ) : ℝ)⟩
  else ⟨⟨0,0,0,0,0,0,0⟩,0,0,0,0,0,0⟩

def DeliveryComparison.gap (d : DeliveryComparison) : ℝ :=
  d.weight * (d.terms.applied - d.terms.alternative + d.adjustment)

def DeliveryComparison.bound (d : DeliveryComparison) : ℝ :=
  d.weight * (d.terms.hysteresis + d.priorCap + d.reportingCost +
    d.driftCost - d.terms.rejected + d.adjustment)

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
          (storedGrid p (s (n+1))) alt +
        movementCost cfg p (decisionStats p (s n) (s (n+1))) past
          (storedGrid p (s (n+1))) alt +
        movementCost cfg p past future (storedGrid p (s (n+1))) alt - v.rejected := by
    intro past future hcommit alt v
    have heq : v = decisionTerms cfg p (s (n+1)).edges (s (n+1)).lastTarget
        (decisionStats p (s n) (s (n+1))) past future (s n).levels alt := by
      unfold v storedTerms
      rw [show (storedGrid p (s (n+1))) = _ from
        sender_grid_eq dep la c kn w hk n hcommit]
      rfl
    rw [heq, show (storedGrid p (s (n+1))) = _ from
      sender_grid_eq dep la c kn w hk n hcommit]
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
    exact mul_le_mul_of_nonneg_left (add_le_add (hrun _ _ hc) le_rfl)
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · simp only [DeliveryComparison.gap, DeliveryComparison.bound, zero_mul, le_refl]

/-- Replace the realized difference of two forecast scores by the
speed allowance and signed per-speaker floor prices. -/
def DeliveryComparison.pricedBound (d : DeliveryComparison) : ℝ :=
  d.weight * (d.hysteresisCap + d.priorCap + d.reportingCost + d.driftCost - d.terms.rejected)

private theorem add_command_price {a b c : ℝ} (i j k l : ℝ) (h : a + b ≤ c) :
    a + i + j + k - l + b ≤ c + i + j + k - l := by linarith only [h]

theorem deliveryComparison_bound_le_priced (hk : TightKnobsValid kn) (lo hi N n : ℕ) (j : Fin R → ℕ) :
    let d := deliveryComparison dep la c kn w lo hi N n j
    d.bound ≤ d.pricedBound := by
  dsimp only [deliveryComparison]
  split
  next hc =>
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    exact add_command_price _ _ _ _ (storedTerms_hysteresis_le dep la c kn w hk n _ _ _ hc)
  · simp only [DeliveryComparison.bound, DeliveryComparison.pricedBound, zero_mul, le_refl]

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
