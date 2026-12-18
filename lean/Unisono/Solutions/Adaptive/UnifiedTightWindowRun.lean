/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedTightWindowScore
public import Unisono.Solutions.Adaptive.UnifiedTightMutes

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

omit [DecidableEq H] in
/-- The initial price per second of delay is the lesser of the
one-round filling cost and half the reference carrying cost. This
also covers zero missed weight without assuming positive prices. -/
theorem initialPrice_eq (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (lv : Fin R → ℝ) :
    initialPrice (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn) [] lv =
      min (c.missed * dep.rate / kn.ermRoundDur)
        ((c.latency + c.tracking * kn.maxLat) / 2) * ∑ r, max 0 (lv r) := by
  let cfg := AlgConfig.ofDeployment dep
  let p := tightParamsOfDeployment dep la c kn
  let m := c.missed * dep.rate
  let a := c.latency + c.tracking * kn.maxLat
  let d := kn.ermRoundDur
  have hm : 0 ≤ m := mul_nonneg c.missed.coe_nonneg dep.rate_pos.le
  have ha : 0 ≤ a := add_nonneg c.latency.coe_nonneg
    (mul_nonneg c.tracking.coe_nonneg hk.maxLat_pos.le)
  have hd : 0 < d := hk.ermRoundDur_pos
  have hb : bufferCost cfg p [] lv = m / d * ∑ r, max 0 (lv r) := by
    rw [bufferCost_eq]
    change m / d * (∑ r, max 0 (lv r - 0)) = _
    simp only [sub_zero]
  change initialShare cfg p * max 0 (bufferCost cfg p [] lv) = min (m/d) (a/2) * _
  rw [hb, max_eq_right (mul_nonneg (div_nonneg hm hd.le)
    (Finset.sum_nonneg fun _ _ => le_max_left _ _)), ← mul_assoc]
  refine congrArg (· * ∑ r, max 0 (lv r)) ?_
  have hr : replacePrice cfg p = 2 * m := by
    change (((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ)) * m = _
    norm_num
  unfold initialShare
  rw [hr]
  change (if decide (0 < 2*m) then min (1 : ℝ) (max 0 (a*d/(2*m))) else 1) * (m/d) = _
  rcases hm.eq_or_lt with h | h
  · rw [← h, zero_div, mul_zero, min_eq_left (div_nonneg ha (by norm_num))]
  have hp : 0 < 2*m := by positivity
  rw [decide_eq_true hp, ite_eq_left rfl, max_eq_right (div_nonneg (mul_nonneg ha hd.le) hp.le),
    min_mul_of_nonneg _ _ (div_nonneg hm hd.le), one_mul]
  congr 1
  field_simp

/-- At the first commitment the actual stored levels minimize the
forecast plus initial fill cost over all common caps. The forecast
uses precisely the sender's feedback and edges at that transition. -/
theorem sender_first_cap_le (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)
    (w : World H R) (n : ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let s := tightHostStateAt dep la c kn w la dep.sender n
    let t := tightHostStateAt dep la c kn w la dep.sender (n+1)
    let win := decisionStats p s t
    let best := chooseBayesErm cfg p t.edges t.lastTarget win
    let score := evalBayesErmScore cfg p
      (fun r => speakerCombMissProb cfg p t.edges t.lastTarget r (win r)) t.lastTarget
    let price := min (c.missed * dep.rate / kn.ermRoundDur)
      ((c.latency + c.tracking * kn.maxLat) / 2)
    let cost := fun lv => score lv + price * ∑ r, max 0 (lv r)
    s.levels = [] → committed s t = true →
      ∀ j ≤ max 1 p.knobs.latGrid,
        cost (fun r => assocGet t.levels r 0) ≤ cost (cappedLevels p [] best j) := by
  intro cfg p s t win best score price cost hfirst hc j hj
  have hs : (fun r => assocGet t.levels r 0) =
      chooseLevelsHyst cfg p t.edges t.lastTarget win s.levels := sender_commit_eq dep la c kn w n hc
  rw [hs, hfirst]
  have h := (first_cap_le cfg p best score).2 j hj
  dsimp only [cfg, p] at h
  rw [initialPrice_eq dep la c hk, initialPrice_eq dep la c hk] at h
  exact h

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

/-- The smaller of the available forecast gain and the switch threshold.
The first command can instead spend its amortized filling cost. -/
def baseSwitchAllowance (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ)
    (win : Fin R → AlgSpeakerStats ℝ) (prev : List (Fin R × ℝ)) : ℝ :=
  let score := evalBayesErmScore cfg p (fun r => speakerCombMissProb cfg p edges tgt r (win r)) tgt
  let best := chooseBayesErm cfg p edges tgt win
  switchBudget prev.isEmpty (initialPrice cfg p prev best) (jumpThreshold cfg p prev best)
    (score (previousGrid p prev) - score best)

omit [DecidableEq H] in
private theorem largeStepPrice_eq (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (prev : List (Fin R × ℝ)) (raw : Fin R → ℝ) :
    let gate := sMul (sQ 1 2) (sMul p.knobs.lqrGateFrac p.syncErrGate)
    largeStepPrice cfg p prev raw =
      if prev.isEmpty ∨ ∀ r, |raw r - previousGrid p prev r| ≤ gate then initialPrice cfg p prev raw
      else bufferCost cfg p prev raw := by
  intro gate
  have h : isLargeStep p prev raw = true ↔
      ¬ (prev.isEmpty ∨ ∀ r, |raw r - previousGrid p prev r| ≤ gate) := by
    simp only [isLargeStep, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true,
      List.mem_finRange, true_and, not_or, not_forall, not_le, Bool.not_eq_true]
    refine and_congr Iff.rfl (exists_congr fun r => ?_)
    exact decide_eq_true_iff
  unfold largeStepPrice
  split
  next ht => rw [ite_eq_right (h.mp ht)]
  next ht =>
    rw [ite_eq_left (not_not.mp (mt h.mpr ht))]

private theorem previousGrid_mem (p : DerivedParams ℝ) (prev : List (Fin R × ℝ)) :
    ∃ i : Fin R → ℕ, ∀ r,
      previousGrid p prev r = gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat (i r) ∧
        i r ≤ max 1 p.knobs.latGrid := by
  let g := max 1 p.knobs.latGrid
  refine ⟨fun r => gridFloorIdx g p.knobs.maxLat (max 0 (min (assocGet prev r 0) p.knobs.maxLat)),
    fun r => ⟨rfl, ?_⟩⟩
  unfold gridFloorIdx
  dsimp only
  rw [show max 1 g = g from max_eq_right (le_max_left 1 _)]
  split <;> omega

/-- A large step pays the buffering price and leaves no hold charge.
In a smooth round the hold charge alone is bounded by the available gain. -/
private theorem base_hold_add_largeStep_le (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (edges : List (H × AlgEdgeEst ℝ))
    (tgt : ℝ) (win : Fin R → AlgSpeakerStats ℝ) (prev : List (Fin R × ℝ)) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let raw := chooseLevelsHystBase cfg p edges tgt win prev
    decisionHoldCharge cfg p edges tgt win prev + largeStepPrice cfg p prev raw ≤
      baseSwitchAllowance cfg p edges tgt win prev + initialPrice cfg p prev raw := by
  intro cfg p raw
  let best := chooseBayesErm cfg p edges tgt win
  let score := evalBayesErmScore cfg p (fun r => speakerCombMissProb cfg p edges tgt r (win r)) tgt
  let gain := score (previousGrid p prev) - score best
  have hg : 0 ≤ gain := by
    obtain ⟨_, hi⟩ := previousGrid_mem p prev
    exact sub_nonneg.mpr (forecast_min_le cfg p edges tgt win _ hi hk.maxLat_pos c.sync.coe_nonneg)
  have ht : 0 ≤ jumpThreshold cfg p prev best := by
    rw [jumpThreshold_eq]
    exact le_max_of_le_left (mul_nonneg (mul_nonneg (mul_nonneg (le_max_of_le_left zero_le_one)
      c.missed.coe_nonneg) dep.rate_pos.le) hk.speedBound_nonneg)
  rw [largeStepPrice_eq]
  unfold decisionHoldCharge baseSwitchAllowance switchBudget
  dsimp only
  by_cases hn : prev.isEmpty = true
  · simp only [hn, true_or, ↓reduceIte]
    exact le_rfl
  rw [ite_eq_right hn, ite_eq_right hn]
  have hi : initialPrice cfg p prev raw = 0 := by
    unfold initialPrice
    rw [ite_eq_right hn]
    rfl
  rw [hi,add_zero]
  split
  · rw [add_zero]
    change holdCharge (jumpThreshold cfg p prev best) gain ≤ min gain (jumpThreshold cfg p prev best)
    unfold holdCharge
    split
    · exact le_min hg ht
    next h =>
      exact (max_le hg le_rfl).trans (le_min le_rfl
        (le_of_not_gt (of_decide_eq_false (Bool.eq_false_iff.mpr h))))
  next h =>
    have hgate : 0 ≤ (1 / 2 : ℝ) * (p.knobs.lqrGateFrac * p.syncErrGate) :=
      mul_nonneg (by norm_num) (mul_nonneg hk.lqrGateFrac_pos.le
        (tightParams_syncErrGate_nonneg dep la c hk))
    have hprev : prev ≠ [] := List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr hn)
    rcases chooseLevelsHystBase_smooth_or_jump cfg p edges tgt win prev hprev hk.maxLat_pos
        hgate hk.speedBound_nonneg hk.ermRoundDur_pos.le with hs | ⟨he, hj⟩
    · exact (h (Or.inr hs)).elim
    have hj' : jumpThreshold cfg p prev best < gain := hj
    have hz : holdCharge (jumpThreshold cfg p prev best) gain = 0 := by
      unfold holdCharge
      rw [ite_eq_left (show AlgScalar.lt (jumpThreshold cfg p prev best) gain = true from
        decide_eq_true hj')]
      rfl
    rw [show raw = best from he]
    refine le_trans (add_le_add (le_of_eq hz) ?_) ((zero_add _).le.trans (le_min hj'.le le_rfl))
    exact le_max_right _ _

/-- The part of the forecast gain that survives the full switching price. -/
def refinementCredit (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ)
    (win : Fin R → AlgSpeakerStats ℝ) (prev : List (Fin R × ℝ)) : ℝ :=
  let score := evalBayesErmScore cfg p (fun r => speakerCombMissProb cfg p edges tgt r (win r)) tgt
  (refineLevels cfg p prev (chooseBayesErm cfg p edges tgt win)
    (chooseLevelsHystBase cfg p edges tgt win prev) score).2

/-- Deduct the improvement before charging the new buffer. At startup
this leaves just the forecast cost of selecting a shorter deadline. -/
def netHoldCharge (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ)
    (win : Fin R → AlgSpeakerStats ℝ) (prev : List (Fin R × ℝ)) : ℝ :=
  let score := evalBayesErmScore cfg p (fun r => speakerCombMissProb cfg p edges tgt r (win r)) tgt
  let base := chooseLevelsHystBase cfg p edges tgt win prev
  decisionHoldCharge cfg p edges tgt win prev -
    (score base + initialPrice cfg p prev base - score (chooseLevelsHystRaw cfg p edges tgt win prev))

/-- Only the improvement remaining after the switch price is deducted
from the joint bound. This prevents counting the same saving twice. -/
def switchAllowance (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ)
    (win : Fin R → AlgSpeakerStats ℝ) (prev : List (Fin R × ℝ)) : ℝ :=
  baseSwitchAllowance cfg p edges tgt win prev - refinementCredit cfg p edges tgt win prev

theorem chooseLevelsHystRaw_score_le_net (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ)
    (win : Fin R → AlgSpeakerStats ℝ) (prev : List (Fin R × ℝ)) :
    let score := evalBayesErmScore cfg p (fun r => speakerCombMissProb cfg p edges tgt r (win r)) tgt
    score (chooseLevelsHystRaw cfg p edges tgt win prev) ≤
      score (chooseBayesErm cfg p edges tgt win) + netHoldCharge cfg p edges tgt win prev := by
  intro score
  let base := chooseLevelsHystBase cfg p edges tgt win prev
  have h : score base + initialPrice cfg p prev base ≤
      score (chooseBayesErm cfg p edges tgt win) + decisionHoldCharge cfg p edges tgt win prev :=
    chooseLevelsHystBase_score_le cfg p edges tgt win prev
  change _ ≤ score (chooseBayesErm cfg p edges tgt win) +
    (decisionHoldCharge cfg p edges tgt win prev - (score base + initialPrice cfg p prev base
      - score (chooseLevelsHystRaw cfg p edges tgt win prev)))
  linarith only [h]

omit [DecidableEq H] in
private theorem refineLevels_price_le (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (prev : List (Fin R × ℝ))
    (best base : Fin R → ℝ) (score : (Fin R → ℝ) → ℝ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let x := refineLevels cfg p prev best base score
    score x.1 + largeStepPrice cfg p prev x.1 + x.2 ≤ score base + largeStepPrice cfg p prev base := by
  intro cfg p x
  rcases (refineLevels_spec cfg p prev best base score).2.2.1 with he | he
  · change x = (base, 0) at he
    rw [he, add_zero]
  by_cases hf : prev.isEmpty = true
  · have he' : score x.1 + initialPrice cfg p prev x.1 + x.2 =
        score base + initialPrice cfg p prev base := by
      simpa only [capPrice, hf, ↓reduceIte] using he
    simpa only [largeStepPrice, isLargeStep, hf, Bool.not_true, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte] using he'.le
  have hz (lv : Fin R → ℝ) : initialPrice cfg p prev lv = 0 := by
    unfold initialPrice
    rw [ite_eq_right hf]
    rfl
  have h0 : 0 ≤ largeStepPrice cfg p prev base := by
    unfold largeStepPrice
    split
    · rw [bufferCost_eq]
      exact mul_nonneg (div_nonneg (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)
        hk.ermRoundDur_pos.le) (Finset.sum_nonneg fun _ _ => le_max_left _ _)
    · exact (hz _).ge
  have hp : largeStepPrice cfg p prev x.1 ≤ capPrice cfg p prev x.1 := by
    unfold largeStepPrice capPrice
    rw [ite_eq_right hf]
    split
    · exact le_max_of_le_right (le_max_right _ _)
    · rw [hz]; exact le_max_left _ _
  exact ((add_le_add (add_le_add le_rfl hp) le_rfl).trans_eq he).trans
    (add_le_add le_rfl ((hz _).le.trans h0))

/-- The combined charge on the actual raw command pays for large moves
and deducts the best available credit on the intermediate grid. -/
theorem hold_add_largeStep_le (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (edges : List (H × AlgEdgeEst ℝ))
    (tgt : ℝ) (win : Fin R → AlgSpeakerStats ℝ) (prev : List (Fin R × ℝ)) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let raw := chooseLevelsHystRaw cfg p edges tgt win prev
    netHoldCharge cfg p edges tgt win prev + largeStepPrice cfg p prev raw ≤
      switchAllowance cfg p edges tgt win prev := by
  intro cfg p raw
  let base := chooseLevelsHystBase cfg p edges tgt win prev
  let score := evalBayesErmScore cfg p (fun r => speakerCombMissProb cfg p edges tgt r (win r)) tgt
  have hb : decisionHoldCharge cfg p edges tgt win prev + largeStepPrice cfg p prev base ≤
      baseSwitchAllowance cfg p edges tgt win prev + initialPrice cfg p prev base :=
    base_hold_add_largeStep_le dep la c hk edges tgt win prev
  have hr : score raw + largeStepPrice cfg p prev raw + refinementCredit cfg p edges tgt win prev ≤
      score base + largeStepPrice cfg p prev base :=
    refineLevels_price_le dep la c hk prev (chooseBayesErm cfg p edges tgt win) base score
  change decisionHoldCharge cfg p edges tgt win prev - (score base + initialPrice cfg p prev base - score raw) +
    largeStepPrice cfg p prev raw ≤
      baseSwitchAllowance cfg p edges tgt win prev - refinementCredit cfg p edges tgt win prev
  linarith only [hb, hr]

/-- Price a commitment from the forgone forecast improvement and the additional
delay imposed on each speaker. No future deliveries enter this term. -/
def senderHysteresisCap (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (s t : AlgState H R ℝ) : ℝ :=
  let raw := chooseLevelsHystRaw cfg p t.edges t.lastTarget (decisionStats p s t) s.levels
  netHoldCharge cfg p t.edges t.lastTarget (decisionStats p s t) s.levels +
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
  have hp : 0 ≤ gridPenalty cfg p :=
    add_nonneg (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)
      (mul_nonneg c.discontinuities.coe_nonneg (div_nonneg dep.rate_pos.le (Nat.cast_nonneg _)))
  have hr := chooseLevelsHystRaw_score_le_net cfg p t.edges t.lastTarget (decisionStats p s t) s.levels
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
  hold : ℝ
  buffer : ℝ
  switchCap : ℝ
  priorCap : ℝ
  reportingCost : ℝ
  driftCost : ℝ
  weight : ℝ

/-- Intersection of the scored source range with a commitment's tenure.
Several changes between consecutive handovers may give an empty range. -/
def commitmentRange (lo hi N n : ℕ) : ℕ × ℕ :=
  let s := senderAt dep la c kn w
  let next := (List.range' (n+1) (N-(n+1))).find? fun m => committed (s m) (s (m+1))
  (max lo (s n).capCount, min hi ((next.map fun m => (s m).capCount).getD hi))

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
    let span := commitmentRange dep la c kn w lo hi N n
    let start := span.1
    let stop := span.2
    let past := deliveredWindow dep la c kn w (feedbackStart dep la c kn w n) (s n).capCount
    let future := deliveredWindow dep la c kn w start stop
    let alt := fun r => gridPoint (max 1 kn.latGrid) kn.maxLat (min (j r) (max 1 kn.latGrid))
    ⟨storedTerms cfg p (s n) (s (n+1)) past future alt,
      commandAdjustment p (s (n+1)), senderHysteresisCap cfg p (s n) (s (n+1)),
      netHoldCharge cfg p (s (n+1)).edges (s (n+1)).lastTarget (decisionStats p (s n) (s (n+1)))
        (s n).levels,
      largeStepPrice cfg p (s n).levels (chooseLevelsHystRaw cfg p (s (n+1)).edges
        (s (n+1)).lastTarget (decisionStats p (s n) (s (n+1))) (s n).levels),
      switchAllowance cfg p (s (n+1)).edges (s (n+1)).lastTarget (decisionStats p (s n) (s (n+1)))
        (s n).levels,
      decisionCharge cfg p (s (n+1)).edges (s (n+1)).lastTarget (decisionStats p (s n) (s (n+1)))
        (storedGrid p (s (n+1))) alt,
      movementCost cfg p (decisionStats p (s n) (s (n+1))) past
        (storedGrid p (s (n+1))) alt,
      movementCost cfg p past future (storedGrid p (s (n+1))) alt,
      ((stop-start : ℕ) : ℝ) / (((hi-lo)*R : ℕ) : ℝ)⟩
  else ⟨⟨0,0,0,0,0,0,0⟩,0,0,0,0,0,0,0,0,0⟩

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
hold charge and signed per-speaker floor prices. -/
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

/-- Initial filling, large upward buffering and holding share one
allowance. The same signed floor correction, prior, report
and drift terms apply on both sides of the decision. -/
def DeliveryComparison.withBuffer (d : DeliveryComparison) : ℝ :=
  d.gap + d.weight * d.buffer

def DeliveryComparison.switchBound (d : DeliveryComparison) : ℝ :=
  d.pricedBound + d.weight * (d.switchCap - d.hold)

theorem deliveryComparison_withBuffer_le (hk : TightKnobsValid kn) (lo hi N n : ℕ)
    (j : Fin R → ℕ) :
    let d := deliveryComparison dep la c kn w lo hi N n j
    d.withBuffer ≤ d.switchBound := by
  have h := (deliveryComparison_le dep la c kn w hk lo hi N n j).trans
    (deliveryComparison_bound_le_priced dep la c kn w hk lo hi N n j)
  refine add_le_add h ?_
  dsimp only [deliveryComparison]
  split
  · refine mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mpr ?_)
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    exact hold_add_largeStep_le dep la c hk _ _ _ _
  · rw [zero_mul, zero_mul]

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

/-- Unconditional comparison with the nominal buffering cost included.
The charge covers the amortized initial fill and large raw command
changes. It does not bound receiver timing mutes. -/
theorem unified_deliveryComparison_withBuffer_le (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (lo hi N : UnifiedSpace H R → ℕ)
    (j : UnifiedSpace H R → ℕ → Fin R → ℕ) :
    let row := fun (ω : UnifiedSpace H R) (n : ℕ) =>
      deliveryComparison dep la c kn (unifiedWorld dep ω) (lo ω) (hi ω) (N ω) n (j ω n)
    (∫⁻ ω, ENNReal.ofReal (∑ n ∈ Finset.range (N ω), (row ω n).withBuffer) ∂unifiedMeasure) ≤
       ∫⁻ ω, ENNReal.ofReal (∑ n ∈ Finset.range (N ω), (row ω n).switchBound) ∂unifiedMeasure := by
  intro row
  exact lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun n _ =>
    deliveryComparison_withBuffer_le dep la c kn (unifiedWorld dep ω) hk (lo ω) (hi ω) (N ω) n (j ω n))

end Unisono.Solutions.Tight
