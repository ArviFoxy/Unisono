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
  (lv = s.levels ∧ sw = s.switchFrame) ∨
    (lv = computeLevelList cfg p edges tgt hist s.levels ∧
      ((s.levels.isEmpty = true ∧ sw = 0) ∨ s.switchFrame + levelSwitchCooldown cfg p.knobs ≤ sw))

private theorem update_levels (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (s : AlgState H R ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ) (hist : List (List (Fin R × AlgSpeakerStats ℝ))) :
    let u := updateSenderLevels cfg p s edges tgt hist
    LevelUpdate cfg p s edges tgt hist u.2.1 u.2.2 := by
  dsimp only [updateSenderLevels]
  split_ifs with hi hc
  · exact Or.inr ⟨rfl, Or.inl ⟨hi,rfl⟩⟩
  · exact Or.inr ⟨rfl, Or.inr hc⟩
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

private theorem sender_step (dep : Deployment H R) (la : ℕ+) (c : Weights) (kn : TightKnobs ℝ)
    (w : World H R) (n : ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let s := tightHostStateAt dep la c kn w la dep.sender n
    let t := tightHostStateAt dep la c kn w la dep.sender (n+1)
    SenderStep cfg p s t := by
  intro cfg p s t
  obtain ⟨h, obs, hv, _⟩ := states_succ_cases (unifiedTightSolution dep la c kn) w la n
  unfold t tightHostStateAt
  rw [hv]
  by_cases hh : dep.sender = h
  · subst h
    rw [Function.update_self, List.map_append, List.map_singleton, runTightHost_concat]
    exact sender_update cfg p s _
  · rw [Function.update_of_ne hh]
    exact Or.inl ⟨rfl, rfl⟩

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
  have hstep : SenderStep cfg p s t := sender_step dep la c kn w n
  rcases hstep with ⟨hl, hf⟩ | ⟨heq, _⟩
  · simp [committed, hl, hf] at hcommit
  funext r
  rw [heq]
  exact assocGet_computeLevelList _ _ _ _ _ _ _

omit [DecidableEq H] in
/-- Charge the greater of the carrying price and the price of
spreading the fill over a full speed-limited traversal of the delay
range. Never charge more than one round of filling. -/
theorem initialPrice_eq (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (lv : Fin R → ℝ) :
    initialPrice (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn) [] lv =
      min (c.missed * dep.rate / kn.ermRoundDur)
        (max ((c.latency + c.tracking * kn.maxLat) / 2)
          (c.missed * dep.rate * kn.speedBound / kn.maxLat)) * ∑ r, max 0 (lv r) := by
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
  change startupShare cfg p * max 0 (bufferCost cfg p [] lv) =
    min (m/d) (max (a/2) (m * kn.speedBound / kn.maxLat)) * _
  rw [hb, max_eq_right (mul_nonneg (div_nonneg hm hd.le)
    (Finset.sum_nonneg fun _ _ => le_max_left _ _)), ← mul_assoc]
  refine congrArg (· * ∑ r, max 0 (lv r)) ?_
  change max (initialShare cfg p) (min 1 (kn.speedBound * d / kn.maxLat)) * (m/d) = _
  have hspeed : kn.speedBound * d / kn.maxLat * (m/d) = m * kn.speedBound / kn.maxLat := by
    have hL := hk.maxLat_pos
    field_simp
  rw [max_mul_of_nonneg _ _ (div_nonneg hm hd.le), min_mul_of_nonneg _ _ (div_nonneg hm hd.le),
    one_mul, hspeed, min_max_distrib_left]
  refine congrArg (fun x => max x (min (m/d) (m * kn.speedBound / kn.maxLat))) ?_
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
      (max ((c.latency + c.tracking * kn.maxLat) / 2) (c.missed * dep.rate * kn.speedBound / kn.maxLat))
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
      else transitionPrice cfg p prev raw := by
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
    exact le_max_of_le_right (transitionPrice_nonneg cfg p prev best (div_nonneg
      (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le) hk.ermRoundDur_pos.le))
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
    · exact transitionPrice_nonneg cfg p prev base (div_nonneg
        (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le) hk.ermRoundDur_pos.le)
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
delay imposed on each speaker. Deduct the forecast misses avoided by retaining
that delay. No future deliveries enter this term. -/
def senderHysteresisCap (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (s t : AlgState H R ℝ) : ℝ :=
  let win := decisionStats p s t
  let raw := chooseLevelsHystRaw cfg p t.edges t.lastTarget win s.levels
  let forecast := fun r => speakerCombMissProb cfg p t.edges t.lastTarget r (win r)
  netHoldCharge cfg p t.edges t.lastTarget win s.levels +
    ∑ r, (floorPrice p t.lastTarget (raw r) (assocGet t.levels r 0) -
      retainedDelivery cfg p (forecast r) (raw r) (storedGrid p t r))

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
  rw [sub_add_eq_add_sub, h]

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

/-- This allowance applies even if the commitment is replaced before
it serves a single block and its delivery weight is zero. -/
theorem deliveryComparison_price_le (hk : TightKnobsValid kn) (lo hi N n : ℕ)
    (j : Fin R → ℕ) :
    let d := deliveryComparison dep la c kn w lo hi N n j
    d.buffer ≤ d.switchCap - d.hold := by
  dsimp only [deliveryComparison]
  split
  · exact le_sub_iff_add_le'.mpr (hold_add_largeStep_le dep la c hk _ _ _ _)
  · exact (sub_zero (0 : ℝ)).ge

theorem deliveryComparison_withBuffer_le (hk : TightKnobsValid kn) (lo hi N n : ℕ)
    (j : Fin R → ℕ) :
    let d := deliveryComparison dep la c kn w lo hi N n j
    d.withBuffer ≤ d.switchBound := by
  have h := (deliveryComparison_le dep la c kn w hk lo hi N n j).trans
    (deliveryComparison_bound_le_priced dep la c kn w hk lo hi N n j)
  refine add_le_add h (mul_le_mul_of_nonneg_left
    (deliveryComparison_price_le dep la c kn w hk lo hi N n j) ?_)
  dsimp only [deliveryComparison]
  split
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact le_rfl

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

section Buffer

omit [DecidableEq H] in
private theorem totalDelay_eq (lv : List (Fin R × ℝ)) :
    totalDelay lv = ∑ r : Fin R, assocGet lv r 0 :=
  foldl_sum_finRange (f := fun r => assocGet lv r 0)

omit [DecidableEq H] in
private theorem addedDelay_eq (a b : List (Fin R × ℝ)) :
    addedDelay a b = ∑ r : Fin R, max 0 (assocGet b r 0 - assocGet a r 0) :=
  foldl_sum_finRange (f := fun r => max 0 (assocGet b r 0 - assocGet a r 0))

omit [DecidableEq H] in
private theorem balance_eq (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (lv : List (Fin R × ℝ)) (sw : ℕ) :
    delayBalance cfg p lv sw =
      ∑ r : Fin R, (assocGet lv r 0 +
        descentBudget cfg p * ((sw / levelSwitchCooldown cfg p.knobs : ℕ) : ℝ)) := by
  change totalDelay lv + ((R : ℝ) * descentBudget cfg p) *
    ((sw / levelSwitchCooldown cfg p.knobs : ℕ) : ℝ) = _
  rw [totalDelay_eq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_assoc]

omit [DecidableEq H] in
private theorem old_le_drain (p : DerivedParams ℝ) (xs : List (Fin R × ℝ))
    (r : Fin R) (hle : assocGet xs r 0 ≤ p.knobs.maxLat) (hd : 0 ≤ drainStep p) :
    assocGet xs r 0 - drainStep p ≤ drainFloor p xs := by
  let value := fun q => min (assocGet xs q 0) p.knobs.maxLat
  let f := fun (x : ℝ) q => max x (value q)
  have hm (ls : List (Fin R)) (a : ℝ) :
      a ≤ ls.foldl f a ∧ (r ∈ ls → value r ≤ ls.foldl f a) := by
    induction ls generalizing a with
    | nil => exact ⟨le_rfl,fun h => (List.not_mem_nil h).elim⟩
    | cons q qs ih =>
      obtain ⟨h1,h2⟩ := ih (f a q)
      refine ⟨(le_max_left _ _).trans h1, fun hr => ?_⟩
      rcases List.mem_cons.mp hr with h | h
      · subst q; exact (le_max_right _ _).trans h1
      · exact h2 h
  have ho : assocGet xs r 0 ≤ (List.finRange R).foldl f 0 :=
    (le_min le_rfl hle).trans ((hm _ _).2 (List.mem_finRange r))
  exact le_max_of_le_right (le_min ((sub_le_self _ hd).trans hle) (sub_le_sub ho le_rfl))

/-- The same price as in the delivery comparison, once per actual
commitment even when no scored block uses the new levels. -/
def postedFill (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (s t : AlgState H R ℝ) : ℝ :=
  if committed s t then largeStepPrice cfg p s.levels
    (chooseLevelsHystRaw cfg p t.edges t.lastTarget (decisionStats p s t) s.levels)
  else 0

theorem deliveryComparison_buffer (dep : Deployment H R) (la : ℕ+) (c : Weights)
    (kn : TightKnobs ℝ) (w : World H R) (lo hi N n : ℕ) (j : Fin R → ℕ) :
    (deliveryComparison dep la c kn w lo hi N n j).buffer =
      postedFill (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn)
        (senderAt dep la c kn w n) (senderAt dep la c kn w (n+1)) := by
  dsimp only [deliveryComparison, postedFill]
  split <;> rfl

private theorem postedFill_nonneg (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (s t : AlgState H R ℝ) (hp : 0 ≤ p.weights.missed * cfg.rate / p.knobs.ermRoundDur) :
    0 ≤ postedFill cfg p s t := by
  unfold postedFill
  split
  · unfold largeStepPrice
    split
    · exact transitionPrice_nonneg _ _ _ _ hp
    unfold initialPrice
    split
    · exact mul_nonneg (startupShare_bounds cfg p).1 (le_max_left ..)
    exact le_rfl
  exact le_rfl

omit [DecidableEq H] in
private theorem full_or_smooth (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (prev : List (Fin R × ℝ)) (x : Fin R → ℝ)
    (ha : allowDownwardJump cfg p = true)
    (hp : 0 ≤ p.weights.missed * cfg.rate / p.knobs.ermRoundDur) :
    largeStepPrice cfg p prev x = bufferCost cfg p prev x ∨
      (prev.isEmpty ≠ true ∧ ∀ r, |x r - previousGrid p prev r| ≤ smoothRoom p) := by
  have hs : initialShare cfg p = 1 := by
    dsimp only [initialShare]
    split
    next h =>
      have hpos : 0 < replacePrice cfg p := of_decide_eq_true h
      have hle : replacePrice cfg p ≤ roundCarry p := of_decide_eq_true ha
      exact min_eq_left (le_max_of_le_right ((one_le_div hpos).mpr hle))
    rfl
  rw [largeStepPrice_eq]
  split
  next h =>
    by_cases he : prev.isEmpty = true
    · left
      have hb : 0 ≤ bufferCost cfg p prev x := by
        rw [bufferCost_eq]
        exact mul_nonneg hp (Finset.sum_nonneg fun _ _ => le_max_left ..)
      have hs' : startupShare cfg p = 1 := le_antisymm (startupShare_bounds cfg p).2
        (hs ▸ (show initialShare cfg p ≤ startupShare cfg p from le_max_left ..))
      change (if prev.isEmpty then startupShare cfg p * max 0 (bufferCost cfg p prev x)
        else 0) = _
      rw [ite_eq_left he, hs', one_mul, max_eq_right hb]
    exact Or.inr ⟨he,h.resolve_left he⟩
  left
  let beyond := bufferCost cfg p prev (fun r => x r - discountRoom p)
  change beyond + initialShare cfg p * (bufferCost cfg p prev x - beyond) = _
  rw [hs, one_mul, add_comm, sub_add_cancel]

omit [DecidableEq H] in
private theorem smooth_rise_le (p : DerivedParams ℝ) (prev next : List (Fin R × ℝ))
    (hm : 0 < p.knobs.maxLat) (hg : 0 ≤ smoothRoom p)
    (hold : ∀ r, 0 ≤ assocGet prev r 0 ∧ assocGet prev r 0 ≤ p.knobs.maxLat)
    (h : ∀ r, |assocGet next r 0 - previousGrid p prev r| ≤ smoothRoom p) :
    addedDelay prev next ≤ R * smoothRoom p := by
  rw [addedDelay_eq]
  refine (Finset.sum_le_sum (g := fun _ => smoothRoom p) fun r _ => ?_).trans_eq ?_
  · obtain ⟨h0,h1⟩ := hold r
    have hprev : previousGrid p prev r ≤ assocGet prev r 0 := by
      change gridSnap p (max 0 (min (assocGet prev r 0) p.knobs.maxLat)) ≤ _
      rw [min_eq_left h1, max_eq_right h0]
      exact (gridSnap_spec p hm h0 h1).1
    exact max_le hg ((sub_le_sub_left hprev _).trans ((le_abs_self _).trans (h r)))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem changed_committed (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (s t : AlgState H R ℝ) (hR : 0 < R) (hs : SenderStep cfg p s t)
    (hd : t.levels ≠ s.levels) :
    committed s t = true ∧
      (s.levels.isEmpty ≠ true → s.switchFrame + levelSwitchCooldown cfg p.knobs ≤ t.switchFrame) := by
  rcases hs with ⟨hl,_⟩ | ⟨hl,hc⟩
  · exact (hd hl).elim
  have he : t.levels.isEmpty ≠ true := by
    intro ht
    have hz := congrArg List.length (List.isEmpty_iff.mp ht)
    simp only [hl, computeLevelList, List.length_map, List.length_finRange, List.length_nil] at hz
    exact hR.ne' hz
  refine ⟨?_,fun h => hc.resolve_left (fun v => h v.1)⟩
  simp only [committed, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, bne_iff_ne]
  refine ⟨Bool.eq_false_iff.mpr he, ?_⟩
  rcases hc with ⟨h,_⟩ | h
  · exact Or.inl h
  exact Or.inr ((Nat.lt_add_of_pos_right (Nat.succ_pos _)).trans_le h).ne'

variable (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
  (hk : TightKnobsValid kn) (w : World H R)

include hk

omit [DecidableEq H] in
private theorem smoothRoom_nonneg :
    0 ≤ smoothRoom (tightParamsOfDeployment dep la c kn) := by
  have hhalf : (0 : ℝ) ≤ sQ 1 2 := by
    change (0 : ℝ) ≤ ((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ)
    norm_num
  exact mul_nonneg hhalf (mul_nonneg hk.lqrGateFrac_pos.le
    (tightParams_syncErrGate_nonneg dep la c hk))

omit [DecidableEq H] in
private theorem drain_nonneg :
    0 ≤ drainStep (tightParamsOfDeployment dep la c kn) := by
  have hhalf : (0 : ℝ) ≤ sQ 1 2 := by
    change (0 : ℝ) ≤ ((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ)
    norm_num
  exact le_min (smoothRoom_nonneg dep la c hk)
    (mul_nonneg (mul_nonneg hhalf hk.speedBound_nonneg) hk.ermRoundDur_pos.le)

omit [DecidableEq H] in
private theorem descent_nonneg :
    0 ≤ descentBudget (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn) := by
  unfold descentBudget
  split
  · exact hk.maxLat_pos.le
  · exact drain_nonneg dep la c hk

private theorem stored_levels (hR : 0 < R) (n : ℕ) :
    let s := senderAt dep la c kn w n
    (s.levels.isEmpty = true → s.switchFrame = 0) ∧
      ∀ r, 0 ≤ assocGet s.levels r 0 ∧ assocGet s.levels r 0 ≤ kn.maxLat := by
  induction n with
  | zero =>
    have h0 : senderAt dep la c kn w 0 = AlgState.init kn.latGrid := by
      simp [senderAt, tightHostStateAt, CodedSolution.states, CodedState.start, State.start,
        runTightHost]; rfl
    rw [h0]
    exact ⟨fun _ => rfl,fun _ => ⟨le_rfl,hk.maxLat_pos.le⟩⟩
  | succ n ih =>
    let s := senderAt dep la c kn w n
    let t := senderAt dep la c kn w (n+1)
    have hs : SenderStep (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn)
        s t := sender_step dep la c kn w n
    change (t.levels.isEmpty = true → t.switchFrame = 0) ∧
      ∀ r, 0 ≤ assocGet t.levels r 0 ∧ assocGet t.levels r 0 ≤ kn.maxLat
    rcases hs with ⟨hl,hf⟩ | ⟨hl,_⟩
    · rw [hl,hf]; exact ih
    rw [hl]
    constructor
    · intro he
      have hz := congrArg List.length (List.isEmpty_iff.mp he)
      simp only [computeLevelList, List.length_map, List.length_finRange, List.length_nil] at hz
      exact (hR.ne' hz).elim
    · intro r
      rw [assocGet_computeLevelList]
      exact chooseLevelsHyst_bounds _ _ _ _ _ _ hk.maxLat_pos.le c.sync.coe_nonneg r

omit [DecidableEq H] in
private theorem retained_delay (prev : List (Fin R × ℝ)) (r : Fin R)
    (ho : assocGet prev r 0 ≤ kn.maxLat) (x : ℝ) (hx : 0 ≤ x)
    (hsmooth : allowDownwardJump (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn)
      = false → drainFloor (tightParamsOfDeployment dep la c kn) prev ≤ x) :
    assocGet prev r 0 ≤ x + descentBudget (AlgConfig.ofDeployment dep)
      (tightParamsOfDeployment dep la c kn) := by
  unfold descentBudget
  split
  · exact ho.trans (le_add_of_nonneg_left hx)
  next h =>
    exact sub_le_iff_le_add.mp
      ((old_le_drain _ _ _ ho (drain_nonneg dep la c hk)).trans
        (hsmooth (Bool.eq_false_iff.mpr h)))

/-- An actual level increase either remains stored or replaces delay
released by a previous switch. Charge each possible release once. -/
theorem sender_addedDelay_le (hR : 0 < R) (n : ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let s := senderAt dep la c kn w n
    let t := senderAt dep la c kn w (n+1)
    s.switchFrame ≤ t.switchFrame ∧
    addedDelay s.levels t.levels + delayBalance cfg p s.levels s.switchFrame ≤
      delayBalance cfg p t.levels t.switchFrame := by
  intro cfg p s t
  let k := levelSwitchCooldown cfg p.knobs
  have hk0 : 0 < k := Nat.succ_pos _
  have hs := stored_levels dep la c hk w hR n
  have ht := stored_levels dep la c hk w hR (n+1)
  have he : SenderStep cfg p s t := sender_step dep la c kn w n
  rcases he with ⟨hl,hf⟩ | ⟨hl,hc⟩
  · rw [hl,hf,addedDelay_eq]
    simp only [sub_self, max_self, Finset.sum_const_zero, zero_add, le_refl, and_self]
  have hsw : s.switchFrame ≤ t.switchFrame := by
    rcases hc with ⟨h0,he⟩ | he
    · rw [he, show s.switchFrame = 0 from hs.1 h0]
    · exact (Nat.le_add_right ..).trans he
  refine ⟨hsw, ?_⟩
  rw [balance_eq, balance_eq, addedDelay_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ => ?_
  let a := assocGet s.levels r 0
  let b := assocGet t.levels r 0
  let d := descentBudget cfg p
  have hd : 0 ≤ d := descent_nonneg dep la c hk
  have hmono := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr
    (Nat.div_le_div_right hsw : s.switchFrame / k ≤ t.switchFrame / k)) hd
  have hb : 0 ≤ b := (ht.2 r).1
  change max 0 (b-a) + (a + d * ((s.switchFrame / k : ℕ) : ℝ)) ≤
    b + d * ((t.switchFrame / k : ℕ) : ℝ)
  rw [← le_sub_iff_add_le]
  refine max_le ?_ (by linarith only [hmono])
  by_cases hi : s.levels.isEmpty = true
  · have haz : a = 0 := by unfold a; rw [List.isEmpty_iff.mp hi]; rfl
    linarith only [haz,hmono,hb]
  have hc' : s.switchFrame + k ≤ t.switchFrame := hc.resolve_left fun h => hi h.1
  have one : s.switchFrame / k + 1 ≤ t.switchFrame / k := by
    rw [← Nat.add_div_right _ hk0]
    exact Nat.div_le_div_right hc'
  have hpay := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr one) hd
  rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one] at hpay
  have hdrop : a ≤ b + d := by
    refine retained_delay dep la c hk s.levels r (hs.2 r).2 b hb fun hoff => ?_
    unfold b
    rw [hl,assocGet_computeLevelList]
    unfold chooseLevelsHyst
    change allowDownwardJump cfg p = false at hoff
    rw [Bool.eq_false_iff.mpr hi, hoff]
    exact le_max_right _ _
  linarith only [hpay,hdrop]

/-- Total commanded increases through a given switch frame. The
event horizon can depend on the trajectory. -/
def cumulativeFill (kn : TightKnobs ℝ) (N lastFrame : ℕ) : ℝ :=
  let s := senderAt dep la c kn w
  ∑ n ∈ Finset.range N, if (s (n+1)).switchFrame ≤ lastFrame then
    addedDelay (s n).levels (s (n+1)).levels else 0

omit [DecidableEq H] in
private theorem balance_cap (levels : List (Fin R × ℝ)) (sw F : ℕ) (hs : sw ≤ F)
    (hle : ∀ r, assocGet levels r 0 ≤ kn.maxLat) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    delayBalance cfg p levels sw ≤ (R : ℝ) * (kn.maxLat +
      descentBudget cfg p * ((F / levelSwitchCooldown cfg kn : ℕ) : ℝ)) := by
  intro cfg p
  rw [balance_eq]
  have hcast := Nat.cast_le (α := ℝ) |>.mpr
    (Nat.div_le_div_right hs :
      sw / levelSwitchCooldown cfg kn ≤ F / levelSwitchCooldown cfg kn)
  refine (Finset.sum_le_sum (s := Finset.univ) fun r _ => add_le_add (hle r)
    (mul_le_mul_of_nonneg_left hcast (descent_nonneg dep la c hk))).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

omit hk [DecidableEq H] in
private theorem sum_through_frame (sw : ℕ → ℕ) (cost balance : ℕ → ℝ) (bound : ℝ)
    (N F : ℕ) (h0 : sw 0 = 0 ∧ 0 ≤ balance 0)
    (hub : ∀ n, sw n ≤ F → balance n ≤ bound)
    (hstep : ∀ n, sw n ≤ sw (n+1) ∧ cost n ≤ balance (n+1) - balance n) :
    (∑ n ∈ Finset.range N, if sw (n+1) ≤ F then cost n else 0) ≤ bound := by
  let pot (n : ℕ) := if sw n ≤ F then balance n else bound
  have hu (n : ℕ) : pot n ≤ bound := by
    unfold pot
    split
    · exact hub n ‹_›
    exact le_rfl
  have hz : 0 ≤ pot 0 := by
    unfold pot
    rw [ite_eq_left (h0.1.trans_le (Nat.zero_le F))]
    exact h0.2
  refine (Finset.sum_le_sum (g := fun n => pot (n+1) - pot n) fun n _ => ?_).trans ?_
  · obtain ⟨hmono,hadd⟩ := hstep n
    by_cases ht : sw (n+1) ≤ F
    · dsimp only [pot]
      rw [ite_eq_left ht, ite_eq_left ht, ite_eq_left (hmono.trans ht)]
      exact hadd
    rw [ite_eq_right ht]
    refine sub_nonneg.mpr ?_
    exact (hu n).trans_eq (show bound = pot (n+1) from (ite_eq_right ht).symm)
  · rw [Finset.sum_range_sub]
    exact (sub_le_self _ hz).trans (hu N)

omit hk in
private theorem sender_initial (kn : TightKnobs ℝ) :
    senderAt dep la c kn w 0 = AlgState.init kn.latGrid := by
  simp [senderAt, tightHostStateAt, CodedSolution.states, CodedState.start, State.start,
    runTightHost]; rfl

omit hk [DecidableEq H] in
private theorem balance_empty (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) :
    delayBalance cfg p [] 0 = 0 := by
  rw [balance_eq]
  simp [assocGet]

/-- Bound the total delay added by the sender, even if updates in the
same timeline repeatedly request a full buffer. Only the first fill
can spend the horizon without a prior descent. -/
theorem cumulativeFill_le (hR : 0 < R) (N F : ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    cumulativeFill dep la c w kn N F ≤ (R : ℝ) * fillCap cfg p F := by
  intro cfg p
  let s := senderAt dep la c kn w
  refine sum_through_frame (fun n => (s n).switchFrame)
    (fun n => addedDelay (s n).levels (s (n+1)).levels)
    (fun n => delayBalance cfg p (s n).levels (s n).switchFrame) _ N F ?_ ?_ ?_
  · have he : s 0 = AlgState.init kn.latGrid := sender_initial dep la c w kn
    rw [he]
    exact ⟨rfl, (balance_empty cfg p).ge⟩
  · exact fun n hn => balance_cap dep la c hk _ _ F hn
      (fun r => ((stored_levels dep la c hk w hR n).2 r).2)
  · intro n
    obtain ⟨hmono,hadd⟩ := sender_addedDelay_le dep la c hk w hR n
    exact ⟨hmono, le_sub_iff_add_le.mpr hadd⟩

/-- Each commitment pays the exact nominal increase, less an amount
covered by the change in the residual balance. This is a bound on
commanded frames, independent of whether those frames reach a speaker. -/
theorem sender_unpriced_le (hR : 0 < R) (n : ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let s := senderAt dep la c kn w n
    let t := senderAt dep la c kn w (n+1)
    unpricedFill cfg p s.levels t.levels (postedFill cfg p s t) ≤
      (c.missed : ℝ) * dep.rate * (residualBalance cfg p t.levels t.switchFrame -
        residualBalance cfg p s.levels s.switchFrame) := by
  intro cfg p s t
  let m := (c.missed : ℝ) * dep.rate
  have hm : 0 ≤ m := mul_nonneg c.missed.coe_nonneg dep.rate_pos.le
  have hp : 0 ≤ p.weights.missed * cfg.rate / p.knobs.ermRoundDur :=
    div_nonneg hm hk.ermRoundDur_pos.le
  have hsub := sub_le_self (m * addedDelay s.levels t.levels)
    (mul_nonneg hk.ermRoundDur_pos.le (postedFill_nonneg cfg p s t hp))
  obtain ⟨hsw,hgross⟩ := sender_addedDelay_le dep la c hk w hR n
  change m * addedDelay s.levels t.levels - kn.ermRoundDur * postedFill cfg p s t ≤ _
  unfold residualBalance
  by_cases ha : allowDownwardJump cfg p = true
  · rw [ite_eq_left ha, ite_eq_left ha]
    let k := levelSwitchCooldown cfg p.knobs
    have hk0 : 0 < k := Nat.succ_pos _
    have hg : 0 ≤ smoothRoom p := smoothRoom_nonneg dep la c hk
    let r := (R : ℝ) * smoothRoom p
    have hr : 0 ≤ r := mul_nonneg (Nat.cast_nonneg _) hg
    let pay (i : ℕ) := r * ((i / k : ℕ) : ℝ)
    have hpos : 0 ≤ pay t.switchFrame - pay s.switchFrame :=
      sub_nonneg.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.div_le_div_right hsw)) hr)
    by_cases he : t.levels = s.levels
    · refine hsub.trans (mul_le_mul_of_nonneg_left ?_ hm)
      rw [he, addedDelay_eq]
      simp only [sub_self, max_self, Finset.sum_const_zero]
      exact hpos
    obtain ⟨hc, hnext⟩ := changed_committed cfg p s t hR (sender_step dep la c kn w n) he
    let x := fun i => assocGet t.levels i 0
    have hx : x = chooseLevelsHystRaw cfg p t.edges t.lastTarget (decisionStats p s t) s.levels := by
      have h : x = chooseLevelsHyst cfg p t.edges t.lastTarget (decisionStats p s t) s.levels :=
        sender_commit_eq dep la c kn w n hc
      simpa only [chooseLevelsHyst, ha, Bool.or_true, ite_true] using h
    rcases full_or_smooth cfg p s.levels x ha hp with hf | ⟨hold,hsmall⟩
    · rw [postedFill, ite_eq_left hc, ← hx, hf, bufferCost_eq, addedDelay_eq]
      change m * (∑ i, max 0 (x i - assocGet s.levels i 0)) -
        kn.ermRoundDur * (m / kn.ermRoundDur * _) ≤ _
      rw [← mul_assoc, mul_div_cancel₀ _ hk.ermRoundDur_pos.ne', sub_self]
      exact mul_nonneg hm hpos
    have hone : s.switchFrame / k + 1 ≤ t.switchFrame / k := by
      rw [← Nat.add_div_right _ hk0]
      exact Nat.div_le_div_right (hnext hold)
    have hpay := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hone) hr
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_comm] at hpay
    have hadd : addedDelay s.levels t.levels ≤ r := smooth_rise_le p _ _ hk.maxLat_pos hg
      (stored_levels dep la c hk w hR n).2 hsmall
    exact hsub.trans (mul_le_mul_of_nonneg_left (hadd.trans (le_sub_iff_add_le.mpr hpay)) hm)
  rw [ite_eq_right ha, ite_eq_right ha]
  exact hsub.trans (mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr hgross) hm)

/-- Nominal weighted frames still owed after paying each price once. -/
def cumulativeUnpriced (kn : TightKnobs ℝ) (N lastFrame : ℕ) : ℝ :=
  let cfg := AlgConfig.ofDeployment dep
  let p := tightParamsOfDeployment dep la c kn
  let s := senderAt dep la c kn w
  ∑ n ∈ Finset.range N, if (s (n+1)).switchFrame ≤ lastFrame then
    unpricedFill cfg p (s n).levels (s (n+1)).levels (postedFill cfg p (s n) (s (n+1))) else 0

omit [DecidableEq H] in
private theorem residual_cap (levels : List (Fin R × ℝ)) (sw F : ℕ) (hs : sw ≤ F)
    (hle : ∀ r, assocGet levels r 0 ≤ kn.maxLat) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    residualBalance cfg p levels sw ≤ (R : ℝ) * residualCap cfg p F := by
  intro cfg p
  unfold residualBalance residualCap
  split
  · have hcast := Nat.cast_le (α := ℝ) |>.mpr
      (Nat.div_le_div_right hs :
        sw / levelSwitchCooldown cfg kn ≤ F / levelSwitchCooldown cfg kn)
    change (R : ℝ) * smoothRoom p * ((sw / levelSwitchCooldown cfg kn : ℕ) : ℝ) ≤
      (R : ℝ) * (smoothRoom p * ((F / levelSwitchCooldown cfg kn : ℕ) : ℝ))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcast
      (smoothRoom_nonneg dep la c hk)) (Nat.cast_nonneg _)
  exact balance_cap dep la c hk levels sw F hs hle

theorem cumulativeUnpriced_le (hR : 0 < R) (N F : ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    cumulativeUnpriced dep la c w kn N F ≤
      (c.missed : ℝ) * dep.rate * (R * residualCap cfg p F) := by
  intro cfg p
  let s := senderAt dep la c kn w
  let m := (c.missed : ℝ) * dep.rate
  have hm : 0 ≤ m := mul_nonneg c.missed.coe_nonneg dep.rate_pos.le
  refine sum_through_frame (fun n => (s n).switchFrame)
    (fun n => unpricedFill cfg p (s n).levels (s (n+1)).levels (postedFill cfg p (s n) (s (n+1))))
    (fun n => m * residualBalance cfg p (s n).levels (s n).switchFrame) _ N F ?_ ?_ ?_
  · have he : s 0 = AlgState.init kn.latGrid := sender_initial dep la c w kn
    rw [he]
    refine ⟨rfl, mul_nonneg hm ?_⟩
    change 0 ≤ residualBalance cfg p [] 0
    unfold residualBalance
    split
    · change 0 ≤ (R : ℝ) * smoothRoom p * ((0 / levelSwitchCooldown cfg kn : ℕ) : ℝ)
      simp only [Nat.zero_div, Nat.cast_zero, mul_zero, le_refl]
    exact (balance_empty cfg p).ge
  · exact fun n hn => mul_le_mul_of_nonneg_left (residual_cap dep la c hk _ _ F hn
      (fun r => ((stored_levels dep la c hk w hR n).2 r).2)) hm
  · intro n
    refine ⟨(sender_addedDelay_le dep la c hk w hR n).1, ?_⟩
    rw [← mul_sub]
    exact sender_unpriced_le dep la c hk w hR n

/-- Source-block membership, independently of the tenure used by
`DeliveryComparison.gap`. An earlier commitment can serve part of this
window without causing the same buffer rise a second time. -/
def committedFill (kn : TightKnobs ℝ) (lo hi N n : ℕ) (j : Fin R → ℕ) : ℝ × ℝ :=
  let s := senderAt dep la c kn w n
  let t := senderAt dep la c kn w (n+1)
  if committed s t ∧ lo ≤ s.capCount ∧ s.capCount < hi then
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let d := deliveryComparison dep la c kn w lo hi N n j
    let increase := delayBalance cfg p t.levels t.switchFrame - delayBalance cfg p s.levels s.switchFrame
    let residual := residualBalance cfg p t.levels t.switchFrame -
      residualBalance cfg p s.levels s.switchFrame
    (c.missed * dep.rate * addedDelay s.levels t.levels,
      fillAllowance cfg p increase residual d.switchCap d.hold)
  else (0,0)

/-- Bound gross commanded fill once per commitment, using the smaller
of the total delay balance and the budget after paying for holding. -/
theorem committedFill_le (hR : 0 < R) (lo hi N n : ℕ) (j : Fin R → ℕ) :
    let a := committedFill dep la c w kn lo hi N n j
    a.1 ≤ a.2 := by
  let cfg := AlgConfig.ofDeployment dep
  let p := tightParamsOfDeployment dep la c kn
  let s := senderAt dep la c kn w n
  let t := senderAt dep la c kn w (n+1)
  let d := deliveryComparison dep la c kn w lo hi N n j
  let m := (c.missed : ℝ) * dep.rate
  have hm : 0 ≤ m := mul_nonneg c.missed.coe_nonneg dep.rate_pos.le
  dsimp only [committedFill]
  split
  · have hp : postedFill cfg p s t ≤ d.switchCap - d.hold :=
      (deliveryComparison_buffer dep la c kn w lo hi N n j).symm.trans_le
        (deliveryComparison_price_le dep la c kn w hk lo hi N n j)
    refine le_min (mul_le_mul_of_nonneg_left
      (le_sub_iff_add_le.mpr (sender_addedDelay_le dep la c hk w hR n).2) hm) ?_
    have hu : m * addedDelay s.levels t.levels - kn.ermRoundDur * postedFill cfg p s t ≤
        m * (residualBalance cfg p t.levels t.switchFrame - residualBalance cfg p s.levels s.switchFrame) :=
      sender_unpriced_le dep la c hk w hR n
    exact (sub_le_iff_le_add'.mp hu).trans
      (add_le_add (mul_le_mul_of_nonneg_left hp hk.ermRoundDur_pos.le) le_rfl)
  exact le_rfl

end Buffer

/-- Full-prior delivery comparison with actual nominal increases of
the stored commands. The grid gap is averaged over the served block
range. Gross fill is in weighted frames, divided by elapsed seconds
and speaker count. This is a sender comparison, with no claim that
nominal frames bound playback losses. -/
theorem unified_deliveryComparison_withFill_le (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (hR : 0 < R) {seconds : ℝ} (ht : 0 < seconds)
    (lo hi N : UnifiedSpace H R → ℕ) (j : UnifiedSpace H R → ℕ → Fin R → ℕ) :
    let d := fun ω n =>
      deliveryComparison dep la c kn (unifiedWorld dep ω) (lo ω) (hi ω) (N ω) n (j ω n)
    let a := fun ω n =>
      committedFill dep la c (unifiedWorld dep ω) kn (lo ω) (hi ω) (N ω) n (j ω n)
    (∫⁻ ω, ENNReal.ofReal (∑ n ∈ Finset.range (N ω),
      ((d ω n).gap + (a ω n).1 / (seconds * R))) ∂unifiedMeasure) ≤
        ∫⁻ ω, ENNReal.ofReal (∑ n ∈ Finset.range (N ω),
          ((d ω n).pricedBound + (a ω n).2 / (seconds * R))) ∂unifiedMeasure := by
  intro d a
  have hd := mul_nonneg ht.le (Nat.cast_nonneg (α := ℝ) R)
  refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun n _ => ?_)
  let w := unifiedWorld dep ω
  have hg := (deliveryComparison_le dep la c kn w hk (lo ω) (hi ω) (N ω) n (j ω n)).trans
    (deliveryComparison_bound_le_priced dep la c kn w hk (lo ω) (hi ω) (N ω) n (j ω n))
  exact add_le_add hg (div_le_div_of_nonneg_right
    (committedFill_le dep la c hk w hR (lo ω) (hi ω) (N ω) n (j ω n)) hd)


/-- Full-prior bound on nominal fill left after counting each posted
price exactly once. Any interval of sender events can be scored, including
a warm run where the initial balance is already positive. -/
theorem unified_unpricedFill_le (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (hR : 0 < R)
    (start count : UnifiedSpace H R → ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let s := fun (ω : UnifiedSpace H R) (n : ℕ) =>
      senderAt dep la c kn (unifiedWorld dep ω) (start ω + n)
    let balance := fun ω n => (c.missed : ℝ) * dep.rate *
      residualBalance cfg p (s ω n).levels (s ω n).switchFrame
    (∫⁻ ω, ENNReal.ofReal (∑ n ∈ Finset.range (count ω), unpricedFill cfg p
      (s ω n).levels (s ω (n+1)).levels (postedFill cfg p (s ω n) (s ω (n+1)))) ∂unifiedMeasure) ≤
        ∫⁻ ω, ENNReal.ofReal (balance ω (count ω) - balance ω 0) ∂unifiedMeasure := by
  intro cfg p s balance
  refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
  refine (Finset.sum_le_sum (g := fun n => balance ω (n+1) - balance ω n) fun n _ => ?_).trans_eq
    (Finset.sum_range_sub _ _)
  have h := sender_unpriced_le dep la c hk (unifiedWorld dep ω) hR (start ω + n)
  dsimp only at h
  rw [mul_sub] at h
  exact h


/-- Full-prior nominal fill allowance in weighted frames per speaker,
including all floor-induced increases and arbitrarily many events.
Receiver mutes and skips are accounted for separately. -/
theorem unified_cumulativeFill_le (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (hR : 0 < R)
    (N : UnifiedSpace H R → ℕ) (F : ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let price := (c.missed : ℝ) * dep.rate
    (∫⁻ ω, ENNReal.ofReal (price *
      cumulativeFill dep la c (unifiedWorld dep ω) kn (N ω) F / R) ∂unifiedMeasure) ≤
        ENNReal.ofReal (price * fillCap cfg p F) := by
  intro cfg p price
  have hr : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hp : 0 ≤ price := mul_nonneg c.missed.coe_nonneg dep.rate_pos.le
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal (price * fillCap cfg p F)) fun ω =>
      ENNReal.ofReal_le_ofReal ?_).trans_eq ?_
  · rw [div_le_iff₀ hr]
    refine (mul_le_mul_of_nonneg_left
      (cumulativeFill_le dep la c hk (unifiedWorld dep ω) hR (N ω) F) hp).trans_eq ?_
    ring
  · rw [lintegral_const, measure_univ, mul_one]

/-- A deployment-only upper bound for the unpaid part of commanded
buffer increases through source frame F. Abrupt switches leave at most
the smooth range per cooldown, with no initial debit. -/
theorem unified_cumulativeUnpriced_le (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (hR : 0 < R)
    (N : UnifiedSpace H R → ℕ) (F : ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let price := (c.missed : ℝ) * dep.rate
    (∫⁻ ω, ENNReal.ofReal (cumulativeUnpriced dep la c (unifiedWorld dep ω) kn (N ω) F / R)
      ∂unifiedMeasure) ≤ ENNReal.ofReal (price * residualCap cfg p F) := by
  intro cfg p price
  have hr : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal (price * residualCap cfg p F))
    fun ω => ENNReal.ofReal_le_ofReal ?_).trans_eq ?_
  · rw [div_le_iff₀ hr]
    refine (cumulativeUnpriced_le dep la c hk (unifiedWorld dep ω) hR (N ω) F).trans_eq ?_
    change price * (R * residualCap cfg p F) = _
    rw [mul_comm (R : ℝ), mul_assoc price]
  · rw [lintegral_const, measure_univ, mul_one]

end Unisono.Solutions.Tight
