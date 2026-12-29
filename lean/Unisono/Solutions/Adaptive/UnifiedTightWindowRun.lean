-- SPDX-License-Identifier: AGPL-3.0-only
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

set_option linter.concreteInstances false

namespace Unisono.Solutions.Tight
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel
open Unisono.Solutions.Adaptive (states_succ_cases)
open MeasureTheory

variable {H : Type} {R : ℕ} [DecidableEq H]

private def LevelUpdate [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (s : AlgState H R ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ) (hist : List (List (Fin R × AlgSpeakerStats ℝ)))
    (lv : List (Fin R × ℝ)) (sw : ℕ) : Prop :=
  (lv = s.levels ∧ sw = s.switchFrame) ∨
    (lv = computeLevelList cfg p edges tgt hist s.levels ∧
      ((s.levels.isEmpty = true ∧ sw = 0) ∨ s.switchFrame + levelSwitchCooldown cfg p.knobs ≤ sw))

private theorem update_levels [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (s : AlgState H R ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ) (hist : List (List (Fin R × AlgSpeakerStats ℝ))) :
    let u := updateSenderLevels cfg p s edges tgt hist
    LevelUpdate cfg p s edges tgt hist u.2.1 u.2.2 := by
  dsimp only [updateSenderLevels]
  split_ifs with hi hc
  · exact Or.inr ⟨rfl, Or.inl ⟨hi,rfl⟩⟩
  · exact Or.inr ⟨rfl, Or.inr hc⟩
  · exact Or.inl ⟨rfl, rfl⟩

private def SenderStep [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (s t : AlgState H R ℝ) : Prop :=
  LevelUpdate cfg p s t.edges t.lastTarget (decisionHistory s t) t.levels t.switchFrame

private theorem sender_update [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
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

private theorem sender_step [WorldPrior ℝ] (dep : Deployment H R) (la : ℕ+) (c : Weights) (kn : TightKnobs ℝ)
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

/-- Any change in the stored levels comes from the sender's own decision. -/
theorem sender_level_step [WorldPrior ℝ] (dep : Deployment H R) (la : ℕ+) (c : Weights) (kn : TightKnobs ℝ)
    (w : World H R) (n : ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let s := tightHostStateAt dep la c kn w la dep.sender n
    let t := tightHostStateAt dep la c kn w la dep.sender (n+1)
    (t.levels = s.levels ∧ t.switchFrame = s.switchFrame) ∨
      (fun r => assocGet t.levels r 0) =
        chooseLevelsHyst cfg p t.edges t.lastTarget (decisionStats p s t) s.levels := by
  intro cfg p s t
  have hstep : SenderStep cfg p s t := sender_step dep la c kn w n
  rcases hstep with h | ⟨heq, _⟩
  · exact .inl h
  right
  funext r
  rw [heq]
  exact assocGet_computeLevelList _ _ _ _ _ _ _

/-- Recover the actual reported window without choosing arbitrary observations
that would happen to reproduce the same delay. -/
theorem sender_commit_eq [WorldPrior ℝ] (dep : Deployment H R) (la : ℕ+) (c : Weights) (kn : TightKnobs ℝ)
    (w : World H R) (n : ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let s := tightHostStateAt dep la c kn w la dep.sender n
    let t := tightHostStateAt dep la c kn w la dep.sender (n+1)
    committed s t = true →
      (fun r => assocGet t.levels r 0) =
        chooseLevelsHyst cfg p t.edges t.lastTarget (decisionStats p s t) s.levels := by
  intro cfg p s t hcommit
  rcases sender_level_step dep la c kn w n with ⟨hl, hf⟩ | he
  · simp [committed, show t.levels = s.levels from hl,
      show t.switchFrame = s.switchFrame from hf] at hcommit
  exact he

omit [DecidableEq H] in
/-- The empty buffer pays the greatest of the carrying, traversal
and forecast renewal prices, capped at one round of filling.
The renewal share may depend on the sender’s measured round trips. -/
theorem initialPrice_eq [WorldPrior ℝ] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (renewal : ℝ) (lv : Fin R → ℝ) :
    initialPrice (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn) renewal [] lv =
      min (c.missed * dep.rate / kn.ermRoundDur)
        (max ((c.latency + c.tracking * carryReference kn.maxLat) / 2)
          (max (c.missed * dep.rate * kn.speedBound / kn.maxLat)
            (renewal * (c.missed * dep.rate / kn.ermRoundDur)))) * ∑ r, max 0 (lv r) := by
  let cfg := AlgConfig.ofDeployment dep
  let p := tightParamsOfDeployment dep la c kn
  let m := c.missed * dep.rate
  let a := c.latency + c.tracking * carryReference kn.maxLat
  let d := kn.ermRoundDur
  have hm : 0 ≤ m := mul_nonneg c.missed.coe_nonneg dep.rate_pos.le
  have ha : 0 ≤ a := add_nonneg c.latency.coe_nonneg
    (mul_nonneg c.tracking.coe_nonneg (le_min hk.maxLat_pos.le (Real.exp_pos _).le))
  have hd : 0 < d := hk.ermRoundDur_pos
  have hb : bufferCost cfg p [] lv = m / d * ∑ r, max 0 (lv r) := by
    rw [bufferCost_eq]
    change m / d * (∑ r, max 0 (lv r - 0)) = _
    simp only [sub_zero]
  let charge := max (m * kn.speedBound / kn.maxLat) (renewal * (m/d))
  change openingShare cfg p renewal * max 0 (bufferCost cfg p [] lv) =
    min (m/d) (max (a/2) charge) * _
  rw [hb, max_eq_right (mul_nonneg (div_nonneg hm hd.le)
    (Finset.sum_nonneg fun _ _ => le_max_left _ _)), ← mul_assoc]
  refine congrArg (· * ∑ r, max 0 (lv r)) ?_
  change max (max (initialShare cfg p) (min 1 (kn.speedBound * d / kn.maxLat)))
    (min 1 renewal) * (m/d) = _
  rw [max_assoc, ← min_max_distrib_left]
  have hspeed : kn.speedBound * d / kn.maxLat * (m/d) = m * kn.speedBound / kn.maxLat := by
    have hL := hk.maxLat_pos
    field_simp
  have hmd := div_nonneg hm hd.le
  rw [max_mul_of_nonneg _ _ hmd, min_mul_of_nonneg _ _ hmd, max_mul_of_nonneg _ _ hmd,
    one_mul, hspeed, min_max_distrib_left (m/d) (a/2) charge]
  refine congrArg (fun x => max x (min (m/d) charge)) ?_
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
theorem sender_first_cap_le [WorldPrior ℝ] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn)
    (w : World H R) (n : ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let s := tightHostStateAt dep la c kn w la dep.sender n
    let t := tightHostStateAt dep la c kn w la dep.sender (n+1)
    let win := decisionStats p s t
    let best := chooseBayesErm cfg p t.edges t.lastTarget win
    let score := evalBayesErmScore cfg p
      (fun r => speakerMissFactor cfg p t.edges t.lastTarget r (win r)) t.lastTarget
    let price := min (c.missed * dep.rate / kn.ermRoundDur)
      (max ((c.latency + c.tracking * carryReference kn.maxLat) / 2)
        (max (c.missed * dep.rate * kn.speedBound / kn.maxLat)
          (probeRenewal cfg p t.edges * (c.missed * dep.rate / kn.ermRoundDur))))
    let cost := fun lv => score lv + price * ∑ r, max 0 (lv r)
    s.levels = [] → committed s t = true →
      ∀ j ≤ max 1 p.knobs.latGrid,
        cost (fun r => assocGet t.levels r 0) ≤ cost (cappedLevels p [] best j) := by
  intro cfg p s t win best score price cost hfirst hc j hj
  have hs : (fun r => assocGet t.levels r 0) =
      chooseLevelsHyst cfg p t.edges t.lastTarget win s.levels := sender_commit_eq dep la c kn w n hc
  rw [hs, hfirst]
  have h := (first_cap_le cfg p (probeRenewal cfg p t.edges) best score).2 j hj
  dsimp only [cfg, p] at h
  rw [initialPrice_eq dep la c hk, initialPrice_eq dep la c hk] at h
  exact h

open scoped ENNReal

/-- The forecast used for the first command, reconstructed from the two
endpoint states. No physical delivery information is used. -/
def senderOpeningLimit [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (s t : AlgState H R ℝ) : ℝ :=
  openingLimit cfg p (probeRenewal cfg p t.edges) t.lastTarget
    (fun r => speakerMissFactor cfg p t.edges t.lastTarget r (decisionStats p s t r))

/-- Total initial delay chosen by the running sender. This bounds the nominal
fill even if no receiver successfully plays a sample. -/
theorem sender_opening_le [population : WorldPrior ℝ] [TimingSupport population] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (w : World H R) (n : ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let s := tightHostStateAt dep la c kn w la dep.sender n
    let t := tightHostStateAt dep la c kn w la dep.sender (n+1)
    s.levels.isEmpty = true → t.levels.isEmpty ≠ true →
      totalDelay t.levels ≤ senderOpeningLimit cfg p s t := by
  intro cfg p s t hi ht
  have hcommit : committed s t = true := by
    simp [committed, hi, Bool.eq_false_iff.mpr ht]
  have h := sender_commit_eq dep la c kn w n hcommit
  change (fun r => assocGet t.levels r 0) =
    chooseLevelsHyst cfg p t.edges t.lastTarget (decisionStats p s t) s.levels at h
  rw [List.isEmpty_iff.mp hi] at h
  have hm : 0 ≤ p.weights.missed * cfg.rate := mul_nonneg c.missed.coe_nonneg dep.rate_pos.le
  have hp : 0 ≤ gridPenalty cfg p := add_nonneg hm
    (mul_nonneg c.discontinuities.coe_nonneg (div_nonneg dep.rate_pos.le (Nat.cast_nonneg _)))
  rw [show totalDelay t.levels = ∑ r, assocGet t.levels r 0 from
    foldl_sum_finRange (f := fun r => assocGet t.levels r 0)]
  rw [Finset.sum_congr rfl (fun r _ => congrFun h r)]
  exact FirstFill.chosen_le cfg p t.edges t.lastTarget (decisionStats p s t)
    hk.maxLat_pos c.sync.coe_nonneg c.tracking.coe_nonneg (div_nonneg hm hk.ermRoundDur_pos.le) hp

/-- Exact signed decrease at a sender commitment with the smooth limit
enabled. A request below this speaker's previous command spends the
smaller of the requested decrease and the available budget, even between bins. -/
theorem sender_drain_eq [WorldPrior ℝ] (dep : Deployment H R) (la : ℕ+) (c : Weights) (kn : TightKnobs ℝ)
    (w : World H R) (hk : TightKnobsValid kn) (n : ℕ) (r : Fin R) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let s := tightHostStateAt dep la c kn w la dep.sender n
    let t := tightHostStateAt dep la c kn w la dep.sender (n+1)
    let old := min (assocGet s.levels r 0) kn.maxLat
    let raw := chooseLevelsHystRaw cfg p t.edges t.lastTarget (decisionStats p s t) s.levels
    committed s t = true → s.levels.isEmpty = false → allowDownwardJump cfg p = false →
      old - assocGet t.levels r 0 = min (old - raw r) (drainStep p) := by
  intro cfg p s t old raw hc hn hj
  have hold : old ≤ kn.maxLat := min_le_right _ _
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

/-- Restore the continuous delays after pricing the last covered bins.
Retain the signed change in spread around the respective means. -/
def commandAdjustment (p : DerivedParams ℝ) (t : AlgState H R ℝ) : ℝ :=
  (∑ r, floorPrice p t.lastTarget (storedGrid p t r) (assocGet t.levels r 0)) +
    (levelSpread p (fun r => assocGet t.levels r 0) - levelSpread p (storedGrid p t))

/-- The command stored by the live sender projects to the decision grid
computed from exactly the reports available at that commitment. -/
theorem sender_grid_eq [WorldPrior ℝ] (dep : Deployment H R) (la : ℕ+) (c : Weights) (kn : TightKnobs ℝ)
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

omit [DecidableEq H] in
/-- The adjustment covers the continuous commands against any reference
for the snapped deadlines. Different speakers may drain independently. -/
theorem sender_command_score_le (p : DerivedParams ℝ) (t : AlgState H R ℝ) (anchor : ℝ)
    (hs : 0 ≤ p.weights.sync) :
    let cost := fun x a : ℝ => p.weights.sync * (x-a)^2 + p.weights.latency * x +
      p.weights.tracking * (x-t.lastTarget)^2
    ∃ a : ℝ, (∑ r : Fin R, cost (assocGet t.levels r 0) a) ≤
        (∑ r : Fin R, cost (storedGrid p t r) anchor) + commandAdjustment p t := by
  intro cost
  let x := fun r : Fin R => assocGet t.levels r 0
  let y := storedGrid p t
  let base := fun z : ℝ => p.weights.latency*z + p.weights.tracking*(z-t.lastTarget)^2
  have splitCost (z : Fin R → ℝ) (a : ℝ) :
      (∑ r, cost (z r) a) = syncAt p z a + ∑ r, base (z r) := by
    rw [syncAt_eq, ← Finset.sum_add_distrib]
    simp only [cost, base, add_assoc]
  have he : (∑ r, floorPrice p t.lastTarget (y r) (x r)) =
      (∑ r, base (x r)) - ∑ r, base (y r) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    change (x r-y r) * (p.weights.latency + p.weights.tracking *
      (x r+y r-(t.lastTarget+t.lastTarget))) = _
    unfold base
    ring
  refine ⟨levelMean x, ?_⟩
  change (∑ r, cost (x r) (levelMean x)) ≤ (∑ r, cost (y r) anchor) +
    ((∑ r, floorPrice p t.lastTarget (y r) (x r)) + (levelSpread p x - levelSpread p y))
  rw [splitCost, splitCost, he, ← show levelSpread p x = syncAt p x (levelMean x) from rfl]
  linarith only [levelSpread_le p y anchor hs]

/-- Score a sender commitment using its actual stored levels. In particular,
the initial levels and the pre-rollover history are taken from the run. -/
def storedTerms [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (s t : AlgState H R ℝ)
    (past future : Fin R → AlgSpeakerStats ℝ) (alt : Fin R → ℝ) : WindowTerms ℝ :=
  let rs := List.finRange R
  let win := decisionStats p s t
  let table := fun xs : Fin R → AlgSpeakerStats ℝ => rs.map fun r => rawTable p.knobs.latGrid (xs r)
  compareWindow cfg p t.lastTarget
    (rs.map fun r => speakerMissFactor cfg p t.edges t.lastTarget r (win r))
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
def blockReceipt [WorldPrior ℝ] (r : Fin R) (b : ℕ) : Option Time := by
  classical
  let σ := unifiedTightSolution dep la c kn
  let k := b * (AlgConfig.ofDeployment dep).capBlock
  exact if h : ∃ n, k ∈ (σ.states w la (n+1)).held (dep.host r) then
    some (σ.eventTime w la (Nat.find h)) else none

def deliveredWindow [WorldPrior ℝ] (lo hi : ℕ) (r : Fin R) : AlgSpeakerStats ℝ :=
  let cfg := AlgConfig.ofDeployment dep
  let p := tightParamsOfDeployment dep la c kn
  (List.range' lo (hi-lo)).foldl (fun acc b =>
    physicalBlock cfg p r (w.source.capture (b * cfg.capBlock))
      (blockReceipt dep la c kn w r b) acc) (AlgSpeakerStats.empty kn.latGrid)

def senderAt [WorldPrior ℝ] (n : ℕ) := tightHostStateAt dep la c kn w la dep.sender n

/-- Source index of the oldest completed round still used in the current
decision. Mirror the sender's queue of completed rounds with one extra
boundary, starting at source block zero. -/
def feedbackStart [WorldPrior ℝ] (n : ℕ) : ℕ :=
  let s := senderAt dep la c kn w
  let starts := (List.range (n+1)).foldl (fun acc j =>
    if (s j).epochId != (s (j+1)).epochId then
      pushBounded (max 1 kn.ermWindow + 1) (s (j+1)).epochCap acc
    else acc) [0]
  starts.head?.getD 0

/-- The smaller of the available forecast gain and the switch threshold.
The first command can instead spend its amortized filling cost. -/
def baseSwitchAllowance [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ)
    (win : Fin R → AlgSpeakerStats ℝ) (prev : List (Fin R × ℝ)) : ℝ :=
  let score := evalBayesErmScore cfg p (fun r => speakerMissFactor cfg p edges tgt r (win r)) tgt
  let best := chooseBayesErm cfg p edges tgt win
  let renewal := probeRenewal cfg p edges
  switchBudget prev.isEmpty (initialPrice cfg p renewal prev best) (jumpThreshold cfg p prev best)
    (score (previousGrid p prev) - score best)

theorem isLargeStep_iff (p : DerivedParams ℝ)
    (prev : List (Fin R × ℝ)) (raw : Fin R → ℝ) :
    let gate := sMul (sQ 1 2) (sMul p.knobs.lqrGateFrac p.syncErrGate)
    isLargeStep p prev raw = true ↔
      ¬ (prev.isEmpty ∨ ∀ r, |raw r - previousGrid p prev r| ≤ gate) := by
  simp only [isLargeStep, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true,
    List.mem_finRange, true_and, not_or, not_forall, not_le, Bool.not_eq_true]
  refine and_congr Iff.rfl (exists_congr fun r => ?_)
  exact decide_eq_true_iff

omit [DecidableEq H] in
private theorem largeStepPrice_eq [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (renewal : ℝ)
    (prev : List (Fin R × ℝ)) (raw : Fin R → ℝ) :
    let gate := sMul (sQ 1 2) (sMul p.knobs.lqrGateFrac p.syncErrGate)
    largeStepPrice cfg p renewal prev raw =
      if prev.isEmpty ∨ ∀ r, |raw r - previousGrid p prev r| ≤ gate then initialPrice cfg p renewal prev raw
      else transitionPrice cfg p prev raw := by
  simp only [largeStepPrice, isLargeStep_iff, ite_not]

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

/-- Before searching the caps, the forecast charge equals the available
budget, and the proposal price covers every large movement. -/
private theorem base_price_spec [WorldPrior ℝ] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (edges : List (H × AlgEdgeEst ℝ))
    (tgt : ℝ) (win : Fin R → AlgSpeakerStats ℝ) (prev : List (Fin R × ℝ)) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let raw := chooseLevelsHystBase cfg p edges tgt win prev
    let renewal := probeRenewal cfg p edges
    let best := chooseBayesErm cfg p edges tgt win
    let score := evalBayesErmScore cfg p (fun r => speakerMissFactor cfg p edges tgt r (win r)) tgt
    decisionHoldCharge cfg p edges tgt win prev = baseSwitchAllowance cfg p edges tgt win prev ∧
      largeStepPrice cfg p renewal prev raw + paidRetention cfg p prev raw ≤
        proposalPrice cfg p renewal prev best raw score := by
  intro cfg p raw renewal best score
  let gain := score (previousGrid p prev) - score best
  have hg : 0 ≤ gain := by
    obtain ⟨_, hi⟩ := previousGrid_mem p prev
    exact sub_nonneg.mpr (forecast_min_le cfg p edges tgt win _ hi hk.maxLat_pos c.sync.coe_nonneg)
  have ht : 0 ≤ jumpThreshold cfg p prev best := by
    refine add_nonneg ?_ (bridgeReserve_nonneg ..)
    exact add_nonneg (le_max_of_le_right (transitionPrice_nonneg cfg p prev best (div_nonneg
      (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le) hk.ermRoundDur_pos.le)))
      (retentionPrice_nonneg ..)
  constructor
  · unfold decisionHoldCharge baseSwitchAllowance switchBudget
    dsimp only
    split
    · rfl
    change holdCharge (jumpThreshold cfg p prev best) gain +
        acceptedPrice (jumpThreshold cfg p prev best) gain = min gain (jumpThreshold cfg p prev best)
    unfold holdCharge acceptedPrice
    split
    next h =>
      have hj : jumpThreshold cfg p prev best < gain := of_decide_eq_true h
      exact (zero_add _).trans ((max_eq_right ht).trans (min_eq_right hj.le).symm)
    next h =>
      have hj : gain ≤ jumpThreshold cfg p prev best :=
        le_of_not_gt (of_decide_eq_false (Bool.eq_false_iff.mpr h))
      exact (add_zero _).trans ((max_eq_right hg).trans (min_eq_left hj).symm)
  simp only [largeStepPrice_eq, paidRetention, isLargeStep_iff, ite_not, show (s0 : ℝ) = 0 from rfl]
  unfold proposalPrice
  by_cases hn : prev.isEmpty = true
  · simp only [hn, true_or, ↓reduceIte, add_zero, le_refl]
  rw [ite_eq_right hn]
  split
  · rw [add_zero]
    unfold initialPrice acceptedPrice
    rw [ite_eq_right hn]
    split
    · exact le_max_left _ _
    · exact le_rfl
  next h =>
    have hgate : 0 ≤ (1 / 2 : ℝ) * (p.knobs.lqrGateFrac * p.syncErrGate) :=
      mul_nonneg (by norm_num) (mul_nonneg hk.lqrGateFrac_pos.le
        (tightParams_syncErrGate_nonneg dep la c hk))
    have hprev : prev ≠ [] := List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr hn)
    rcases chooseLevelsHystBase_smooth_or_jump cfg p edges tgt win prev hprev hk.maxLat_pos
        hgate hk.speedBound_nonneg hk.ermRoundDur_pos.le with hs | ⟨he, hj⟩
    · exact (h (Or.inr hs)).elim
    have hj' : jumpThreshold cfg p prev best < gain := hj
    rw [show raw = best from he]
    change transitionPrice cfg p prev best + retentionPrice cfg p prev best ≤
      acceptedPrice (jumpThreshold cfg p prev best) gain
    unfold acceptedPrice
    rw [ite_eq_left (show AlgScalar.lt (jumpThreshold cfg p prev best) gain = true from
      decide_eq_true hj')]
    exact le_max_of_le_right ((add_le_add (le_max_right ..) le_rfl).trans
      (le_add_of_nonneg_right (bridgeReserve_nonneg ..)))

/-- The part of the forecast gain that survives the full switching price. -/
def refinementCredit [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ)
    (win : Fin R → AlgSpeakerStats ℝ) (prev : List (Fin R × ℝ)) : ℝ :=
  let score := evalBayesErmScore cfg p (fun r => speakerMissFactor cfg p edges tgt r (win r)) tgt
  (refineLevels cfg p (probeRenewal cfg p edges) prev (chooseBayesErm cfg p edges tgt win)
    (chooseLevelsHystBase cfg p edges tgt win prev) score).2

/-- Deduct the improvement before charging the new buffer. At startup
this leaves just the forecast cost of selecting a shorter deadline. -/
def netHoldCharge [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ)
    (win : Fin R → AlgSpeakerStats ℝ) (prev : List (Fin R × ℝ)) : ℝ :=
  let score := evalBayesErmScore cfg p (fun r => speakerMissFactor cfg p edges tgt r (win r)) tgt
  let renewal := probeRenewal cfg p edges
  let base := chooseLevelsHystBase cfg p edges tgt win prev
  decisionHoldCharge cfg p edges tgt win prev -
    (score base + proposalPrice cfg p renewal prev (chooseBayesErm cfg p edges tgt win) base score - score (chooseLevelsHystRaw cfg p edges tgt win prev))

/-- Use the fee of the actual winner. Even a payment deferred by the
recovery decision must appear in full in the delivery comparison. -/
def recoveryShortfall [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ)
    (win : Fin R → AlgSpeakerStats ℝ) (prev : List (Fin R × ℝ)) : ℝ :=
  let score := evalBayesErmScore cfg p (fun r => speakerMissFactor cfg p edges tgt r (win r)) tgt
  let renewal := probeRenewal cfg p edges
  let best := chooseBayesErm cfg p edges tgt win
  let base := chooseLevelsHystBase cfg p edges tgt win prev
  let raw := chooseLevelsHystRaw cfg p edges tgt win prev
  let fee := selectedFee (refinementCredit cfg p edges tgt win prev)
    (proposalPrice cfg p renewal prev best base score) (offerPrice cfg p renewal prev best score raw)
  fillShortfall (largeStepPrice cfg p renewal prev raw) (paidRetention cfg p prev raw) fee

/-- Deduct the improvement and the retained delay charge. Restore
any deferred fill once, before applying the physical fill allowance. -/
def switchAllowance [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ)
    (win : Fin R → AlgSpeakerStats ℝ) (prev : List (Fin R × ℝ)) : ℝ :=
  baseSwitchAllowance cfg p edges tgt win prev - refinementCredit cfg p edges tgt win prev -
    paidRetention cfg p prev (chooseLevelsHystRaw cfg p edges tgt win prev) +
    recoveryShortfall cfg p edges tgt win prev

theorem chooseLevelsHystRaw_score_le_net [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ)
    (win : Fin R → AlgSpeakerStats ℝ) (prev : List (Fin R × ℝ)) :
    let score := evalBayesErmScore cfg p (fun r => speakerMissFactor cfg p edges tgt r (win r)) tgt
    score (chooseLevelsHystRaw cfg p edges tgt win prev) ≤
      score (chooseBayesErm cfg p edges tgt win) + netHoldCharge cfg p edges tgt win prev := by
  intro score
  let renewal := probeRenewal cfg p edges
  let base := chooseLevelsHystBase cfg p edges tgt win prev
  have h : score base + proposalPrice cfg p renewal prev (chooseBayesErm cfg p edges tgt win) base score ≤
      score (chooseBayesErm cfg p edges tgt win) + decisionHoldCharge cfg p edges tgt win prev :=
    chooseLevelsHystBase_score_le cfg p edges tgt win prev
  change _ ≤ score (chooseBayesErm cfg p edges tgt win) +
    (decisionHoldCharge cfg p edges tgt win prev - (score base + proposalPrice cfg p renewal prev (chooseBayesErm cfg p edges tgt win) base score
      - score (chooseLevelsHystRaw cfg p edges tgt win prev)))
  linarith only [h]

/-- Least nonnegative addition to the winning fee that covers both
the posted fill and the part reserved for carrying the rise. -/
theorem fillShortfall_le_iff (posted carry fee x : ℝ) :
    fillShortfall posted carry fee ≤ x ↔ 0 ≤ x ∧ posted + carry ≤ fee + x := by
  change max 0 (posted + carry - fee) ≤ x ↔ _
  rw [max_le_iff, sub_le_iff_le_add']

/-- The same command can be offered twice at different fees. Keeping
the pair together allows the original price to survive rescoring. -/
def pricedOffers (p : DerivedParams ℝ) (prev : List (Fin R × ℝ))
    (best base : Fin R → ℝ) (inc : ℝ) (fee : (Fin R → ℝ) → ℝ) :
    Set ((Fin R → ℝ) × ℝ) :=
  insert (base, inc) ((fun j =>
    let x := cappedLevels p prev best j
    (x, fee x)) '' Set.Iic (max 1 p.knobs.latGrid))

theorem minimumWithCaps_isLeast (g : ℕ) (cost : ℕ → ℝ) (inc : ℝ) :
    IsLeast (insert inc (cost '' Set.Iic g)) (min inc (cheapestCap g cost).2) := by
  let a := cheapestCap g cost
  obtain ⟨hi, he, hle⟩ := cheapestCap_spec g cost
  change IsLeast _ (min inc a.2)
  constructor
  · rcases le_total inc a.2 with h | h
    · rw [min_eq_left h]
      exact Set.mem_insert _ _
    rw [min_eq_right h]
    exact Set.mem_insert_of_mem _ ⟨a.1, hi, he.symm⟩
  · rintro x (rfl | ⟨j,hj,rfl⟩)
    · exact min_le_left ..
    exact (min_le_right ..).trans (hle j hj)

omit [DecidableEq H] in
/-- The menu contains the incumbent and all admissible common caps.
Two offers with identical levels can incur different fees. -/
theorem minimumOffer_isLeast [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (renewal : ℝ) (prev : List (Fin R × ℝ)) (best base : Fin R → ℝ) (score : (Fin R → ℝ) → ℝ) :
    let inc := score base + proposalPrice cfg p renewal prev best base score
    let cost := capCost cfg p renewal prev best score
    IsLeast (insert inc (cost '' Set.Iic (max 1 p.knobs.latGrid)))
      (minimumOffer cfg p renewal prev best base score) := by
  intro inc cost
  exact minimumWithCaps_isLeast _ cost inc

omit [DecidableEq H] in
private theorem refineLevels_minimum [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (renewal : ℝ) (prev : List (Fin R × ℝ)) (best base : Fin R → ℝ) (score : (Fin R → ℝ) → ℝ)
    (hskip : prev.isEmpty ≠ true → ∀ j ≤ max 1 p.knobs.latGrid,
      score best ≤ capCost cfg p renewal prev best score j) :
    let x := refineLevels cfg p renewal prev best base score
    let fee := proposalPrice cfg p renewal prev best base score
    let low := minimumOffer cfg p renewal prev best base score
    score x.1 + selectedFee x.2 fee (offerPrice cfg p renewal prev best score x.1) = low ∧
      score base + fee - x.2 = low ∧
      (x.1, selectedFee x.2 fee (offerPrice cfg p renewal prev best score x.1)) ∈
        pricedOffers p prev best base fee (offerPrice cfg p renewal prev best score) := by
  let fee := proposalPrice cfg p renewal prev best base score
  let inc := score base + fee
  let cost := capCost cfg p renewal prev best score
  let a := cheapestCap (max 1 p.knobs.latGrid) cost
  have ha := cheapestCap_spec (max 1 p.knobs.latGrid) cost
  have hcost : score (cappedLevels p prev best a.1) +
      offerPrice cfg p renewal prev best score (cappedLevels p prev best a.1) = a.2 := ha.2.1.symm
  have keep (h : inc ≤ a.2) :
      score base + selectedFee 0 fee (offerPrice cfg p renewal prev best score base) = min inc a.2 ∧
        inc - 0 = min inc a.2 ∧
        (base, selectedFee 0 fee (offerPrice cfg p renewal prev best score base)) ∈
          pricedOffers p prev best base fee (offerPrice cfg p renewal prev best score) := by
    rw [min_eq_left h, sub_zero, selectedFee, ite_eq_right
      (show AlgScalar.lt s0 (0 : ℝ) ≠ true from fun hc => lt_irrefl (0 : ℝ) (of_decide_eq_true hc))]
    exact ⟨rfl, rfl, Set.mem_insert _ _⟩
  dsimp only [refineLevels]
  split
  · split
    next h =>
      have hlt : a.2 < inc := of_decide_eq_true h
      change score (cappedLevels p prev best a.1) + selectedFee (inc - a.2) fee
          (offerPrice cfg p renewal prev best score (cappedLevels p prev best a.1)) = min inc a.2 ∧
        inc - (inc - a.2) = min inc a.2 ∧
        (cappedLevels p prev best a.1, selectedFee (inc - a.2) fee
          (offerPrice cfg p renewal prev best score (cappedLevels p prev best a.1))) ∈
          pricedOffers p prev best base fee (offerPrice cfg p renewal prev best score)
      rw [min_eq_right hlt.le, sub_sub_cancel, selectedFee, ite_eq_left
        (show AlgScalar.lt s0 (inc - a.2) = true from decide_eq_true (sub_pos.mpr hlt))]
      exact ⟨hcost, rfl, Set.mem_insert_of_mem _ ⟨a.1,ha.1,rfl⟩⟩
    next h => exact keep (le_of_not_gt (of_decide_eq_false (Bool.eq_false_iff.mpr h)))
  next h =>
    have hs : ¬(prev.isEmpty ∨ score best < inc) :=
      fun hh => h (Bool.or_eq_true_iff.mpr (hh.imp_right fun lt => decide_eq_true lt))
    exact keep ((le_of_not_gt (not_or.mp hs).2).trans
      ((hskip (not_or.mp hs).1 a.1 ha.1).trans_eq ha.2.1.symm))

/-- Every decision attains the minimum priced forecast on the actual
offer menu. The proof discharges the skipped search using the global
unpriced grid minimum. It uses no condition on delivery or reporting. -/
theorem chooseLevelsHystRaw_minimum [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ) (win : Fin R → AlgSpeakerStats ℝ)
    (prev : List (Fin R × ℝ)) (hmax : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) :
    let raw := chooseLevelsHystRaw cfg p edges tgt win prev
    let renewal := probeRenewal cfg p edges
    let best := chooseBayesErm cfg p edges tgt win
    let base := chooseLevelsHystBase cfg p edges tgt win prev
    let score := evalBayesErmScore cfg p (fun r => speakerMissFactor cfg p edges tgt r (win r)) tgt
    let credit := refinementCredit cfg p edges tgt win prev
    let fee := proposalPrice cfg p renewal prev best base score
    let low := minimumOffer cfg p renewal prev best base score
    score raw + selectedFee credit fee (offerPrice cfg p renewal prev best score raw) = low ∧
      score base + fee - credit = low ∧
      (raw, selectedFee credit fee (offerPrice cfg p renewal prev best score raw)) ∈
        pricedOffers p prev best base fee (offerPrice cfg p renewal prev best score) := by
  intro raw renewal best base score credit fee low
  refine refineLevels_minimum cfg p renewal prev best base score ?_
  intro _ j hj
  obtain ⟨_, hi⟩ := cappedLevels_grid_mem cfg p edges tgt win prev hs j hj
  have hmin := forecast_min_le cfg p edges tgt win _ hi hmax hs
  have hcost : 0 ≤ offerPrice cfg p renewal prev best score (cappedLevels p prev best j) := by
    exact offerPrice_nonneg ..
  exact hmin.trans (le_add_of_nonneg_right hcost)

private theorem jump_gap (guard carry full part : ℝ) (h : part ≤ full) :
    max 0 (max guard part + carry) ≤ max 0 (max guard full + carry) ∧
    max 0 (max guard full + carry) ≤ max 0 (max guard part + carry) + (full-part) := by
  refine ⟨max_le_max le_rfl (add_le_add (max_le_max le_rfl h) le_rfl), ?_⟩
  refine max_le (add_nonneg (le_max_left ..) (sub_nonneg.mpr h)) ?_
  refine le_trans ?_ (add_le_add (le_max_right ..) le_rfl)
  rw [add_right_comm]
  refine add_le_add (max_le ?_ ?_) le_rfl
  · exact (le_max_left ..).trans (le_add_of_nonneg_right (sub_nonneg.mpr h))
  exact (show full = part + (full - part) by ring).le.trans
    (add_le_add (le_max_right ..) le_rfl)

omit [DecidableEq H] in
/-- The guard can absorb some of the change of fill price. The carry
is identical. No discount is available outside a recovery comparison. -/
theorem offerPrice_bounds [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (renewal : ℝ) (prev : List (Fin R × ℝ)) (best : Fin R → ℝ)
    (score : (Fin R → ℝ) → ℝ) (lv : Fin R → ℝ)
    (hp : 0 ≤ p.weights.missed * cfg.rate / p.knobs.ermRoundDur) :
    let fee := offerPrice cfg p renewal prev best score lv
    let full := capPrice cfg p renewal prev lv
    let gap := if recoveryOffer cfg p prev best score = true ∧ score lv + fee < groupSilence cfg p
      then (1 - retentionShare p) * transitionPrice cfg p prev lv else 0
    fee ≤ full ∧ full ≤ fee + gap := by
  dsimp only [offerPrice, capFee]
  have ht := transitionPrice_nonneg cfg p prev lv hp
  have hq := (retentionShare_bounds p).2
  split
  next h =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    change recoveryOffer cfg p prev best score = true at ha
    let stalled := (recoveryPlan cfg p prev best score).2
    have hs : score lv + fundedFee cfg p prev stalled lv < groupSilence cfg p :=
      of_decide_eq_true hb
    have ho : ¬prev.isEmpty = true := by
      intro e
      simp only [recoveryOffer, recoveryPlan, e, ↓reduceIte, Bool.false_eq_true] at ha
    rw [ite_eq_left (And.intro ha hs), capPrice, ite_eq_right ho, sub_mul, one_mul]
    have hm : 0 ≤ motionPrice cfg p prev lv :=
      add_nonneg (le_max_of_le_right ht) (retentionPrice_nonneg ..)
    have hb := bridgeReserve_nonneg cfg p prev lv
    have he : recoveryMotion cfg p prev lv ≤ motionPrice cfg p prev lv ∧
        motionPrice cfg p prev lv ≤ recoveryMotion cfg p prev lv +
          (transitionPrice cfg p prev lv - retentionShare p * transitionPrice cfg p prev lv) := by
      rw [← max_eq_right hm]
      exact jump_gap _ _ _ _ (mul_le_of_le_one_left ht hq)
    let paid := if stalled then recoveryMotion cfg p prev lv
      else max (transitionPrice cfg p prev lv) (recoveryMotion cfg p prev lv)
    have hpaid : paid ∈ Set.Icc (recoveryMotion cfg p prev lv) (motionPrice cfg p prev lv) := by
      unfold paid
      split
      · exact ⟨le_rfl,he.1⟩
      exact ⟨le_max_right ..,max_le ((le_max_right ..).trans
        (le_add_of_nonneg_right (retentionPrice_nonneg ..))) he.1⟩
    change paid + bridgeReserve cfg p prev lv ≤
        max 0 (motionPrice cfg p prev lv + bridgeReserve cfg p prev lv) ∧
      max 0 (motionPrice cfg p prev lv + bridgeReserve cfg p prev lv) ≤
        paid + bridgeReserve cfg p prev lv + _
    rw [max_eq_right (add_nonneg hm hb), add_right_comm paid]
    exact ⟨add_le_add hpaid.2 le_rfl,
      add_le_add (he.2.trans (add_le_add hpaid.1 le_rfl)) le_rfl⟩
  refine ⟨le_rfl, le_add_of_nonneg_right ?_⟩
  split
  · exact mul_nonneg (sub_nonneg.mpr hq) ht
  exact le_rfl

omit [DecidableEq H] in
private theorem cap_covers [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (renewal : ℝ) (prev : List (Fin R × ℝ)) (lv : Fin R → ℝ) :
    largeStepPrice cfg p renewal prev lv + paidRetention cfg p prev lv ≤
      capPrice cfg p renewal prev lv := by
  by_cases hf : prev.isEmpty = true
  · simp only [largeStepPrice, paidRetention, isLargeStep, capPrice, hf, Bool.not_true,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, show (s0 : ℝ) = 0 from rfl, add_zero, le_refl]
  unfold largeStepPrice paidRetention capPrice
  rw [ite_eq_right hf]
  split
  · exact le_max_of_le_right ((add_le_add (le_max_right ..) le_rfl).trans
      (le_add_of_nonneg_right (bridgeReserve_nonneg ..)))
  rw [show (s0 : ℝ) = 0 from rfl, add_zero]
  unfold initialPrice
  rw [ite_eq_right hf]
  exact le_max_left _ _

/-- Bound the correction for the actual winner, including the case
where the original incumbent wins at a different fee. -/
theorem recoveryShortfall_le [WorldPrior ℝ] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (edges : List (H × AlgEdgeEst ℝ))
    (tgt : ℝ) (win : Fin R → AlgSpeakerStats ℝ) (prev : List (Fin R × ℝ)) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let raw := chooseLevelsHystRaw cfg p edges tgt win prev
    let best := chooseBayesErm cfg p edges tgt win
    let score := evalBayesErmScore cfg p (fun r => speakerMissFactor cfg p edges tgt r (win r)) tgt
    let base := chooseLevelsHystBase cfg p edges tgt win prev
    let low := minimumOffer cfg p (probeRenewal cfg p edges) prev best base score
    recoveryShortfall cfg p edges tgt win prev ≤
      if recoveryOffer cfg p prev best score = true ∧ low < groupSilence cfg p
      then (1 - retentionShare p) * transitionPrice cfg p prev raw else 0 := by
  intro cfg p raw best score base low
  let renewal := probeRenewal cfg p edges
  let inc := proposalPrice cfg p renewal prev best base score
  let price := offerPrice cfg p renewal prev best score
  let fee := selectedFee (refinementCredit cfg p edges tgt win prev) inc (price raw)
  let gap := if recoveryOffer cfg p prev best score = true ∧ low < groupSilence cfg p
    then (1 - retentionShare p) * transitionPrice cfg p prev raw else 0
  have h := chooseLevelsHystRaw_minimum cfg p edges tgt win prev hk.maxLat_pos c.sync.coe_nonneg
  have hm : (raw,fee) ∈ pricedOffers p prev best base inc price := h.2.2
  have heq : score raw + fee = low := h.1
  have hp : 0 ≤ p.weights.missed * cfg.rate / p.knobs.ermRoundDur :=
    div_nonneg (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le) hk.ermRoundDur_pos.le
  have hg : 0 ≤ gap := by
    unfold gap
    split
    · exact mul_nonneg (sub_nonneg.mpr (retentionShare_bounds p).2)
        (transitionPrice_nonneg cfg p prev raw hp)
    exact le_rfl
  change fillShortfall (largeStepPrice cfg p renewal prev raw) (paidRetention cfg p prev raw) fee ≤ gap
  refine (fillShortfall_le_iff ..).mpr ⟨hg, ?_⟩
  rcases hm with he | ⟨j,_,he⟩
  · have hlv : raw = base := congrArg Prod.fst he
    have hf : fee = inc := congrArg Prod.snd he
    rw [hlv, hf]
    exact (base_price_spec dep la c hk edges tgt win prev).2.trans (le_add_of_nonneg_right hg)
  have hlv : cappedLevels p prev best j = raw := congrArg Prod.fst he
  have hf : price (cappedLevels p prev best j) = fee := congrArg Prod.snd he
  rw [hlv] at hf
  unfold gap
  rw [← heq, ← hf]
  exact (cap_covers cfg p renewal prev raw).trans (offerPrice_bounds cfg p renewal prev best score raw hp).2

/-- The selected forecast plus the full physical price is at most
the menu minimum plus the least correction for its winning fee. -/
private theorem charged_minimum [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ) (win : Fin R → AlgSpeakerStats ℝ)
    (prev : List (Fin R × ℝ)) (hmax : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) :
    let raw := chooseLevelsHystRaw cfg p edges tgt win prev
    let renewal := probeRenewal cfg p edges
    let best := chooseBayesErm cfg p edges tgt win
    let base := chooseLevelsHystBase cfg p edges tgt win prev
    let score := evalBayesErmScore cfg p (fun r => speakerMissFactor cfg p edges tgt r (win r)) tgt
    score raw + (largeStepPrice cfg p renewal prev raw + paidRetention cfg p prev raw) ≤
      minimumOffer cfg p renewal prev best base score + recoveryShortfall cfg p edges tgt win prev := by
  intro raw renewal best base score
  have h := (chooseLevelsHystRaw_minimum cfg p edges tgt win prev hmax hs).1
  rw [← h, add_assoc]
  exact add_le_add le_rfl ((fillShortfall_le_iff _ _ _ _).mp le_rfl).2

/-- When the selected fee leaves any fill unpaid, the minimum priced
forecast is strictly cheaper than missing every sample. Restoring the
full charge can cost at most the unamortized part of this very rise.
This compares forecasts before descent, not realized playback. -/
theorem recovery_forecast_lt_silence [WorldPrior ℝ] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (edges : List (H × AlgEdgeEst ℝ))
    (tgt : ℝ) (win : Fin R → AlgSpeakerStats ℝ) (prev : List (Fin R × ℝ)) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let raw := chooseLevelsHystRaw cfg p edges tgt win prev
    let best := chooseBayesErm cfg p edges tgt win
    let score := evalBayesErmScore cfg p (fun r => speakerMissFactor cfg p edges tgt r (win r)) tgt
    let base := chooseLevelsHystBase cfg p edges tgt win prev
    let renewal := probeRenewal cfg p edges
    let low := minimumOffer cfg p renewal prev best base score
    0 < recoveryShortfall cfg p edges tgt win prev →
      low < groupSilence cfg p ∧
      score raw + (largeStepPrice cfg p renewal prev raw + paidRetention cfg p prev raw) <
        groupSilence cfg p + (1 - retentionShare p) * transitionPrice cfg p prev raw := by
  intro cfg p raw best score base renewal low hd
  have h := recoveryShortfall_le dep la c hk edges tgt win prev
  dsimp only at h
  split at h
  next he =>
    exact ⟨he.2, (charged_minimum cfg p edges tgt win prev hk.maxLat_pos c.sync.coe_nonneg).trans_lt
      (add_lt_add_of_lt_of_le he.2 h)⟩
  exact (hd.not_ge h).elim

/-- Compare the fully charged raw command with each common cap
while keeping the amount deferred during recovery explicit. -/
theorem chooseLevelsHystRaw_price_le_cap [WorldPrior ℝ] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (edges : List (H × AlgEdgeEst ℝ))
    (tgt : ℝ) (win : Fin R → AlgSpeakerStats ℝ) (prev : List (Fin R × ℝ)) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let raw := chooseLevelsHystRaw cfg p edges tgt win prev
    let renewal := probeRenewal cfg p edges
    let best := chooseBayesErm cfg p edges tgt win
    let score := evalBayesErmScore cfg p (fun r => speakerMissFactor cfg p edges tgt r (win r)) tgt
    ∀ j ≤ max 1 p.knobs.latGrid, score raw +
      (largeStepPrice cfg p renewal prev raw + paidRetention cfg p prev raw) ≤
      capCost cfg p renewal prev best score j + recoveryShortfall cfg p edges tgt win prev := by
  intro cfg p raw renewal best score j hj
  let base := chooseLevelsHystBase cfg p edges tgt win prev
  refine (charged_minimum cfg p edges tgt win prev hk.maxLat_pos c.sync.coe_nonneg).trans ?_
  exact add_le_add ((minimumOffer_isLeast cfg p renewal prev best base score).2
    (Set.mem_insert_of_mem _ ⟨j,hj,rfl⟩)) le_rfl

omit [DecidableEq H] in
private theorem working_fee [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (renewal : ℝ) (prev : List (Fin R × ℝ)) (best : Fin R → ℝ)
    (score : (Fin R → ℝ) → ℝ) (lv : Fin R → ℝ)
    (hl : score (previousGrid p prev) < groupSilence cfg p) :
    largeStepPrice cfg p renewal prev lv ≤ offerPrice cfg p renewal prev best score lv := by
  have ho : AlgScalar.le (groupSilence cfg p) (score (previousGrid p prev)) = false :=
    decide_eq_false hl.not_ge
  dsimp only [offerPrice,capFee]
  split
  next h =>
    have ha := (Bool.and_eq_true_iff.mp h).1
    have he : ¬prev.isEmpty = true := by
      intro h0
      simp only [recoveryPlan, h0, ↓reduceIte, Bool.false_eq_true] at ha
    have hf : (recoveryPlan cfg p prev best score).2 = false := by
      simp only [recoveryPlan, ite_eq_right he, ho]
    rw [hf]
    unfold largeStepPrice
    split
    · exact (le_max_left ..).trans (le_add_of_nonneg_right (bridgeReserve_nonneg ..))
    rw [initialPrice, ite_eq_right he]
    exact add_nonneg (le_max_of_le_right (le_max_left ..)) (bridgeReserve_nonneg ..)
  have hn : 0 ≤ paidRetention cfg p prev lv := by
    unfold paidRetention
    split
    · exact retentionPrice_nonneg ..
    exact le_rfl
  exact (le_add_of_nonneg_right hn).trans (cap_covers ..)

/-- On a forecast cheaper than silence, even the winning discounted
offer covers the immediate large move. Restoring the shortfall consumes
at most the amount reserved for carrying delay in the very same
`switchAllowance`. This includes a win by the original incumbent. -/
theorem working_shortfall_le [WorldPrior ℝ] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (edges : List (H × AlgEdgeEst ℝ))
    (tgt : ℝ) (win : Fin R → AlgSpeakerStats ℝ) (prev : List (Fin R × ℝ)) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let raw := chooseLevelsHystRaw cfg p edges tgt win prev
    let score := evalBayesErmScore cfg p (fun r => speakerMissFactor cfg p edges tgt r (win r)) tgt
    score (previousGrid p prev) < groupSilence cfg p →
      recoveryShortfall cfg p edges tgt win prev ≤ paidRetention cfg p prev raw := by
  intro cfg p raw score hl
  let best := chooseBayesErm cfg p edges tgt win
  let base := chooseLevelsHystBase cfg p edges tgt win prev
  let renewal := probeRenewal cfg p edges
  let inc := proposalPrice cfg p renewal prev best base score
  let price := offerPrice cfg p renewal prev best score
  let fee := selectedFee (refinementCredit cfg p edges tgt win prev) inc (price raw)
  have hn (lv : Fin R → ℝ) : 0 ≤ paidRetention cfg p prev lv := by
    unfold paidRetention
    split
    · exact retentionPrice_nonneg ..
    exact le_rfl
  have hm : (raw,fee) ∈ pricedOffers p prev best base inc price :=
    (chooseLevelsHystRaw_minimum cfg p edges tgt win prev hk.maxLat_pos c.sync.coe_nonneg).2.2
  change fillShortfall (largeStepPrice cfg p renewal prev raw) (paidRetention cfg p prev raw)
    fee ≤ paidRetention cfg p prev raw
  refine (fillShortfall_le_iff ..).mpr ⟨hn raw, add_le_add ?_ le_rfl⟩
  rcases hm with he | ⟨j,_,he⟩
  · have hlv : raw = base := congrArg Prod.fst he
    have hf : fee = inc := congrArg Prod.snd he
    rw [hlv, hf]
    exact (le_add_of_nonneg_right (hn base)).trans (base_price_spec dep la c hk edges tgt win prev).2
  have hlv : cappedLevels p prev best j = raw := congrArg Prod.fst he
  have hf : price (cappedLevels p prev best j) = fee := congrArg Prod.snd he
  rw [hlv] at hf
  rw [← hf]
  exact working_fee cfg p renewal prev best score raw hl

omit [DecidableEq H] in
/-- Smallest fee covering both the immediate fill with its own bridge
reserve and the amortized motion quote. Neither can fund the bridge. -/
theorem fundedFee_eq [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (prev : List (Fin R × ℝ)) (lv : Fin R → ℝ) :
    fundedFee cfg p prev false lv =
      max (transitionPrice cfg p prev lv + bridgeReserve cfg p prev lv)
        (recoveryFee cfg p prev lv) := by
  exact (max_add_add_right (transitionPrice cfg p prev lv) (recoveryMotion cfg p prev lv)
    (bridgeReserve cfg p prev lv)).symm

omit [DecidableEq H] in
/-- Eligibility in a playing group has two lower tests on the
forecast gain and no upper test. Once the prices are covered, a larger
gain or a lower quote cannot revoke the offer while the group plays. -/
theorem working_offer_iff [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (prev : List (Fin R × ℝ)) (best : Fin R → ℝ) (score : (Fin R → ℝ) → ℝ)
    (he : ¬prev.isEmpty = true)
    (hl : score (previousGrid p prev) < groupSilence cfg p) :
    let gain := score (previousGrid p prev) - score best
    recoveryOffer cfg p prev best score = true ↔ allowDownwardJump cfg p = false ∧
      transitionPrice cfg p prev best + bridgeReserve cfg p prev best < gain ∧
      recoveryFee cfg p prev best < gain := by
  intro gain
  have ho : AlgScalar.le (groupSilence cfg p) (score (previousGrid p prev)) = false :=
    decide_eq_false hl.not_ge
  simp only [recoveryOffer, recoveryPlan, ite_eq_right he, ho, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true_iff, Bool.not_eq_true']
  change ((allowDownwardJump cfg p = false ∧ decide (fundedFee cfg p prev false best < gain) = true) ∧
    decide ((0 : ℝ) < gain) = true) ↔ _
  rw [decide_eq_true_eq,decide_eq_true_eq,fundedFee_eq,max_lt_iff]
  exact and_iff_left_of_imp fun h =>
    lt_of_le_of_lt (add_nonneg (le_max_left ..) (bridgeReserve_nonneg ..)) h.2.2

omit [DecidableEq H] in
private theorem working_best [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (renewal : ℝ) (prev : List (Fin R × ℝ)) (best : Fin R → ℝ)
    (score : (Fin R → ℝ) → ℝ)
    (hl : score (previousGrid p prev) < groupSilence cfg p)
    (ha : recoveryOffer cfg p prev best score = true) :
    offerPrice cfg p renewal prev best score best = fundedFee cfg p prev false best ∧
    score best + fundedFee cfg p prev false best < score (previousGrid p prev) := by
  have ho : AlgScalar.le (groupSilence cfg p) (score (previousGrid p prev)) = false :=
    decide_eq_false hl.not_ge
  have he : ¬prev.isEmpty = true := by
    intro h0
    simp only [recoveryOffer, recoveryPlan, h0, ↓reduceIte, Bool.false_eq_true] at ha
  have hr := (working_offer_iff cfg p prev best score he hl).mp ha
  have hg : fundedFee cfg p prev false best < score (previousGrid p prev) - score best := by
    rw [fundedFee_eq, max_lt_iff]
    exact hr.2
  have ht := add_lt_of_lt_sub_left hg
  refine ⟨?_,ht⟩
  dsimp only [offerPrice,capFee]
  have hf : (recoveryPlan cfg p prev best score).2 = false := by
    simp only [recoveryPlan, ite_eq_right he, ho]
  rw [hf]
  exact ite_eq_left (Bool.and_eq_true_iff.mpr ⟨ha,decide_eq_true (ht.trans hl)⟩)

/-- Guaranteed gain in the sender's pre-descent forecast after paying
for the full immediate rise. The right side is a feasible cap at the
top grid index. No assumption on future delivery is used. -/
theorem working_recovery_le [WorldPrior ℝ] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (edges : List (H × AlgEdgeEst ℝ))
    (tgt : ℝ) (win : Fin R → AlgSpeakerStats ℝ) (prev : List (Fin R × ℝ)) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let raw := chooseLevelsHystRaw cfg p edges tgt win prev
    let best := chooseBayesErm cfg p edges tgt win
    let score := evalBayesErmScore cfg p (fun r => speakerMissFactor cfg p edges tgt r (win r)) tgt
    let full := score best + fundedFee cfg p prev false best
    score (previousGrid p prev) < groupSilence cfg p →
      recoveryOffer cfg p prev best score = true →
      score raw + largeStepPrice cfg p (probeRenewal cfg p edges) prev raw ≤ full ∧
      full < score (previousGrid p prev) := by
  intro cfg p raw best score full hl ha
  let g := max 1 p.knobs.latGrid
  let renewal := probeRenewal cfg p edges
  obtain ⟨_,js,hj,_⟩ := chooseBayesErm_total_le cfg p edges tgt win
    (j₀ := 0) (Nat.zero_le _) c.sync.coe_nonneg
  have he : cappedLevels p prev best g = best := by
    funext r
    refine min_eq_left ?_
    apply le_max_of_le_right
    exact (hj r).1.le.trans (gridPoint_mono_real hk.maxLat_pos (hj r).2)
  obtain ⟨hp,ht⟩ := working_best cfg p renewal prev best score hl ha
  refine ⟨?_,ht⟩
  have hc := chooseLevelsHystRaw_price_le_cap dep la c hk edges tgt win prev g le_rfl
  change score raw + (largeStepPrice cfg p renewal prev raw + paidRetention cfg p prev raw) ≤
    score (cappedLevels p prev best g) + offerPrice cfg p renewal prev best score
      (cappedLevels p prev best g) + recoveryShortfall cfg p edges tgt win prev at hc
  rw [he, hp, ← add_assoc] at hc
  exact le_of_add_le_add_right (hc.trans (add_le_add le_rfl
    (working_shortfall_le dep la c hk edges tgt win prev hl)))


/-- The combined charge on the actual raw command pays for large moves
and deducts the best available credit on the intermediate grid. -/
theorem hold_add_largeStep_le [WorldPrior ℝ] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (edges : List (H × AlgEdgeEst ℝ))
    (tgt : ℝ) (win : Fin R → AlgSpeakerStats ℝ) (prev : List (Fin R × ℝ)) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let raw := chooseLevelsHystRaw cfg p edges tgt win prev
    let renewal := probeRenewal cfg p edges
    netHoldCharge cfg p edges tgt win prev + largeStepPrice cfg p renewal prev raw ≤
      switchAllowance cfg p edges tgt win prev := by
  intro cfg p raw renewal
  let base := chooseLevelsHystBase cfg p edges tgt win prev
  let score := evalBayesErmScore cfg p (fun r => speakerMissFactor cfg p edges tgt r (win r)) tgt
  let best := chooseBayesErm cfg p edges tgt win
  have hb := (base_price_spec dep la c hk edges tgt win prev).1
  have hr := charged_minimum cfg p edges tgt win prev hk.maxLat_pos c.sync.coe_nonneg
  have hm := (chooseLevelsHystRaw_minimum cfg p edges tgt win prev hk.maxLat_pos c.sync.coe_nonneg).2.1
  dsimp only at hr hm
  rw [← hm] at hr
  change decisionHoldCharge cfg p edges tgt win prev -
    (score base + proposalPrice cfg p renewal prev best base score - score raw) +
    largeStepPrice cfg p renewal prev raw ≤
      baseSwitchAllowance cfg p edges tgt win prev - refinementCredit cfg p edges tgt win prev -
        paidRetention cfg p prev raw + recoveryShortfall cfg p edges tgt win prev
  linarith only [hb, hr]

/-- Price a commitment from the forgone forecast improvement and the additional
delay imposed on each speaker. Deduct the forecast misses avoided by retaining
that delay. No future deliveries enter this term. -/
def senderHysteresisCap [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (s t : AlgState H R ℝ) : ℝ :=
  let win := decisionStats p s t
  let raw := chooseLevelsHystRaw cfg p t.edges t.lastTarget win s.levels
  let forecast := fun r => speakerMissFactor cfg p t.edges t.lastTarget r (win r)
  netHoldCharge cfg p t.edges t.lastTarget win s.levels +
    ((∑ r, (floorPrice p t.lastTarget (raw r) (storedGrid p t r) -
      retainedDelivery cfg p (forecast r) (raw r) (storedGrid p t r))) +
        (gridSpread p (storedGrid p t) - gridSpread p raw)) + commandAdjustment p t

/-- Excess of a priced cap over the best unpriced forecast. The index
is clipped so that a comparison may be supplied on every sample path. -/
def senderCapExcess [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (s t : AlgState H R ℝ) (k : ℕ) : ℝ :=
  let win := decisionStats p s t
  let best := chooseBayesErm cfg p t.edges t.lastTarget win
  let renewal := probeRenewal cfg p t.edges
  let score := evalBayesErmScore cfg p
    (fun r => speakerMissFactor cfg p t.edges t.lastTarget r (win r)) t.lastTarget
  let raw := chooseLevelsHystRaw cfg p t.edges t.lastTarget win s.levels
  capCost cfg p renewal s.levels best score (min k (max 1 p.knobs.latGrid)) +
    recoveryShortfall cfg p t.edges t.lastTarget win s.levels - score best -
    paidRetention cfg p s.levels raw

private theorem add_floor_fee {applied raw best floor fee excess : ℝ} (adj hold : ℝ)
    (hf : applied ≤ raw + floor) (h : raw + fee ≤ best + excess) :
    applied - best + adj + fee ≤ hold + floor + adj + (excess - hold) := by
  linarith only [hf, h]

private theorem storedTerms_hysteresis_fee_le [population : WorldPrior ℝ] [TimingSupport population] (hk : TightKnobsValid kn) (n : ℕ) (fee excess : ℝ)
    (past future : Fin R → AlgSpeakerStats ℝ) (alt : Fin R → ℝ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let s := senderAt dep la c kn w n
    let t := senderAt dep la c kn w (n+1)
    let win := decisionStats p s t
    let score := evalBayesErmScore cfg p
      (fun r => speakerMissFactor cfg p t.edges t.lastTarget r (win r)) t.lastTarget
    committed s t = true →
    score (chooseLevelsHystRaw cfg p t.edges t.lastTarget win s.levels) + fee ≤
      score (chooseBayesErm cfg p t.edges t.lastTarget win) + excess →
    (storedTerms cfg p s t past future alt).hysteresis + commandAdjustment p t + fee ≤
      senderHysteresisCap cfg p s t + (excess - netHoldCharge cfg p t.edges t.lastTarget win s.levels) := by
  intro cfg p s t win score hc hr
  have hp : 0 ≤ gridPenalty cfg p :=
    add_nonneg (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)
      (mul_nonneg c.discontinuities.coe_nonneg (div_nonneg dep.rate_pos.le (Nat.cast_nonneg _)))
  have hf := (chooseLevelsGrid_floor_le cfg p t.edges t.lastTarget (decisionStats p s t) s.levels
    hk.maxLat_pos c.sync.coe_nonneg c.latency.coe_nonneg c.tracking.coe_nonneg hp).1
  have heq : storedGrid p t =
      chooseLevelsGrid cfg p t.edges t.lastTarget (decisionStats p s t) s.levels :=
    sender_grid_eq dep la c kn w hk n hc
  dsimp only [storedTerms, compareWindow, senderHysteresisCap]
  rw [evalBayesErmScoreList_eq, evalBayesErmScoreList_eq, heq]
  exact add_floor_fee _ _ hf hr

theorem storedTerms_hysteresis_le [population : WorldPrior ℝ] [TimingSupport population] (hk : TightKnobsValid kn) (n : ℕ)
    (past future : Fin R → AlgSpeakerStats ℝ) (alt : Fin R → ℝ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let s := senderAt dep la c kn w n
    let t := senderAt dep la c kn w (n+1)
    committed s t = true →
      (storedTerms cfg p s t past future alt).hysteresis + commandAdjustment p t ≤ senderHysteresisCap cfg p s t := by
  intro cfg p s t hc
  let win := decisionStats p s t
  let hold := netHoldCharge cfg p t.edges t.lastTarget win s.levels
  have hr := chooseLevelsHystRaw_score_le_net cfg p t.edges t.lastTarget win s.levels
  have h := storedTerms_hysteresis_fee_le dep la c kn w hk n 0 hold past future alt hc
    ((add_zero _).le.trans hr)
  change _ + 0 ≤ _ + (hold - hold) at h
  simpa only [sub_self, add_zero] using h

structure DeliveryComparison where
  terms : WindowTerms ℝ
  adjustment : ℝ
  hysteresisCap : ℝ
  hold : ℝ
  buffer : ℝ
  switchCap : ℝ
  priorCost : ℝ
  reportingCost : ℝ
  driftCost : ℝ
  weight : ℝ

/-- Intersection of the scored source range with a commitment's tenure.
Several changes between consecutive handovers may give an empty range. -/
def commitmentRange [WorldPrior ℝ] (lo hi N n : ℕ) : ℕ × ℕ :=
  let s := senderAt dep la c kn w
  let next := (List.range' (n+1) (N-(n+1))).find? fun m => committed (s m) (s (m+1))
  (max lo (s n).capCount, min hi ((next.map fun m => (s m).capCount).getD hi))

/-- Contribution at event n, scored on the intersection of its active
source blocks with [lo,hi). The event horizon N controls which commitments
are observed. Physical receipts use the complete transport trajectory.
Blocks without a decision have zero decision cost, never zero playback cost
by convention. -/
def deliveryComparison [WorldPrior ℝ] (lo hi N n : ℕ) (j : Fin R → ℕ) : DeliveryComparison :=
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
      largeStepPrice cfg p (probeRenewal cfg p (s (n+1)).edges) (s n).levels
        (chooseLevelsHystRaw cfg p (s (n+1)).edges
        (s (n+1)).lastTarget (decisionStats p (s n) (s (n+1))) (s n).levels),
      switchAllowance cfg p (s (n+1)).edges (s (n+1)).lastTarget (decisionStats p (s n) (s (n+1)))
        (s n).levels,
      decisionPriorCost cfg p (s (n+1)).edges (s (n+1)).lastTarget (decisionStats p (s n) (s (n+1)))
        (storedGrid p (s (n+1))) alt,
      movementCost cfg p (decisionStats p (s n) (s (n+1))) past
        (storedGrid p (s (n+1))) alt,
      movementCost cfg p past future (storedGrid p (s (n+1))) alt,
      ((stop-start : ℕ) : ℝ) / (((hi-lo)*R : ℕ) : ℝ)⟩
  else ⟨⟨0,0,0,0,0,0,0⟩,0,0,0,0,0,0,0,0,0⟩

def DeliveryComparison.gap (d : DeliveryComparison) : ℝ :=
  d.weight * (d.terms.applied - d.terms.alternative + d.adjustment)

def DeliveryComparison.bound (d : DeliveryComparison) : ℝ :=
  d.weight * (d.terms.hysteresis + d.priorCost + d.reportingCost +
    d.driftCost - d.terms.rejected + d.adjustment)

/-- The signed interval contributions reproduce the delivery gap at every sender step,
including unchanged states, cold starts and arbitrary outages. -/
theorem deliveryComparison_eq [population : WorldPrior ℝ] [TimingSupport population] (hk : TightKnobsValid kn) (lo hi N n : ℕ) (j : Fin R → ℕ) :
    let d := deliveryComparison dep la c kn w lo hi N n j
    d.gap = d.bound := by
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
      v.applied - v.alternative = v.hysteresis +
        decisionPriorCost cfg p (s (n+1)).edges (s (n+1)).lastTarget (decisionStats p (s n) (s (n+1)))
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
    obtain ⟨hbal, _, _, hu, _, i, hi, hr, hd⟩ := decisionTerms_spec cfg p (s (n+1)).edges (s (n+1)).lastTarget
      (decisionStats p (s n) (s (n+1))) past future (s n).levels alt hj
      hk.maxLat_pos c.sync.coe_nonneg hpen
    rw [hbal, hu, hr, hd, ← movementCost_eq cfg p (decisionStats p (s n) (s (n+1))) past _ _ hi hj hk.maxLat_pos,
      ← movementCost_eq cfg p past future _ _ hi hj hk.maxLat_pos]
    rfl
  dsimp only [deliveryComparison]
  split
  next hc =>
    dsimp only [DeliveryComparison.gap, DeliveryComparison.bound]
    exact congrArg₂ (· * ·) rfl (congrArg₂ (· + ·) (hrun _ _ hc) rfl)
  · simp only [DeliveryComparison.gap, DeliveryComparison.bound, zero_mul]

theorem deliveryComparison_le [population : WorldPrior ℝ] [TimingSupport population] (hk : TightKnobsValid kn) (lo hi N n : ℕ) (j : Fin R → ℕ) :
    let d := deliveryComparison dep la c kn w lo hi N n j
    d.gap ≤ d.bound :=
  (deliveryComparison_eq dep la c kn w hk lo hi N n j).le

/-- Replace the realized difference of two forecast scores by the
hold charge and signed per-speaker floor prices. -/
def DeliveryComparison.pricedBound (d : DeliveryComparison) : ℝ :=
  d.weight * (d.hysteresisCap + d.priorCost + d.reportingCost + d.driftCost - d.terms.rejected)

private theorem add_command_price {a b c : ℝ} (i j k l : ℝ) (h : a + b ≤ c) :
    a + i + j + k - l + b ≤ c + i + j + k - l := by linarith only [h]

theorem deliveryComparison_bound_le_priced [population : WorldPrior ℝ] [TimingSupport population] (hk : TightKnobsValid kn) (lo hi N n : ℕ) (j : Fin R → ℕ) :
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
theorem deliveryComparison_price_le [WorldPrior ℝ] (hk : TightKnobsValid kn) (lo hi N n : ℕ)
    (j : Fin R → ℕ) :
    let d := deliveryComparison dep la c kn w lo hi N n j
    d.buffer ≤ d.switchCap - d.hold := by
  dsimp only [deliveryComparison]
  split
  · exact le_sub_iff_add_le'.mpr (hold_add_largeStep_le dep la c hk _ _ _ _)
  · exact (sub_zero (0 : ℝ)).ge

theorem deliveryComparison_withBuffer_le [population : WorldPrior ℝ] [TimingSupport population] (hk : TightKnobsValid kn) (lo hi N n : ℕ)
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

private theorem DeliveryComparison.fee_le (d : DeliveryComparison) (excess : ℝ)
    (hw : 0 ≤ d.weight)
    (hh : 0 < d.weight → d.terms.hysteresis + d.adjustment + d.buffer ≤ d.hysteresisCap + (excess - d.hold)) :
    d.bound + d.weight * d.buffer ≤ d.pricedBound + d.weight * (excess - d.hold) := by
  unfold DeliveryComparison.bound DeliveryComparison.pricedBound
  rcases hw.eq_or_lt with hw | hw
  · simp only [← hw, zero_mul, add_zero, le_refl]
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [hh hw]) hw.le

/-- Replace the switch allowance by the price of any common cap,
retaining the sender's signed floor correction and the same reporting
and delivery errors. The smaller bound applies to each commitment. -/
def capComparison [WorldPrior ℝ] (lo hi N n : ℕ) (j : Fin R → ℕ) (k : ℕ) : ℝ :=
  let cfg := AlgConfig.ofDeployment dep
  let p := tightParamsOfDeployment dep la c kn
  let s := senderAt dep la c kn w
  let excess := senderCapExcess cfg p (s n) (s (n+1)) k
  let d := deliveryComparison dep la c kn w lo hi N n j
  min d.switchBound (d.pricedBound + d.weight * (excess - d.hold))

private theorem cap_sub_retention {score fee retained cap : ℝ} (best : ℝ)
    (h : score + (fee + retained) ≤ cap) :
    score + fee ≤ best + (cap - best - retained) := by
  linarith only [h]

theorem deliveryComparison_withBuffer_le_cap [population : WorldPrior ℝ] [TimingSupport population] (hk : TightKnobsValid kn) (lo hi N n : ℕ)
    (j : Fin R → ℕ) (k : ℕ) :
    (deliveryComparison dep la c kn w lo hi N n j).withBuffer ≤
      capComparison dep la c kn w lo hi N n j k := by
  let cfg := AlgConfig.ofDeployment dep
  let p := tightParamsOfDeployment dep la c kn
  let s := senderAt dep la c kn w n
  let t := senderAt dep la c kn w (n+1)
  let win := decisionStats p s t
  let excess := senderCapExcess cfg p s t k
  let d := deliveryComparison dep la c kn w lo hi N n j
  refine le_min (deliveryComparison_withBuffer_le dep la c kn w hk lo hi N n j) ?_
  change d.gap + d.weight * d.buffer ≤ d.pricedBound + d.weight * (excess - d.hold)
  rw [show d.gap = d.bound from deliveryComparison_eq dep la c kn w hk lo hi N n j]
  apply DeliveryComparison.fee_le
  · dsimp only [d, deliveryComparison]
    split
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact le_rfl
  dsimp only [d, deliveryComparison]
  split
  next hc =>
    intro _
    have hr := chooseLevelsHystRaw_price_le_cap dep la c hk t.edges t.lastTarget win s.levels
      (min k (max 1 p.knobs.latGrid)) (Nat.min_le_right ..)
    exact storedTerms_hysteresis_fee_le dep la c kn w hk n _ excess _ _ _ hc
      (cap_sub_retention _ hr)
  · exact fun h => (lt_irrefl _ h).elim

end Run

/-- Full-prior lower-integral comparison of the positive part of the cumulative
delivery-score gap. Event and source bounds may depend on the trajectory, as
may the alternative grid indices. No restriction to favorable feedback, clocks
or link conditions is imposed. The right side still contains physical changes
in delivery and reporting, not a closed-form bound on the playback objective. -/
theorem unified_deliveryComparison_lintegral_le [population : WorldPrior ℝ] [TimingSupport population] (dep : Deployment H R) (la : ℕ+) (c : Weights)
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
theorem unified_deliveryComparison_priced_le [population : WorldPrior ℝ] [TimingSupport population] (dep : Deployment H R) (la : ℕ+) (c : Weights)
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
theorem unified_deliveryComparison_withBuffer_le [population : WorldPrior ℝ] [TimingSupport population] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (lo hi N : UnifiedSpace H R → ℕ)
    (j : UnifiedSpace H R → ℕ → Fin R → ℕ) :
    let row := fun (ω : UnifiedSpace H R) (n : ℕ) =>
      deliveryComparison dep la c kn (unifiedWorld dep ω) (lo ω) (hi ω) (N ω) n (j ω n)
    (∫⁻ ω, ENNReal.ofReal (∑ n ∈ Finset.range (N ω), (row ω n).withBuffer) ∂unifiedMeasure) ≤
       ∫⁻ ω, ENNReal.ofReal (∑ n ∈ Finset.range (N ω), (row ω n).switchBound) ∂unifiedMeasure := by
  intro row
  exact lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun n _ =>
    deliveryComparison_withBuffer_le dep la c kn (unifiedWorld dep ω) hk (lo ω) (hi ω) (N ω) n (j ω n))

/-- Unconditional positive-part comparison for the joint delivery gap
and nominal fill. Both the reference grid and the comparison cap may
depend on the whole trajectory. Receiver timing errors remain separate. -/
theorem unified_deliveryComparison_withBuffer_le_cap [population : WorldPrior ℝ] [TimingSupport population] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (lo hi N : UnifiedSpace H R → ℕ)
    (j : UnifiedSpace H R → ℕ → Fin R → ℕ) (k : UnifiedSpace H R → ℕ → ℕ) :
    (∫⁻ ω, ENNReal.ofReal (∑ n ∈ Finset.range (N ω),
      (deliveryComparison dep la c kn (unifiedWorld dep ω) (lo ω) (hi ω) (N ω) n (j ω n)).withBuffer)
      ∂unifiedMeasure) ≤
    ∫⁻ ω, ENNReal.ofReal (∑ n ∈ Finset.range (N ω),
      capComparison dep la c kn (unifiedWorld dep ω) (lo ω) (hi ω) (N ω) n (j ω n) (k ω n))
      ∂unifiedMeasure := by
  exact lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun n _ =>
    deliveryComparison_withBuffer_le_cap dep la c kn (unifiedWorld dep ω) hk
      (lo ω) (hi ω) (N ω) n (j ω n) (k ω n))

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
private theorem balance_eq [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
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
    assocGet xs r 0 - drainStep p ≤ drainFloor p xs r :=
  le_max_of_le_right (le_min ((sub_le_self _ hd).trans hle)
    (sub_le_sub (le_min le_rfl hle) le_rfl))

/-- The same price as in the delivery comparison, once per actual
commitment even when no scored block uses the new levels. -/
def postedFill [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (s t : AlgState H R ℝ) : ℝ :=
  if committed s t then largeStepPrice cfg p (probeRenewal cfg p t.edges) s.levels
    (chooseLevelsHystRaw cfg p t.edges t.lastTarget (decisionStats p s t) s.levels)
  else 0

theorem deliveryComparison_buffer [WorldPrior ℝ] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    (kn : TightKnobs ℝ) (w : World H R) (lo hi N n : ℕ) (j : Fin R → ℕ) :
    (deliveryComparison dep la c kn w lo hi N n j).buffer =
      postedFill (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn)
        (senderAt dep la c kn w n) (senderAt dep la c kn w (n+1)) := by
  dsimp only [deliveryComparison, postedFill]
  split <;> rfl

private theorem postedFill_nonneg [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (s t : AlgState H R ℝ) (hp : 0 ≤ p.weights.missed * cfg.rate / p.knobs.ermRoundDur) :
    0 ≤ postedFill cfg p s t := by
  unfold postedFill
  split
  · unfold largeStepPrice
    split
    · exact transitionPrice_nonneg _ _ _ _ hp
    unfold initialPrice
    split
    · exact mul_nonneg (openingShare_bounds cfg p _).1 (le_max_left ..)
    exact le_rfl
  exact le_rfl

omit [DecidableEq H] in
private theorem startupShare_of_abrupt [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (ha : allowDownwardJump cfg p = true) : startupShare cfg p = 1 := by
  have hs : initialShare cfg p = 1 := by
    dsimp only [initialShare]
    split
    next h =>
      have hpos : 0 < replacePrice cfg p := of_decide_eq_true h
      have hle : replacePrice cfg p ≤ roundCarry p := of_decide_eq_true ha
      exact min_eq_left (le_max_of_le_right ((one_le_div hpos).mpr hle))
    rfl
  exact le_antisymm (startupShare_bounds cfg p).2
    (hs ▸ (show initialShare cfg p ≤ startupShare cfg p from le_max_left ..))

omit [DecidableEq H] in
private theorem refillShare_spec (p : DerivedParams ℝ)
    (hu : 0 ≤ smoothRoom p) (hd : 0 ≤ drainStep p) :
    0 ≤ refillShare p ∧ refillShare p ≤ 1 ∧
      refillShare p * (smoothRoom p + drainStep p) = smoothRoom p := by
  dsimp only [refillShare]
  split
  next h =>
    have hp : 0 < smoothRoom p := of_decide_eq_true h
    have hs := add_pos_of_pos_of_nonneg hp hd
    exact ⟨div_nonneg hu hs.le, (div_le_one hs).mpr (le_add_of_nonneg_right hd),
      div_mul_cancel₀ _ hs.ne'⟩
  next h =>
    have hz := le_antisymm (le_of_not_gt (of_decide_eq_false (Bool.eq_false_iff.mpr h) :
      ¬ (0 : ℝ) < smoothRoom p)) hu
    change (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) * _ = _
    exact ⟨le_rfl, zero_le_one, (zero_mul _).trans hz.symm⟩

omit [DecidableEq H] in
/-- Linear upper bound for a clipped rise, exact at maximum descent and
at a rise equal to the smooth range. A speaker cannot do both at once. -/
theorem refillShare_bound (p : DerivedParams ℝ) (hu : 0 ≤ smoothRoom p) (hd : 0 ≤ drainStep p)
    {x : ℝ} (hx : 0 ≤ x + drainStep p) :
    min (smoothRoom p) (max 0 x) ≤ refillShare p * (x + drainStep p) := by
  obtain ⟨ha,hb,he⟩ := refillShare_spec p hu hd
  rcases le_total (smoothRoom p) x with h | h
  · exact (min_le_left ..).trans (he.ge.trans
      (mul_le_mul_of_nonneg_left (add_le_add_left h _) ha))
  refine (min_le_right ..).trans (max_le (mul_nonneg ha hx) ?_)
  nlinarith only [he, mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr h)]

omit [DecidableEq H] in
/-- Whether or not the raw proposal is smooth, its posted price covers
the part of every later rise beyond the smooth range. -/
private theorem price_covers_excess [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (renewal : ℝ)
    (prev : List (Fin R × ℝ)) (x : Fin R → ℝ)
    (hn : prev.isEmpty ≠ true) (hm : 0 < p.knobs.maxLat)
    (hp : 0 ≤ p.weights.missed * cfg.rate / p.knobs.ermRoundDur)
    (hu : 0 ≤ smoothRoom p) (hs : 0 ≤ p.knobs.speedBound * p.knobs.ermRoundDur)
    (hold : ∀ r, 0 ≤ assocGet prev r 0 ∧ assocGet prev r 0 ≤ p.knobs.maxLat) :
    let inc := fun r => max 0 (x r - assocGet prev r 0)
    (p.weights.missed * cfg.rate / p.knobs.ermRoundDur) *
        ∑ r, (inc r - min (smoothRoom p) (inc r)) ≤ largeStepPrice cfg p renewal prev x := by
  intro inc
  rw [largeStepPrice_eq]
  split
  next h =>
    have hb : ∀ r, inc r ≤ smoothRoom p := by
      intro r
      obtain ⟨h0,h1⟩ := hold r
      have hprev : previousGrid p prev r ≤ assocGet prev r 0 := by
        change gridSnap p (max 0 (min (assocGet prev r 0) p.knobs.maxLat)) ≤ _
        rw [min_eq_left h1, max_eq_right h0]
        exact (gridSnap_spec p hm h0 h1).1
      exact max_le hu ((sub_le_sub_left hprev _).trans
        ((le_abs_self _).trans (h.resolve_left hn r)))
    simp only [min_eq_right (hb _), sub_self, Finset.sum_const_zero, mul_zero,
      initialPrice, ite_eq_right hn]
    exact le_rfl
  rw [transitionPrice_eq]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) hp
  have hroom : discountRoom p ≤ smoothRoom p := max_le hu (sub_le_self _ hs)
  have htotal : inc r - min (smoothRoom p) (inc r) ≤ inc r :=
    sub_le_self _ (le_min hu (le_max_left ..))
  have hpart : inc r - min (smoothRoom p) (inc r) ≤
      max 0 (x r - assocGet prev r 0 - discountRoom p) := by
    rw [sub_le_comm]
    apply le_min
    · rw [sub_le_comm]
      unfold inc
      rw [← max_sub_sub_right]
      exact (max_le (sub_nonpos.mpr hu |>.trans (le_max_left ..))
        ((sub_le_sub_left hroom _).trans (le_max_right ..)) :
          max (0 - smoothRoom p) (x r - assocGet prev r 0 - smoothRoom p) ≤ _)
    · exact sub_le_self _ (le_max_left ..)
  obtain ⟨ha,hb⟩ := initialShare_bounds cfg p
  refine le_trans (le_of_eq ?_) (add_le_add (mul_le_mul_of_nonneg_left htotal ha)
    (mul_le_mul_of_nonneg_left hpart (sub_nonneg.mpr hb)))
  ring

omit [DecidableEq H] in
/-- Each rising speaker receives the smooth allowance or just the
unpaid part of the reserved range, depending on the joint decision. -/
theorem riseAllowance_eq [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (prev : List (Fin R × ℝ)) (x : Fin R → ℝ) :
    let room := if isLargeStep p prev x then (1 - initialShare cfg p) * discountRoom p
      else smoothRoom p
    riseAllowance cfg p prev x = ∑ r, if assocGet prev r 0 < x r then room else 0 := by
  intro room
  dsimp only [riseAllowance]
  rw [foldl_sum_finRange]
  refine Finset.sum_congr rfl fun r _ => ?_
  change (if decide (assocGet prev r 0 < x r) then room else (0 : ℝ)) = _
  simp only [decide_eq_true_iff]

omit [DecidableEq H] in
/-- A fully priced large jump needs no recurring allowance, including
when an increase at one speaker coincides with a decrease at another. -/
theorem riseAllowance_zero [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (prev : List (Fin R × ℝ)) (x : Fin R → ℝ) (hj : isLargeStep p prev x = true)
    (hf : initialShare cfg p = 1 ∨ smoothRoom p ≤ p.knobs.speedBound * p.knobs.ermRoundDur) :
    riseAllowance cfg p prev x = 0 := by
  have hz : (1 - initialShare cfg p) * discountRoom p = 0 := by
    rcases hf with hf | hf
    · rw [hf, sub_self, zero_mul]
    exact mul_eq_zero_of_right _ (max_eq_left (sub_nonpos.mpr hf))
  simp only [riseAllowance_eq, hj, ↓reduceIte, hz, ite_self, Finset.sum_const_zero]

private theorem price_after_credit (x y a d : ℝ) (ha : a ≤ 1) (hd : 0 ≤ d) :
    max 0 (x-y) - (if y < x then (1-a)*d else 0) ≤
      a * max 0 (x-y) + (1-a) * max 0 (x-y-d) := by
  split
  next h =>
    rw [max_eq_right (sub_nonneg.mpr h.le)]
    linarith only [mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) (x-y-d)) (sub_nonneg.mpr ha)]
  next h =>
    have hx := sub_nonpos.mpr (le_of_not_gt h)
    rw [max_eq_left hx, max_eq_left (sub_nonpos.mpr (hx.trans hd)), sub_zero, mul_zero,
      mul_zero, add_zero]

omit [DecidableEq H] in
private theorem price_covers_rises [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (renewal : ℝ)
    (prev : List (Fin R × ℝ)) (x : Fin R → ℝ)
    (hn : prev.isEmpty ≠ true) (hm : 0 < p.knobs.maxLat)
    (hp : 0 ≤ p.weights.missed * cfg.rate / p.knobs.ermRoundDur)
    (hu : 0 ≤ smoothRoom p) (hs : 0 ≤ p.knobs.speedBound * p.knobs.ermRoundDur)
    (hold : ∀ r, 0 ≤ assocGet prev r 0 ∧ assocGet prev r 0 ≤ p.knobs.maxLat) :
    (p.weights.missed * cfg.rate / p.knobs.ermRoundDur) *
      ((∑ r, max 0 (x r - assocGet prev r 0)) - riseAllowance cfg p prev x) ≤
        largeStepPrice cfg p renewal prev x := by
  rw [riseAllowance_eq, ← Finset.sum_sub_distrib]
  by_cases h : isLargeStep p prev x = true
  · rw [ite_eq_left h, largeStepPrice, ite_eq_left h, transitionPrice_eq]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ =>
      price_after_credit _ _ _ _ (initialShare_bounds cfg p).2 (le_max_left ..)) hp
  rw [ite_eq_right h]
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ =>
    sub_le_sub_left ?_ _) hp) (price_covers_excess cfg p renewal prev x hn hm hp hu hs hold)
  split
  · exact min_le_left ..
  next he =>
    exact min_le_of_right_le (max_le le_rfl (sub_nonpos.mpr (le_of_not_gt he)))

/-- Use the actual proposal that was priced, even on a descent where
the stored level can differ from the raw level. -/
def senderResidualLimit [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (s t : AlgState H R ℝ) : ℝ :=
  residualLimit cfg p s.levels t.levels
    (chooseLevelsHystRaw cfg p t.edges t.lastTarget (decisionStats p s t) s.levels)
    (probeRenewal cfg p t.edges)

theorem senderResidualLimit_le [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (s t : AlgState H R ℝ) :
    senderResidualLimit cfg p s t ≤ residualRise cfg p s.levels t.levels := by
  unfold senderResidualLimit residualLimit
  split <;> exact min_le_left ..

/-- For the same proposed levels and forecast budget, the new fill
allowance cannot exceed the earlier balance-only comparison. -/
theorem senderFillAllowance_le [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (s t : AlgState H R ℝ) (increase budget hold : ℝ)
    (hm : 0 ≤ p.weights.missed * cfg.rate) :
    fillAllowance cfg p increase (senderResidualLimit cfg p s t) budget hold ≤
      fillAllowance cfg p increase (residualRise cfg p s.levels t.levels) budget hold :=
  min_le_min le_rfl (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (senderResidualLimit_le cfg p s t) hm))

private theorem changed_committed [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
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
theorem drain_nonneg :
    0 ≤ drainStep (tightParamsOfDeployment dep la c kn) := by
  have hhalf : (0 : ℝ) ≤ sQ 1 2 := by
    change (0 : ℝ) ≤ ((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ)
    norm_num
  exact le_min (smoothRoom_nonneg dep la c hk)
    (mul_nonneg (mul_nonneg hhalf hk.speedBound_nonneg) hk.ermRoundDur_pos.le)

omit [DecidableEq H] in
private theorem descent_nonneg [WorldPrior ℝ] :
    0 ≤ descentBudget (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn) := by
  unfold descentBudget
  split
  · exact hk.maxLat_pos.le
  · exact drain_nonneg dep la c hk

theorem stored_levels [WorldPrior ℝ] (hR : 0 < R) (n : ℕ) :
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

/-- Exact positive command changes on every step, including steps with
no decision. The limiter can never create a fill on another speaker. -/
theorem sender_fill_eq [WorldPrior ℝ] (n : ℕ) (r : Fin R) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let s := senderAt dep la c kn w n
    let t := senderAt dep la c kn w (n+1)
    let raw := chooseLevelsHystRaw cfg p t.edges t.lastTarget (decisionStats p s t) s.levels
    let old := assocGet s.levels r 0
    max 0 (assocGet t.levels r 0 - old) =
      if committed s t then max 0 (raw r - old) else 0 := by
  intro cfg p s t raw old
  have hR := Nat.zero_lt_of_lt r.isLt
  split
  next hc =>
    have he : (fun i => assocGet t.levels i 0) =
        chooseLevelsHyst cfg p t.edges t.lastTarget (decisionStats p s t) s.levels :=
      sender_commit_eq dep la c kn w n hc
    rw [show assocGet t.levels r 0 = _ from congrFun he r]
    unfold chooseLevelsHyst
    split
    · rfl
    · have hf : drainFloor p s.levels r ≤ old :=
        max_le ((stored_levels dep la c hk w hR n).2 r).1
          (min_le_of_right_le ((sub_le_self _ (drain_nonneg dep la c hk)).trans (min_le_left _ _)))
      change max 0 (max (raw r) (drainFloor p s.levels r) - old) = _
      rw [← max_sub_sub_right, ← max_assoc, max_eq_left
        ((sub_nonpos.mpr hf).trans (le_max_left _ _))]
  next hc =>
    have he : t.levels = s.levels := by
      by_contra hd
      exact hc (changed_committed cfg p s t hR (sender_step dep la c kn w n) hd).1
    rw [he, show assocGet s.levels r 0 = old from rfl, sub_self, max_self]

omit [DecidableEq H] in
private theorem retained_delay [WorldPrior ℝ] (prev : List (Fin R × ℝ)) (r : Fin R)
    (ho : assocGet prev r 0 ≤ kn.maxLat) (x : ℝ) (hx : 0 ≤ x)
    (hsmooth : allowDownwardJump (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn)
      = false → drainFloor (tightParamsOfDeployment dep la c kn) prev r ≤ x) :
    assocGet prev r 0 ≤ x + descentBudget (AlgConfig.ofDeployment dep)
      (tightParamsOfDeployment dep la c kn) := by
  unfold descentBudget
  split
  · exact ho.trans (le_add_of_nonneg_left hx)
  next h =>
    exact sub_le_iff_le_add.mp
      ((old_le_drain _ _ _ ho (drain_nonneg dep la c hk)).trans
        (hsmooth (Bool.eq_false_iff.mpr h)))

private theorem sender_revision_drop_le [WorldPrior ℝ] (n : ℕ) (r : Fin R) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let s := senderAt dep la c kn w n
    let t := senderAt dep la c kn w (n+1)
    assocGet s.levels r 0 ≤ assocGet t.levels r 0 +
      ((revised s.levels t.levels).toNat : ℝ) * descentBudget cfg p := by
  intro cfg p s t
  have hR := Nat.zero_lt_of_lt r.isLt
  have hn := (stored_levels dep la c hk w hR (n+1)).2 r
  have h0 : 0 ≤ ((revised s.levels t.levels).toNat : ℝ) * descentBudget cfg p :=
    mul_nonneg (Nat.cast_nonneg _) (descent_nonneg dep la c hk)
  by_cases he : t.levels = s.levels
  · exact (congrArg (fun l => assocGet l r 0) he.symm).le.trans (le_add_of_nonneg_right h0)
  by_cases hi : s.levels.isEmpty = true
  · have hz : assocGet s.levels r (0 : ℝ) = 0 := by rw [List.isEmpty_iff.mp hi]; rfl
    exact hz.le.trans (add_nonneg hn.1 h0)
  have hr : revised s.levels t.levels = true := by
    simp only [revised, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne]
    exact ⟨Bool.eq_false_iff.mpr hi, Ne.symm he⟩
  rw [hr, Bool.toNat_true, Nat.cast_one, one_mul]
  refine retained_delay dep la c hk s.levels r ((stored_levels dep la c hk w hR n).2 r).2
    _ hn.1 fun hd => ?_
  have hc := (changed_committed cfg p s t hR (sender_step dep la c kn w n) he).1
  have hstep : (fun i => assocGet t.levels i 0) =
      chooseLevelsHyst cfg p t.edges t.lastTarget (decisionStats p s t) s.levels :=
    sender_commit_eq dep la c kn w n hc
  rw [show assocGet t.levels r 0 = _ from congrFun hstep r]
  unfold chooseLevelsHyst
  change allowDownwardJump cfg p = false at hd
  rw [Bool.eq_false_iff.mpr hi, hd]
  exact le_max_right _ _

/-- The residual in the price is a lower bound on the positive command
increase still stored after any number of sender events. Only revisions
can drain it. This concerns the command relative to its previous value,
without assuming anything about the future target or delivered audio. -/
theorem sender_retainedRise_le [WorldPrior ℝ] (n m : ℕ) (r : Fin R) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let s := senderAt dep la c kn w
    let level := fun j => assocGet (s j).levels r 0
    let rev := fun i => (revised (s (n+1+i)).levels (s (n+1+i+1)).levels).toNat
    allowDownwardJump cfg p = false →
      retainedRise p (level (n+1) - level n) (∑ i ∈ Finset.range m, rev i) ≤
        max 0 (level (n+1+m) - level n) := by
  intro cfg p s level rev hd
  have he : descentBudget cfg p = drainStep p := by
    rw [descentBudget, hd, ite_eq_right Bool.false_ne_true]
  have h : level (n+1) ≤ level (n+1+m) +
      ((∑ i ∈ Finset.range m, rev i : ℕ) : ℝ) * drainStep p := by
    induction m with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul, add_zero, le_refl]
    | succ i ih =>
      have hstep : level (n+1+i) ≤ level (n+1+i+1) + (rev i : ℝ) * descentBudget cfg p :=
        sender_revision_drop_le dep la c hk w (n+1+i) r
      rw [he] at hstep
      rw [Finset.sum_range_succ, Nat.cast_add, add_mul]
      exact ih.trans ((add_le_add hstep le_rfl).trans_eq
        ((add_right_comm ..).trans (add_assoc ..)))
  change max 0 (level (n+1) - level n -
    ((∑ i ∈ Finset.range m, rev i : ℕ) : ℝ) * max 0 (drainStep p)) ≤ _
  rw [max_eq_right (show 0 ≤ drainStep p from drain_nonneg dep la c hk)]
  exact max_le_max le_rfl (by linarith only [h])

omit hk [DecidableEq H] in
/-- Match each term after the feedback window to just one actual
revision, irrespective of the number of intervening sender events. -/
private theorem sum_after_revisions (rev : ℕ → Bool) (k m : ℕ) (f g : ℕ → ℝ)
    (h : ∀ i, rev i = true → k ≤ ∑ j ∈ Finset.range i, (rev j).toNat →
      f ((∑ j ∈ Finset.range i, (rev j).toNat) - k) ≤ g i) :
    let count := fun i => ∑ j ∈ Finset.range i, (rev j).toNat
    ∑ j ∈ Finset.range (count m - k), f j ≤
      ∑ i ∈ Finset.range m, if rev i = true ∧ k ≤ count i then g i else 0 := by
  intro count
  induction m with
  | zero =>
    simp only [count, Finset.range_zero, Finset.sum_empty, Nat.zero_sub, le_refl]
  | succ m ih =>
    have hs : count (m+1) = count m + (rev m).toNat := Finset.sum_range_succ _ _
    rw [Finset.sum_range_succ _ m]
    split
    next hr =>
      have hc : count (m+1) - k = count m - k + 1 := by
        rw [hs, hr.1, Bool.toNat_true]
        omega
      rw [hc, Finset.sum_range_succ]
      exact add_le_add ih (h m hr.1 hr.2)
    next hr =>
      have hc : count (m+1) - k = count m - k := by
        rw [hs]
        cases he : rev m with
        | false => rw [Bool.toNat_false, add_zero]
        | true =>
          have hlt : count m < k := Nat.lt_of_not_ge fun hle => hr ⟨he,hle⟩
          rw [Bool.toNat_true]
          omega
      rw [hc, add_zero]
      exact ih

/-- On any sender path with rate-limited descent, the extra charge for
one rise is covered by the command increments still present at later
revisions plus a terminal reserve. Both measure excess above the old
command plus its smooth refill discount. This makes no assumption about delivery. -/
theorem sender_beyondWindow_le [WorldPrior ℝ] (n m : ℕ) (r : Fin R) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let s := senderAt dep la c kn w
    let level := fun j => assocGet (s j).levels r 0
    let rev := fun i => revised (s (n+1+i)).levels (s (n+1+i+1)).levels
    let count := fun i => ∑ j ∈ Finset.range i, (rev j).toNat
    let k := max 1 p.knobs.ermWindow
    let l := max 0 p.weights.latency
    let q := max 0 p.weights.tracking
    let rise := level (n+1) - level n
    let rem := retainedRise p (rise - discountRoom p) (k + 1 + (count m - k))
    allowDownwardJump cfg p = false →
      beyondWindow cfg p rise ≤
        (∑ i ∈ Finset.range m, if rev i = true ∧ k ≤ count i then
          revisionCost l q (max 0 (level (n+1+i+1) - level n - discountRoom p)) else 0) +
        carryTail (max 0 (p.weights.missed * cfg.rate)) l q (max 0 (drainStep p)) rem := by
  intro cfg p s level rev count k l q rise rem hd
  refine (beyondWindow_bounds cfg p rise (count m - k)).1.trans (add_le_add ?_ le_rfl)
  refine sum_after_revisions rev k m
    (fun j => revisionCost l q (retainedRise p (rise - discountRoom p) (k + 1 + j)))
    (fun i => revisionCost l q (max 0 (level (n+1+i+1) - level n - discountRoom p))) ?_
  intro i hr hi
  change k ≤ count i at hi
  have hs : count (i+1) = count i + (rev i).toNat := Finset.sum_range_succ _ _
  have he : k + 1 + (count i - k) = count (i+1) := by
    rw [hs, hr, Bool.toNat_true]
    omega
  refine revisionCost_mono (le_max_left ..) (le_max_left ..) (le_max_left ..) ?_
  change retainedRise p (rise - discountRoom p) (k + 1 + (count i - k)) ≤ _
  rw [he]
  have ht : retainedRise p rise (count (i+1)) ≤ max 0 (level (n+1+i+1) - level n) :=
    sender_retainedRise_le dep la c hk w n (i+1) r hd
  have hroom : 0 ≤ discountRoom p := le_max_left ..
  change max 0 (rise - discountRoom p - (count (i+1) : ℝ) * max 0 (drainStep p)) ≤ _
  rw [sub_right_comm]
  refine max_le (le_max_left ..) ((sub_le_sub
    ((le_max_right ..).trans ht) (le_refl (discountRoom p))).trans ?_)
  rw [← max_sub_sub_right]
  exact max_le ((sub_nonpos.mpr hroom).trans (le_max_left ..)) (le_max_right ..)

/-- An actual level increase either remains stored or replaces delay
released by a previous switch. Charge each possible release once. -/
theorem sender_addedDelay_le [WorldPrior ℝ] (hR : 0 < R) (n : ℕ) :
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
def cumulativeFill [WorldPrior ℝ] (kn : TightKnobs ℝ) (N lastFrame : ℕ) : ℝ :=
  let s := senderAt dep la c kn w
  ∑ n ∈ Finset.range N, if (s (n+1)).switchFrame ≤ lastFrame then
    addedDelay (s n).levels (s (n+1)).levels else 0

omit [DecidableEq H] in
private theorem balance_cap [WorldPrior ℝ] (levels : List (Fin R × ℝ)) (sw F : ℕ) (hs : sw ≤ F)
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
private theorem sender_initial [WorldPrior ℝ] (kn : TightKnobs ℝ) :
    senderAt dep la c kn w 0 = AlgState.init kn.latGrid := by
  simp [senderAt, tightHostStateAt, CodedSolution.states, CodedState.start, State.start,
    runTightHost]; rfl

omit hk [DecidableEq H] in
private theorem balance_empty [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) :
    delayBalance cfg p [] 0 = 0 := by
  rw [balance_eq]
  simp [assocGet]

/-- Bound the total delay added by the sender, even if updates in the
same timeline repeatedly request a full buffer. Only the first fill
can spend the horizon without a prior descent. -/
theorem cumulativeFill_le [WorldPrior ℝ] (hR : 0 < R) (N F : ℕ) :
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

/-- The price paid at a later commitment covers every rise beyond the
smooth range. The positive rises agree before and after the limiter. -/
private theorem later_unpaid_le [WorldPrior ℝ] (hR : 0 < R) (n : ℕ)
    (hc : committed (senderAt dep la c kn w n) (senderAt dep la c kn w (n+1)) = true)
    (hn : (senderAt dep la c kn w n).levels.isEmpty ≠ true) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let s := senderAt dep la c kn w n
    let t := senderAt dep la c kn w (n+1)
    unpricedFill cfg p s.levels t.levels (postedFill cfg p s t) ≤
      (c.missed : ℝ) * dep.rate * ∑ r, min (smoothRoom p)
        (max 0 (assocGet t.levels r 0 - assocGet s.levels r 0)) := by
  intro cfg p s t
  let raw := chooseLevelsHystRaw cfg p t.edges t.lastTarget (decisionStats p s t) s.levels
  let m := (c.missed : ℝ) * dep.rate
  let inc := fun r => max 0 (assocGet t.levels r 0 - assocGet s.levels r 0)
  have hf (r) : max 0 (raw r - assocGet s.levels r 0) = inc r := by
    have h := sender_fill_eq dep la c hk w n r
    dsimp only at h
    rw [ite_eq_left hc] at h
    exact h.symm
  have hp : 0 ≤ p.weights.missed * cfg.rate / p.knobs.ermRoundDur :=
    div_nonneg (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le) hk.ermRoundDur_pos.le
  have h := price_covers_excess cfg p (probeRenewal cfg p t.edges) s.levels raw hn hk.maxLat_pos hp
    (smoothRoom_nonneg dep la c hk) (mul_nonneg hk.speedBound_nonneg hk.ermRoundDur_pos.le)
    (stored_levels dep la c hk w hR n).2
  change m / kn.ermRoundDur * (∑ r, (max 0 (raw r - assocGet s.levels r 0) -
    min (smoothRoom p) (max 0 (raw r - assocGet s.levels r 0)))) ≤ _ at h
  simp_rw [hf] at h
  have ht := mul_le_mul_of_nonneg_left h hk.ermRoundDur_pos.le
  rw [← mul_assoc, mul_div_cancel₀ _ hk.ermRoundDur_pos.ne', Finset.sum_sub_distrib, mul_sub] at ht
  unfold unpricedFill postedFill
  rw [ite_eq_left hc, addedDelay_eq]
  exact sub_le_comm.mp ht

private theorem clipped_rises_le [WorldPrior ℝ] (hR : 0 < R) (n : ℕ)
    (hc : committed (senderAt dep la c kn w n) (senderAt dep la c kn w (n+1)) = true)
    (hn : (senderAt dep la c kn w n).levels.isEmpty ≠ true) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let s := senderAt dep la c kn w n
    let t := senderAt dep la c kn w (n+1)
    (∑ r, min (smoothRoom p) (max 0 (assocGet t.levels r 0 - assocGet s.levels r 0))) ≤
      residualRise cfg p s.levels t.levels := by
  intro cfg p s t
  unfold residualRise
  rw [ite_eq_right hn]
  split
  · refine (Finset.sum_le_sum (g := fun _ => smoothRoom p) fun _ _ => min_le_left ..).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl
  next ha =>
    have he : (fun r => assocGet t.levels r 0) =
        chooseLevelsHyst cfg p t.edges t.lastTarget (decisionStats p s t) s.levels :=
      sender_commit_eq dep la c kn w n hc
    change _ ≤ refillShare p *
      (totalDelay t.levels - totalDelay s.levels + R * drainStep p)
    rw [totalDelay_eq, totalDelay_eq, ← Finset.sum_sub_distrib,
      show (R : ℝ) * drainStep p = ∑ _ : Fin R, drainStep p by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul],
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => refillShare_bound p
      (smoothRoom_nonneg dep la c hk) (drain_nonneg dep la c hk) ?_
    have hd := old_le_drain p s.levels r ((stored_levels dep la c hk w hR n).2 r).2
      (drain_nonneg dep la c hk)
    have hh : drainFloor p s.levels r ≤ assocGet t.levels r 0 := by
      rw [show assocGet t.levels r 0 = _ from congrFun he r]
      unfold chooseLevelsHyst
      rw [Bool.eq_false_iff.mpr hn, Bool.eq_false_iff.mpr ha]
      exact le_max_right _ _
    linarith only [hd,hh]

/-- On the first commitment every speaker fills from zero. The
posted price covers exactly the share computed from the probe table. -/
theorem sender_unpriced_opening_eq [WorldPrior ℝ] (hR : 0 < R) (n : ℕ)
    (hc : committed (senderAt dep la c kn w n) (senderAt dep la c kn w (n+1)) = true)
    (hi : (senderAt dep la c kn w n).levels.isEmpty = true) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let s := senderAt dep la c kn w n
    let t := senderAt dep la c kn w (n+1)
    let renewal := probeRenewal cfg p t.edges
    unpricedFill cfg p s.levels t.levels (postedFill cfg p s t) =
      (c.missed : ℝ) * dep.rate * ((1 - openingShare cfg p renewal) * totalDelay t.levels) := by
  intro cfg p s t renewal
  let m := (c.missed : ℝ) * dep.rate
  have hm : 0 ≤ m := mul_nonneg c.missed.coe_nonneg dep.rate_pos.le
  change s.levels.isEmpty = true at hi
  let raw := chooseLevelsHystRaw cfg p t.edges t.lastTarget (decisionStats p s t) s.levels
  have he : (fun r => assocGet t.levels r 0) = raw := by
    refine (sender_commit_eq dep la c kn w n hc).trans ?_
    change chooseLevelsHyst cfg p t.edges t.lastTarget (decisionStats p s t) s.levels = raw
    unfold chooseLevelsHyst
    rw [hi]; rfl
  have hinc (r) : max 0 (raw r - assocGet s.levels r 0) = assocGet t.levels r 0 := by
    rw [← show assocGet t.levels r 0 = raw r from congrFun he r, List.isEmpty_iff.mp hi]
    change max 0 (assocGet t.levels r 0 - 0) = _
    rw [sub_zero, max_eq_right ((stored_levels dep la c hk w hR (n+1)).2 r).1]
  have hadd : addedDelay s.levels t.levels = totalDelay t.levels := by
    rw [addedDelay_eq, totalDelay_eq]
    exact Finset.sum_congr rfl fun r _ => by
      rw [List.isEmpty_iff.mp hi]
      change max 0 (assocGet t.levels r 0 - 0) = _
      rw [sub_zero, max_eq_right ((stored_levels dep la c hk w hR (n+1)).2 r).1]
  have hpost : postedFill cfg p s t =
      openingShare cfg p renewal * (m / kn.ermRoundDur * totalDelay t.levels) := by
    rw [postedFill, ite_eq_left hc, largeStepPrice_eq, ite_eq_left (Or.inl hi),
      initialPrice, ite_eq_left hi, bufferCost_eq, totalDelay_eq]
    change openingShare cfg p renewal * max 0 (m / kn.ermRoundDur *
      ∑ r, max 0 (raw r - assocGet s.levels r 0)) = _
    simp_rw [hinc]
    rw [max_eq_right (mul_nonneg (div_nonneg hm hk.ermRoundDur_pos.le)
      (Finset.sum_nonneg fun r _ => ((stored_levels dep la c hk w hR (n+1)).2 r).1))]
  rw [unpricedFill, hadd, hpost]
  change m * totalDelay t.levels - kn.ermRoundDur * _ = m * ((1 - openingShare cfg p renewal) * _)
  rw [mul_left_comm kn.ermRoundDur, ← mul_assoc kn.ermRoundDur, mul_div_cancel₀ _ hk.ermRoundDur_pos.ne']
  ring

/-- Charge a single opportunity per actual switch, including switches
whose subsequent interval contains no scored handovers. -/
theorem sender_unpriced_commit_le [WorldPrior ℝ] (hR : 0 < R) (n : ℕ)
    (hc : committed (senderAt dep la c kn w n) (senderAt dep la c kn w (n+1)) = true) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let s := senderAt dep la c kn w n
    let t := senderAt dep la c kn w (n+1)
    unpricedFill cfg p s.levels t.levels (postedFill cfg p s t) ≤
      (c.missed : ℝ) * dep.rate * residualRise cfg p s.levels t.levels := by
  intro cfg p s t
  let m := (c.missed : ℝ) * dep.rate
  have hm : 0 ≤ m := mul_nonneg c.missed.coe_nonneg dep.rate_pos.le
  by_cases hi : s.levels.isEmpty = true
  · have he := sender_unpriced_opening_eq dep la c hk w hR n hc hi
    dsimp only at he
    rw [he, residualRise, ite_eq_left hi]
    have hnn : 0 ≤ totalDelay t.levels := by
      rw [totalDelay_eq]
      exact Finset.sum_nonneg fun r _ => ((stored_levels dep la c hk w hR (n+1)).2 r).1
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (show startupShare cfg p ≤
        openingShare cfg p (probeRenewal cfg p t.edges) from le_max_left ..)
        1) hnn) hm
  exact (later_unpaid_le dep la c hk w hR n hc hi).trans
    (mul_le_mul_of_nonneg_left (clipped_rises_le dep la c hk w hR n hc hi) hm)

/-- The minimum still pays for each committed rise. The limiter
preserves all positive changes, including on simultaneous moves. -/
theorem sender_unpriced_commit_le_limit [WorldPrior ℝ] (hR : 0 < R) (n : ℕ)
    (hc : committed (senderAt dep la c kn w n) (senderAt dep la c kn w (n+1)) = true) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let s := senderAt dep la c kn w n
    let t := senderAt dep la c kn w (n+1)
    unpricedFill cfg p s.levels t.levels (postedFill cfg p s t) ≤
      (c.missed : ℝ) * dep.rate * senderResidualLimit cfg p s t := by
  intro cfg p s t
  have hb := sender_unpriced_commit_le dep la c hk w hR n hc
  let raw := chooseLevelsHystRaw cfg p t.edges t.lastTarget (decisionStats p s t) s.levels
  let m := (c.missed : ℝ) * dep.rate
  have hm : 0 ≤ m := mul_nonneg c.missed.coe_nonneg dep.rate_pos.le
  unfold senderResidualLimit residualLimit
  split
  next hi =>
    change _ ≤ m * min (residualRise cfg p s.levels t.levels)
      ((1 - openingShare cfg p (probeRenewal cfg p t.edges)) * totalDelay t.levels)
    rw [mul_min_of_nonneg _ _ hm]
    exact le_min hb (sender_unpriced_opening_eq dep la c hk w hR n hc hi).le
  next hn =>
    change _ ≤ m * min _ (riseAllowance cfg p s.levels raw)
    rw [mul_min_of_nonneg _ _ hm]
    refine le_min hb ?_
    have hf (r) : max 0 (raw r - assocGet s.levels r 0) =
        max 0 (assocGet t.levels r 0 - assocGet s.levels r 0) := by
      have h := sender_fill_eq dep la c hk w n r
      dsimp only at h
      rw [ite_eq_left hc] at h
      exact h.symm
    have h := price_covers_rises cfg p (probeRenewal cfg p t.edges)
      s.levels raw hn hk.maxLat_pos (div_nonneg hm hk.ermRoundDur_pos.le)
      (smoothRoom_nonneg dep la c hk) (mul_nonneg hk.speedBound_nonneg hk.ermRoundDur_pos.le)
      (stored_levels dep la c hk w hR n).2
    simp_rw [hf] at h
    have ht := mul_le_mul_of_nonneg_left h hk.ermRoundDur_pos.le
    change kn.ermRoundDur * (m / kn.ermRoundDur * _) ≤ _ at ht
    rw [← mul_assoc, mul_div_cancel₀ _ hk.ermRoundDur_pos.ne', mul_sub] at ht
    unfold unpricedFill postedFill
    rw [ite_eq_left hc, addedDelay_eq]
    exact sub_le_comm.mp ht

omit [DecidableEq H] in
private theorem initialReserve_nonneg [WorldPrior ℝ] :
    0 ≤ initialReserve (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn) :=
  mul_nonneg (le_max_left ..) hk.maxLat_pos.le

/-- The sender can release the unused part of its initial reserve only
on the transition out of the empty state. -/
def senderRefund [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (s t : AlgState H R ℝ) : ℝ :=
  if s.levels.isEmpty && !t.levels.isEmpty then
    openingRefund cfg p (senderOpeningLimit cfg p s t)
  else 0

omit hk in
theorem senderRefund_nonneg [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (s t : AlgState H R ℝ) : 0 ≤ senderRefund cfg p s t := by
  unfold senderRefund openingRefund
  split
  · split
    · exact le_rfl
    exact mul_nonneg (le_max_left ..) (sub_nonneg.mpr (FirstFill.openingLimit_le cfg p _ _ _))
  exact le_rfl

private theorem first_balance [population : WorldPrior ℝ] [TimingSupport population] (hR : 0 < R) (n frame : ℕ)
    (hi : (senderAt dep la c kn w n).levels.isEmpty = true)
    (ht : (senderAt dep la c kn w (n+1)).levels.isEmpty ≠ true) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let s := senderAt dep la c kn w n
    let t := senderAt dep la c kn w (n+1)
    residualRise cfg p s.levels t.levels + senderRefund cfg p s t ≤
      residualBalance cfg p t.levels frame - residualBalance cfg p s.levels s.switchFrame := by
  intro cfg p s t
  have hzero : s.switchFrame = 0 := (stored_levels dep la c hk w hR n).1 hi
  have htotal : totalDelay t.levels ≤ senderOpeningLimit cfg p s t :=
    sender_opening_le dep la c hk w n hi ht
  rw [residualRise, ite_eq_left hi, residualBalance, residualBalance, hzero,
    senderRefund, ite_eq_left (Bool.and_eq_true_iff.mpr ⟨hi, by
      rw [Bool.eq_false_iff.mpr ht]; rfl⟩), openingRefund]
  split
  next ha =>
    have hs := startupShare_of_abrupt cfg p ha
    rw [hs]
    change (1 - (1 : ℝ)) * _ + 0 ≤ R * smoothRoom p *
      ((frame / levelSwitchCooldown cfg kn : ℕ) : ℝ) -
      R * smoothRoom p * ((0 / levelSwitchCooldown cfg kn : ℕ) : ℝ)
    rw [sub_self, zero_mul, add_zero, Nat.zero_div, Nat.cast_zero, mul_zero, sub_zero]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (smoothRoom_nonneg dep la c hk))
      (Nat.cast_nonneg _)
  rw [List.isEmpty_iff.mp hi, balance_empty]
  let a := refillShare p
  let b := max 0 (1 - startupShare cfg p - a)
  have ha : 0 ≤ a := (refillShare_spec p (smoothRoom_nonneg dep la c hk) (drain_nonneg dep la c hk)).1
  have hnn : 0 ≤ totalDelay t.levels := by
    rw [totalDelay_eq]
    exact Finset.sum_nonneg fun r _ => ((stored_levels dep la c hk w hR (n+1)).2 r).1
  have hd : totalDelay t.levels ≤ delayBalance cfg p t.levels frame :=
    le_add_of_nonneg_right (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (descent_nonneg dep la c hk)) (Nat.cast_nonneg _))
  have hx := mul_le_mul (show 1 - startupShare cfg p - a ≤ b from le_max_right ..)
    htotal hnn (show 0 ≤ b from le_max_left ..)
  change (1 - startupShare cfg p) * totalDelay t.levels +
    b * ((R : ℝ) * kn.maxLat - senderOpeningLimit cfg p s t) ≤
    a * delayBalance cfg p t.levels frame + R * (b * kn.maxLat) - (a * 0 + 0)
  linarith only [hx, mul_le_mul_of_nonneg_left hd ha]

private theorem later_balance [WorldPrior ℝ] (n : ℕ) {u v : ℕ}
    (hs : (senderAt dep la c kn w n).levels.isEmpty ≠ true)
    (ht : (senderAt dep la c kn w (n+1)).levels.isEmpty ≠ true)
    (hsw : u + levelSwitchCooldown (AlgConfig.ofDeployment dep) kn ≤ v) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let s := senderAt dep la c kn w n
    let t := senderAt dep la c kn w (n+1)
    residualRise cfg p s.levels t.levels ≤
      residualBalance cfg p t.levels v - residualBalance cfg p s.levels u := by
  intro cfg p s t
  let k := levelSwitchCooldown cfg kn
  have hone : u / k + 1 ≤ v / k := by
    rw [← Nat.add_div_right _ (show 0 < k from Nat.succ_pos _)]
    exact Nat.div_le_div_right hsw
  have hcast := Nat.cast_le (α := ℝ) |>.mpr hone
  rw [Nat.cast_add, Nat.cast_one] at hcast
  rw [residualRise, ite_eq_right hs, residualBalance, residualBalance]
  split
  · have hpay := mul_le_mul_of_nonneg_left hcast
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) R) (smoothRoom_nonneg dep la c hk))
    rw [mul_add, mul_one, add_comm] at hpay
    exact le_sub_iff_add_le.mpr hpay
  have ha := (refillShare_spec p (smoothRoom_nonneg dep la c hk) (drain_nonneg dep la c hk)).1
  change refillShare p * (totalDelay t.levels - totalDelay s.levels + R * drainStep p) ≤
    refillShare p * delayBalance cfg p t.levels v + R * initialReserve cfg p -
    (refillShare p * delayBalance cfg p s.levels u + R * initialReserve cfg p)
  rw [add_sub_add_right_eq_sub, ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ ha
  have hpay := mul_le_mul_of_nonneg_left hcast
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) R) (drain_nonneg dep la c hk))
  have he : descentBudget cfg p = drainStep p := by
    unfold descentBudget
    exact ite_eq_right (by assumption)
  change _ ≤ totalDelay t.levels + R * descentBudget cfg p * ((v / k : ℕ) : ℝ) -
    (totalDelay s.levels + R * descentBudget cfg p * ((u / k : ℕ) : ℝ))
  rw [he]
  linarith only [hpay]

/-- The allowance used by the controller audit. An idle interval earns
no credit, even if many cooldowns elapse before the next actual switch. -/
def committedResidual [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (s t : AlgState H R ℝ) : ℝ :=
  if t.levels = s.levels then 0 else p.weights.missed * cfg.rate * senderResidualLimit cfg p s t

private theorem committedResidual_nonneg [WorldPrior ℝ] (hR : 0 < R) (n : ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let s := senderAt dep la c kn w n
    let t := senderAt dep la c kn w (n+1)
    0 ≤ committedResidual cfg p s t := by
  intro cfg p s t
  unfold committedResidual
  split
  · exact le_rfl
  next he =>
    have hc := (changed_committed cfg p s t hR (sender_step dep la c kn w n) he).1
    refine mul_nonneg (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le) ?_
    unfold senderResidualLimit residualLimit
    split
    next hi =>
      rw [residualRise, ite_eq_left hi, totalDelay_eq]
      have hnn := Finset.sum_nonneg (s := Finset.univ)
        fun r _ => ((stored_levels dep la c hk w hR (n+1)).2 r).1
      exact le_min (mul_nonneg (sub_nonneg.mpr (startupShare_bounds cfg p).2) hnn)
        (mul_nonneg (sub_nonneg.mpr (openingShare_bounds cfg p _).2) hnn)
    next hi =>
      refine le_min (le_trans ?_ (clipped_rises_le dep la c hk w hR n hc hi)) ?_
      · exact Finset.sum_nonneg fun _ _ => le_min (smoothRoom_nonneg dep la c hk) (le_max_left ..)
      · rw [riseAllowance_eq]
        refine Finset.sum_nonneg fun r _ => ?_
        split
        · split
          · exact mul_nonneg (sub_nonneg.mpr (initialShare_bounds cfg p).2) (le_max_left ..)
          · exact smoothRoom_nonneg dep la c hk
        · exact le_rfl

/-- The price shortfall is bounded by one allowance per change,
which in turn is bounded by the change in the cumulative balance. -/
theorem sender_unpriced_chain [population : WorldPrior ℝ] [TimingSupport population] (hR : 0 < R) (n : ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let s := senderAt dep la c kn w n
    let t := senderAt dep la c kn w (n+1)
    unpricedFill cfg p s.levels t.levels (postedFill cfg p s t) ≤ committedResidual cfg p s t ∧
    committedResidual cfg p s t ≤ (c.missed : ℝ) * dep.rate *
      (residualBalance cfg p t.levels t.switchFrame - residualBalance cfg p s.levels s.switchFrame) := by
  intro cfg p s t
  let m := (c.missed : ℝ) * dep.rate
  have hm : 0 ≤ m := mul_nonneg c.missed.coe_nonneg dep.rate_pos.le
  unfold committedResidual
  split
  next he =>
    have hp : 0 ≤ p.weights.missed * cfg.rate / p.knobs.ermRoundDur :=
      div_nonneg hm hk.ermRoundDur_pos.le
    have hz : addedDelay s.levels t.levels = 0 := by
      rw [he, addedDelay_eq]
      simp only [sub_self, max_self, Finset.sum_const_zero]
    have h : unpricedFill cfg p s.levels t.levels (postedFill cfg p s t) ≤ 0 := by
      change m * addedDelay s.levels t.levels - kn.ermRoundDur * postedFill cfg p s t ≤ 0
      rw [hz, mul_zero]
      exact sub_nonpos.mpr (mul_nonneg hk.ermRoundDur_pos.le (postedFill_nonneg cfg p s t hp))
    refine ⟨h, mul_nonneg hm (sub_nonneg.mpr ?_)⟩
    obtain ⟨hsw,hb⟩ := sender_addedDelay_le dep la c hk w hR n
    unfold residualBalance
    split
    · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.div_le_div_right hsw))
        (mul_nonneg (Nat.cast_nonneg _) (smoothRoom_nonneg dep la c hk))
    rw [hz,zero_add] at hb
    refine add_le_add (mul_le_mul_of_nonneg_left hb
      (refillShare_spec p (smoothRoom_nonneg dep la c hk) (drain_nonneg dep la c hk)).1) ?_
    rw [he]
  next he =>
    obtain ⟨hc,hnext⟩ := changed_committed cfg p s t hR (sender_step dep la c kn w n) he
    have ht : t.levels.isEmpty ≠ true := by
      have h := hc
      simp only [committed, Bool.and_eq_true, Bool.not_eq_true'] at h
      exact Bool.eq_false_iff.mp h.1
    refine ⟨sender_unpriced_commit_le_limit dep la c hk w hR n hc, mul_le_mul_of_nonneg_left
      ((senderResidualLimit_le cfg p s t).trans ?_) hm⟩
    by_cases hi : s.levels.isEmpty = true
    · exact (le_add_of_nonneg_right (senderRefund_nonneg cfg p s t)).trans
        (first_balance dep la c hk w hR n t.switchFrame hi ht)
    exact later_balance dep la c hk w n hi ht (hnext hi)

/-- The same allowance telescopes through all sender events, whether
they change the command or leave the levels fixed. -/
theorem sender_unpriced_le [population : WorldPrior ℝ] [TimingSupport population] (hR : 0 < R) (n : ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let s := senderAt dep la c kn w n
    let t := senderAt dep la c kn w (n+1)
    unpricedFill cfg p s.levels t.levels (postedFill cfg p s t) ≤
      (c.missed : ℝ) * dep.rate * (residualBalance cfg p t.levels t.switchFrame -
        residualBalance cfg p s.levels s.switchFrame) := by
  have h := sender_unpriced_chain dep la c hk w hR n
  exact h.1.trans h.2

omit hk [DecidableEq H] in
private theorem balance_one [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (lv : List (Fin R × ℝ)) :
    residualBalance cfg p lv (levelSwitchCooldown cfg p.knobs) =
      residualBalance cfg p lv 0 + R * residualStep cfg p := by
  let k := levelSwitchCooldown cfg p.knobs
  have hk0 : 0 < k := Nat.succ_pos _
  unfold residualBalance residualStep
  split
  · change (R : ℝ) * smoothRoom p * ((k / k : ℕ) : ℝ) =
      R * smoothRoom p * ((0 / k : ℕ) : ℝ) + R * smoothRoom p
    rw [Nat.div_self hk0, Nat.zero_div, Nat.cast_zero, Nat.cast_one, mul_one, mul_zero, zero_add]
  let b := if lv.isEmpty then 0 else (R : ℝ) * initialReserve cfg p
  change refillShare p * (totalDelay lv + R * descentBudget cfg p * ((k / k : ℕ) : ℝ)) + b =
    refillShare p * (totalDelay lv + R * descentBudget cfg p * ((0 / k : ℕ) : ℝ)) + b +
      R * (refillShare p * descentBudget cfg p)
  rw [Nat.div_self hk0, Nat.zero_div, Nat.cast_one, Nat.cast_zero]
  ring

/-- Remove the cooldown counter from the balance and pay for exactly
one step each time a noninitial command changes. -/
private theorem pay_revision [population : WorldPrior ℝ] [TimingSupport population] (hR : 0 < R) (n : ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let m := (c.missed : ℝ) * dep.rate
    let s := senderAt dep la c kn w n
    let t := senderAt dep la c kn w (n+1)
    committedResidual cfg p s t + m * senderRefund cfg p s t - R * (m * residualStep cfg p) * (revised s.levels t.levels).toNat ≤
      m * residualBalance cfg p t.levels 0 - m * residualBalance cfg p s.levels 0 := by
  intro cfg p m s t
  have hm : 0 ≤ m := mul_nonneg c.missed.coe_nonneg dep.rate_pos.le
  rw [← mul_sub]
  unfold committedResidual
  split
  next he => simp [he, senderRefund, revised]
  next he =>
    have ht : t.levels.isEmpty ≠ true := by
      have hc := (changed_committed cfg p s t hR (sender_step dep la c kn w n) he).1
      simp only [committed, Bool.and_eq_true, Bool.not_eq_true'] at hc
      exact Bool.eq_false_iff.mp hc.1
    change m * senderResidualLimit cfg p s t + m * senderRefund cfg p s t - _ ≤ _
    rw [← mul_add]
    refine le_trans (sub_le_sub (mul_le_mul_of_nonneg_left
      (add_le_add (senderResidualLimit_le cfg p s t) le_rfl) hm) le_rfl) ?_
    by_cases hi : s.levels.isEmpty = true
    · have hh := first_balance dep la c hk w hR n 0 hi ht
      dsimp only at hh
      rw [(stored_levels dep la c hk w hR n).1 hi] at hh
      simp only [revised, hi, Bool.not_true, Bool.false_and, Bool.toNat_false,
        Nat.cast_zero, mul_zero, sub_zero]
      exact mul_le_mul_of_nonneg_left hh hm
    let k := levelSwitchCooldown cfg p.knobs
    have hh := later_balance dep la c hk w n (u := 0) (v := k) hi ht (Nat.zero_add k).le
    dsimp only [k] at hh
    rw [balance_one] at hh
    have hr : revised s.levels t.levels = true := by
      simp only [revised, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne]
      exact ⟨Bool.eq_false_iff.mpr hi, Ne.symm he⟩
    rw [hr, Bool.toNat_true, Nat.cast_one, mul_one, senderRefund, ite_eq_right (by
      simp [Bool.eq_false_iff.mpr hi]), add_zero]
    change m * residualRise cfg p s.levels t.levels - _ ≤ _
    linarith only [mul_le_mul_of_nonneg_left hh hm]

/-- Number of changes after the first command, through the specified
source frame. A change can move any subset of speakers. -/
def revisionCount [WorldPrior ℝ] (kn : TightKnobs ℝ) (N lastFrame : ℕ) : ℕ :=
  let s := senderAt dep la c kn w
  ∑ n ∈ Finset.range N, if (s (n+1)).switchFrame ≤ lastFrame then
    (revised (s n).levels (s (n+1)).levels).toNat else 0

omit [DecidableEq H] in
theorem fillStep_bounds [WorldPrior ℝ] :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    0 ≤ fillStep cfg p ∧ fillStep cfg p ≤ descentBudget cfg p := by
  intro cfg p
  have hd := descent_nonneg dep la c hk
  have hs := add_pos_of_pos_of_nonneg hk.maxLat_pos hd
  exact ⟨mul_nonneg (div_nonneg hk.maxLat_pos.le hs.le) hd,
    mul_le_of_le_one_left hd ((div_le_one hs).mpr (le_add_of_nonneg_right hd))⟩

/-- Each speaker starts with zero credit. At the first command reserve
the part of the horizon which the linear price does not account for. -/
private def storedFill (l d : ℝ) (levels : List (Fin R × ℝ)) (r : Fin R) : ℝ :=
  if levels.isEmpty then 0 else l + l / (l+d) * (assocGet levels r 0 - l)

omit hk [DecidableEq H] in
private theorem fill_chord {l d x y : ℝ} (hl : 0 < l) (hd : 0 ≤ d)
    (hx : 0 ≤ x) (hy : y ≤ l) (hdrop : x ≤ y + d) :
    let a := l / (l+d)
    max 0 (y-x) - a*d ≤ (l + a*(y-l)) - (l + a*(x-l)) := by
  intro a
  have hs := add_pos_of_pos_of_nonneg hl hd
  have ha : 0 ≤ a := div_nonneg hl.le hs.le
  have hb : a ≤ 1 := (div_le_one hs).mpr (le_add_of_nonneg_right hd)
  have he : a*(l+d) = l := div_mul_cancel₀ _ hs.ne'
  refine sub_le_iff_le_add.mpr (max_le ?_ ?_)
  · linarith only [mul_le_mul_of_nonneg_left hdrop ha]
  · have h := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr ((sub_le_self y hx).trans hy))
    linarith only [h,he]

private theorem sender_fill_move [WorldPrior ℝ] (n : ℕ) (r : Fin R) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let s := senderAt dep la c kn w n
    let t := senderAt dep la c kn w (n+1)
    let store := storedFill (R := R) kn.maxLat (descentBudget cfg p)
    max 0 (assocGet t.levels r 0 - assocGet s.levels r 0) -
        fillStep cfg p * (revised s.levels t.levels).toNat ≤
      store t.levels r - store s.levels r := by
  intro cfg p s t store
  by_cases he : t.levels = s.levels
  · simp [he, revised]
  have hR := Nat.zero_lt_of_lt r.isLt
  have ht : t.levels.isEmpty ≠ true := by
    have hc := (changed_committed cfg p s t hR (sender_step dep la c kn w n) he).1
    simp only [committed, Bool.and_eq_true, Bool.not_eq_true'] at hc
    exact Bool.eq_false_iff.mp hc.1
  have hb := (stored_levels dep la c hk w hR (n+1)).2 r
  have hd : 0 ≤ descentBudget cfg p := descent_nonneg dep la c hk
  unfold store storedFill
  rw [ite_eq_right ht]
  by_cases hi : s.levels.isEmpty = true
  · have ho : assocGet s.levels r (0 : ℝ) = 0 := by rw [List.isEmpty_iff.mp hi]; rfl
    have hu : kn.maxLat / (kn.maxLat + descentBudget cfg p) ≤ 1 :=
      (div_le_one (add_pos_of_pos_of_nonneg hk.maxLat_pos hd)).mpr (le_add_of_nonneg_right hd)
    rw [ite_eq_left hi]
    simp only [revised, hi, Bool.not_true, Bool.false_and, Bool.toNat_false,
      Nat.cast_zero, mul_zero, sub_zero, ho]
    rw [max_eq_right (show 0 ≤ assocGet t.levels r 0 from hb.1)]
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hb.2)]
  have hr : revised s.levels t.levels = true := by
    simp only [revised, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne]
    exact ⟨Bool.eq_false_iff.mpr hi, Ne.symm he⟩
  have hx := sender_revision_drop_le dep la c hk w n r
  change assocGet s.levels r 0 ≤ assocGet t.levels r 0 +
    ((revised s.levels t.levels).toNat : ℝ) * descentBudget cfg p at hx
  rw [hr, Bool.toNat_true, Nat.cast_one, one_mul] at hx
  rw [ite_eq_right hi, hr, Bool.toNat_true, Nat.cast_one, mul_one]
  exact fill_chord hk.maxLat_pos hd ((stored_levels dep la c hk w hR n).2 r).1 hb.2 hx

/-- Count changes instead of all elapsed cooldowns. In addition, the
same speaker cannot refill and drain on one revision. This charges all
positive level changes including those paid at the decision. -/
theorem cumulativeFill_le_revisions [WorldPrior ℝ] (hR : 0 < R) (N F : ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    cumulativeFill dep la c w kn N F ≤ (R : ℝ) *
      (kn.maxLat + fillStep cfg p * revisionCount dep la c w kn N F) := by
  intro cfg p
  let s := senderAt dep la c kn w
  let d := descentBudget cfg p
  let store := storedFill (R := R) kn.maxLat d
  have hite (q : Prop) [Decidable q] (a b : ℝ) :
      (if q then a else 0) - (if q then b else 0) = if q then a-b else 0 := by
    split
    · rfl
    exact sub_self _
  rw [mul_add, ← mul_assoc (R : ℝ) (fillStep cfg p), ← sub_le_iff_le_add]
  dsimp only [cumulativeFill, revisionCount]
  rw [Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp only [Nat.cast_ite, Nat.cast_zero, mul_ite, mul_zero, hite]
  refine sum_through_frame (fun n => (s n).switchFrame)
    (fun n => addedDelay (s n).levels (s (n+1)).levels - R * fillStep cfg p *
      (revised (s n).levels (s (n+1)).levels).toNat)
    (fun n => ∑ r, store (s n).levels r) _ N F ?_ ?_ ?_
  · have he : s 0 = AlgState.init kn.latGrid := sender_initial dep la c w kn
    rw [he]
    exact ⟨rfl, Finset.sum_nonneg fun _ _ => le_rfl⟩
  · intro n _
    have hd : 0 ≤ d := descent_nonneg dep la c hk
    have ha := div_nonneg hk.maxLat_pos.le (add_nonneg hk.maxLat_pos.le hd)
    refine (Finset.sum_le_sum (g := fun _ => kn.maxLat) fun r _ => ?_).trans_eq ?_
    · unfold store storedFill
      split
      · exact hk.maxLat_pos.le
      · exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ha
          (sub_nonpos.mpr ((stored_levels dep la c hk w hR n).2 r).2))
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · intro n
    refine ⟨(sender_addedDelay_le dep la c hk w hR n).1, ?_⟩
    have h := Finset.sum_le_sum (s := Finset.univ) (fun r _ =>
      sender_fill_move dep la c hk w n r)
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc] at h
    rw [addedDelay_eq]
    exact h

omit [DecidableEq H] in
theorem bridgeLimit_pos [WorldPrior ℝ] :
    let p := tightParamsOfDeployment dep la c kn
    0 < bridgeLimit (AlgConfig.ofDeployment dep) p := by
  intro p
  let g := kn.lqrGateFrac * p.syncErrGate
  have hg : 0 ≤ g := mul_nonneg hk.lqrGateFrac_pos.le (tightParams_syncErrGate_nonneg dep la c hk)
  change 0 < g + g + (((maxRelSkewK : ℝ) / (1 - maxRelSkewK)) + kn.speedBound) / dep.rate
  rw [maxRelSkewK_real]
  exact add_pos_of_nonneg_of_pos (add_nonneg hg hg) (div_pos
    (add_pos_of_pos_of_nonneg (by norm_num) hk.speedBound_nonneg) dep.rate_pos)

omit [DecidableEq H] in
theorem bridge_den_pos [WorldPrior ℝ] :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    0 < bridgeLimit cfg p + descentBudget cfg p ∧ 0 ≤ descentBudget cfg p := by
  have hd := descent_nonneg dep la c hk
  exact ⟨add_pos_of_pos_of_nonneg (bridgeLimit_pos dep la c hk) hd,hd⟩

/-- Value one possible break for this change, even if the
receiver is already in a gap. Remove the round normalization once. -/
def committedBridge (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (a b : List (Fin R × ℝ)) : ℝ :=
  if revised a b then p.knobs.ermRoundDur * bridgePrice cfg p a (fun r => assocGet b r 0) else 0

omit hk [DecidableEq H] in
private theorem bridge_move {b d x y D t : ℝ} {rev : Bool} (ht : 0 < t) (hD : 0 ≤ D)
    (hp : 0 < b+d) (hdrop : x ≤ y + (rev.toNat : ℝ)*d) :
    let price := D/(b+d)
    (if rev then t * (if b < y-x then max 0 (D/t) else 0) else 0) -
      price*d*rev.toNat ≤ price*y - price*x := by
  intro price
  have h0 : 0 ≤ price := div_nonneg hD hp.le
  have hlow := mul_le_mul_of_nonneg_left hdrop h0
  split
  next hr =>
    split
    next h =>
      rw [hr, Bool.toNat_true, Nat.cast_one, mul_one, max_eq_right (div_nonneg hD ht.le),
        mul_div_cancel₀ _ ht.ne']
      have he : price * (b+d) = D := div_mul_cancel₀ _ hp.ne'
      linarith only [he,mul_le_mul_of_nonneg_left h.le h0]
    linarith only [hlow]
  linarith only [hlow]

private theorem sender_bridge_move [WorldPrior ℝ] (n : ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let d := descentBudget cfg p
    let price := (c.discontinuities : ℝ) / (bridgeLimit cfg p + d)
    let a := (senderAt dep la c kn w n).levels
    let b := (senderAt dep la c kn w (n+1)).levels
    committedBridge cfg p a b - R * (price*d) * (revised a b).toNat ≤
      price * totalDelay b - price * totalDelay a := by
  intro cfg p d price a b
  have hs := Finset.sum_le_sum (s := Finset.univ) fun r _ =>
    bridge_move hk.ermRoundDur_pos c.discontinuities.coe_nonneg
      (bridge_den_pos dep la c hk).1 (sender_revision_drop_le dep la c hk w n r)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    ← Finset.mul_sum, ← Finset.mul_sum] at hs
  rw [totalDelay_eq, totalDelay_eq]
  unfold committedBridge
  rw [bridgePrice_eq, Finset.mul_sum]
  unfold a b
  by_cases h : revised (senderAt dep la c kn w n).levels (senderAt dep la c kn w (n+1)).levels = true
  · simp only [h,↓reduceIte] at hs ⊢
    exact hs
  simp only [h, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero] at hs ⊢
  exact hs

/-- One round's break reserve per committed change, up to a source frame.
The opening schedule and repeated announcements cost zero here. -/
def cumulativeBridge [WorldPrior ℝ] (kn : TightKnobs ℝ) (N F : ℕ) : ℝ :=
  let cfg := AlgConfig.ofDeployment dep
  let p := tightParamsOfDeployment dep la c kn
  let s := senderAt dep la c kn w
  ∑ n ∈ Finset.range N, if (s (n+1)).switchFrame ≤ F then
    committedBridge cfg p (s n).levels (s (n+1)).levels else 0

/-- Each charged rise uses more than b of the finite delay range and
forgoes a possible decline of d. Telescope the stored delays, including
the initial rise in the potential but never in the charge. -/
theorem cumulativeBridge_le_revisions [WorldPrior ℝ] (hR : 0 < R) (N F : ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let d := descentBudget cfg p
    let price := (c.discontinuities : ℝ) / (bridgeLimit cfg p + d)
    cumulativeBridge dep la c w kn N F ≤ (R : ℝ) *
      (price * kn.maxLat + price * d * revisionCount dep la c w kn N F) := by
  intro cfg p d price
  let s := senderAt dep la c kn w
  have hite (q : Prop) [Decidable q] (a b : ℝ) :
      (if q then a else 0) - (if q then b else 0) = if q then a-b else 0 := by
    split
    · rfl
    exact sub_self _
  rw [mul_add, ← mul_assoc (R : ℝ) (price*d), ← sub_le_iff_le_add]
  dsimp only [cumulativeBridge, revisionCount]
  rw [Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp only [Nat.cast_ite, Nat.cast_zero, mul_ite, mul_zero, hite]
  refine sum_through_frame (fun n => (s n).switchFrame)
    (fun n => committedBridge cfg p (s n).levels (s (n+1)).levels - R * (price*d) *
      (revised (s n).levels (s (n+1)).levels).toNat)
    (fun n => price * totalDelay (s n).levels) _ N F ?_ ?_ ?_
  · have he : s 0 = AlgState.init kn.latGrid := sender_initial dep la c w kn
    rw [he]
    refine ⟨rfl,?_⟩
    change 0 ≤ price * totalDelay ([] : List (Fin R × ℝ))
    rw [totalDelay_eq]
    simp [assocGet]
  · intro n _
    rw [totalDelay_eq, Finset.mul_sum]
    have hp : 0 ≤ price := div_nonneg c.discontinuities.coe_nonneg (bridge_den_pos dep la c hk).1.le
    refine (Finset.sum_le_sum (g := fun _ => price * kn.maxLat) fun r _ =>
      mul_le_mul_of_nonneg_left ((stored_levels dep la c hk w hR n).2 r).2 hp).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · exact fun n => ⟨(sender_addedDelay_le dep la c hk w hR n).1,sender_bridge_move dep la c hk w n⟩

def cumulativeResidual [WorldPrior ℝ] (kn : TightKnobs ℝ) (N lastFrame : ℕ) : ℝ :=
  let cfg := AlgConfig.ofDeployment dep
  let p := tightParamsOfDeployment dep la c kn
  let s := senderAt dep la c kn w
  ∑ n ∈ Finset.range N, if (s (n+1)).switchFrame ≤ lastFrame then
    committedResidual cfg p (s n) (s (n+1)) else 0

/-- Weighted frames released from the opening reserve through this prefix. -/
def cumulativeRefund [WorldPrior ℝ] (kn : TightKnobs ℝ) (N lastFrame : ℕ) : ℝ :=
  let cfg := AlgConfig.ofDeployment dep
  let p := tightParamsOfDeployment dep la c kn
  let s := senderAt dep la c kn w
  ∑ n ∈ Finset.range N, if (s (n+1)).switchFrame ≤ lastFrame then
    c.missed * dep.rate * senderRefund cfg p (s n) (s (n+1)) else 0

omit hk in
theorem cumulativeRefund_nonneg [WorldPrior ℝ] (kn : TightKnobs ℝ) (N F : ℕ) :
    0 ≤ cumulativeRefund dep la c w kn N F := by
  refine Finset.sum_nonneg fun _ _ => ?_
  split
  · exact mul_nonneg (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le) (senderRefund_nonneg ..)
  exact le_rfl

theorem cumulativeResidual_nonneg [WorldPrior ℝ] (hR : 0 < R) (N F : ℕ) :
    0 ≤ cumulativeResidual dep la c w kn N F := by
  refine Finset.sum_nonneg fun n _ => ?_
  split
  · exact committedResidual_nonneg dep la c hk w hR n
  exact le_rfl

/-- Nominal weighted frames still owed after paying each price once. -/
def cumulativeUnpriced [WorldPrior ℝ] (kn : TightKnobs ℝ) (N lastFrame : ℕ) : ℝ :=
  let cfg := AlgConfig.ofDeployment dep
  let p := tightParamsOfDeployment dep la c kn
  let s := senderAt dep la c kn w
  ∑ n ∈ Finset.range N, if (s (n+1)).switchFrame ≤ lastFrame then
    unpricedFill cfg p (s n).levels (s (n+1)).levels (postedFill cfg p (s n) (s (n+1))) else 0

omit [DecidableEq H] in
private theorem residual_cap [WorldPrior ℝ] (levels : List (Fin R × ℝ)) (sw F : ℕ) (hs : sw ≤ F)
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
  have ha := (refillShare_spec p (smoothRoom_nonneg dep la c hk) (drain_nonneg dep la c hk)).1
  change refillShare p * delayBalance cfg p levels sw +
    (if levels.isEmpty then 0 else (R : ℝ) * initialReserve cfg p) ≤
    R * (refillShare p * fillCap cfg p F + initialReserve cfg p)
  rw [mul_add, mul_left_comm (R : ℝ)]
  refine add_le_add (mul_le_mul_of_nonneg_left (balance_cap dep la c hk levels sw F hs hle) ha) ?_
  split
  · exact mul_nonneg (Nat.cast_nonneg _) (initialReserve_nonneg dep la c hk)
  exact le_rfl

/-- No more than one revision per elapsed cooldown. The event horizon
may include arbitrarily many intervening clock or network events. -/
theorem revisionCount_le [WorldPrior ℝ] (hR : 0 < R) (N F : ℕ) :
    revisionCount dep la c w kn N F ≤ F / levelSwitchCooldown (AlgConfig.ofDeployment dep) kn := by
  let cfg := AlgConfig.ofDeployment dep
  let p := tightParamsOfDeployment dep la c kn
  let s := senderAt dep la c kn w
  let k := levelSwitchCooldown cfg kn
  let rev := fun n => (revised (s n).levels (s (n+1)).levels).toNat
  rw [← Nat.cast_le (α := ℝ)]
  unfold revisionCount
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]
  refine sum_through_frame (fun n => (s n).switchFrame) (fun n => rev n)
    (fun n => ((s n).switchFrame / k : ℕ)) _ N F ?_ ?_ ?_
  · have he : s 0 = AlgState.init kn.latGrid := sender_initial dep la c w kn
    rw [he]
    exact ⟨rfl, Nat.cast_nonneg _⟩
  · exact fun _ hn => Nat.cast_le.mpr (Nat.div_le_div_right hn)
  · intro n
    have hm := (sender_addedDelay_le dep la c hk w hR n).1
    refine ⟨hm, le_sub_iff_add_le.mpr ?_⟩
    rw [← Nat.cast_add, Nat.cast_le, add_comm]
    dsimp only [rev]
    cases he : revised (s n).levels (s (n+1)).levels
    · exact Nat.div_le_div_right hm
    simp only [revised, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at he
    have hl := (changed_committed cfg p (s n) (s (n+1)) hR
      (sender_step dep la c kn w n) (Ne.symm he.2)).2 (Bool.eq_false_iff.mp he.1)
    rw [Bool.toNat_true, ← Nat.add_div_right _ (show 0 < k from Nat.succ_pos _)]
    exact Nat.div_le_div_right hl

/-- The opening refund and all subsequent changes share one budget.
The initial state earns no refund and the ledger never resets. -/
theorem cumulativeResidual_add_refund_le [population : WorldPrior ℝ] [TimingSupport population] (hR : 0 < R) (N F : ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    cumulativeResidual dep la c w kn N F + cumulativeRefund dep la c w kn N F ≤
      R * revisionCap cfg p (revisionCount dep la c w kn N F) := by
  intro cfg p
  let due := cumulativeResidual dep la c w kn N F + cumulativeRefund dep la c w kn N F
  let s := senderAt dep la c kn w
  let m := (c.missed : ℝ) * dep.rate
  let fee := (R : ℝ) * (m * residualStep cfg p)
  have hm : 0 ≤ m := mul_nonneg c.missed.coe_nonneg dep.rate_pos.le
  change due ≤ R * (m * residualCap cfg p 0 + m * residualStep cfg p *
    (revisionCount dep la c w kn N F : ℝ))
  rw [mul_add, ← mul_assoc (R : ℝ) (m * residualStep cfg p), mul_left_comm (R : ℝ) m,
    ← sub_le_iff_le_add]
  dsimp only [due, cumulativeResidual, cumulativeRefund, revisionCount]
  rw [← Finset.sum_add_distrib, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hadd (q : Prop) [Decidable q] (a b : ℝ) :
      (if q then a else 0) + (if q then b else 0) = if q then a+b else 0 := by
    split
    · rfl
    exact add_zero _
  have hite (q : Prop) [Decidable q] (a b : ℝ) :
      (if q then a else 0) - (if q then b else 0) = if q then a-b else 0 := by
    split
    · rfl
    exact sub_self _
  simp only [Nat.cast_ite, Nat.cast_zero, mul_ite, mul_zero, hadd, hite]
  refine sum_through_frame (fun n => (s n).switchFrame)
    (fun n => committedResidual cfg p (s n) (s (n+1)) + m * senderRefund cfg p (s n) (s (n+1)) -
      fee * (revised (s n).levels (s (n+1)).levels).toNat)
    (fun n => m * residualBalance cfg p (s n).levels 0) _ N F ?_ ?_ ?_
  · have he : s 0 = AlgState.init kn.latGrid := sender_initial dep la c w kn
    rw [he]
    refine ⟨rfl, mul_nonneg hm ?_⟩
    change 0 ≤ residualBalance cfg p [] 0
    unfold residualBalance
    split
    · change 0 ≤ (R : ℝ) * smoothRoom p * ((0 / levelSwitchCooldown cfg kn : ℕ) : ℝ)
      simp only [Nat.zero_div, Nat.cast_zero, mul_zero, le_refl]
    change 0 ≤ refillShare p * delayBalance cfg p [] 0 + 0
    rw [balance_empty, mul_zero, add_zero]
  · exact fun n _ => mul_le_mul_of_nonneg_left (residual_cap dep la c hk _ 0 0 le_rfl
      (fun r => ((stored_levels dep la c hk w hR n).2 r).2)) hm
  · exact fun n => ⟨(sender_addedDelay_le dep la c hk w hR n).1, pay_revision dep la c hk w hR n⟩

/-- Actual unpaid fill, the sum over changes, and the deployment
allowance at that count. No feedback or delivery hypothesis is needed. -/
theorem cumulativeUnpriced_le_revisions [population : WorldPrior ℝ] [TimingSupport population] (hR : 0 < R) (N F : ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let due := cumulativeResidual dep la c w kn N F
    cumulativeUnpriced dep la c w kn N F ≤ due ∧
      due ≤ R * revisionCap cfg p (revisionCount dep la c w kn N F) := by
  intro cfg p due
  constructor
  · refine Finset.sum_le_sum fun n _ => ?_
    split
    · exact (sender_unpriced_chain dep la c hk w hR n).1
    exact le_rfl
  exact (le_add_of_nonneg_right (cumulativeRefund_nonneg dep la c w kn N F)).trans
    (cumulativeResidual_add_refund_le dep la c hk w hR N F)

omit hk [DecidableEq H] in
/-- The one-time allowance is the intercept. Every additional cooldown
contributes the same slope, including when the smooth range vanishes. -/
theorem residualCap_affine [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (F : ℕ) :
    residualCap cfg p F = residualStep cfg p * ((F / levelSwitchCooldown cfg p.knobs : ℕ) : ℝ)
        + residualCap cfg p 0 := by
  let k := levelSwitchCooldown cfg p.knobs
  unfold residualCap residualStep fillCap
  split
  · change smoothRoom p * ((F / k : ℕ) : ℝ) =
      smoothRoom p * ((F / k : ℕ) : ℝ) + smoothRoom p * ((0 / k : ℕ) : ℝ)
    rw [Nat.zero_div, Nat.cast_zero, mul_zero, add_zero]
  · change refillShare p * (p.knobs.maxLat + descentBudget cfg p * ((F / k : ℕ) : ℝ)) +
        initialReserve cfg p =
      refillShare p * descentBudget cfg p * ((F / k : ℕ) : ℝ) +
        (refillShare p * (p.knobs.maxLat + descentBudget cfg p * ((0 / k : ℕ) : ℝ)) +
          initialReserve cfg p)
    rw [Nat.zero_div, Nat.cast_zero]
    ring

omit [DecidableEq H] in
theorem residualCap_zero_nonneg [WorldPrior ℝ] :
    0 ≤ residualCap (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn) 0 := by
  unfold residualCap
  split
  · exact mul_nonneg (smoothRoom_nonneg dep la c hk) (Nat.cast_nonneg _)
  exact add_nonneg (mul_nonneg (refillShare_spec _ (smoothRoom_nonneg dep la c hk)
    (drain_nonneg dep la c hk)).1 (add_nonneg hk.maxLat_pos.le
      (mul_nonneg (descent_nonneg dep la c hk) (Nat.cast_nonneg _))))
    (initialReserve_nonneg dep la c hk)

omit [DecidableEq H] in
theorem residualStep_nonneg [WorldPrior ℝ] :
    0 ≤ residualStep (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn) := by
  unfold residualStep
  split
  · exact smoothRoom_nonneg dep la c hk
  exact mul_nonneg (refillShare_spec _ (smoothRoom_nonneg dep la c hk)
    (drain_nonneg dep la c hk)).1 (descent_nonneg dep la c hk)

/-- Pricing the realized changes never costs more than exhausting
the cooldown allowance, on every draw and at every prefix. -/
theorem revisionCap_le [WorldPrior ℝ] (hR : 0 < R) (N F : ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    revisionCap cfg p (revisionCount dep la c w kn N F) ≤
      (c.missed : ℝ) * dep.rate * residualCap cfg p F := by
  intro cfg p
  let m := (c.missed : ℝ) * dep.rate
  have hm : 0 ≤ m := mul_nonneg c.missed.coe_nonneg dep.rate_pos.le
  have hc := Nat.cast_le (α := ℝ) |>.mpr (revisionCount_le dep la c hk w hR N F)
  change m * residualCap cfg p 0 + m * residualStep cfg p * (revisionCount dep la c w kn N F : ℝ)
    ≤ m * residualCap cfg p F
  rw [residualCap_affine cfg p F, mul_add, add_comm, ← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left hc
    (mul_nonneg hm (residualStep_nonneg dep la c hk))) le_rfl

theorem cumulativeUnpriced_le [population : WorldPrior ℝ] [TimingSupport population] (hR : 0 < R) (N F : ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    cumulativeUnpriced dep la c w kn N F ≤
      (c.missed : ℝ) * dep.rate * (R * residualCap cfg p F) := by
  intro cfg p
  obtain ⟨hu,hb⟩ := cumulativeUnpriced_le_revisions dep la c hk w hR N F
  refine (hu.trans hb).trans ?_
  rw [mul_left_comm _ (R : ℝ)]
  exact mul_le_mul_of_nonneg_left (revisionCap_le dep la c hk w hR N F) (Nat.cast_nonneg _)

/-- Source-block membership, independently of the tenure used by
`DeliveryComparison.gap`. An earlier commitment can serve part of this
window without causing the same buffer rise a second time. -/
def committedFill [WorldPrior ℝ] (kn : TightKnobs ℝ) (lo hi N n : ℕ) (j : Fin R → ℕ) : ℝ × ℝ :=
  let s := senderAt dep la c kn w n
  let t := senderAt dep la c kn w (n+1)
  if committed s t ∧ lo ≤ s.capCount ∧ s.capCount < hi then
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let d := deliveryComparison dep la c kn w lo hi N n j
    let increase := delayBalance cfg p t.levels t.switchFrame - delayBalance cfg p s.levels s.switchFrame
    let residual := senderResidualLimit cfg p s t
    (c.missed * dep.rate * addedDelay s.levels t.levels,
      fillAllowance cfg p increase residual d.switchCap d.hold)
  else (0,0)

/-- Bound gross commanded fill once per commitment, using the smaller
of the total delay balance and the budget after paying for holding. -/
theorem committedFill_le [WorldPrior ℝ] (hR : 0 < R) (lo hi N n : ℕ) (j : Fin R → ℕ) :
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
  next hc =>
    have hp : postedFill cfg p s t ≤ d.switchCap - d.hold :=
      (deliveryComparison_buffer dep la c kn w lo hi N n j).symm.trans_le
        (deliveryComparison_price_le dep la c kn w hk lo hi N n j)
    refine le_min (mul_le_mul_of_nonneg_left
      (le_sub_iff_add_le.mpr (sender_addedDelay_le dep la c hk w hR n).2) hm) ?_
    have hu : m * addedDelay s.levels t.levels - kn.ermRoundDur * postedFill cfg p s t ≤
        m * senderResidualLimit cfg p s t :=
      sender_unpriced_commit_le_limit dep la c hk w hR n hc.1
    exact (sub_le_iff_le_add'.mp hu).trans
      (add_le_add (mul_le_mul_of_nonneg_left hp hk.ermRoundDur_pos.le) le_rfl)
  exact le_rfl

end Buffer

/-- Full-prior delivery comparison with actual nominal increases of
the stored commands. The grid gap is averaged over the served block
range. Gross fill is in weighted frames, divided by elapsed seconds
and speaker count. This is a sender comparison, with no claim that
nominal frames bound playback losses. -/
theorem unified_deliveryComparison_withFill_le [population : WorldPrior ℝ] [TimingSupport population] (dep : Deployment H R) (la : ℕ+) (c : Weights)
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

/-- Charge only actual changes of level over any interval, including
a warm interval with a positive opening balance. This keeps the first
fill at the selected levels and drops unused cooldowns. -/
theorem unified_unpricedFill_chain [population : WorldPrior ℝ] [TimingSupport population] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (hR : 0 < R)
    (start count : UnifiedSpace H R → ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let s := fun (ω : UnifiedSpace H R) (n : ℕ) =>
      senderAt dep la c kn (unifiedWorld dep ω) (start ω + n)
    let balance := fun ω n => (c.missed : ℝ) * dep.rate *
      residualBalance cfg p (s ω n).levels (s ω n).switchFrame
    let allowance := ∫⁻ ω, ENNReal.ofReal (∑ n ∈ Finset.range (count ω),
      committedResidual cfg p (s ω n) (s ω (n+1))) ∂unifiedMeasure
    (∫⁻ ω, ENNReal.ofReal (∑ n ∈ Finset.range (count ω), unpricedFill cfg p
      (s ω n).levels (s ω (n+1)).levels (postedFill cfg p (s ω n) (s ω (n+1)))) ∂unifiedMeasure) ≤
        allowance ∧ allowance ≤ ∫⁻ ω, ENNReal.ofReal (balance ω (count ω) - balance ω 0) ∂unifiedMeasure := by
  intro cfg p s balance allowance
  constructor
  · refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun n _ => ?_)
    exact (sender_unpriced_chain dep la c hk (unifiedWorld dep ω) hR (start ω + n)).1
  refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
  refine (Finset.sum_le_sum (g := fun n => balance ω (n+1) - balance ω n) fun n _ => ?_).trans_eq
    (Finset.sum_range_sub _ _)
  have h := (sender_unpriced_chain dep la c hk (unifiedWorld dep ω) hR (start ω + n)).2
  rw [mul_sub] at h
  exact h

/-- The endpoint balance alone also bounds the unpriced part of the fill. -/
theorem unified_unpricedFill_le [population : WorldPrior ℝ] [TimingSupport population] (dep : Deployment H R) (la : ℕ+) (c : Weights)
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
  have h := unified_unpricedFill_chain dep la c hk hR start count
  exact h.1.trans h.2

/-- Full-prior nominal fill allowance in weighted frames per speaker,
including all floor-induced increases and arbitrarily many events.
Receiver mutes and skips are accounted for separately. -/
theorem unified_cumulativeFill_le [population : WorldPrior ℝ] [TimingSupport population] (dep : Deployment H R) (la : ℕ+) (c : Weights)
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
theorem unified_cumulativeUnpriced_le [population : WorldPrior ℝ] [TimingSupport population] (dep : Deployment H R) (la : ℕ+) (c : Weights)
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

omit [DecidableEq H] in
/-- For limited descent the recurring delay is U D / (U + D).
Abrupt moves are paid in full, leaving only the smooth range U. -/
theorem residualStep_eq [WorldPrior ℝ] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let u := smoothRoom p
    let d := drainStep p
    residualStep cfg p = if allowDownwardJump cfg p then u else u * d / (u + d) := by
  intro cfg p u d
  unfold residualStep descentBudget
  split
  · rfl
  change refillShare p * d = u * d / (u + d)
  dsimp only [refillShare]
  split
  · change u / (u + d) * d = _
    ring
  next h =>
    have hu : u = 0 := le_antisymm (le_of_not_gt
      (of_decide_eq_false (Bool.eq_false_iff.mpr h) : ¬ (0 : ℝ) < u))
      (smoothRoom_nonneg dep la c hk)
    change 0 * d = _
    rw [hu,zero_mul,zero_div]

/-- Expected changes per second on the full prior, with no restriction
on the event horizon or how often the measured feedback changes. -/
def revisionRate [population : WorldPrior ℝ] [TimingSupport population] (dep : Deployment H R) (la : ℕ+) (c : Weights) (kn : TightKnobs ℝ)
    (N : Time → UnifiedSpace H R → ℕ) : ℝ≥0∞ :=
  longRun fun T => ∫⁻ ω, ENNReal.ofReal
    (revisionCount dep la c (unifiedWorld dep ω) kn (N T ω) ⌊T * dep.rate⌋₊) ∂unifiedMeasure

theorem revisionRate_le [population : WorldPrior ℝ] [TimingSupport population] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (hR : 0 < R)
    (N : Time → UnifiedSpace H R → ℕ) :
    revisionRate dep la c kn N ≤
      ENNReal.ofReal (dep.rate / levelSwitchCooldown (AlgConfig.ofDeployment dep) kn) := by
  let k := levelSwitchCooldown (AlgConfig.ofDeployment dep) kn
  have hkpos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  apply Unisono.Spec.longRun_le (C := 0) ENNReal.zero_ne_top 0
  intro T ht
  rw [add_zero, ← ENNReal.ofReal_mul' ht]
  let f := ⌊T * dep.rate⌋₊
  have hn : ((f / k : ℕ) : ℝ) ≤ dep.rate / k * T := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hkpos, mul_comm dep.rate]
    have hv := Nat.cast_le (α := ℝ) |>.mpr (Nat.div_mul_le_self f k)
    rw [Nat.cast_mul] at hv
    exact hv.trans (Nat.floor_le (mul_nonneg ht dep.rate_pos.le))
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal (dep.rate / k * T))
    fun ω => ENNReal.ofReal_le_ofReal ?_).trans_eq ?_
  · exact (Nat.cast_le.mpr (revisionCount_le dep la c hk (unifiedWorld dep ω) hR (N T ω) f)).trans hn
  · rw [lintegral_const, measure_univ, mul_one]

theorem cumulativeFill_charge_le [WorldPrior ℝ] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (w : World H R) (hR : 0 < R) (N F : ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let price := (c.missed : ℝ) * dep.rate
    let fee := price * fillStep cfg p
    ENNReal.ofReal (price * cumulativeFill dep la c w kn N F / R) ≤
      ENNReal.ofReal (price * kn.maxLat) +
        ENNReal.ofReal fee * ENNReal.ofReal (revisionCount dep la c w kn N F) := by
  intro cfg p price fee
  have hm : 0 ≤ price := mul_nonneg c.missed.coe_nonneg dep.rate_pos.le
  have hf : 0 ≤ fee := mul_nonneg hm (fillStep_bounds dep la c hk).1
  rw [← ENNReal.ofReal_mul hf]
  refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
  rw [div_le_iff₀ (Nat.cast_pos.mpr hR)]
  have hb := cumulativeFill_le_revisions dep la c hk w hR N F
  refine (mul_le_mul_of_nonneg_left hb hm).trans_eq ?_
  unfold fee
  ring

/-- The nominal frame cost of all positive commands, per speaker, through
a fixed source frame. The event horizon may depend on the entire path. -/
theorem fill_revision_prefix_le [population : WorldPrior ℝ] [TimingSupport population] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (hR : 0 < R)
    (N : UnifiedSpace H R → ℕ) (F : ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let price := (c.missed : ℝ) * dep.rate
    let fee := price * fillStep cfg p
    let count := fun ω => ENNReal.ofReal (revisionCount dep la c (unifiedWorld dep ω) kn (N ω) F)
    (∫⁻ ω, ENNReal.ofReal (price * cumulativeFill dep la c (unifiedWorld dep ω) kn (N ω) F / R)
      ∂unifiedMeasure) ≤ ENNReal.ofReal (price * kn.maxLat) +
        ENNReal.ofReal fee * ∫⁻ ω, count ω ∂unifiedMeasure := by
  intro cfg p price fee count
  let initial := price * kn.maxLat
  refine (lintegral_mono (g := fun ω => ENNReal.ofReal initial + ENNReal.ofReal fee * count ω)
    fun ω => cumulativeFill_charge_le dep la c hk (unifiedWorld dep ω) hR (N ω) F).trans_eq ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- The per-speaker allowance charges the opening once and each
subsequent revision once, for any path-dependent event horizon. -/
theorem revision_prefix_refund_le [population : WorldPrior ℝ] [TimingSupport population] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (hR : 0 < R)
    (N : UnifiedSpace H R → ℕ) (F : ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let price := (c.missed : ℝ) * dep.rate
    let fee := price * residualStep cfg p
    let count := fun ω => ENNReal.ofReal (revisionCount dep la c (unifiedWorld dep ω) kn (N ω) F)
    (∫⁻ ω, ENNReal.ofReal ((cumulativeResidual dep la c (unifiedWorld dep ω) kn (N ω) F +
      cumulativeRefund dep la c (unifiedWorld dep ω) kn (N ω) F) / R)
      ∂unifiedMeasure) ≤ ENNReal.ofReal (price * residualCap cfg p 0) +
        ENNReal.ofReal fee * ∫⁻ ω, count ω ∂unifiedMeasure := by
  intro cfg p price fee count
  let initial := price * residualCap cfg p 0
  have hr : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hf : 0 ≤ fee := mul_nonneg (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)
    (residualStep_nonneg dep la c hk)
  refine (lintegral_mono (g := fun ω => ENNReal.ofReal initial + ENNReal.ofReal fee * count ω)
    fun ω => ?_).trans_eq ?_
  · let w := unifiedWorld dep ω
    have hb := cumulativeResidual_add_refund_le dep la c hk w hR (N ω) F
    change _ ≤ ENNReal.ofReal initial +
      ENNReal.ofReal fee * ENNReal.ofReal (revisionCount dep la c w kn (N ω) F)
    rw [← ENNReal.ofReal_mul hf]
    refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
    rw [div_le_iff₀ hr, mul_comm _ (R : ℝ)]
    exact hb
  · rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

theorem revision_prefix_le [population : WorldPrior ℝ] [TimingSupport population] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (hR : 0 < R)
    (N : UnifiedSpace H R → ℕ) (F : ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let price := (c.missed : ℝ) * dep.rate
    let fee := price * residualStep cfg p
    let count := fun ω => ENNReal.ofReal (revisionCount dep la c (unifiedWorld dep ω) kn (N ω) F)
    (∫⁻ ω, ENNReal.ofReal (cumulativeResidual dep la c (unifiedWorld dep ω) kn (N ω) F / R)
      ∂unifiedMeasure) ≤ ENNReal.ofReal (price * residualCap cfg p 0) +
        ENNReal.ofReal fee * ∫⁻ ω, count ω ∂unifiedMeasure := by
  intro cfg p price fee count
  refine le_trans ?_ (revision_prefix_refund_le dep la c hk hR N F)
  exact lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (le_add_of_nonneg_right (cumulativeRefund_nonneg dep la c (unifiedWorld dep ω) kn (N ω) F))
    (Nat.cast_nonneg _))

/-- Full-prior cost per speaker of nominal fill left unpaid. The initial
allowance vanishes. Only changes after the first command contribute to
the recurring price. The last inequality recovers the cooldown ceiling. -/
theorem unified_cumulativeUnpriced_longRun_chain [population : WorldPrior ℝ] [TimingSupport population] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (hR : 0 < R)
    (N : Time → UnifiedSpace H R → ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    let fee := (c.missed : ℝ) * dep.rate * residualStep cfg p
    let changes := ENNReal.ofReal fee * revisionRate dep la c kn N
    let allowance := longRun fun T => ∫⁻ ω, ENNReal.ofReal
      (cumulativeResidual dep la c (unifiedWorld dep ω) kn (N T ω) ⌊T * dep.rate⌋₊ / R)
      ∂unifiedMeasure
    longRun (fun T => ∫⁻ ω, ENNReal.ofReal
      (cumulativeUnpriced dep la c (unifiedWorld dep ω) kn (N T ω) ⌊T * dep.rate⌋₊ / R)
      ∂unifiedMeasure) ≤ allowance ∧
      allowance ≤ changes ∧ changes ≤ ENNReal.ofReal (residualRate cfg p) := by
  intro cfg p fee changes allowance
  have hf : 0 ≤ fee := mul_nonneg (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)
    (residualStep_nonneg dep la c hk)
  refine ⟨?_, ?_, ?_⟩
  · unfold allowance longRun
    refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun T =>
      ENNReal.div_le_div_right (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_) _)
    exact div_le_div_of_nonneg_right
      (cumulativeUnpriced_le_revisions dep la c hk (unifiedWorld dep ω) hR (N T ω) _).1
      (Nat.cast_nonneg _)
  · let initial := (c.missed : ℝ) * dep.rate * residualCap cfg p 0
    unfold changes revisionRate allowance
    exact longRun_le_mul_add (C := ENNReal.ofReal initial) ENNReal.ofReal_ne_top fee.toNNReal
      (fun T => revision_prefix_le dep la c hk hR (N T) ⌊T * dep.rate⌋₊)
  · refine (mul_le_mul_right (revisionRate_le dep la c hk hR N) (ENNReal.ofReal fee)).trans_eq ?_
    rw [← ENNReal.ofReal_mul hf]
    apply congrArg ENNReal.ofReal
    let m := (c.missed : ℝ) * dep.rate
    let k := levelSwitchCooldown cfg kn
    change m * residualStep cfg p * (dep.rate / k) = m * dep.rate / k * residualStep cfg p
    ring

/-- Full-prior long-run cost of the unpaid part of nominal sender fill
per speaker. Use the evaluator's score horizon in nominal source frames.
The event horizon may depend on the entire trajectory. This is one term
in the delivery comparison, not an estimate of actual playback losses. -/
theorem unified_cumulativeUnpriced_longRun_le [population : WorldPrior ℝ] [TimingSupport population] (dep : Deployment H R) (la : ℕ+) (c : Weights)
    {kn : TightKnobs ℝ} (hk : TightKnobsValid kn) (hR : 0 < R)
    (N : Time → UnifiedSpace H R → ℕ) :
    let cfg := AlgConfig.ofDeployment dep
    let p := tightParamsOfDeployment dep la c kn
    longRun (fun T => ∫⁻ ω, ENNReal.ofReal
      (cumulativeUnpriced dep la c (unifiedWorld dep ω) kn (N T ω) ⌊T * dep.rate⌋₊ / R)
      ∂unifiedMeasure) ≤ ENNReal.ofReal (residualRate cfg p) := by
  obtain ⟨hu,hb,hc⟩ := unified_cumulativeUnpriced_longRun_chain dep la c hk hR N
  exact (hu.trans hb).trans hc

end Unisono.Solutions.Tight
