-- SPDX-License-Identifier: AGPL-3.0-only
module

public import Unisono.Solutions.Adaptive.UnifiedTightDelivery
public import Unisono.Solutions.Adaptive.UnifiedTightRenewal
public import Unisono.Solutions.Adaptive.UnifiedTightWindowKernel

/-!
# Comparing delay decisions on the reported window

The empirical miss difference between two grid points is the mass in one
interval. The forecast can move that difference by at most one prior weight.
We compare the forecast with reports at the same price, then restore the
exact difference to the raw fractions before comparing arrival windows.
The opening bound limits the first command by the mass still
available above each deadline. Neither calculation assumes that the
forecast describes future deliveries.
-/

@[expose] public noncomputable section

set_option linter.concreteInstances false

namespace Unisono.Solutions.Tight

open Unisono.Spec Unisono.Spec.UnifiedWorld
open Finset Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel

variable {H : Type} {R : ℕ}

/-! ## How closely the integral prices the remaining revisions -/

section Descent

/-- Price a single revision at the residual delay above its reference. -/
def revisionCost (l q z : ℝ) : ℝ := z * (l + q * z)

theorem revisionCost_mono {l q x y : ℝ} (hl : 0 ≤ l) (hq : 0 ≤ q)
    (hx : 0 ≤ x) (h : x ≤ y) : revisionCost l q x ≤ revisionCost l q y :=
  mul_le_mul h (add_le_add le_rfl (mul_le_mul_of_nonneg_left h hq))
    (add_nonneg hl (mul_nonneg hq hx)) (hx.trans h)

private theorem descentArea_step {l q d x : ℝ}
    (hl : 0 ≤ l) (hq : 0 ≤ q) (hd : 0 ≤ d) (hx : 0 ≤ x) :
    let y := max 0 (x - d)
    revisionCost l q y * d + descentArea l q y ≤ descentArea l q x ∧
      descentArea l q x ≤ revisionCost l q x * d + descentArea l q y := by
  intro y
  by_cases he : d ≤ x
  · rw [show y = x - d from max_eq_right (sub_nonneg.mpr he)]
    have a := mul_nonneg (mul_self_nonneg d) hl
    have b := mul_nonneg (mul_nonneg (mul_self_nonneg d) hq) (sub_nonneg.mpr he)
    have c := mul_nonneg (mul_nonneg (mul_self_nonneg d) hq) hd
    unfold revisionCost descentArea
    constructor <;> linarith only [a,b,c]
  rw [show y = 0 from max_eq_left (sub_nonpos.mpr (le_of_not_ge he))]
  have h := mul_le_mul_of_nonneg_left (le_of_not_ge he)
    (show 0 ≤ revisionCost l q x from mul_nonneg hx (add_nonneg hl (mul_nonneg hq hx)))
  have ha := descentArea_nonneg hl hq hx
  unfold revisionCost descentArea at *
  constructor
  · linarith only [ha]
  · linarith only [h, mul_nonneg (mul_self_nonneg x) hl,
      mul_nonneg (mul_self_nonneg x) (mul_nonneg hq hx)]

/-- The two endpoint prices sandwich the change in the capped reserve.
Even a stalled descent is covered without dividing by zero. -/
theorem carryTail_step {b l q d x : ℝ}
    (hl : 0 ≤ l) (hq : 0 ≤ q) (hd : 0 ≤ d) (hx : 0 ≤ x) :
    let y := max 0 (x - d)
    carryTail b l q d x ≤ revisionCost l q x + carryTail b l q d y ∧
      min b (revisionCost l q y + carryTail b l q d y) ≤ carryTail b l q d x := by
  intro y
  have hc : 0 ≤ revisionCost l q x := mul_nonneg hx (add_nonneg hl (mul_nonneg hq hx))
  rw [carryTail_eq, carryTail_eq]
  by_cases hp : 0 < d
  · rw [ite_eq_left hp, ite_eq_left hp]
    obtain ⟨h₁,h₂⟩ := descentArea_step hl hq hd hx
    constructor
    · rw [← min_add_add_left]
      refine le_min ((min_le_left ..).trans (le_add_of_nonneg_left hc))
        (min_le_of_right_le ((div_le_iff₀ hp).mpr ?_))
      rw [add_mul, div_mul_cancel₀ _ hp.ne']
      exact h₂
    · refine le_min (min_le_left ..) (min_le_of_right_le ?_)
      refine (add_le_add le_rfl (min_le_right ..)).trans ((le_div_iff₀ hp).mpr ?_)
      rw [add_mul, div_mul_cancel₀ _ hp.ne']
      exact h₁
  have h0 : d = 0 := le_antisymm (le_of_not_gt hp) hd
  rw [show y = x by rw [show y = max 0 (x-d) from rfl, h0, sub_zero, max_eq_right hx],
    ite_eq_right hp]
  refine ⟨le_add_of_nonneg_left hc, ?_⟩
  split
  · exact min_le_left ..
  next ha =>
    refine min_le_of_right_le (add_le_of_nonpos_left ?_)
    by_cases hz : x = 0
    · rw [hz, revisionCost, zero_mul]
    have hxx := mul_pos (hx.lt_of_ne (Ne.symm hz)) (hx.lt_of_ne (Ne.symm hz))
    apply le_of_mul_le_mul_left _ (hx.lt_of_ne (Ne.symm hz))
    unfold revisionCost
    unfold descentArea at ha
    linarith only [le_of_not_gt ha, mul_nonneg hxx.le hl]

private theorem reserve_sum {b : ℝ} (f a : ℕ → ℝ)
    (hn : ∀ i, 0 ≤ f i) (h : ∀ i, a i ≤ f i + a (i+1) ∧
      min b (f (i+1) + a (i+1)) ≤ a i) (n : ℕ) :
    a 0 ≤ (∑ i ∈ range n, f i) + a n ∧
      min b ((∑ i ∈ range n, f i) + f n + a n) ≤ f 0 + a 0 := by
  induction n with
  | zero =>
    rw [sum_range_zero, zero_add, zero_add]
    exact ⟨le_rfl, min_le_right ..⟩
  | succ n ih =>
    rw [sum_range_succ, add_assoc (∑ i ∈ range n, f i) (f n) (a _),
      add_assoc _ (f (n+1)) (a (n+1))]
    refine ⟨ih.1.trans (add_le_add le_rfl (h n).1), le_trans ?_ ih.2⟩
    refine le_min (min_le_left ..) ?_
    have hp := add_nonneg (sum_nonneg (fun i _ => hn i) (s := range n)) (hn n)
    refine le_trans ?_ (add_le_add le_rfl (h n).2)
    rw [← min_add_add_left]
    exact le_min ((min_le_left ..).trans (le_add_of_nonneg_left hp)) (min_le_right ..)

/-- Residual delay above the smooth discount, starting at the first omitted
revision. The gap between the capped discrete charge and the integral is at most
one such revision. An unfinished descent keeps its residual reserve. -/
theorem beyondWindow_bounds (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (rise : ℝ) (n : ℕ) :
    let k := max 1 p.knobs.ermWindow + 1
    let z := fun i => retainedRise p (rise - discountRoom p) (k + i)
    let l := max 0 p.weights.latency
    let q := max 0 p.weights.tracking
    let b := max 0 (p.weights.missed * cfg.rate)
    let a := carryTail b l q (max 0 (drainStep p)) (z n)
    let s := ∑ i ∈ range n, revisionCost l q (z i)
    beyondWindow cfg p rise ≤ s + a ∧
      min b (s + a) ≤ beyondWindow cfg p rise + revisionCost l q (z 0) := by
  intro k z l q b a s
  let d := max 0 (drainStep p)
  have hd : 0 ≤ d := le_max_left ..
  have hz (i : ℕ) : 0 ≤ z i := le_max_left ..
  have hs (i : ℕ) : z (i+1) = max 0 (z i - d) := by
    change max 0 (rise - discountRoom p - ((k + i + 1 : ℕ) : ℝ) * d) =
      max 0 (max 0 (rise - discountRoom p - ((k + i : ℕ) : ℝ) * d) - d)
    rw [Nat.cast_add (k+i), Nat.cast_one, add_mul, one_mul, ← sub_sub,
      ← max_sub_sub_right, ← max_assoc, max_eq_left (sub_nonpos.mpr hd)]
  have hl : 0 ≤ l := le_max_left ..
  have hq : 0 ≤ q := le_max_left ..
  have h := reserve_sum (b := b) (fun i => revisionCost l q (z i))
    (fun i => carryTail b l q d (z i))
    (fun i => mul_nonneg (hz i) (add_nonneg hl (mul_nonneg hq (hz i)))) (fun i => by
      rw [hs i]
      exact carryTail_step hl hq hd (hz i)) n
  refine ⟨h.1, ?_⟩
  rw [add_comm (beyondWindow ..)]
  exact le_trans (min_le_min le_rfl (add_le_add
    (le_add_of_nonneg_right (mul_nonneg (hz n) (add_nonneg hl (mul_nonneg hq (hz n)))))
    le_rfl)) h.2

end Descent

variable [DecidableEq H]

/-- At this sender state, changing the level or the time of the next
announcement cannot admit a blocked receiver. A new RTT can change the state. -/
theorem coldSyncBlocked_no_ready (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (s : AlgState H R ℝ) (r : Fin R) (st : AlgSpeakerStats ℝ)
    (hb : coldSyncBlocked cfg p s.edges r st = true) (now : ℝ) :
    (syncInfoFor p s (cfg.host r) now).ready = false := by
  simp only [coldSyncBlocked, Bool.and_eq_true] at hb
  unfold syncInfoFor
  cases h : lookupEdge s.edges (cfg.host r) with
  | none => rfl
  | some e =>
    rw [h] at hb
    have hlt : p.syncBudget <
        ((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) * e.minRtt :=
      of_decide_eq_true hb.2
    norm_num at hlt
    apply Bool.eq_false_iff.mpr
    intro hy
    dsimp only at hy
    simp only [Bool.and_eq_true] at hy
    have hr := rtt_le_of_sync_radius hy.1.2
    linarith only [hr, hlt]

def windowBadBlocks (st : AlgSpeakerStats ℝ) (j : ℕ) : ℕ :=
  st.total - min st.total (∑ i ∈ Finset.range (j + 1), st.counts.getD i 0)

/-- Miss fraction before adding the forecast. Empty windows contribute zero. -/
def observedMiss (st : AlgSpeakerStats ℝ) (j : ℕ) : ℝ :=
  (windowBadBlocks st j : ℝ) / st.total

/-- Fraction of the effective sample size contributed by the forecast. -/
def priorShare [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (r : Fin R) (st : AlgSpeakerStats ℝ) : ℝ :=
  let k := max 1 (forecastBlocks cfg p r st.total)
  (k : ℝ) / ((st.total + k : ℕ) : ℝ)

private theorem interval_shift [population : WorldPrior ℝ] [TimingSupport population] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (r : Fin R) (st : AlgSpeakerStats ℝ)
    (hmax : 0 < p.knobs.maxLat) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ max 1 p.knobs.latGrid) :
    let q := speakerMissRisk cfg p edges r st
    |(q.getD i 1 - q.getD j 1) - (observedMiss st i - observedMiss st j)| ≤ priorShare cfg p r st := by
  intro q
  let pred := modelMissRisk cfg p edges r st
  have hbad : windowBadBlocks st j ≤ windowBadBlocks st i := by
    unfold windowBadBlocks
    exact Nat.sub_le_sub_left (min_le_min_left _ (Finset.sum_le_sum_of_subset
      (Finset.range_mono (Nat.succ_le_succ hij)))) _
  have hcap : windowBadBlocks st i - windowBadBlocks st j ≤ st.total :=
    (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  have hpred : 0 ≤ pred i - pred j :=
    sub_nonneg.mpr (modelMissRisk_antitone cfg p edges r st hmax hij)
  have hpred' : pred i - pred j ≤ priorShare cfg p r st :=
    (sub_le_self _ (modelMissRisk_nonneg cfg p edges r st j)).trans
      (modelMissRisk_le cfg p edges r st i)
  have h := (missMixture_bounds _ _ _ hcap
    (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) _ hpred hpred').2.2
  rw [Nat.cast_sub hbad, sub_div, sub_div] at h
  dsimp only [q, observedMiss]
  rw [speakerMissRisk_getD_eq cfg p edges r st (hij.trans hj),
      speakerMissRisk_getD_eq cfg p edges r st hj, add_sub_add_comm]
  exact h

theorem speakerMissRisk_difference [population : WorldPrior ℝ] [TimingSupport population] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (r : Fin R) (st : AlgSpeakerStats ℝ)
    (hmax : 0 < p.knobs.maxLat) {i j : ℕ} (hi : i ≤ max 1 p.knobs.latGrid)
    (hj : j ≤ max 1 p.knobs.latGrid) :
    let q := speakerMissRisk cfg p edges r st
    observedMiss st i - observedMiss st j ≤ q.getD i 1 - q.getD j 1 + priorShare cfg p r st := by
  intro q
  rcases le_total i j with h | h
  · have hl := (abs_le.mp (interval_shift cfg p edges r st hmax h hj)).1
    linarith only [hl]
  · have hu := (abs_le.mp (interval_shift cfg p edges r st hmax h hi)).2
    linarith only [hu]

/-- The native evaluator and the comparison theorem use the same miss fraction,
including the conventions for lost blocks and empty windows. -/
theorem rawTable_getD (g : ℕ) (s : AlgSpeakerStats ℝ) {i : ℕ} (hi : i ≤ max 1 g) :
    (rawTable g s).getD i 1 = observedMiss s i := by
  have hsum (n : ℕ) : ((List.range n).map fun j => s.counts.getD j 0).sum =
      ∑ j ∈ Finset.range n, s.counts.getD j 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
      simp only [List.map_singleton, List.sum_singleton]
  unfold rawTable
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using Nat.lt_succ_of_le hi),
      Option.getD_some, List.getElem_map, List.getElem_range, hsum]
  change (windowBadBlocks s i : ℝ) / ((max 1 s.total : ℕ) : ℝ) = _
  unfold observedMiss
  by_cases hz : s.total = 0
  · simp [windowBadBlocks, hz]
  · rw [max_eq_right (Nat.pos_of_ne_zero hz)]

/-- A table change is additive even for commands on the fractional
descent floor. The minimizing synchronization anchor can be kept. -/
theorem score_table_sub_floor [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (tgt : ℝ)
    (s t : Fin R → List ℝ) (lv : Fin R → ℝ) (hs : 0 ≤ p.weights.sync) :
    let pen := p.weights.missed * cfg.rate
    evalBayesErmScore cfg p s tgt lv - evalBayesErmScore cfg p t tgt lv =
      ∑ r, pen * ((s r).getD (gridFloorIdx (max 1 p.knobs.latGrid) p.knobs.maxLat (lv r)) 1 - (t r).getD (gridFloorIdx (max 1 p.knobs.latGrid) p.knobs.maxLat (lv r)) 1) := by
  intro pen
  obtain ⟨a, ha, ea, sa⟩ := evalBayesErmScore_floor_eq cfg p s tgt lv hs
  obtain ⟨b, hb, eb, sb⟩ := evalBayesErmScore_floor_eq cfg p t tgt lv hs
  apply le_antisymm
  · refine (sub_le_sub (sa b hb) eb.ge).trans_eq ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by rw [add_sub_add_left_eq_sub, mul_sub]
  · refine le_trans ?_ (sub_le_sub ea.ge (sb a ha))
    rw [← Finset.sum_sub_distrib]
    exact le_of_eq (Finset.sum_congr rfl fun _ _ => by rw [add_sub_add_left_eq_sub, mul_sub])

/-- Changing the table leaves the minimization over the sync anchor unchanged.
Only the coefficient at the actual level of each speaker enters the change. -/
theorem score_table_sub [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (tgt : ℝ)
    (s t : Fin R → List ℝ) (lv : Fin R → ℝ) {i : Fin R → ℕ}
    (hi : ∀ r, lv r = gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat (i r) ∧
      i r ≤ max 1 p.knobs.latGrid) (hmax : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) :
    let pen := p.weights.missed * cfg.rate
    evalBayesErmScore cfg p s tgt lv - evalBayesErmScore cfg p t tgt lv =
      ∑ r, pen * ((s r).getD (i r) 1 - (t r).getD (i r) 1) := by
  have hf (r : Fin R) : gridFloorIdx (max 1 p.knobs.latGrid) p.knobs.maxLat (lv r) = i r := by
    rw [(hi r).1]
    exact gridFloorIdx_gridPoint hmax (hi r).2
  simpa only [hf] using score_table_sub_floor cfg p tgt s t lv hs

/-- Forecast and hindsight use one minimizer, with no distributional
conditions on the table or on the chronology of the observations. -/
theorem table_min_le [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (q : Fin R → List ℝ) (tgt : ℝ)
    (lv : Fin R → ℝ) {i : Fin R → ℕ}
    (hi : ∀ r, lv r = gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat (i r) ∧
      i r ≤ max 1 p.knobs.latGrid) (hmax : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) :
    evalBayesErmScore cfg p q tgt (chooseTableLevels cfg p q tgt) ≤
      evalBayesErmScore cfg p q tgt lv := by
  obtain ⟨a, ha, ea, _⟩ := evalBayesErmScore_grid_eq cfg p q tgt hi hmax hs
  rw [ea]
  refine (chooseTableLevels_le_any_grid cfg p q tgt ha (fun r => (hi r).2) hmax hs).trans_eq ?_
  exact Finset.sum_congr rfl fun r _ => by rw [(hi r).1]

/-- Every admissible raw vector on the sender's quadratic grid. -/
def gridCommands (p : DerivedParams ℝ) (R : ℕ) : Set (Fin R → ℝ) :=
  {x | ∃ j : Fin R → ℕ, ∀ r,
    x r = gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat (j r) ∧ j r ≤ max 1 p.knobs.latGrid}

/-- Sorting two commands coordinatewise keeps every coordinate on
the same grid. In particular this allows ties and repeated indices. -/
theorem gridCommands_pair (p : DerivedParams ℝ) (x y : Fin R → ℝ) (hm : 0 < p.knobs.maxLat)
    (hx : x ∈ gridCommands p R) (hy : y ∈ gridCommands p R) :
    x ⊓ y ∈ gridCommands p R ∧ x ⊔ y ∈ gridCommands p R := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  have h := drain_grid_mono p hm.le
  refine ⟨⟨fun r => min (i r) (j r), fun r => ?_⟩,⟨fun r => max (i r) (j r), fun r => ?_⟩⟩
  · change min (x r) (y r) = _ ∧ _
    rw [(hi r).1, (hj r).1]
    exact ⟨h.map_min.symm, (min_le_left ..).trans (hi r).2⟩
  · change max (x r) (y r) = _ ∧ _
    rw [(hi r).1, (hj r).1]
    exact ⟨h.map_max.symm, max_le (hi r).2 (hj r).2⟩

omit [DecidableEq H] in
/-- Each coordinate of the projection is monotone in its own command
and independent of all other commands at this decision. -/
theorem projectOffer_pair [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (prev : List (Fin R × ℝ)) (x y : Fin R → ℝ) :
    let P := projectOffer cfg p prev
    P (x ⊓ y) = P x ⊓ P y ∧ P (x ⊔ y) = P x ⊔ P y := by
  dsimp only [projectOffer]
  split
  · exact ⟨rfl,rfl⟩
  have h (r : Fin R) : Monotone (fun z : ℝ => max z (gridSnap p (drainFloor p prev r))) :=
    fun _ _ h => max_le_max h le_rfl
  exact ⟨funext fun r => (h r).map_min, funext fun r => (h r).map_max⟩

/-- The projected score is submodular for *any* table of receipts or
forecasts. Per-speaker terms are merely permuted. The common anchor is
reoptimized after sorting the two commands. -/
theorem projectedScore_submodular [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (prev : List (Fin R × ℝ)) (q : Fin R → List ℝ) (tgt : ℝ)
    (x y : Fin R → ℝ) (hx : x ∈ gridCommands p R) (hy : y ∈ gridCommands p R)
    (hm : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) :
    let P := projectOffer cfg p prev
    let D := fun z => evalBayesErmScore cfg p q tgt (P z)
    D (x ⊓ y) + D (x ⊔ y) ≤ D x + D y := by
  intro P D
  let w := p.weights
  let pen := w.missed * cfg.rate
  let f := fun r z => w.latency * z + w.tracking * (z - tgt)^2 +
    pen * (q r).getD (gridFloorIdx (max 1 p.knobs.latGrid) p.knobs.maxLat z) 1
  have parts (z) (hz : z ∈ gridCommands p R) :
      D z = gridSpread p (P z) + ∑ r, f r (P z r) := by
    obtain ⟨_,h⟩ := hz
    obtain ⟨j,hj⟩ := projectOffer_grid_mem cfg p prev z h
    refine (evalBayesErmScore_split cfg p q tgt hj hm hs).trans (congrArg (_ + ·) ?_)
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [f, P]
    rw [(hj r).1, gridFloorIdx_gridPoint hm (hj r).2]
  obtain ⟨hl,hh⟩ := gridCommands_pair p x y hm hx hy
  obtain ⟨lo,hi⟩ : P (x ⊓ y) = P x ⊓ P y ∧ P (x ⊔ y) = P x ⊔ P y :=
    projectOffer_pair cfg p prev x y
  rw [parts _ hl, parts _ hh, parts _ hx, parts _ hy, lo, hi, add_add_add_comm,
      add_add_add_comm (gridSpread p (P x)), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine add_le_add (gridSpread_submodular p _ _ hm.le hs) (le_of_eq ?_)
  refine Finset.sum_congr rfl fun r _ => ?_
  change f r (min (P x r) (P y r)) + f r (max (P x r) (P y r)) = _
  rcases le_total (P x r) (P y r) with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, add_comm]

/-- A single certificate for both the unrestricted proposals and the
cap family. The index map is checked against the live projection before
any use of the score table. -/
private theorem projected_minimum [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (prev : List (Fin R × ℝ)) (q : Fin R → List ℝ) (tgt : ℝ)
    (raw : (Fin R → ℕ) → Fin R → ℝ) (idx : Fin R → ℕ → ℕ)
    (hm : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync)
    (proj : ∀ k : Fin R → ℕ, (∀ r, k r ≤ max 1 p.knobs.latGrid) → ∀ r,
      projectOffer cfg p prev (raw k) r =
        gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat (idx r (k r)) ∧
        idx r (k r) ≤ max 1 p.knobs.latGrid) :
    let x := chooseIndexedLevels cfg p q tgt idx
    let score := evalBayesErmScore cfg p q tgt
    let choices := raw '' {k | ∀ r, k r ≤ max 1 p.knobs.latGrid}
    x ∈ projectOffer cfg p prev '' choices ∧
      ∀ y ∈ choices, score x ≤ score (projectOffer cfg p prev y) := by
  intro x score choices
  let g := max 1 p.knobs.latGrid
  have hi (r j) (hj : j ≤ g) : idx r j ≤ g := (proj (fun _ => j) (fun _ => hj) r).2
  obtain ⟨j,hj,h⟩ := chooseIndexedLevels_spec cfg p q tgt idx hi hm hs
  constructor
  · have hb (r) : j r ≤ g := (hj r).2
    exact ⟨_, ⟨j,hb,rfl⟩, funext fun r => (proj j hb r).1.trans (hj r).1.symm⟩
  rintro _ ⟨k,hk,rfl⟩
  obtain ⟨a,ha,e,_⟩ := evalBayesErmScore_grid_eq cfg p q tgt
    (jLv := fun r => idx r (k r)) (proj k hk) hm hs
  refine (h a ha k hk).trans_eq (Eq.trans ?_ e.symm)
  exact Finset.sum_congr rfl fun r _ => by rw [(proj k hk r).1]

/-- The constrained search attains the least score in the image of
the full grid under the actual limiter. This holds for an arbitrary
table, including forecasts and subsequent physical receipts. -/
theorem chooseReachable_minimum [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (prev : List (Fin R × ℝ)) (q : Fin R → List ℝ) (tgt : ℝ)
    (hm : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) :
    let x := chooseReachable cfg p prev q tgt
    let score := evalBayesErmScore cfg p q tgt
    x ∈ projectOffer cfg p prev '' gridCommands p R ∧
      ∀ y ∈ gridCommands p R, score x ≤ score (projectOffer cfg p prev y) := by
  intro x score
  let g := max 1 p.knobs.latGrid
  let pt := gridPoint g p.knobs.maxLat
  let raw := fun (k : Fin R → ℕ) r => pt (k r)
  have e : gridCommands p R = raw '' {k | ∀ r, k r ≤ g} := by
    ext y
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨j, fun r => (hj r).2, funext fun r => (hj r).1.symm⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨j, fun r => ⟨rfl,hj r⟩⟩
  rw [e]
  exact projected_minimum cfg p prev q tgt raw (reachableIndex cfg p prev) hm hs
    (fun k hk => reachableIndex_grid cfg p prev hm (raw k) (j := k) fun r => ⟨rfl,hk r⟩)

/-- Hindsight cannot gain from the limiter. Every feasible choice
remains on the same grid, even when a floor is fractional. -/
theorem table_min_le_reachable [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (prev : List (Fin R × ℝ)) (q : Fin R → List ℝ) (tgt : ℝ)
    (hm : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) :
    let score := evalBayesErmScore cfg p q tgt
    score (chooseTableLevels cfg p q tgt) ≤ score (chooseReachable cfg p prev q tgt) := by
  intro score
  obtain ⟨y, ⟨_,hy⟩, he⟩ := (chooseReachable_minimum cfg p prev q tgt hm hs).1
  obtain ⟨_,hg⟩ := projectOffer_grid_mem cfg p prev y hy
  rw [← he]
  exact table_min_le cfg p q tgt _ hg hm hs

/-- The forecast minimizer is no worse than an arbitrary alternative, including
the minimizer of a subsequently revealed delivery table. -/
theorem forecast_min_le [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ) (win : Fin R → AlgSpeakerStats ℝ)
    (lv : Fin R → ℝ) {i : Fin R → ℕ}
    (hi : ∀ r, lv r = gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat (i r) ∧
      i r ≤ max 1 p.knobs.latGrid) (hmax : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) :
    let q := fun r => speakerMissFactor cfg p edges tgt r (win r)
    evalBayesErmScore cfg p q tgt (chooseBayesErm cfg p edges tgt win) ≤
      evalBayesErmScore cfg p q tgt lv :=
  table_min_le cfg p (fun r => speakerMissFactor cfg p edges tgt r (win r)) tgt lv hi hmax hs

/-- A change in the fraction of blocks between two grid deadlines.
This can have either sign, even when the second window has more losses. -/
def intervalChange (before after : AlgSpeakerStats ℝ) (i j : ℕ) : ℝ :=
  (observedMiss after i - observedMiss after j) -
    (observedMiss before i - observedMiss before j)

def gridPenalty (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) : ℝ :=
  p.weights.missed * cfg.rate

private theorem score_gap_change [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (tgt : ℝ)
    (s t : Fin R → List ℝ) (x y : Fin R → ℝ) {i j : Fin R → ℕ}
    (hi : ∀ r, x r = gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat (i r) ∧
      i r ≤ max 1 p.knobs.latGrid)
    (hj : ∀ r, y r = gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat (j r) ∧
      j r ≤ max 1 p.knobs.latGrid) (hmax : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) :
    let score := fun u => evalBayesErmScore cfg p u tgt
    (score s x - score s y) - (score t x - score t y) =
      ∑ r, gridPenalty cfg p * (((s r).getD (i r) 1 - (s r).getD (j r) 1) -
        ((t r).getD (i r) 1 - (t r).getD (j r) 1)) := by
  dsimp only
  rw [sub_sub_sub_comm, score_table_sub cfg p tgt s t x hi hmax hs,
    score_table_sub cfg p tgt s t y hj hmax hs, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← mul_sub, sub_sub_sub_comm]
  rfl

/-! ## How much can a longer deadline improve the result? -/

/-- All grid changes that only increase the applied deadlines. -/
def laterCommands (p : DerivedParams ℝ) (x : Fin R → ℝ) : Set (Fin R → ℝ) :=
  {z | z ∈ gridCommands p R ∧ x ≤ z}

omit [DecidableEq H] in
private theorem waitingPeak_spec (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (before after : List ℝ) (i : ℕ) (hi : i ≤ max 1 p.knobs.latGrid) :
    let e := intervalMovement cfg p before after i
    let peak := waitingPeak cfg p before after i
    ∃ j, i ≤ j ∧ j ≤ max 1 p.knobs.latGrid ∧ e j = peak ∧
      ∀ k ≤ max 1 p.knobs.latGrid, e (max i k) ≤ peak := by
  intro e peak
  let price := fun j => -(e (max i j))
  obtain ⟨ha,he,h⟩ := cheapestCap_spec (max 1 p.knobs.latGrid) price
  refine ⟨_,le_max_left _ _,max_le hi ha,?_,fun k hk => ?_⟩
  · change _ = -(cheapestCap (max 1 p.knobs.latGrid) price).2
    rw [he]
    exact (neg_neg _).symm
  · exact (neg_neg _).symm.trans_le (neg_le_neg (h k hk))

omit [DecidableEq H] in
/-- This is the least uniform upper bound on missed-delivery
underprediction for upward moves. Each speaker can independently
attain its worst interval, even when the score has a shared anchor. -/
theorem waitingEnvelope_greatest (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (before after : Fin R → List ℝ) (x : Fin R → ℝ)
    (hx : x ∈ gridCommands p R) (hm : 0 < p.knobs.maxLat) :
    IsGreatest (waitingError cfg p before after x '' laterCommands p x)
      (waitingEnvelope cfg p before after x) := by
  obtain ⟨i,hi⟩ := hx
  let g := max 1 p.knobs.latGrid
  let pt := gridPoint g p.knobs.maxLat
  have hidx (r) : gridFloorIdx g p.knobs.maxLat (x r) = i r := by
    rw [(hi r).1, gridFloorIdx_gridPoint hm (hi r).2]
  choose j hlo hhi he hbound using fun r =>
    waitingPeak_spec cfg p (before r) (after r) (i r) (hi r).2
  have hmono := drain_grid_mono p hm.le
  constructor
  · refine ⟨fun r => pt (j r), ⟨⟨j,fun r => ⟨rfl,hhi r⟩⟩,fun r =>
      (hi r).1.trans_le (hmono (hlo r))⟩,?_⟩
    unfold waitingError waitingEnvelope
    rw [foldl_sum_finRange, foldl_sum_finRange]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hidx, gridFloorIdx_gridPoint hm (hhi r)]
    exact he r
  rintro _ ⟨z,⟨⟨k,hk⟩,hle⟩,rfl⟩
  unfold waitingError waitingEnvelope
  rw [foldl_sum_finRange, foldl_sum_finRange]
  refine Finset.sum_le_sum fun r _ => ?_
  have ez : z r = pt (max (i r) (k r)) := by
    exact (max_eq_right (hle r)).symm.trans
      ((congrArg₂ max (hi r).1 (hk r).1).trans hmono.map_max.symm)
  rw [hidx, ez, gridFloorIdx_gridPoint hm (max_le (hi r).2 (hk r).2)]
  exact hbound r (k r) (hk r).2

/-- Subtract the scores at both endpoints. Timing, tracking and the
two optimized anchors cancel exactly across delivery tables. -/
theorem waitingError_eq [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (before after : Fin R → List ℝ) (tgt : ℝ) (x z : Fin R → ℝ)
    (hx : x ∈ gridCommands p R) (hz : z ∈ gridCommands p R)
    (hm : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) :
    let D := evalBayesErmScore cfg p after tgt
    let F := evalBayesErmScore cfg p before tgt
    D x - D z - (F x - F z) = waitingError cfg p before after x z := by
  intro D F
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hz
  refine (score_gap_change cfg p tgt after before x z hi hj hm hs).trans ?_
  unfold waitingError
  rw [foldl_sum_finRange]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [(hi r).1, (hj r).1, gridFloorIdx_gridPoint hm (hi r).2, gridFloorIdx_gridPoint hm (hj r).2]
  rfl

theorem chooseTableLevels_grid [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (q : Fin R → List ℝ) (tgt : ℝ) (hm : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) :
    chooseTableLevels cfg p q tgt ∈ gridCommands p R := by
  obtain ⟨j,hj,_⟩ := chooseIndexedLevels_spec cfg p q tgt (fun _ k => k)
    (fun _ _ h => h) hm hs
  exact ⟨j,hj⟩

omit [DecidableEq H] in
private theorem projectOffer_fix [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (prev : List (Fin R × ℝ)) {x z : Fin R → ℝ}
    (h : projectOffer cfg p prev x ≤ z) : projectOffer cfg p prev z = z := by
  unfold projectOffer at h ⊢
  split at h <;> rename_i ht
  · rw [ite_eq_left ht]
  rw [ite_eq_right ht]
  exact funext fun r => max_eq_left ((le_max_right ..).trans (h r))

/-- A reachable forecast optimum can always be obtained by raising
deadlines alone. Sorting the full-grid and reachable optima preserves
feasibility on the high side. The low side cannot beat the free optimum. -/
theorem forecastRefit_greatest [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (prev : List (Fin R × ℝ)) (q : Fin R → List ℝ) (tgt : ℝ)
    (hm : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) :
    let b := chooseTableLevels cfg p q tgt
    let x := projectOffer cfg p prev b
    let F := evalBayesErmScore cfg p q tgt
    IsGreatest ((fun z => F x - F z) '' laterCommands p x)
      (forecastRefit cfg p prev q tgt b) := by
  intro b x F
  let v := chooseReachable cfg p prev q tgt
  obtain ⟨⟨y,⟨_,hy⟩,ey⟩,hmin⟩ := chooseReachable_minimum cfg p prev q tgt hm hs
  have hv : v ∈ gridCommands p R := by
    rw [show v = projectOffer cfg p prev y from ey.symm]
    exact projectOffer_grid_mem cfg p prev y hy
  have hb : b ∈ gridCommands p R := chooseTableLevels_grid cfg p q tgt hm hs
  have order (z) (hz : z ∈ laterCommands p x) : F v ≤ F z := by
    exact (hmin z hz.1).trans_eq (congrArg F (projectOffer_fix cfg p prev hz.2))
  have value : forecastRefit cfg p prev q tgt b = F x - F v := by
    simp only [forecastRefit, evalBayesErmScoreList_eq]
    split
    next h =>
      have h₁ : F x ≤ F b := of_decide_eq_true h
      have h₂ : F b ≤ F v := table_min_le_reachable cfg p prev q tgt hm hs
      exact (sub_eq_zero.mpr (le_antisymm (h₁.trans h₂) (hmin b hb))).symm
    · rfl
  rw [value]
  refine ⟨?_,?_⟩
  · obtain ⟨⟨_,hl⟩,hh⟩ := gridCommands_pair p b v hm hb hv
    have hz : b ⊔ v ∈ laterCommands p x := by
      refine ⟨hh,?_⟩
      change projectOffer cfg p prev b ≤ b ⊔ chooseReachable cfg p prev q tgt
      rw [← ey]
      unfold projectOffer
      split
      · exact le_sup_left
      · exact fun r => max_le (le_max_left ..) ((le_max_right ..).trans (le_max_right ..))
    have hlo : F b ≤ F (b ⊓ v) := table_min_le cfg p q tgt _ hl hm hs
    have hp : F (b ⊓ v) + F (b ⊔ v) ≤ F b + F v :=
      projectedScore_submodular cfg p [] q tgt b v hb hv hm hs
    have he : F (b ⊔ v) = F v := le_antisymm (by linarith only [hlo,hp]) (order _ hz)
    exact ⟨_,hz,congrArg (F x - ·) he⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact sub_le_sub le_rfl (order _ hz)

private theorem waiting_price_balance [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (rows : Fin R → List ℝ) (tgt : ℝ) (x z : Fin R → ℝ)
    (hx : x ∈ gridCommands p R) (hz : z ∈ gridCommands p R)
    (hm : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) :
    let D := evalBayesErmScore cfg p rows tgt
    D x - D z + gridSpread p z = gridSpread p x +
      ∑ r, -(floorPrice p tgt (x r) (z r) - retainedDelivery cfg p (rows r) (x r) (z r)) := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hz
  dsimp only
  rw [evalBayesErmScore_split cfg p rows tgt hi hm hs,
    evalBayesErmScore_split cfg p rows tgt hj hm hs, add_sub_add_comm, add_right_comm,
    sub_add_cancel, ← Finset.sum_sub_distrib]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun r _ => ?_)
  have e : retainedDelivery cfg p (rows r) (x r) (z r) =
      gridPenalty cfg p * ((rows r).getD (i r) 1 - (rows r).getD (j r) 1) := by
    dsimp only [retainedDelivery]
    rw [(hi r).1, (hj r).1, gridFloorIdx_gridPoint hm (hi r).2, gridFloorIdx_gridPoint hm (hj r).2]
    rfl
  rw [e]
  have hp : floorPrice p tgt (x r) (z r) = (z r - x r) * (p.weights.latency +
      p.weights.tracking * (z r + x r - (tgt + tgt))) := rfl
  rw [hp, gridPenalty]
  ring

/-- The priced bound is attained when only the final synchronization
cost is waived. It keeps the actual initial anchor cost, and subtracts
latency and tracking prices before optimizing each extra delay. -/
theorem pricedWaiting_greatest [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (rows : Fin R → List ℝ) (tgt : ℝ) (x : Fin R → ℝ)
    (hx : x ∈ gridCommands p R) (hm : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) :
    let D := evalBayesErmScore cfg p rows tgt
    IsGreatest ((fun z => D x - D z + gridSpread p z) '' laterCommands p x)
      (pricedWaiting cfg p rows tgt x) := by
  intro D
  let g := max 1 p.knobs.latGrid
  let pt := gridPoint g p.knobs.maxLat
  let price := fun r y => floorPrice p tgt (x r) y - retainedDelivery cfg p (rows r) (x r) y
  let f := fun r k => price r (max (x r) (pt k))
  let j := fun r => (cheapestCap g (f r)).1
  have h (r) := cheapestCap_spec g (f r)
  have cost : pricedWaiting cfg p rows tgt x =
      gridSpread p x + ∑ r, -(cheapestCap g (f r)).2 := by
    dsimp only [pricedWaiting]
    rw [foldl_sum_finRange]
    rfl
  rw [cost]
  constructor
  · let z := fun r => max (x r) (pt (j r))
    have hz : z ∈ gridCommands p R := by
      obtain ⟨i,hi⟩ := hx
      refine ⟨fun r => max (i r) (j r),fun r => ?_⟩
      exact ⟨(congrArg (fun a => max a (pt (j r))) (hi r).1).trans
        (drain_grid_mono p hm.le).map_max.symm,max_le (hi r).2 (h r).1⟩
    refine ⟨z,⟨hz,fun _ => le_max_left ..⟩,?_⟩
    exact (waiting_price_balance cfg p rows tgt x z hx hz hm hs).trans
      (congrArg (_ + ·) (Finset.sum_congr rfl fun r _ => congrArg Neg.neg (h r).2.1.symm))
  rintro _ ⟨z,⟨hz,hle⟩,rfl⟩
  refine (waiting_price_balance cfg p rows tgt x z hx hz hm hs).trans_le ?_
  refine add_le_add le_rfl (Finset.sum_le_sum fun r _ => neg_le_neg ?_)
  obtain ⟨k,hk⟩ := hz
  have e : max (x r) (pt (k r)) = z r := (congrArg (max (x r)) (hk r).1.symm).trans (max_eq_right (hle r))
  exact ((h r).2.2 _ (hk r).2).trans_eq (congrArg (price r) e)

/-- The first charge adds the two attainable maxima on the same set.
The second keeps the timing price of each move. Pay the smaller bound
at each decision, before summing over commitments. -/
theorem waitingGain_le [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (prev : List (Fin R × ℝ)) (q receipts : Fin R → List ℝ) (tgt : ℝ)
    (hm : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) :
    let b := chooseTableLevels cfg p q tgt
    let x := projectOffer cfg p prev b
    let D := evalBayesErmScore cfg p receipts tgt
    ∀ z ∈ laterCommands p x, D x - D z ≤ (waitingCost cfg p prev q receipts tgt b).bound := by
  intro b x D z hz
  obtain ⟨j,hj⟩ := chooseTableLevels_grid cfg p q tgt hm hs
  have hx : x ∈ gridCommands p R := projectOffer_grid_mem cfg p prev b (jRaw := j) hj
  let F := evalBayesErmScore cfg p q tgt
  have h : D x - D z = (F x - F z) + waitingError cfg p q receipts x z :=
    sub_eq_iff_eq_add'.mp (waitingError_eq cfg p q receipts tgt x z hx hz.1 hm hs)
  have hp := pricedWaiting_greatest cfg p receipts tgt x hx hm hs
  refine le_min ?_ ((le_add_of_nonneg_right (gridSpread_nonneg p z hs)).trans (hp.2 ⟨z,hz,rfl⟩))
  rw [h]
  exact add_le_add ((forecastRefit_greatest cfg p prev q tgt hm hs).2 ⟨z,hz,rfl⟩)
    ((waitingEnvelope_greatest cfg p q receipts x hx hm).2 ⟨z,hz,rfl⟩)

/-- Search the entire upper part of the grid, keeping the shared
anchor. No assumption on the delivery table or its accuracy is needed. -/
theorem chooseLater_minimum [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (q : Fin R → List ℝ) (tgt : ℝ) {x : Fin R → ℝ} (hx : x ∈ gridCommands p R)
    (hm : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) :
    let y := chooseLater cfg p q tgt x
    let D := evalBayesErmScore cfg p q tgt
    y ∈ laterCommands p x ∧ ∀ z ∈ laterCommands p x, D y ≤ D z := by
  obtain ⟨i,hi⟩ := hx
  let g := max 1 p.knobs.latGrid
  let pt := gridPoint g p.knobs.maxLat
  let floors := (List.finRange R).map fun r => gridFloorIdx g p.knobs.maxLat (x r)
  let idx := fun (r : Fin R) j => max j (floors.getD r.val 0)
  let raw := fun (k : Fin R → ℕ) r => pt (max (k r) (i r))
  have e (r : Fin R) (j : ℕ) : idx r j = max j (i r) := by
    unfold idx floors
    rw [finRange_map_getD, (hi r).1, gridFloorIdx_gridPoint hm (hi r).2]
  obtain ⟨⟨_,⟨k,hk,rfl⟩,ey⟩,h⟩ := projected_minimum cfg p [] q tgt raw idx hm hs
    (fun k hk r => by rw [e]; exact ⟨rfl,max_le (hk r) (hi r).2⟩)
  intro y D
  have hmono := drain_grid_mono p hm.le
  have eq : y = raw k := ey.symm
  refine ⟨eq.symm ▸ ?_,?_⟩
  · exact ⟨⟨fun r => max (k r) (i r),fun r => ⟨rfl,max_le (hk r) (hi r).2⟩⟩,
      fun r => (hi r).1.trans_le (hmono (le_max_right ..))⟩
  · rintro z ⟨⟨j,hj⟩,hle⟩
    have ez : raw j = z := funext fun r => hmono.map_max.trans
      ((congrArg₂ max (hj r).1.symm (hi r).1.symm).trans (max_eq_left (hle r)))
    exact h z ⟨j,fun r => (hj r).2,ez⟩

/-! ## What can one command recover before seeing the deliveries? -/

private theorem waitingTotal_cons (d : WaitingSample ℝ) (ds : List (WaitingSample ℝ))
    (f : WaitingSample ℝ → ℝ) :
    waitingTotal (d :: ds) f = d.weight * f d + waitingTotal ds f := rfl

private theorem waitingTotal_sub (ds : List (WaitingSample ℝ))
    (f g : WaitingSample ℝ → ℝ) :
    waitingTotal ds (fun d => f d - g d) = waitingTotal ds f - waitingTotal ds g := by
  induction ds with
  | nil => exact (sub_zero (0 : ℝ)).symm
  | cons d ds ih => rw [waitingTotal_cons, waitingTotal_cons, waitingTotal_cons, ih, mul_sub]; ring

private theorem waitingTotal_sum (ds : List (WaitingSample ℝ))
    (c : ℝ) (f : Fin R → WaitingSample ℝ → ℝ) :
    waitingTotal ds (fun d => c + ∑ r, f r d) =
      waitingTotal ds (fun _ => 1) * c + ∑ r, waitingTotal ds (f r) := by
  induction ds with
  | nil =>
    have h (f : WaitingSample ℝ → ℝ) : waitingTotal [] f = 0 := rfl
    simp only [h,zero_mul,Finset.sum_const_zero,add_zero]
  | cons d ds ih =>
    simp only [waitingTotal_cons, ih, Finset.sum_add_distrib, mul_add, Finset.mul_sum, mul_one]
    ring

/-- The squared target cancels in a comparison, so the target and the
two receipt probabilities enter only through their weighted means. -/
private theorem waitingTotal_prices (ds : List (WaitingSample ℝ))
    (l t b x y : ℝ) (u v : WaitingSample ℝ → ℝ)
    (hm : 0 < waitingTotal ds (fun _ => 1)) :
    let price := fun z q m => l*z + t*(z-m)^2 + b*q
    let a := waitingTotal ds (fun _ => 1)
    let m := waitingTotal ds WaitingSample.target / a
    waitingTotal ds (fun d => price x (u d) d.target - price y (v d) d.target) =
      a * (price x (waitingTotal ds u / a) m - price y (waitingTotal ds v / a) m) := by
  intro price a m
  have h (zs : List (WaitingSample ℝ)) :
      waitingTotal zs (fun d => price x (u d) d.target - price y (v d) d.target) =
        waitingTotal zs (fun _ => 1) * (l*(x-y) + t*(x^2-y^2)) -
          2*t*(x-y)*waitingTotal zs WaitingSample.target + b*(waitingTotal zs u - waitingTotal zs v) := by
    induction zs with
    | nil =>
      have e (f : WaitingSample ℝ → ℝ) : waitingTotal [] f = 0 := rfl
      simp only [e,zero_mul,mul_zero,sub_zero,add_zero]
    | cons d zs ih =>
      simp only [waitingTotal_cons, ih]
      unfold price
      ring
  rw [h]
  dsimp only [price,m,a]
  field_simp
  ring

private def waitingRows (g : ℕ) (ds : List (WaitingSample ℝ)) (r : Fin R) : List ℝ :=
  (List.range (g+1)).map fun j =>
    waitingTotal ds (fun d => (d.rows.getD r.val []).getD j 1) / waitingTotal ds (fun _ => 1)

private theorem waitingRows_at (g : ℕ) (ds : List (WaitingSample ℝ)) (r : Fin R)
    {j : ℕ} (hj : j ≤ g) :
    (waitingRows g ds r).getD j 1 =
      waitingTotal ds (fun d => (d.rows.getD r.val []).getD j 1) / waitingTotal ds (fun _ => 1) := by
  unfold waitingRows
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using Nat.lt_succ_of_le hj),
    Option.getD_some, List.getElem_map, List.getElem_range]

def waitingScore (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (d : WaitingSample ℝ) :=
  evalBayesErmScore cfg p (fun r => d.rows.getD r.val []) d.target

private theorem waitingTotal_compare [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (ds : List (WaitingSample ℝ)) (ha : 0 < waitingTotal ds (fun _ => 1))
    {x y : Fin R → ℝ} (hx : x ∈ gridCommands p R) (hy : y ∈ gridCommands p R)
    (hm : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) :
    let a := waitingTotal ds (fun _ => 1)
    let D := evalBayesErmScore cfg p (waitingRows (max 1 p.knobs.latGrid) ds)
      (waitingTotal ds WaitingSample.target / a)
    waitingTotal ds (fun d => waitingScore cfg p d x - waitingScore cfg p d y) =
      a * (D x - D y) := by
  intro a D
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  let w := p.weights
  let b := w.missed * cfg.rate
  let f := fun r (d : WaitingSample ℝ) =>
    (w.latency*x r + w.tracking*(x r-d.target)^2 + b*(d.rows.getD r.val []).getD (i r) 1) -
    (w.latency*y r + w.tracking*(y r-d.target)^2 + b*(d.rows.getD r.val []).getD (j r) 1)
  have split (d : WaitingSample ℝ) : waitingScore cfg p d x - waitingScore cfg p d y =
      gridSpread p x - gridSpread p y + ∑ r, f r d := by
    unfold waitingScore
    rw [evalBayesErmScore_split cfg p _ _ hi hm hs, evalBayesErmScore_split cfg p _ _ hj hm hs,
      add_sub_add_comm, ← Finset.sum_sub_distrib]
  simp only [split]
  rw [waitingTotal_sum, show D x = _ from evalBayesErmScore_split cfg p _ _ hi hm hs,
    show D y = _ from evalBayesErmScore_split cfg p _ _ hj hm hs,
    add_sub_add_comm, ← Finset.sum_sub_distrib, mul_add, Finset.mul_sum]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun r _ => ?_)
  rw [waitingRows_at _ ds _ (hi r).2, waitingRows_at _ ds _ (hj r).2]
  exact waitingTotal_prices ds w.latency w.tracking b (x r) (y r)
    (fun d => (d.rows.getD r.val []).getD (i r) 1)
    (fun d => (d.rows.getD r.val []).getD (j r) 1) ha

private theorem waitingTotal_mass (ds : List (WaitingSample ℝ))
    (hw : ∀ d ∈ ds, 0 ≤ d.weight) :
    0 < waitingTotal ds (fun _ => 1) ∨ ∀ f, waitingTotal ds f = 0 := by
  induction ds with
  | nil => exact Or.inr fun _ => rfl
  | cons d ds ih =>
    have hd : 0 ≤ d.weight := hw d List.mem_cons_self
    rcases ih (fun z hz => hw z (List.mem_cons_of_mem _ hz)) with h|h
    · exact Or.inl (by rw [waitingTotal_cons, mul_one]; exact add_pos_of_nonneg_of_pos hd h)
    rcases hd.eq_or_lt with e|p
    · exact Or.inr fun f => by rw [waitingTotal_cons, ← e, zero_mul, h, add_zero]
    · exact Or.inl (by rw [waitingTotal_cons, mul_one, h, add_zero]; exact p)

/-- With the starting vector fixed, the weighted mean table and target
give a single command of least weighted score. Weights can depend on
the outcome, in particular on how long the command remained active. -/
theorem fitLater_minimum [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (ds : List (WaitingSample ℝ)) (hw : ∀ d ∈ ds, 0 ≤ d.weight)
    {x : Fin R → ℝ} (hx : x ∈ gridCommands p R)
    (hm : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) :
    let y := fitLater cfg p ds x
    let cost := fun z => waitingTotal ds (fun d => waitingScore cfg p d z)
    y ∈ laterCommands p x ∧ ∀ z ∈ laterCommands p x, cost y ≤ cost z := by
  intro y cost
  let a := waitingTotal ds (fun _ => 1)
  rcases waitingTotal_mass ds hw with ha|ha
  · let q := waitingRows (max 1 p.knobs.latGrid) ds (R := R)
    let t := waitingTotal ds WaitingSample.target / a
    have e : y = chooseLater cfg p q t x := by
      have h : decide (0 < a) = true := decide_eq_true ha
      have rows : (fun r : Fin R => ((List.finRange R).map q).getD r.val []) = q :=
        funext (finRange_map_getD q [])
      change (if decide (0 < a) then
        chooseLater cfg p (fun r => ((List.finRange R).map q).getD r.val []) t x else x) = _
      rw [ite_eq_left h,rows]
    obtain ⟨hy,h⟩ := chooseLater_minimum cfg p q t hx hm hs
    rw [e]
    refine ⟨hy,fun z hz => sub_nonpos.mp ?_⟩
    unfold cost
    rw [← waitingTotal_sub, waitingTotal_compare cfg p ds ha hy.1 hz.1 hm hs]
    exact mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr (h z hz))
  · have hy : y = x := by
      dsimp only [y,fitLater]
      split
      next h => exact False.elim ((of_decide_eq_true h : 0 < a).ne (ha _).symm)
      · rfl
    rw [hy]
    exact ⟨⟨hx,le_rfl⟩,fun _ _ => (ha _).trans_le (ha _).symm.le⟩

/-- Separate improvement by a single shared decision from improvement
that requires choosing again on each outcome. The residual is the least
possible over the same upward commands, including doing nothing. -/
theorem fitLater_balance [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (ds : List (WaitingSample ℝ)) (hw : ∀ d ∈ ds, 0 ≤ d.weight)
    {x : Fin R → ℝ} (hx : x ∈ gridCommands p R)
    (hm : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) :
    let y := fitLater cfg p ds x
    let D := waitingScore cfg p
    let best := fun d : WaitingSample ℝ => chooseLater cfg p (fun r => d.rows.getD r.val []) d.target x
    let gain := fun z => waitingTotal ds (fun d => D d x - D d z)
    let loss := fun z => waitingTotal ds (fun d => D d z - D d (best d))
    IsGreatest (gain '' laterCommands p x) (gain y) ∧
      IsLeast (loss '' laterCommands p x) (loss y) ∧
      0 ≤ gain y ∧ 0 ≤ loss y ∧
      waitingTotal ds (fun d => D d x - D d (best d)) = gain y + loss y := by
  intro y D best gain loss
  obtain ⟨hy,h⟩ := fitLater_minimum cfg p ds hw hx hm hs
  refine ⟨⟨⟨_,hy,rfl⟩,?_⟩,⟨⟨_,hy,rfl⟩,?_⟩,?_,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    unfold gain
    rw [waitingTotal_sub,waitingTotal_sub]
    exact sub_le_sub le_rfl (h z hz)
  · rintro _ ⟨z,hz,rfl⟩
    unfold loss
    rw [waitingTotal_sub,waitingTotal_sub]
    exact sub_le_sub (h z hz) le_rfl
  · unfold gain
    rw [waitingTotal_sub]
    exact sub_nonneg.mpr (h x ⟨hx,le_rfl⟩)
  · have aux (zs : List (WaitingSample ℝ)) (hn : ∀ d ∈ zs, 0 ≤ d.weight) :
        0 ≤ waitingTotal zs (fun d => D d y - D d (best d)) := by
      induction zs with
      | nil => exact le_rfl
      | cons d zs ih =>
        rw [waitingTotal_cons]
        exact add_nonneg (mul_nonneg (hn d List.mem_cons_self) (sub_nonneg.mpr
          ((chooseLater_minimum cfg p (fun r => d.rows.getD r.val []) d.target hx hm hs).2 y hy)))
          (ih fun z hz => hn z (List.mem_cons_of_mem _ hz))
    exact aux ds hw
  · unfold gain loss
    rw [waitingTotal_sub,waitingTotal_sub,waitingTotal_sub]
    exact (sub_add_sub_cancel _ _ _).symm

/-- The gain used in the playback comparison for one weighted
observation at starting vector x. The weight is applied by waitingTotal. -/
def observedWaitingGain (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (x : Fin R → ℝ) (d : WaitingSample ℝ) : ℝ :=
  let q := fun r : Fin R => d.rows.getD r.val []
  waitingScore cfg p d x - waitingScore cfg p d (chooseLater cfg p q d.target x)

/-- For each starting vector, charge the signed improvement transferred
from training, the penalty relative to refitting on the scored sample,
and the remaining loss from sharing one command. The last two terms are
nonnegative even for a previously unseen start with empty training data.
None of these identities requires independent or identically distributed
observations. The fitted test command is used only to measure the split. -/
theorem fitLater_transfer [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (train test : List (WaitingSample ℝ))
    (htrain : ∀ d ∈ train, 0 ≤ d.weight) (htest : ∀ d ∈ test, 0 ≤ d.weight)
    {x : Fin R → ℝ} (hx : x ∈ gridCommands p R)
    (hm : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) :
    let a := fitLater cfg p train x
    let b := fitLater cfg p test x
    let D := waitingScore cfg p
    let best := fun d : WaitingSample ℝ => chooseLater cfg p (fun r => d.rows.getD r.val []) d.target x
    let held := waitingTotal test (fun d => D d x - D d a)
    let transfer := waitingTotal test (fun d => D d a - D d b)
    let residual := fun z => waitingTotal test (fun d => D d z - D d (best d))
    0 ≤ transfer ∧ 0 ≤ residual b ∧
      waitingTotal test (observedWaitingGain cfg p x) = held + transfer + residual b ∧
      IsLeast (residual '' laterCommands p x) (residual b) := by
  intro a b D best held transfer residual
  have hfit : a ∈ laterCommands p x := (fitLater_minimum cfg p train htrain hx hm hs).1
  obtain ⟨_,hmin,_,hres,hsum⟩ := fitLater_balance cfg p test htest hx hm hs
  refine ⟨?_,hres,?_,hmin⟩
  · unfold transfer
    rw [waitingTotal_sub]
    exact sub_nonneg.mpr ((fitLater_minimum cfg p test htest hx hm hs).2 a hfit)
  · refine hsum.trans (congrArg (· + residual b) ?_)
    change waitingTotal test (fun d => D d x - D d b) = held + transfer
    unfold held transfer
    rw [waitingTotal_sub,waitingTotal_sub,waitingTotal_sub,sub_add_sub_cancel]

private theorem score_gap_raw [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (tgt : ℝ)
    (s t : Fin R → AlgSpeakerStats ℝ) (x y : Fin R → ℝ) {i j : Fin R → ℕ}
    (hi : ∀ r, x r = gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat (i r) ∧
      i r ≤ max 1 p.knobs.latGrid)
    (hj : ∀ r, y r = gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat (j r) ∧
      j r ≤ max 1 p.knobs.latGrid) (hmax : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) :
    let score := fun u : Fin R → AlgSpeakerStats ℝ =>
      evalBayesErmScore cfg p (fun r => rawTable p.knobs.latGrid (u r)) tgt
    (score s x - score s y) - (score t x - score t y) =
      ∑ r, gridPenalty cfg p * intervalChange (t r) (s r) (i r) (j r) := by
  dsimp only
  rw [score_gap_change cfg p tgt _ _ x y hi hj hmax hs]
  exact Finset.sum_congr rfl fun r _ => by
    rw [rawTable_getD _ _ (hi r).2, rawTable_getD _ _ (hj r).2,
      rawTable_getD _ _ (hi r).2, rawTable_getD _ _ (hj r).2]
    rfl

/-- Evaluate a real sender decision, including the same score arithmetic
as the native evaluator. The alternative can depend on all subsequent deliveries. -/
def decisionTerms [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ) (win past future : Fin R → AlgSpeakerStats ℝ)
    (prev : List (Fin R × ℝ)) (alt : Fin R → ℝ) : WindowTerms ℝ :=
  let rs := List.finRange R
  let table := fun s : Fin R → AlgSpeakerStats ℝ => rs.map fun r => rawTable p.knobs.latGrid (s r)
  compareWindow cfg p tgt (rs.map fun r => speakerMissFactor cfg p edges tgt r (win r))
    (table win) (table past) (table future)
    (rs.map (chooseLevelsGrid cfg p edges tgt win prev)) (rs.map (chooseBayesErm cfg p edges tgt win))
    (rs.map alt)

private theorem observed_bounds (st : AlgSpeakerStats ℝ) (i : ℕ) :
    0 ≤ observedMiss st i ∧ observedMiss st i ≤ 1 := by
  unfold observedMiss
  refine ⟨by positivity, ?_⟩
  by_cases hz : st.total = 0
  · simp [hz]
  exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz))).mpr (Nat.cast_le.mpr (Nat.sub_le _ _))

/-- The model prediction before multiplication by its effective
share. At a nonempty remote window the prior share is positive. -/
def modelFraction [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (r : Fin R) (st : AlgSpeakerStats ℝ) (j : ℕ) : ℝ :=
  modelMissRisk cfg p edges r st j / priorShare cfg p r st

/-- Exact fractional version of the sender's chosen mixture. This
changes only the integer rounding of the effective count. -/
def fractionalRisk [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (r : Fin R) (st : AlgSpeakerStats ℝ) (j : ℕ) : ℝ :=
  let w := forecastWeight p st.total
  w * observedMiss st j + (1-w) * modelFraction cfg p edges r st j

section ReportRounding

variable [pop : WorldPrior ℝ] [TimingSupport pop] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)

/-- The same estimator before the effective report count is rounded.
No adjustment applies at a local device or before receiving evidence. -/
def fractionalRow (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ)
    (r : Fin R) (st : AlgSpeakerStats ℝ) : List ℝ :=
  if cfg.host r = cfg.sender ∨ st.total = 0 then speakerMissFactor cfg p edges tgt r st
  else (List.range (max 1 p.knobs.latGrid + 1)).map fun j =>
    fractionalRisk cfg p edges r st j * gridShare cfg p tgt j

omit [TimingSupport pop] in
private theorem share_pos (r : Fin R) (st : AlgSpeakerStats ℝ) :
    0 < priorShare cfg p r st :=
  div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))

private theorem model_bounds (edges : List (H × AlgEdgeEst ℝ))
    (r : Fin R) (st : AlgSpeakerStats ℝ) (j : ℕ) :
    modelFraction cfg p edges r st j ∈ Set.Icc (0 : ℝ) 1 := by
  have hs := share_pos cfg p r st
  exact ⟨div_nonneg (modelMissRisk_nonneg cfg p edges r st j) hs.le,
    (div_le_one hs).mpr (modelMissRisk_le cfg p edges r st j)⟩

private def weightError (r : Fin R) (st : AlgSpeakerStats ℝ) : ℝ :=
  (st.total : ℝ) / ((st.total + max 1 (forecastBlocks cfg p r st.total) : ℕ) : ℝ) -
    forecastWeight p st.total

omit [TimingSupport pop] in
/-- Factor out the same signed weight error at every deadline before
taking absolute values. -/
private theorem factor_error (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ)
    (r : Fin R) (st : AlgSpeakerStats ℝ) (hn : 0 < st.total)
    {j : ℕ} (hj : j ≤ max 1 p.knobs.latGrid) :
    (speakerMissFactor cfg p edges tgt r st).getD j 1 -
      fractionalRisk cfg p edges r st j * gridShare cfg p tgt j =
      weightError cfg p r st * (observedMiss st j * gridShare cfg p tgt j -
        modelFraction cfg p edges r st j * gridShare cfg p tgt j) := by
  let n := (st.total : ℝ)
  let k := max 1 (forecastBlocks cfg p r st.total)
  let d := ((st.total + k : ℕ) : ℝ)
  have hn' : 0 < n := Nat.cast_pos.mpr hn
  have hd : d = n + k := Nat.cast_add ..
  have hp : 0 < d := Nat.cast_pos.mpr (by omega)
  have he : (speakerMissRisk cfg p edges r st).getD j 1 =
      n/d * observedMiss st j + (1-n/d) * modelFraction cfg p edges r st j := by
    rw [speakerMissRisk_getD_eq cfg p edges r st hj]
    have he' : 1 - n/d = priorShare cfg p r st := by
      change 1 - n/d = k / d
      rw [← div_self hp.ne', ← sub_div, hd, add_sub_cancel_left]
    rw [he',modelFraction,mul_div_cancel₀ _ (share_pos cfg p r st).ne']
    change (windowBadBlocks st j : ℝ)/d + _ = n/d * (windowBadBlocks st j / n) + _
    rw [div_mul_div_comm,mul_comm d, mul_div_mul_left _ _ hn'.ne']
  rw [speakerMissFactor_eq cfg p edges tgt r st hj,he]
  have hw : weightError cfg p r st = n/d - forecastWeight p st.total := rfl
  rw [hw]
  unfold fractionalRisk
  dsimp only
  ring

omit [TimingSupport pop] in
/-- With the data, the model and the two feasible deadlines held
fixed, no integer count improves the absolute error in this speaker's
contribution to the price difference. This compares the rounding of
the same forecast. The posterior can favor either decision. -/
theorem forecast_pair_nearest (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ)
    (r : Fin R) (st : AlgSpeakerStats ℝ) (hr : cfg.host r ≠ cfg.sender)
    (hd : 0 < p.knobs.ermRoundDur) (hn : 0 < st.total)
    {i j : ℕ} (hi : i ≤ max 1 p.knobs.latGrid) (hj : j ≤ max 1 p.knobs.latGrid) (m : ℕ) :
    let raw := speakerMissFactor cfg p edges tgt r st
    let price := fun w k => (w * observedMiss st k + (1-w) * modelFraction cfg p edges r st k)
      * gridShare cfg p tgt k
    let gain := fun w => price w i - price w j
    let target := gain (forecastWeight p st.total)
    |(raw.getD i 1 - raw.getD j 1) - target| ≤
      |gain ((st.total : ℝ) / ((st.total+m : ℕ) : ℝ)) - target| := by
  intro raw price gain target
  let a := observedMiss st
  let b := modelFraction cfg p edges r st
  let s := gridShare cfg p tgt
  let slope := (a i * s i - b i * s i) - (a j * s j - b j * s j)
  have he (k) (hk : k ≤ max 1 p.knobs.latGrid) :
      raw.getD k 1 - price (forecastWeight p st.total) k =
        weightError cfg p r st * (a k * s k - b k * s k) :=
    factor_error cfg p edges tgt r st hn hk
  have hx (v : ℝ) : gain v - target = (v - forecastWeight p st.total) * slope := by
    dsimp only [gain,target,price,slope,a,b,s]
    ring
  rw [hx]
  unfold target gain
  rw [sub_sub_sub_comm,he i hi,he j hj,← mul_sub,abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (Renewal.forecastBlocks_nearest cfg p r hr hd hn m)
    (abs_nonneg slope)

omit [TimingSupport pop] in
private theorem weight_price (r : Fin R) (st : AlgSpeakerStats ℝ) (hr : cfg.host r ≠ cfg.sender)
    (hd : 0 < p.knobs.ermRoundDur) (hn : 0 < st.total) (hp : 0 ≤ gridPenalty cfg p)
    {z : ℝ} (hz : |z| ≤ 1) :
    gridPenalty cfg p * |weightError cfg p r st * z| ≤ reportRounding cfg p r st.total := by
  rw [abs_mul]
  simp only [reportRounding,decide_eq_false hr,beq_eq_false_iff_ne.mpr hn.ne',
    Bool.false_or,Bool.false_eq_true,↓reduceIte]
  have hw := Renewal.forecastBlocks_weight cfg p r hr hd hn
  rw [← one_add_one_eq_two (R := ℝ)] at hw
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (abs_nonneg _) hz).trans hw) hp

/-- The effect on one deadline, separate from forecast bias and the
cost of changing the receiver command. -/
theorem forecast_rounding_price (edges : List (H × AlgEdgeEst ℝ))
    (tgt : ℝ) (r : Fin R) (st : AlgSpeakerStats ℝ) (hr : cfg.host r ≠ cfg.sender)
    (hd : 0 < p.knobs.ermRoundDur) (hn : 0 < st.total) (hp : 0 ≤ gridPenalty cfg p)
    {j : ℕ} (hj : j ≤ max 1 p.knobs.latGrid) :
    gridPenalty cfg p * |(speakerMissFactor cfg p edges tgt r st).getD j 1 -
      fractionalRisk cfg p edges r st j * gridShare cfg p tgt j| ≤
      reportRounding cfg p r st.total := by
  rw [factor_error cfg p edges tgt r st hn hj]
  apply weight_price cfg p r st hr hd hn hp
  have ha := observed_bounds st j
  have hb := model_bounds cfg p edges r st j
  have hs : gridShare cfg p tgt j ∈ Set.Icc (0 : ℝ) 1 := missPriceShare_bounds ..
  rw [← sub_mul, abs_mul, abs_of_nonneg hs.1]
  exact (mul_le_of_le_one_right (abs_nonneg _) hs.2).trans (abs_sub_le_iff.mpr
    ⟨(sub_le_self _ hb.1).trans ha.2,(sub_le_self _ ha.1).trans hb.2⟩)

omit [DecidableEq H] pop [TimingSupport pop] in
private theorem priced_drop (tgt : ℝ) (hm : 0 < p.knobs.maxLat)
    {a : ℕ → ℝ} (ha : Antitone a) (hu : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    {i j : ℕ} (hij : i ≤ j) :
    a i * gridShare cfg p tgt i - a j * gridShare cfg p tgt j ∈ Set.Icc (0 : ℝ) 1 := by
  have hs (k) : gridShare cfg p tgt k ∈ Set.Icc (0 : ℝ) 1 := missPriceShare_bounds ..
  exact ⟨sub_nonneg.mpr (mul_le_mul (ha hij) (gridShare_antitone cfg p tgt hm hij)
    (hs j).1 (hu i).1), (sub_le_self _ (mul_nonneg (hu j).1 (hs j).1)).trans
      ((mul_le_of_le_one_right (hu i).1 (hs i).2).trans (hu i).2)⟩

private theorem pair_row_error (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ)
    (r : Fin R) (st : AlgSpeakerStats ℝ) (hd : 0 < p.knobs.ermRoundDur)
    (hm : 0 < p.knobs.maxLat) (hp : 0 ≤ gridPenalty cfg p) {i j : ℕ}
    (hi : i ≤ max 1 p.knobs.latGrid) (hj : j ≤ max 1 p.knobs.latGrid) :
    let gap := fun k => gridPenalty cfg p * ((speakerMissFactor cfg p edges tgt r st).getD k 1 -
      (fractionalRow cfg p edges tgt r st).getD k 1)
    |gap i - gap j| ≤ reportRounding cfg p r st.total := by
  dsimp only
  by_cases h : cfg.host r = cfg.sender ∨ st.total = 0
  · simp only [fractionalRow,sub_self,abs_zero,reportRounding,
      Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,h,↓reduceIte]
    exact le_rfl
  obtain ⟨hr,hn⟩ := not_or.mp h
  have hpos := Nat.pos_of_ne_zero hn
  have he (k) (hk : k ≤ max 1 p.knobs.latGrid) :
      (fractionalRow cfg p edges tgt r st).getD k 1 =
        fractionalRisk cfg p edges r st k * gridShare cfg p tgt k := by
    rw [fractionalRow,ite_eq_right h,List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simpa using Nat.lt_succ_of_le hk), Option.getD_some,
      List.getElem_map,List.getElem_range]
  rw [he i hi,he j hj,factor_error cfg p edges tgt r st hpos hi,
    factor_error cfg p edges tgt r st hpos hj,← mul_sub,← mul_sub,abs_mul,abs_of_nonneg hp]
  apply weight_price cfg p r st hr hd hpos hp
  have ha : Antitone (observedMiss st) := by
    intro m n hmn
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact Nat.cast_le.mpr (Nat.sub_le_sub_left (min_le_min_left _ (Finset.sum_le_sum_of_subset
      (Finset.range_mono (Nat.succ_le_succ hmn)))) _)
  have hb : Antitone (modelFraction cfg p edges r st) := fun _ _ hmn =>
    div_le_div_of_nonneg_right (modelMissRisk_antitone cfg p edges r st hm hmn)
      (share_pos cfg p r st).le
  have fact {m n : ℕ} (hmn : m ≤ n) :
      |(observedMiss st m * gridShare cfg p tgt m - modelFraction cfg p edges r st m * gridShare cfg p tgt m) -
       (observedMiss st n * gridShare cfg p tgt n - modelFraction cfg p edges r st n * gridShare cfg p tgt n)| ≤ 1 := by
    have x := priced_drop cfg p tgt hm ha (observed_bounds st) hmn
    have y := priced_drop cfg p tgt hm hb (model_bounds cfg p edges r st) hmn
    rw [sub_sub_sub_comm]
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ y.1).trans x.2,(sub_le_self _ x.1).trans y.2⟩
  rcases le_total i j with hij | hji
  · exact fact hij
  rw [abs_sub_comm]
  exact fact hji

variable (old st : AlgState H R ℝ) (proposal : List (Fin R × ℝ))

/-- Price a fixed pair of feasible commands under a supplied
delivery table, including their different transition costs. -/
def gainAtRows (rows : Fin R → List ℝ) : ℝ :=
  let price (lv : List (Fin R × ℝ)) :=
    let x := fun r => assocGet lv r (0 : ℝ)
    evalBayesErmScore cfg p rows st.lastTarget x + motionPrice cfg p old.levels x
  (price st.levels - price proposal) / (max 1 R : ℕ)

/-- Reprice precisely the same two commands, including both switching
charges. This isolates rounding from a change in the optimizer's menu. -/
def fractionalTimerGain : ℝ :=
  let rows := fun r => fractionalRow cfg p st.edges st.lastTarget r (decisionStats p old st r)
  gainAtRows cfg p old st proposal rows

omit [TimingSupport pop] in
theorem timerGain_error (ideal : Fin R → List ℝ) (hs : 0 ≤ p.weights.sync) :
    timerGain cfg p old st proposal - gainAtRows cfg p old st proposal ideal =
      (∑ r, let raw := speakerMissFactor cfg p st.edges st.lastTarget r (decisionStats p old st r)
            let f (lv : List (Fin R × ℝ)) :=
              let j := gridFloorIdx (max 1 p.knobs.latGrid) p.knobs.maxLat (assocGet lv r 0)
              gridPenalty cfg p * (raw.getD j 1 - (ideal r).getD j 1)
            f st.levels - f proposal) / ((max 1 R : ℕ) : ℝ) := by
  let raw := fun r => speakerMissFactor cfg p st.edges st.lastTarget r (decisionStats p old st r)
  let bill (q : Fin R → List ℝ) (lv : List (Fin R × ℝ)) :=
    let x := fun r => assocGet lv r (0 : ℝ)
    evalBayesErmScore cfg p q st.lastTarget x + motionPrice cfg p old.levels x
  let err (r : Fin R) (j : ℕ) := gridPenalty cfg p * ((raw r).getD j 1 - (ideal r).getD j 1)
  let bin (lv : List (Fin R × ℝ)) (r : Fin R) :=
    gridFloorIdx (max 1 p.knobs.latGrid) p.knobs.maxLat (assocGet lv r 0)
  have diff (lv) : bill raw lv - bill ideal lv = ∑ r, err r (bin lv r) := by
    dsimp only [bill]
    rw [add_sub_add_right_eq_sub]
    exact score_table_sub_floor cfg p st.lastTarget raw ideal _ hs
  have gain : timerGain cfg p old st proposal =
      (bill raw st.levels - bill raw proposal) / (max 1 R : ℕ) := by
    unfold timerGain timerRows
    dsimp only
    rw [evalBayesErmScoreList_eq, evalBayesErmScoreList_eq]
    rfl
  rw [gain]
  change (_ - _) / ((max 1 R : ℕ) : ℝ) -
    (bill ideal st.levels - bill ideal proposal) / ((max 1 R : ℕ) : ℝ) = _
  rw [← sub_div, sub_sub_sub_comm, diff, diff, ← sum_sub_distrib]

/-- Every score term except the report-dependent miss
price cancels. The bound holds for the issued fractional levels and any
feasible alternative, including an adaptively selected one. -/
theorem timerGain_rounding (hd : 0 < p.knobs.ermRoundDur) (hm : 0 < p.knobs.maxLat)
    (hs : 0 ≤ p.weights.sync) (hp : 0 ≤ gridPenalty cfg p) :
    |timerGain cfg p old st proposal - fractionalTimerGain cfg p old st proposal| ≤
      timerRounding cfg p old st proposal := by
  unfold fractionalTimerGain
  rw [timerGain_error _ _ _ _ _ _ hs,abs_div,
    abs_of_nonneg (Nat.cast_nonneg (max 1 R) : (0 : ℝ) ≤ _)]
  unfold timerRounding
  dsimp only
  rw [foldl_sum_finRange]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun r _ => ?_)
  split
  next h =>
    have he : gridFloorIdx (max 1 p.knobs.latGrid) p.knobs.maxLat (assocGet st.levels r 0) =
        gridFloorIdx (max 1 p.knobs.latGrid) p.knobs.maxLat (assocGet proposal r 0) :=
      beq_iff_eq.mp h
    rw [he,sub_self,abs_zero]
    exact le_rfl
  exact pair_row_error cfg p st.edges st.lastTarget r _ hd hm hp
    (gridFloorIdx_bound p _) (gridFloorIdx_bound p _)

omit [DecidableEq H] pop [TimingSupport pop] in
theorem timerRoundingCap_nonneg (hp : 0 ≤ gridPenalty cfg p) :
    0 ≤ timerRoundingCap cfg p :=
  div_nonneg hp (Nat.cast_nonneg _)

omit [TimingSupport pop] in
private theorem reportRounding_pair_le (hp : 0 ≤ gridPenalty cfg p) (r : Fin R) (n : ℕ) :
    reportRounding cfg p r n ≤ timerRoundingCap cfg p := by
  unfold reportRounding
  split
  · exact timerRoundingCap_nonneg cfg p hp
  let k := max 1 p.knobs.priorBlocks
  let d := ((n + lowerModelCount k n (forecastWeight p n) : ℕ) : ℝ)
  have hk : 0 < (k : ℝ) := Nat.cast_pos.mpr (by unfold k; omega)
  have hd : n + (k : ℝ) ≤ d := by
    refine (Nat.cast_add n k).symm.le.trans (Nat.cast_le.mpr (Nat.add_le_add_left ?_ _))
    exact Nat.le_add_right _ _
  have hpos := (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hk).trans_le hd
  have h : (n : ℝ) * (8 * k + 4) ≤ 2 * (d * (d+1)) := by
    have hmul := mul_le_mul hd (add_le_add_left hd 1) (by positivity) hpos.le
    rcases Nat.lt_or_ge k n with hkn | hnk
    · have h : (k : ℝ)+1 ≤ n := by exact_mod_cast hkn
      nlinarith only [hmul, mul_nonneg (sub_nonneg.mpr h)
        (sub_nonneg.mpr ((le_add_of_nonneg_right zero_le_one).trans h))]
    · have h : (n : ℝ) ≤ k := Nat.cast_le.mpr hnk
      nlinarith only [hmul, mul_nonneg (sub_nonneg.mpr h)
        (sub_nonneg.mpr (h.trans (le_add_of_nonneg_right zero_le_one)))]
  change gridPenalty cfg p * (n / ((1+1) * (d * (d+1)))) ≤
    gridPenalty cfg p / ((8*k+4 : ℕ) : ℝ)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat, one_add_one_eq_two,
    ← mul_one_div (gridPenalty cfg p)]
  refine mul_le_mul_of_nonneg_left ?_ hp
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact h

omit [TimingSupport pop] in
/-- Uniform over all topologies, retained histories and proposed
delays. The sharper observation-dependent price is zero when the
two lists differ only within delivery bins. -/
theorem timerRounding_le (hp : 0 ≤ gridPenalty cfg p) :
    timerRounding cfg p old st proposal ≤ timerRoundingCap cfg p := by
  unfold timerRounding
  dsimp only
  rw [foldl_sum_finRange]
  have hu := timerRoundingCap_nonneg cfg p hp
  have ht : 0 < ((max 1 R : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  apply (div_le_iff₀ ht).mpr
  refine le_trans (b := ∑ _ : Fin R, timerRoundingCap cfg p) ?_ ?_
  · refine sum_le_sum fun r _ => ?_
    split
    · exact hu
    · exact reportRounding_pair_le cfg p hp _ _
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_max_right ..)) hu

end ReportRounding

/-- Price the sender's observations at exactly the same deadlines as its
forecast. The raw fractions remain available for physical comparisons. -/
def observedFactor (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (tgt : ℝ) (st : AlgSpeakerStats ℝ) (i : ℕ) : ℝ :=
  observedMiss st i * gridShare cfg p tgt i

omit [DecidableEq H] in
private theorem pricedTable_getD (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (tgt : ℝ) (st : AlgSpeakerStats ℝ) {i : ℕ} (hi : i ≤ max 1 p.knobs.latGrid) :
    (priceMisses cfg p tgt (rawTable p.knobs.latGrid st)).getD i 1 =
      observedFactor cfg p tgt st i := by
  rw [priceMisses_getD _ _ _ _ (by simpa [rawTable] using Nat.lt_succ_of_le hi),
    rawTable_getD _ _ hi]
  rfl

omit [DecidableEq H] in
private theorem two_endpoint_bound {u v w : ℝ} (hw : 0 ≤ w)
    (hu : u ≤ w) (hv : v ≤ w) (hs : u+v ≤ w) :
    max 0 u + max 0 v ≤ w := by
  rcases le_total u 0 with h | h <;> rcases le_total v 0 with k | k <;>
    simp only [max_eq_left, max_eq_right, h, k, zero_add, add_zero] <;> assumption

/-- The timing credit can only reduce the adverse change at each endpoint. When
both endpoints hurt, their sum is controlled by the original bound on
the interval of delays. Only one prior mass is needed. -/
private theorem priced_shift [pop : WorldPrior ℝ] [TimingSupport pop]
    (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (edges : List (H × AlgEdgeEst ℝ))
    (tgt : ℝ) (r : Fin R) (st : AlgSpeakerStats ℝ) (hmax : 0 < p.knobs.maxLat)
    {i j : ℕ} (hi : i ≤ max 1 p.knobs.latGrid) (hj : j ≤ max 1 p.knobs.latGrid) :
    let f := speakerMissFactor cfg p edges tgt r st
    (observedFactor cfg p tgt st i - observedFactor cfg p tgt st j) -
      (f.getD i 1 - f.getD j 1) ≤ priorShare cfg p r st := by
  intro f
  let q := speakerMissRisk cfg p edges r st
  let x := observedMiss st
  let w := priorShare cfg p r st
  have h (k) (hk : k ≤ max 1 p.knobs.latGrid) :
      q.getD k 1 ∈ Set.Icc (0 : ℝ) 1 ∧ |q.getD k 1 - x k| ≤ w := by
    obtain ⟨h₀,h₁,h₂⟩ := speakerMissRisk_bounds cfg p edges r st hk
    exact ⟨⟨h₀,h₁⟩,h₂⟩
  have hu := (abs_le.mp (h i hi).2).1
  have hv := (abs_le.mp (h j hj).2).2
  have hs : x i - x j ≤ q.getD i 1 - q.getD j 1 + w :=
    speakerMissRisk_difference cfg p edges r st hmax hi hj
  have hw : 0 ≤ w := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hc (k) (a b : ℝ) : a * gridShare cfg p tgt k - b * gridShare cfg p tgt k ≤ max 0 (a-b) := by
    have hm : gridShare cfg p tgt k ∈ Set.Icc (0 : ℝ) 1 := missPriceShare_bounds ..
    rw [← sub_mul]
    exact (mul_le_mul_of_nonneg_right (le_max_right _ _) hm.1).trans
      (mul_le_of_le_one_right (le_max_left ..) hm.2)
  have hu' : observedFactor cfg p tgt st i - f.getD i 1 ≤ max 0 (x i - q.getD i 1) := by
    rw [speakerMissFactor_eq cfg p edges tgt r st hi]
    exact hc i _ _
  have hv' : f.getD j 1 - observedFactor cfg p tgt st j ≤ max 0 (q.getD j 1 - x j) := by
    rw [speakerMissFactor_eq cfg p edges tgt r st hj]
    exact hc j _ _
  rw [sub_sub_sub_comm,sub_eq_add_neg (_ - _),neg_sub]
  exact (add_le_add hu' hv').trans (two_endpoint_bound hw
    (by linarith only [hu]) hv (by linarith only [hs]))

/-- Compare the change in relative prices with one prior mass, or the
range of the priced forecast when a remote has no reports and fails admission. -/
theorem intervalCharge_bounds [population : WorldPrior ℝ] [TimingSupport population] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ) (r : Fin R) (st : AlgSpeakerStats ℝ)
    (hmax : 0 < p.knobs.maxLat) (hp : 0 ≤ gridPenalty cfg p)
    {i j : ℕ} (hi : i ≤ max 1 p.knobs.latGrid) (hj : j ≤ max 1 p.knobs.latGrid) :
    let raw := priceMisses cfg p tgt (rawTable p.knobs.latGrid st)
    let q := speakerMissFactor cfg p edges tgt r st
    let charge := intervalCharge cfg p raw q i j
    gridPenalty cfg p * ((raw.getD i 1 - raw.getD j 1) - (q.getD i 1 - q.getD j 1)) ≤ charge ∧
      charge ≤ decisionPriorCharge cfg p edges tgt r st := by
  intro raw q charge
  refine ⟨mul_le_mul_of_nonneg_left (le_max_right ..) hp,?_⟩
  change gridPenalty cfg p * max 0 ((raw.getD i 1 - raw.getD j 1) -
    (q.getD i 1 - q.getD j 1)) ≤ _
  rw [pricedTable_getD cfg p tgt st hi,pricedTable_getD cfg p tgt st hj]
  unfold decisionPriorCharge
  split
  next hb =>
    let g := max 1 p.knobs.latGrid
    have hx (k) : observedFactor cfg p tgt st k = 0 := by
      simp [observedFactor,observedMiss,coldSyncBlocked_empty cfg p edges r st hb]
    have mono {k l : ℕ} (h : k ≤ l) (hl : l ≤ g) : q.getD l 1 ≤ q.getD k 1 :=
      speakerMissFactor_antitone cfg p edges tgt r st hmax h hl
    rw [hx,hx,sub_self,zero_sub,neg_sub]
    exact mul_le_mul_of_nonneg_left (max_le (sub_nonneg.mpr (mono (Nat.zero_le g) le_rfl))
      (sub_le_sub (mono (Nat.zero_le j) hj) (mono hi le_rfl))) hp
  next =>
    exact mul_le_mul_of_nonneg_left (max_le (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (priced_shift cfg p edges tgt r st hmax hi hj)) hp

/-- Compare the applied level vector with any grid alternative on the
priced reports, including the chosen sync anchor. The excess is the exact
hysteresis increment plus the prior share, reduced on blocked rows to
the actual range of their priced forecasts. The score excludes playout roughness. -/
theorem chooseLevelsGrid_observed_le [population : WorldPrior ℝ] [TimingSupport population] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ) (win : Fin R → AlgSpeakerStats ℝ)
    (prev : List (Fin R × ℝ)) (hmax : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync)
    (hp : 0 ≤ p.weights.missed * cfg.rate) :
    let g := max 1 p.knobs.latGrid
    let G := gridPoint g p.knobs.maxLat
    let w := p.weights
    let pen := w.missed * cfg.rate
    let q := fun r => speakerMissFactor cfg p edges tgt r (win r)
    let score := evalBayesErmScore cfg p q tgt
    let chosen := chooseLevelsGrid cfg p edges tgt win prev
    let best := chooseBayesErm cfg p edges tgt win
    let cost := fun L a : ℝ => w.sync * (L - a)^2 + w.latency * L + w.tracking * (L - tgt)^2
    ∃ (i : Fin R → ℕ) (m : ℕ), (∀ r, chosen r = G (i r) ∧ i r ≤ g) ∧ m ≤ g ∧
      ∀ (j : Fin R → ℕ) (a : ℕ), (∀ r, j r ≤ g) → a ≤ g →
        ∑ r, (cost (chosen r) (G m) + pen * observedFactor cfg p tgt (win r) (i r)) ≤
          (∑ r, (cost (G (j r)) (G a) + pen * observedFactor cfg p tgt (win r) (j r))) +
          (score chosen - score best) + ∑ r, decisionPriorCharge cfg p edges tgt r (win r) := by
  intro g G w pen q score chosen best cost
  obtain ⟨i, hi⟩ := chooseLevelsGrid_grid_mem cfg p edges tgt win prev hs
  obtain ⟨m, hm, heq, _⟩ := evalBayesErmScore_grid_eq cfg p q tgt hi hmax hs
  refine ⟨i, m, hi, hm, ?_⟩
  intro j a hj ha
  let x := fun r => cost (chosen r) (G m)
  let y := fun r => cost (G (j r)) (G a)
  have hchosen : score chosen = ∑ r, (x r + pen * (q r).getD (i r) 1) := heq
  have hbest : score best ≤ ∑ r, (y r + pen * (q r).getD (j r) 1) :=
    chooseBayesErm_le_any_grid cfg p edges tgt win ha hj hmax hs
  have hshift : (∑ r, (x r + pen * observedFactor cfg p tgt (win r) (i r))) -
      (∑ r, (y r + pen * observedFactor cfg p tgt (win r) (j r))) ≤
      (∑ r, (x r + pen * (q r).getD (i r) 1)) -
      (∑ r, (y r + pen * (q r).getD (j r) 1)) + ∑ r, decisionPriorCharge cfg p edges tgt r (win r) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    have h := intervalCharge_bounds cfg p edges tgt r (win r) hmax hp (hi r).2 (hj r)
    have hpen := h.1.trans h.2
    rw [pricedTable_getD cfg p tgt (win r) (hi r).2, pricedTable_getD cfg p tgt (win r) (hj r)] at hpen
    change pen * ((observedFactor cfg p tgt (win r) (i r) - observedFactor cfg p tgt (win r) (j r)) -
      ((q r).getD (i r) 1 - (q r).getD (j r) 1)) ≤ decisionPriorCharge cfg p edges tgt r (win r) at hpen
    linarith only [hpen]
  rw [← hchosen] at hshift
  exact (sub_le_iff_le_add.mp (hshift.trans (add_le_add
    (sub_le_sub_left hbest (score chosen)) le_rfl))).trans_eq (by rw [add_comm, ← add_assoc])

/-- Evaluate the interval allowance at the actual grid indices. -/
def decisionCharge [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ) (win : Fin R → AlgSpeakerStats ℝ)
    (x y : Fin R → ℝ) : ℝ :=
  let idx := gridFloorIdx (max 1 p.knobs.latGrid) p.knobs.maxLat
  ∑ r, intervalCharge cfg p (priceMisses cfg p tgt (rawTable p.knobs.latGrid (win r)))
    (speakerMissFactor cfg p edges tgt r (win r)) (idx (x r)) (idx (y r))

/-- Signed adjustment from the priced reports to the actual reported
miss fractions. This term persists even when the prior share tends to zero. -/
def decisionTimingRestore [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (tgt : ℝ)
    (win : Fin R → AlgSpeakerStats ℝ) (x y : Fin R → ℝ) : ℝ :=
  let idx := gridFloorIdx (max 1 p.knobs.latGrid) p.knobs.maxLat
  ∑ r, let raw := rawTable p.knobs.latGrid (win r)
       intervalMovement cfg p (priceMisses cfg p tgt raw) raw (idx (x r)) (idx (y r))

omit [DecidableEq H] in
private theorem intervalMovement_split (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (a b c : List ℝ) (i j : ℕ) :
    intervalMovement cfg p a c i j =
      intervalMovement cfg p a b i j + intervalMovement cfg p b c i j := by
  let gap := fun row : List ℝ => row.getD i 1 - row.getD j 1
  let M := gridPenalty cfg p
  change M * (gap c - gap a) = M * (gap b - gap a) + M * (gap c - gap b)
  rw [← mul_add, add_comm, sub_add_sub_cancel]

/-- Signed change in the relative price of two grid decisions when the
forecast is replaced by the sender's reports. Use the same interval
movement as for later reporting and delivery changes. -/
def decisionPriorCost [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ) (win : Fin R → AlgSpeakerStats ℝ)
    (x y : Fin R → ℝ) : ℝ :=
  let idx := gridFloorIdx (max 1 p.knobs.latGrid) p.knobs.maxLat
  ∑ r, intervalMovement cfg p (speakerMissFactor cfg p edges tgt r (win r))
    (rawTable p.knobs.latGrid (win r)) (idx (x r)) (idx (y r))

/-- A pathwise comparison on subsequently delivered blocks. Keep the price
the alternative would have paid at decision time, which offsets the change
in its relative performance. No independence of the two windows is needed. -/
theorem decisionTerms_spec [population : WorldPrior ℝ] [TimingSupport population] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ) (win past future : Fin R → AlgSpeakerStats ℝ)
    (prev : List (Fin R × ℝ)) (alt : Fin R → ℝ) {j : Fin R → ℕ}
    (hj : ∀ r, alt r = gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat (j r) ∧
      j r ≤ max 1 p.knobs.latGrid) (hmax : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync)
    (hp : 0 ≤ gridPenalty cfg p) :
    let v := decisionTerms cfg p edges tgt win past future prev alt
    let pen := gridPenalty cfg p
    v.applied - v.alternative = v.hysteresis + v.prior + v.reporting + v.drift - v.rejected ∧
    0 ≤ v.hysteresis ∧ 0 ≤ v.rejected ∧
    v.prior = decisionPriorCost cfg p edges tgt win (chooseLevelsGrid cfg p edges tgt win prev) alt ∧
    v.prior ≤ decisionCharge cfg p edges tgt win (chooseLevelsGrid cfg p edges tgt win prev) alt +
      decisionTimingRestore cfg p tgt win (chooseLevelsGrid cfg p edges tgt win prev) alt ∧
    ∃ i : Fin R → ℕ,
      (∀ r, chooseLevelsGrid cfg p edges tgt win prev r =
        gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat (i r) ∧ i r ≤ max 1 p.knobs.latGrid) ∧
      v.reporting = ∑ r, pen * intervalChange (win r) (past r) (i r) (j r) ∧
      v.drift = ∑ r, pen * intervalChange (past r) (future r) (i r) (j r) := by
  let x := chooseLevelsGrid cfg p edges tgt win prev
  let q := fun r => speakerMissFactor cfg p edges tgt r (win r)
  obtain ⟨i, hi⟩ := chooseLevelsGrid_grid_mem cfg p edges tgt win prev hs
  have h := score_gap_change cfg p tgt (fun r => rawTable p.knobs.latGrid (win r)) q
    x alt hi hj hmax hs
  dsimp only [decisionTerms, compareWindow]
  simp only [evalBayesErmScoreList_eq]
  refine ⟨?_, sub_nonneg.mpr (forecast_min_le cfg p edges tgt win x hi hmax hs),
    sub_nonneg.mpr (forecast_min_le cfg p edges tgt win alt hj hmax hs), ?_, ?_, i, hi,
    score_gap_raw cfg p tgt past win x alt hi hj hmax hs,
    score_gap_raw cfg p tgt future past x alt hi hj hmax hs⟩
  · have hsub (a b : ℝ) : Unisono.Spec.UnifiedWorldKernel.sSub a b = a - b := rfl
    simp only [hsub]
    ring
  · refine h.trans (Finset.sum_congr rfl fun r _ => ?_)
    rw [(hi r).1, (hj r).1, gridFloorIdx_gridPoint hmax (hi r).2,
      gridFloorIdx_gridPoint hmax (hj r).2]
    rfl
  · unfold decisionCharge decisionTimingRestore
    dsimp only
    rw [← Finset.sum_add_distrib]
    refine h.trans_le (Finset.sum_le_sum fun r _ => ?_)
    rw [(hi r).1, (hj r).1, gridFloorIdx_gridPoint hmax (hi r).2,
      gridFloorIdx_gridPoint hmax (hj r).2]
    let raw := rawTable p.knobs.latGrid (win r)
    refine (intervalMovement_split cfg p (q r) (priceMisses cfg p tgt raw) raw (i r) (j r)).trans_le ?_
    exact add_le_add (intervalCharge_bounds cfg p edges tgt r (win r) hmax hp (hi r).2 (hj r).2).1 le_rfl

namespace FirstFill

section
omit [DecidableEq H]

/-- Score at one speaker, including the nominal cost of the first fill. -/
private def term (p : DerivedParams ℝ) (pen price t x a q : ℝ) : ℝ :=
  p.weights.sync * (x-a)^2 + p.weights.latency * x + p.weights.tracking * (x-t)^2 +
    pen * q + price * x

/-- Clipping the anchor too makes the sync term harmless for every speaker.
Above the cap the linear approximation leaves a nonnegative tracking square. -/
private theorem clip_term (p : DerivedParams ℝ) (pen price t x a L q q' low : ℝ)
    (hs : 0 ≤ p.weights.sync) (ht : 0 ≤ p.weights.tracking) (hp : 0 ≤ pen)
    (hl : 0 ≤ price + p.weights.latency + p.weights.tracking * (L+L-(t+t)))
    (hq : low ≤ q) (hq' : low ≤ q') (keep : Bool)
    (hk : if keep then x ≤ L else L ≤ x) :
    (price + p.weights.latency + p.weights.tracking * (L+L-(t+t))) * (x-L) ≤
      term p pen price t x a q -
        term p pen price t (min x L) (min a L) (if keep then q else q') +
          pen * (q' - low) := by
  have hd : |min x L - min a L| ≤ |x-a| := by
    simpa only [sub_self, abs_zero, max_eq_left (abs_nonneg (x-a))] using
      abs_min_sub_min_le_max x L a L
  have hsync := mul_le_mul_of_nonneg_left (sq_le_sq.mpr hd) hs
  unfold term
  cases keep
  · change L ≤ x at hk
    simp only [min_eq_right hk, Bool.false_eq_true, ↓reduceIte] at hsync ⊢
    linarith only [hsync, mul_nonneg ht (sq_nonneg (x-L)), mul_le_mul_of_nonneg_left hq hp]
  · change x ≤ L at hk
    simp only [min_eq_left hk, ↓reduceIte] at hsync ⊢
    linarith only [hsync, mul_nonpos_of_nonneg_of_nonpos hl (sub_nonpos.mpr hk),
      mul_nonneg hp (sub_nonneg.mpr hq')]

private theorem empty_cap (p : DerivedParams ℝ) (best : Fin R → ℝ)
    (hm : 0 < p.knobs.maxLat) {j : ℕ} (hj : j ≤ max 1 p.knobs.latGrid) :
    cappedLevels p [] best j = fun r =>
      min (best r) (gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat j) := by
  let g := max 1 p.knobs.latGrid
  let G := gridPoint g p.knobs.maxLat
  have hz : G 0 = 0 := by
    change p.knobs.maxLat * (((0 : ℕ) : ℝ) / (max 1 g : ℕ) *
      (((0 : ℕ) : ℝ) / (max 1 g : ℕ))) = 0
    simp only [Nat.cast_zero, zero_div, mul_zero]
  funext r
  change min (best r) (max (G (gridFloorIdx g p.knobs.maxLat
    (max 0 (min 0 p.knobs.maxLat)))) (G j)) = _
  have hf : gridFloorIdx g p.knobs.maxLat 0 = 0 := by
    rw [← hz]
    exact gridFloorIdx_gridPoint hm (Nat.zero_le _)
  rw [min_eq_left hm.le, max_self, hf, hz, max_eq_right (drain_grid_bounds p hm.le hj).1]

private theorem clip_le [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (renewal : ℝ)
    (best : Fin R → ℝ) (score : (Fin R → ℝ) → ℝ)
    (hm : 0 < p.knobs.maxLat) {j : ℕ} (hj : j ≤ max 1 p.knobs.latGrid) :
    let L := gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat j
    let x := (refineLevels cfg p renewal [] best best score).1
    let charge := fun z => score z + initialPrice cfg p renewal [] z
    charge x ≤ charge (fun r => min (x r) L) := by
  intro L x charge
  have h := (first_cap_le cfg p renewal best score).2 j hj
  rw [empty_cap p best hm hj] at h
  let cost := capCost cfg p renewal [] best score
  let k := (cheapestCap (max 1 p.knobs.latGrid) cost).1
  have hx : x = cappedLevels p [] best k ∨ x = best := by
    dsimp only [x, refineLevels]
    split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl
  suffices he : (fun r => min (x r) L) = x ∨
      (fun r => min (x r) L) = fun r => min (best r) L by
    rcases he with he | he
    · rw [he]
    · rw [he]
      exact h
  rcases hx with hx | hx
  · rw [hx, empty_cap p best hm (cheapestCap_spec _ cost).1]
    rcases le_total k j with hkj | hjk
    · exact Or.inl (funext fun r => min_eq_left ((min_le_right _ _).trans
        (drain_grid_mono p hm.le hkj)))
    · exact Or.inr (funext fun r => by rw [min_assoc, min_eq_right (drain_grid_mono p hm.le hjk)])
  · exact Or.inr (by rw [hx])

end

section

private def fillPrice [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (a : ℝ) : ℝ :=
  openingShare cfg p a * (p.weights.missed * cfg.rate / p.knobs.ermRoundDur)

private theorem priced_grid [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (a t : ℝ)
    (q : Fin R → List ℝ) (x : Fin R → ℝ) (i : Fin R → ℕ)
    (hx : ∀ r, x r = gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat (i r) ∧
      i r ≤ max 1 p.knobs.latGrid)
    (hm : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync)
    (hc : 0 ≤ p.weights.missed * cfg.rate / p.knobs.ermRoundDur) :
    let g := max 1 p.knobs.latGrid
    let price := fillPrice cfg p a
    let cost := evalBayesErmScore cfg p q t x + initialPrice cfg p a [] x
    let sum := fun m => ∑ r, term p (gridPenalty cfg p) price t (x r)
      (gridPoint g p.knobs.maxLat m) ((q r).getD (i r) 1)
    ∃ m ≤ g, cost = sum m ∧ ∀ k ≤ g, cost ≤ sum k := by
  intro g price cost sum
  have hpos (r) : 0 ≤ x r := (hx r).1.symm ▸ (drain_grid_bounds p hm.le (hx r).2).1
  have fee : initialPrice cfg p a [] x = ∑ r, price * x r := by
    simp only [initialPrice, List.isEmpty_nil, ↓reduceIte, bufferCost_eq]
    change openingShare cfg p a * max 0 (p.weights.missed * cfg.rate / p.knobs.ermRoundDur *
      ∑ r, max 0 (x r - 0)) = _
    simp_rw [sub_zero, max_eq_right (hpos _)]
    rw [max_eq_right (mul_nonneg hc (Finset.sum_nonneg fun r _ => hpos r)),
      ← mul_assoc, Finset.mul_sum]
    rfl
  obtain ⟨m,hmg,he,hk⟩ := evalBayesErmScore_grid_eq cfg p q t hx hm hs
  refine ⟨m,hmg,?_,fun k hkg => ?_⟩
  · dsimp only [cost, sum, term]
    rw [he, fee, Finset.sum_add_distrib (s := Finset.univ) (g := fun r => price * x r)]
    rfl
  · dsimp only [cost, sum, term]
    rw [fee, Finset.sum_add_distrib (s := Finset.univ) (g := fun r => price * x r)]
    exact add_le_add (hk k hkg) le_rfl

private theorem clipped_mass [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (a t : ℝ)
    (q : Fin R → List ℝ) (x : Fin R → ℝ) (i : Fin R → ℕ)
    (hx : ∀ r, x r = gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat (i r) ∧
      i r ≤ max 1 p.knobs.latGrid)
    (hm : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) (ht : 0 ≤ p.weights.tracking)
    (hc : 0 ≤ p.weights.missed * cfg.rate / p.knobs.ermRoundDur) (hp : 0 ≤ gridPenalty cfg p)
    (hq : ∀ r k, k ≤ max 1 p.knobs.latGrid →
      (q r).getD (max 1 p.knobs.latGrid) 1 ≤ (q r).getD k 1)
    (j : ℕ) (hj : j ≤ max 1 p.knobs.latGrid) :
    let g := max 1 p.knobs.latGrid
    let L := gridPoint g p.knobs.maxLat j
    let slope := openingSlope cfg p a t L
    let cost := fun z => evalBayesErmScore cfg p q t z + initialPrice cfg p a [] z
    0 ≤ slope → cost x ≤ cost (fun r => min (x r) L) →
      slope * ((∑ r, x r) - R * L) ≤ gridPenalty cfg p *
        ∑ r, ((q r).getD j 1 - (q r).getD g 1) := by
  intro g L slope cost hsl hcap
  let G := gridPoint g p.knobs.maxLat
  let y := fun r => min (x r) L
  let u := fun r => min (i r) j
  have hG := drain_grid_mono p hm.le
  have hy (r) : y r = G (u r) ∧ u r ≤ g := by
    refine ⟨?_, (min_le_right _ _).trans hj⟩
    dsimp only [y, u]
    rw [(hx r).1, show G (min (i r) j) = _ from hG.map_min]
  obtain ⟨m,hmg,he,_⟩ := priced_grid cfg p a t q x i hx hm hs hc
  obtain ⟨_,_,_,hb⟩ := priced_grid cfg p a t q y u hy hm hs hc
  have hc' := he.symm.le.trans (hcap.trans (hb (min m j) ((min_le_left _ _).trans hmg)))
  have hsum := sub_nonpos.mpr hc'
  have ht' : (R : ℝ) * L = ∑ _ : Fin R, L := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [ht', ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  refine le_trans ?_ (add_le_of_nonpos_left hsum)
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ => ?_
  have hk : if decide (i r ≤ j) then x r ≤ L else L ≤ x r := by
    rw [(hx r).1]
    simp only [decide_eq_true_eq]
    split
    · exact hG (by assumption)
    · exact hG (le_of_not_ge (by assumption))
  have hu : (q r).getD (u r) 1 =
      if decide (i r ≤ j) then (q r).getD (i r) 1 else (q r).getD j 1 := by
    simp only [u, min_def, decide_eq_true_eq]
    split <;> rfl
  rw [hu, hG.map_min]
  exact clip_term p _ (fillPrice cfg p a) t (x r) (G m) L _ _ _ hs ht hp hsl
    (hq r _ (hx r).2) (hq r j hj) _ hk

omit [DecidableEq H] in
theorem openingLimit_le [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) (a t : ℝ)
    (q : Fin R → List ℝ) :
    openingLimit cfg p a t q ≤ R * p.knobs.maxLat := by
  let g := max 1 p.knobs.latGrid
  refine ((cheapestCap_spec g (openingLimitAt cfg p a t q)).2.2 g le_rfl).trans ?_
  have hg : 0 < (g : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  have htop : gridPoint g p.knobs.maxLat g = p.knobs.maxLat := by
    unfold gridPoint
    rw [show max 1 g = g from max_eq_right (le_max_left _ _)]
    change p.knobs.maxLat * ((g / (g : ℝ)) * (g / (g : ℝ))) = _
    rw [div_self hg.ne', one_mul, mul_one]
  unfold openingLimitAt
  dsimp only
  split
  · rw [foldl_sum_finRange]
    change (R : ℝ) * gridPoint g p.knobs.maxLat g + gridPenalty cfg p *
      (∑ r, ((q r).getD g 1 - (q r).getD g 1)) / _ ≤ _
    rw [htop]
    simp only [sub_self, Finset.sum_const_zero, mul_zero, zero_div, add_zero, le_refl]
  · exact le_rfl

/-- The chosen initial fill is bounded using only the forecast, target and
marginal price at each candidate deadline. No receiver assumptions enter. -/
theorem chosen_le [population : WorldPrior ℝ] [TimingSupport population] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (t : ℝ) (win : Fin R → AlgSpeakerStats ℝ)
    (hm : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) (ht : 0 ≤ p.weights.tracking)
    (hc : 0 ≤ p.weights.missed * cfg.rate / p.knobs.ermRoundDur) (hp : 0 ≤ gridPenalty cfg p) :
    let q := fun r => speakerMissFactor cfg p edges t r (win r)
    let a := probeRenewal cfg p edges
    (∑ r, chooseLevelsHyst cfg p edges t win [] r) ≤ openingLimit cfg p a t q := by
  intro q a
  let g := max 1 p.knobs.latGrid
  let x := chooseLevelsHystRaw cfg p edges t win []
  let score := evalBayesErmScore cfg p q t
  obtain ⟨idx,hx⟩ := chooseLevelsHystRaw_grid_mem cfg p edges t win [] hs
  let cost := openingLimitAt cfg p a t q
  obtain ⟨hj,he,_⟩ := cheapestCap_spec g cost
  let j := (cheapestCap g cost).1
  let L := gridPoint g p.knobs.maxLat j
  let slope := openingSlope cfg p a t L
  change (∑ r, x r) ≤ (cheapestCap g cost).2
  rw [he]
  change (∑ r, x r) ≤ openingLimitAt cfg p a t q j
  unfold openingLimitAt
  dsimp only
  split
  · next h =>
    have hsl : 0 < slope := of_decide_eq_true h
    have hq (r k) (hk : k ≤ g) : (q r).getD g 1 ≤ (q r).getD k 1 := by
      dsimp only [q]
      exact speakerMissFactor_antitone cfg p edges t r (win r) hm hk (le_refl g)
    have hclip := clip_le cfg p a (chooseBayesErm cfg p edges t win) score hm hj
    have hb := clipped_mass cfg p a t q x idx hx hm hs ht hc hp hq j hj hsl.le hclip
    rw [foldl_sum_finRange]
    change (∑ r, x r) ≤ R * L + gridPenalty cfg p *
      (∑ r, ((q r).getD j 1 - (q r).getD g 1)) / slope
    rw [add_comm, ← sub_le_iff_le_add, le_div_iff₀ hsl, mul_comm]
    exact hb
  · change (∑ r, x r) ≤ (R : ℝ) * p.knobs.maxLat
    refine (Finset.sum_le_sum (g := fun _ => p.knobs.maxLat) fun r _ =>
      (hx r).1.le.trans (drain_grid_bounds p hm.le (hx r).2).2).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end

end FirstFill

/-! ## Separate caps on the same physical receipts -/

/-- Apply the sender's existing cap rule separately at each speaker. -/
def separateLevels (p : DerivedParams ℝ) (lower : List (Fin R × ℝ))
    (best : Fin R → ℝ) (k : Fin R → ℕ) : Fin R → ℝ :=
  fun r => cappedLevels p lower best (k r) r

def separateOffers (p : DerivedParams ℝ) (lower : List (Fin R × ℝ))
    (best base : Fin R → ℝ) : Set (Fin R → ℝ) :=
  insert base (separateLevels p lower best '' {k | ∀ r, k r ≤ max 1 p.knobs.latGrid})

/-- Remove the old lower endpoints while keeping the forecast ceilings
and the incumbent. The actual descent limiter still applies to every choice. -/
def ceilingOffers (p : DerivedParams ℝ) (best base : Fin R → ℝ) : Set (Fin R → ℝ) :=
  insert base {x | x ∈ gridCommands p R ∧ ∀ r, x r ≤ best r}

private theorem separateLevels_grid (p : DerivedParams ℝ) (lower : List (Fin R × ℝ))
    (best : Fin R → ℝ)
    (hc : ∀ j ≤ max 1 p.knobs.latGrid, cappedLevels p lower best j ∈ gridCommands p R)
    (k : Fin R → ℕ) (hk : ∀ r, k r ≤ max 1 p.knobs.latGrid) :
    separateLevels p lower best k ∈ gridCommands p R := by
  choose i hi using fun r => hc (k r) (hk r)
  exact ⟨fun r => i r r, fun r => hi r r⟩

theorem separateOffers_subset_ceiling (p : DerivedParams ℝ) (lower : List (Fin R × ℝ))
    (best base : Fin R → ℝ)
    (hc : ∀ j ≤ max 1 p.knobs.latGrid, cappedLevels p lower best j ∈ gridCommands p R) :
    separateOffers p lower best base ⊆ ceilingOffers p best base := by
  rintro _ (rfl | ⟨k,hk,rfl⟩)
  · exact Set.mem_insert _ _
  exact Set.mem_insert_of_mem _ ⟨separateLevels_grid p lower best hc k hk,
    fun _ => min_le_left _ _⟩

theorem separateOffers_empty (p : DerivedParams ℝ) (best base : Fin R → ℝ)
    (hm : 0 < p.knobs.maxLat)
    (hc : ∀ j ≤ max 1 p.knobs.latGrid, cappedLevels p [] best j ∈ gridCommands p R) :
    separateOffers p [] best base = ceilingOffers p best base := by
  refine Set.Subset.antisymm (separateOffers_subset_ceiling p [] best base hc) ?_
  rintro x (rfl | ⟨⟨k,hk⟩,hle⟩)
  · exact Set.mem_insert _ _
  refine Set.mem_insert_of_mem _ ⟨k, fun r => (hk r).2, funext fun r => ?_⟩
  unfold separateLevels
  rw [FirstFill.empty_cap p best hm (hk r).2]
  exact (congrArg (min (best r)) (hk r).1.symm).trans (min_eq_right (hle r))

/-- The independent search uses the same projection as the sender.
Only the lower endpoint of the cap family is allowed to vary. -/
theorem chooseIndependentCaps_minimum [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (prev lower : List (Fin R × ℝ)) (best : Fin R → ℝ) (q : Fin R → List ℝ) (tgt : ℝ)
    (hc : ∀ j ≤ max 1 p.knobs.latGrid, cappedLevels p lower best j ∈ gridCommands p R)
    (hm : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) :
    let x := chooseIndependentCaps cfg p prev lower best q tgt
    let score := evalBayesErmScore cfg p q tgt
    let choices := separateLevels p lower best '' {k | ∀ r, k r ≤ max 1 p.knobs.latGrid}
    x ∈ projectOffer cfg p prev '' choices ∧
      ∀ y ∈ choices, score x ≤ score (projectOffer cfg p prev y) := by
  intro x score choices
  let g := max 1 p.knobs.latGrid
  let pt := gridPoint g p.knobs.maxLat
  let idx := fun r j => reachableIndex cfg p prev r
    (gridFloorIdx g p.knobs.maxLat (cappedLevels p lower best j r))
  have proj (k : Fin R → ℕ) (hk : ∀ r, k r ≤ g) (r) :
      projectOffer cfg p prev (separateLevels p lower best k) r = pt (idx r (k r)) ∧
      idx r (k r) ≤ g := by
    let y := separateLevels p lower best k
    obtain ⟨j,hj⟩ := separateLevels_grid p lower best hc k hk
    have e : idx r (k r) = reachableIndex cfg p prev r (j r) := by
      change reachableIndex cfg p prev r (gridFloorIdx g p.knobs.maxLat
        (separateLevels p lower best k r)) = _
      rw [(hj r).1, gridFloorIdx_gridPoint hm (hj r).2]
    rw [e]
    exact reachableIndex_grid cfg p prev hm y hj r
  exact projected_minimum cfg p prev q tgt (separateLevels p lower best) idx hm hs proj

private theorem independent_isLeast [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (prev lower : List (Fin R × ℝ)) (best base : Fin R → ℝ)
    (q : Fin R → List ℝ) (tgt : ℝ)
    (hc : ∀ j ≤ max 1 p.knobs.latGrid, cappedLevels p lower best j ∈ gridCommands p R)
    (hm : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) :
    let score := evalBayesErmScore cfg p q tgt
    let d := fun x => score (projectOffer cfg p prev x)
    IsLeast (d '' separateOffers p lower best base)
      (min (d base) (score (chooseIndependentCaps cfg p prev lower best q tgt))) := by
  intro score d
  let x := chooseIndependentCaps cfg p prev lower best q tgt
  obtain ⟨⟨y,hy,e⟩,h⟩ := chooseIndependentCaps_minimum cfg p prev lower best q tgt hc hm hs
  constructor
  · rcases le_total (d base) (score x) with hle | hle
    · exact ⟨base, Set.mem_insert _ _, (min_eq_left hle).symm⟩
    · exact ⟨y, Set.mem_insert_of_mem _ hy, (congrArg score e).trans (min_eq_right hle).symm⟩
  rintro _ ⟨z,hz,rfl⟩
  rcases hz with rfl | hz
  · exact min_le_left _ _
  exact (min_le_right _ _).trans (h _ hz)

/-- Retaining the incumbent gives attained minima over nested sets.
The shared anchor may change at either step. -/
theorem capMinima_spec [WorldPrior ℝ] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (prev : List (Fin R × ℝ)) (best base : Fin R → ℝ) (q : Fin R → List ℝ) (tgt : ℝ)
    (hc : ∀ lower, ∀ j ≤ max 1 p.knobs.latGrid,
      cappedLevels p lower best j ∈ gridCommands p R)
    (hm : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync) :
    let c := capMinima cfg p prev best base q tgt
    let d := fun x => evalBayesErmScore cfg p q tgt (projectOffer cfg p prev x)
    IsLeast (d '' separateOffers p prev best base) c.independent ∧
      IsLeast (d '' ceilingOffers p best base) c.ceiling ∧ c.ceiling ≤ c.independent := by
  intro c d
  have h (lower) := independent_isLeast cfg p prev lower best base q tgt (hc lower) hm hs
  have hi : IsLeast (d '' separateOffers p prev best base) c.independent := by
    simp only [c, capMinima, evalBayesErmScoreList_eq]
    exact h prev
  have he : IsLeast (d '' ceilingOffers p best base) c.ceiling := by
    rw [← separateOffers_empty p best base hm (hc [])]
    simp only [c, capMinima, evalBayesErmScoreList_eq]
    split
    next hnil =>
      have eq := List.isEmpty_iff.mp hnil
      subst prev
      exact h []
    · exact h []
  obtain ⟨x,hx,ex⟩ := hi.1
  exact ⟨hi,he,he.2 ⟨x,separateOffers_subset_ceiling p prev best base (hc prev) hx,ex⟩⟩

end Unisono.Solutions.Tight
