-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Kernel
public import Unisono.Solutions.Adaptive.UnifiedTightDevL2
import Unisono.Solutions.Adaptive.UnifiedTightWindowRun
import Unisono.Solutions.Adaptive.CodedRunMessages

/-!
# Spread of the commanded playout times

The raw forecast choices compete with every common grid deadline.
After that choice the sender can limit decreases using the old levels. A
diameter bound survives this step without adding a new copy of the
old spread. Apply it to the actual history used on a played frame.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight.Bellman
open Finset
open scoped Classical
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.UnifiedTightWindowKernel
open Unisono.Solutions.Adaptive (coded_step handle_views_eq)

set_option linter.concreteInstances false

variable {H : Type} {R : ℕ} [pop : WorldPrior ℝ]

/-- All three terms of the jump price depend only on changes, including
the free portion of a transition and the reserve beyond the window. -/
private theorem jump_shift (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (prev : List (Fin R × ℝ)) (x : Fin R → ℝ) :
    jumpThreshold cfg p prev x =
      jumpThreshold cfg p [] (fun r => x r - assocGet prev r 0) := by
  have he (r : Fin R) : assocGet ([] : List (Fin R × ℝ)) r 0 = 0 := rfl
  simp only [jumpThreshold_eq, transitionPrice_eq, retentionPrice_eq,
    retentionReserve_eq, bufferCost_eq, he, sub_zero]

private theorem hold_le (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (prev : List (Fin R × ℝ)) (hn : ∀ r, 0 ≤ assocGet prev r 0)
    (hp : 0 ≤ p.weights.missed * cfg.rate / p.knobs.ermRoundDur) :
    holdCeiling cfg p prev ≤ holdBudget cfg p := by
  let top := fun _ : Fin R => p.knobs.maxLat
  let renewal := max 0 (renewalShare p.knobs.ermRoundDur)
  change capPrice cfg p renewal prev top ≤
    max (capPrice cfg p renewal [] top) (max 0 (jumpThreshold cfg p [] top))
  cases prev with
  | nil => exact le_max_left ..
  | cons a l =>
    refine le_max_of_le_right (max_le_max le_rfl ?_)
    rw [jump_shift, jumpThreshold_eq, jumpThreshold_eq]
    have h (r : Fin R) : top r - assocGet (a :: l) r 0 ≤ top r := sub_le_self _ (hn r)
    refine add_le_add (max_le_max ?_ (transitionPrice_mono cfg p [] hp h))
      (retentionPrice_mono cfg p [] hp h)
    split
    · exact le_rfl
    · exact min_le_min le_rfl (bufferCost_mono cfg p [] hp h)

omit pop in
private theorem half_distance (x : Fin R → ℝ) {w a b : ℝ} (hw : 0 < w)
    (h : ∑ r, w * (x r - a)^2 ≤ b) (i j : Fin R) :
    |x i - x j| / 2 ≤ Real.sqrt (b / (2*w)) := by
  by_cases hij : i = j
  · rw [hij, sub_self, abs_zero, zero_div]
    exact Real.sqrt_nonneg _
  have hs : w * (x i - a)^2 + w * (x j - a)^2 ≤ b := by
    have sub := sum_le_sum_of_subset_of_nonneg (f := fun r => w * (x r - a)^2)
      (subset_univ ({i,j} : Finset (Fin R))) (fun _ _ _ => mul_nonneg hw.le (sq_nonneg _))
    rw [sum_pair hij] at sub
    exact sub.trans h
  apply Real.le_sqrt_of_sq_le
  rw [div_pow, sq_abs, le_div_iff₀ (by positivity : 0 < 2*w)]
  linarith only [hs, mul_nonneg hw.le (sq_nonneg (x i + x j - 2*a))]

omit pop in
/-- Give the whole group speaker i's deadline. The change at speaker
j is charged against the reverse assignment, once for each pair. -/
private theorem average_offers (cost : Fin R → Fin R → ℝ) {sync hold price : ℝ}
    (hR : 0 < R)
    (offer : ∀ i, sync + ∑ r, cost r r ≤ (∑ r, cost r i) + hold)
    (pair : ∀ i j, cost j i - cost j j + (cost i j - cost i i) ≤ price) :
    sync ≤ ((R-1 : ℕ) : ℝ) * price / 2 + hold := by
  let d (i j : Fin R) := cost j i - cost j j
  have change (i : Fin R) : sync - hold ≤ ∑ j, d i j := by
    unfold d
    rw [sum_sub_distrib]
    linarith only [offer i]
  have row (i : Fin R) :
      (∑ j, (d i j + d j i)) ≤ ((R-1 : ℕ) : ℝ) * price := by
    rw [← add_sum_erase _ _ (mem_univ i), show d i i = 0 from sub_self _, add_zero, zero_add]
    exact (sum_le_sum (fun j _ => pair i j)).trans_eq (by
      rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul])
  have upper := sum_le_sum (s := univ) (fun i _ => row i)
  have lower := sum_le_sum (s := univ) (fun i _ => change i)
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at upper lower
  rw [show (∑ i, ∑ j, d j i) = ∑ i, ∑ j, d i j from sum_comm] at upper
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hR : (0 : ℝ) < R)
  linarith only [upper, lower]

section Offers

variable [DecidableEq H] [TimingSupport pop] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
  (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ) (win : Fin R → AlgSpeakerStats ℝ)

local notation "table" => fun r => speakerMissFactor cfg p edges tgt r (win r)

section Delivered

local notation "Gd" => gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat
local notation "risk" => fun r => speakerMissRisk cfg p edges r (win r)

/-- Sender-side comparison with timing charged only on forecast delivery.
The synchronization anchor and interruption proxy are unchanged. -/
def deliveryOffer (r : Fin R) (j a : ℕ) : ℝ :=
  let L := Gd j
  let q := ((risk) r).getD j 1
  let T := p.weights.latency * L + p.weights.tracking * (L-tgt)^2
  p.weights.sync * (L - Gd a)^2 + (1-q)*T + forecastMissPrice cfg p * q

/-- Excess over the delivery-weighted offer at a grid point. The blocked
branch retains only early tracking or timing beyond the miss price. -/
def extraTiming (r : Fin R) (j : ℕ) : ℝ :=
  let L := Gd j
  let T := p.weights.latency * L + p.weights.tracking * (L-tgt)^2
  if coldSyncBlocked cfg p edges r (win r) then
    max (p.weights.tracking * (max 0 (tgt-L))^2) (T - forecastMissPrice cfg p)
  else ((risk) r).getD j 1 * T

/-- The sender's price covers the delivery-weighted price at every
deadline. The excess is at most the timing charge on predicted misses. -/
theorem deliveryOffer_price (hm : 0 < p.knobs.maxLat) (ha : 0 ≤ p.weights.latency)
    (hb : 0 ≤ p.weights.tracking) (hp : 0 ≤ forecastMissPrice cfg p)
    (r : Fin R) {j : ℕ} (hj : j ≤ max 1 p.knobs.latGrid) (a : ℕ) :
    let L := Gd j
    let T := p.weights.latency * L + p.weights.tracking * (L-tgt)^2
    let D := extraTiming cfg p edges tgt win r j
    let q := ((risk) r).getD j 1
    let f := ((table) r).getD j 1
    p.weights.sync * (L - Gd a)^2 + p.weights.latency * L +
        p.weights.tracking * (L-tgt)^2 + forecastMissPrice cfg p * f =
      deliveryOffer cfg p edges tgt win r j a + D ∧ 0 ≤ D ∧ D ≤ q*T := by
  intro L T D q f
  let M := forecastMissPrice cfg p
  let S := p.weights.sync * (L - Gd a)^2
  have hl : 0 ≤ L := (drain_grid_bounds p hm.le hj).1
  have hf : 0 ≤ f ∧ f ≤ 1 := by
    have h := speakerMissFactor_bounds cfg p edges tgt r (win r) hj
    exact ⟨h.1,h.2.1⟩
  rw [add_assoc S]
  change S + T + M*f = S + (1-q)*T + M*q + D ∧ _
  by_cases hc : coldSyncBlocked cfg p edges r (win r) = true
  · have hq : q = 1 := by
      simp [q, speakerMissRisk, hc, List.getD_eq_getElem?_getD, Nat.lt_succ_of_le hj]
      rfl
    have hprice : T + M*f = M + D := by
      unfold f D extraTiming
      rw [speakerMissFactor_getD_eq cfg p edges tgt r (win r) hj]
      simp only [modelMissFactor, hc, ↓reduceIte, speakerEmpProbAt,
        coldSyncBlocked_empty cfg p edges r (win r) hc, Nat.zero_sub, Nat.cast_zero, zero_div, zero_add]
      exact blockedMissFactor_score cfg p tgt L hl ha hb hp
    have hd : 0 ≤ D := by
      simp only [D, extraTiming, hc, ↓reduceIte]
      exact (mul_nonneg hb (sq_nonneg _)).trans (le_max_left ..)
    rw [hq, sub_self, zero_mul, one_mul, mul_one, add_zero, add_assoc S T, hprice, add_assoc]
    exact ⟨rfl, hd, by linarith only [hprice, mul_le_of_le_one_right hp hf.2]⟩
  · have hq : q = f := by simp only [q, f, speakerMissRisk, speakerMissFactor, hc, Bool.false_eq_true, ↓reduceIte]
    have hd : D = q*T := by simp only [D, extraTiming, hc, Bool.false_eq_true, ↓reduceIte]; rfl
    rw [hd, hq]
    exact ⟨by ring, mul_nonneg hf.1 (add_nonneg (mul_nonneg ha hl)
      (mul_nonneg hb (sq_nonneg _))), le_rfl⟩

/-- Compare the actual proposal before the descent limiter with any grid
offer, including distinct deadlines for different remote receivers. Excess
timing on the proposal is deducted from the competitor's allowance. This
controls a decision error under the sender's forecasts only. -/
theorem raw_deliveryOffer_le (prev : List (Fin R × ℝ)) (hm : 0 < p.knobs.maxLat)
    (hs : 0 ≤ p.weights.sync) (ha : 0 ≤ p.weights.latency) (hb : 0 ≤ p.weights.tracking)
    (hp : 0 ≤ forecastMissPrice cfg p) :
    let raw := chooseLevelsHystRaw cfg p edges tgt win prev
    let cost (j : Fin R → ℕ) (a : ℕ) := ∑ r, deliveryOffer cfg p edges tgt win r (j r) a
    let extra (j : Fin R → ℕ) := ∑ r, extraTiming cfg p edges tgt win r (j r)
    ∃ (i : Fin R → ℕ) (a : ℕ), (∀ r, raw r = Gd (i r) ∧ i r ≤ max 1 p.knobs.latGrid) ∧
      a ≤ max 1 p.knobs.latGrid ∧ ∀ (j : Fin R → ℕ) (b : ℕ),
      (∀ r, j r ≤ max 1 p.knobs.latGrid) → b ≤ max 1 p.knobs.latGrid →
      cost i a - cost j b ≤ extra j - extra i + decisionHoldCharge cfg p edges tgt win prev := by
  intro raw cost extra
  obtain ⟨i, hi⟩ := chooseLevelsHystRaw_grid_mem cfg p edges tgt win prev hs
  obtain ⟨a, ha', he, _⟩ := evalBayesErmScore_grid_eq cfg p (table) tgt hi hm hs
  have price := deliveryOffer_price cfg p edges tgt win hm ha hb hp
  have eq : evalBayesErmScore cfg p (table) tgt raw = cost i a + extra i := by
    rw [he]
    unfold cost extra
    rw [← sum_add_distrib]
    exact sum_congr rfl fun r _ => by rw [(hi r).1]; exact (price r (hi r).2 a).1
  refine ⟨i, a, hi, ha', ?_⟩
  intro j b hj hgrid
  have opt : evalBayesErmScore cfg p (table) tgt (chooseBayesErm cfg p edges tgt win) ≤
      cost j b + extra j := by
    refine (chooseBayesErm_le_any_grid cfg p edges tgt win hgrid hj hm hs).trans_eq ?_
    unfold cost extra
    rw [← sum_add_distrib]
    exact sum_congr rfl fun r _ => (price r (hj r) b).1
  have h := chooseLevelsHystRaw_score_le cfg p edges tgt win prev
  change evalBayesErmScore cfg p (table) tgt raw ≤ _ at h
  rw [eq] at h
  linarith only [h, opt]

end Delivered

/-- Raising a receiver's deadline can only reduce its miss coefficient.
The other receiver's coefficient can increase by at most one. -/
private theorem pair_change (hm : 0 < p.knobs.maxLat) (j : Fin R → ℕ)
    (hj : ∀ r, j r ≤ max 1 p.knobs.latGrid) (i k : Fin R) :
    let q := fun r t => ((table) r).getD (j t) 1
    q k i - q k k + (q i k - q i i) ≤ 1 := by
  intro q
  have mono (r a b : Fin R) (hab : j a ≤ j b) : q r b ≤ q r a := by
    dsimp only [q]
    rw [speakerMissFactor_getD_eq cfg p edges tgt r (win r) (hj b),
      speakerMissFactor_getD_eq cfg p edges tgt r (win r) (hj a)]
    exact add_le_add (speakerEmpProbAt_antitone _ _ hab)
      (modelMissFactor_antitone cfg p edges tgt r (win r) hm hab)
  have diff (r a b : Fin R) : q r a - q r b ≤ 1 :=
    (sub_le_self _ (speakerMissFactor_bounds cfg p edges tgt r (win r) (hj b)).1).trans
      (speakerMissFactor_bounds cfg p edges tgt r (win r) (hj a)).2.1
  rcases le_total (j i) (j k) with h | h
  · exact add_le_of_le_of_nonpos (diff k i k) (sub_nonpos.mpr (mono i i k h))
  · exact add_le_of_nonpos_of_le (sub_nonpos.mpr (mono k k i h)) (diff i k i)

/-- The latency and tracking prices of swapping two raw commands
cancel. Consequently this comparison does not need a bound on the
target, the grid spacing, or the size of either timing weight. -/
theorem raw_sync_le_misses (prev : List (Fin R × ℝ)) (hR : 0 < R)
    (hm : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync)
    (hp : 0 ≤ forecastMissPrice cfg p) :
    let raw := chooseLevelsHystRaw cfg p edges tgt win prev
    ∃ a : ℝ, ∑ r, p.weights.sync * (raw r - a)^2 ≤
      missSpreadBudget cfg p + decisionHoldCharge cfg p edges tgt win prev := by
  intro raw
  let price := forecastMissPrice cfg p
  let cost (r i : Fin R) (j : ℕ) :=
    p.weights.latency * raw i + p.weights.tracking * (raw i - tgt)^2 +
      price * ((table) r).getD j 1
  obtain ⟨j, hj⟩ := chooseLevelsHystRaw_grid_mem cfg p edges tgt win prev hs
  obtain ⟨m, _, he, _⟩ := evalBayesErmScore_grid_eq cfg p (table) tgt hj hm hs
  let a := gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat m
  let s r := p.weights.sync * (raw r - a)^2
  have score : evalBayesErmScore cfg p (table) tgt raw =
      (∑ r, s r) + ∑ r, cost r r (j r) := by
    rw [he, ← sum_add_distrib]
    exact sum_congr rfl fun r _ => by simp only [cost, s, add_assoc]; rfl
  refine ⟨a, ?_⟩
  have budget : missSpreadBudget cfg p = ((R-1 : ℕ) : ℝ) * price / 2 := by
    rw [← (one_add_one_eq_two : (1 : ℝ) + 1 = 2)]; rfl
  rw [budget]
  refine average_offers (fun r i => cost r i (j i)) hR ?_ ?_
  · intro i
    change (∑ r, s r) + (∑ r, cost r r (j r)) ≤ _
    rw [← score]
    refine (chooseLevelsHystRaw_score_le cfg p edges tgt win prev).trans (add_le_add ?_ le_rfl)
    refine (chooseBayesErm_le_any_grid cfg p edges tgt win (hj i).2
      (fun _ => (hj i).2) hm hs).trans_eq ?_
    refine sum_congr rfl fun r _ => ?_
    have hi : raw i = _ := (hj i).1
    simp only [cost, hi, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add]
    rfl
  · intro i k
    have h := mul_le_mul_of_nonneg_left
      (pair_change cfg p edges tgt win hm j (fun r => (hj r).2) i k) hp
    dsimp only [cost, price]
    dsimp only at h
    linarith only [h]

end Offers

private def slope (p : DerivedParams ℝ) (count : ℕ) : ℝ :=
  (p.weights.latency + 2 * p.weights.tracking * p.knobs.maxLat) *
    Real.sqrt ((count : ℝ) * ((count - 1 : ℕ) : ℝ))

private def commandBudget (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) : ℝ :=
  min (syncQuadraticCost p.weights.sync (slope p R) (holdBudget cfg p))
    (missSpreadBudget cfg p + holdBudget cfg p)

private theorem command_eq (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) :
    commandRadius cfg p =
      if 0 < p.weights.sync then min (p.knobs.maxLat / 2)
        (Real.sqrt (commandBudget cfg p / (2 * p.weights.sync)))
      else p.knobs.maxLat / 2 := by
  unfold commandRadius commandBudget syncQuadraticCost slope
  dsimp only
  simp only [show (AlgScalar.lt s0 p.weights.sync = true) = (0 < p.weights.sync) from
    propext decide_eq_true_iff, ← (one_add_one_eq_two : (1 : ℝ) + 1 = 2), pow_two]
  rfl

theorem commandRadius_nonneg (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (hm : 0 ≤ p.knobs.maxLat) : 0 ≤ commandRadius cfg p := by
  rw [command_eq]
  split <;> positivity

variable [DecidableEq H] [TimingSupport pop]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
  (hk : TightKnobsValid kn) (p : UnifiedSpace H R)

local notation "cfg" => AlgConfig.ofDeployment dep
local notation "tp" => tightParamsOfDeployment dep la c kn
local notation "D" => commandRadius (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn)
local notation "W" => unifiedWorld dep p
local notation "S" => unifiedTightSolution dep la c kn
local notation "stAt" => senderAt dep la c kn (unifiedWorld dep p)

include hk in
private theorem raw_distance (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ)
    (win : Fin R → AlgSpeakerStats ℝ) (prev : List (Fin R × ℝ))
    (hn : ∀ r, 0 ≤ assocGet prev r 0) (ht : 0 ≤ tgt) (hs : 0 < (tp).weights.sync)
    (i j : Fin R) :
    let raw := chooseLevelsHystRaw cfg tp edges tgt win prev
    |raw i - raw j| / 2 ≤ Real.sqrt (commandBudget cfg tp / (2 * (tp).weights.sync)) := by
  intro raw
  have hmiss : 0 ≤ (tp).weights.missed * (cfg).rate :=
    mul_nonneg c.missed.coe_nonneg dep.rate_pos.le
  have hp := div_nonneg hmiss hk.ermRoundDur_pos.le
  have hmp := add_nonneg hmiss (mul_nonneg c.discontinuities.coe_nonneg
    (div_nonneg dep.rate_pos.le (Nat.cast_nonneg (α := ℝ) (cfg).capBlock)))
  have hh := (decisionHoldCharge_le_ceiling cfg tp edges tgt win prev hk.maxLat_pos.le hs.le hp).trans
    (hold_le cfg tp prev hn hp)
  unfold commandBudget
  rcases le_total (syncQuadraticCost (tp).weights.sync (slope tp R) (holdBudget cfg tp))
      (missSpreadBudget cfg tp + holdBudget cfg tp) with h | h
  · rw [min_eq_left h]
    obtain ⟨a, ha⟩ := chooseLevelsHystRaw_sync_quad_le cfg tp edges tgt win prev (Fin.pos i)
      hk.maxLat_pos ht hs c.latency.coe_nonneg c.tracking.coe_nonneg hmp
    refine half_distance raw hs (ha.trans (syncQuadraticCost_mono ?_ hh)) i j
    exact mul_nonneg (add_nonneg c.latency.coe_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) c.tracking.coe_nonneg) hk.maxLat_pos.le))
      (Real.sqrt_nonneg _)
  · rw [min_eq_right h]
    obtain ⟨a, ha⟩ := raw_sync_le_misses cfg tp edges tgt win prev (Fin.pos i) hk.maxLat_pos hs.le hmp
    exact half_distance raw hs (ha.trans (add_le_add le_rfl hh)) i j

omit [TimingSupport pop] in
private theorem step_target (config : AlgConfig H R ℝ) (params : DerivedParams ℝ)
    (st : AlgState H R ℝ) (ev : AlgEvent H R ℝ) (h : 0 ≤ st.lastTarget)
    (ht : ∀ frames reported, ev.obs = .handed frames reported →
      0 ≤ (frames.head?.map Prod.snd).getD st.lastTarget) :
    0 ≤ (stepHost config params config.sender st ev).1.lastTarget := by
  obtain ⟨now, obs⟩ := ev
  cases obs with
  | handed frames reported => exact ht frames reported rfl
  | asked => exact h
  | timer => simp only [stepHost, stepTimer, ↓reduceIte]; exact h
  | received origin msg brought stamp =>
    cases msg with
    | ping =>
      dsimp only [stepHost, stepReceived]
      split_ifs <;> exact h
    | audio | sync | feedback =>
      simp only [stepHost, stepReceived, ↓reduceIte, decide_true, Bool.true_or]
      exact h
    | pong =>
      simp only [stepHost, stepReceived, ↓reduceIte]
      split <;> exact h

/-- Each nonempty handover supplies the switched target at the actual
capture time. An empty handover preserves the previous value. -/
private theorem sender_target (n : ℕ) : 0 ≤ (stAt n).lastTarget := by
  induction n with
  | zero =>
    have hz : stAt 0 = AlgState.init kn.latGrid := by
      simp [senderAt, tightHostStateAt, CodedSolution.states, CodedState.start, State.start,
        runTightHost]; rfl
    rw [hz]
    exact le_rfl
  | succ n ih =>
    obtain ⟨h, obs, st, hv, _, _, _, _, he, _, _, _, _, hand, cases, _⟩ := coded_step (S) (W) la n
    unfold senderAt tightHostStateAt
    rw [he, handle_views_eq, hv]
    by_cases hh : dep.sender = h
    · subst h
      rw [Function.update_self, List.map_append, List.map_singleton, runTightHost_concat]
      apply step_target cfg tp _ _ ih
      intro frames reported hobs
      rcases cases with ⟨b, hb, _⟩ | ⟨_, hn⟩
      · have ho := (hand b hb).2.1
        rw [ho] at hobs
        change AlgObs.handed (((W).source.brings b).map fun k => (k, (W).target k))
          ((W).source.reported b) = AlgObs.handed frames reported at hobs
        obtain ⟨rfl, rfl⟩ := AlgObs.handed.inj hobs
        cases (W).source.brings b with
        | nil => exact ih
        | cons k l => exact (PathSample.targetLatencyAt_pos (extractHyper p.1)
            ((W).source.capture k)).le
      · cases obs with
        | handed => exact (hn _ _ rfl).elim
        | _ => contradiction
    · rw [Function.update_of_ne hh]
      exact ih

private def Coordinated (limit radius : ℝ) (x : Fin R → ℝ) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i ≤ limit) ∧ ∀ i j, |x i - x j| / 2 ≤ radius

include hk in
private theorem update_coordinated (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ)
    (win : Fin R → AlgSpeakerStats ℝ) (prev : List (Fin R × ℝ)) (ht : 0 ≤ tgt)
    (ih : Coordinated kn.maxLat D (fun i => assocGet prev i 0)) :
    Coordinated kn.maxLat D (chooseLevelsHyst cfg tp edges tgt win prev) := by
  let x := chooseLevelsHyst cfg tp edges tgt win prev
  have hx (i) : 0 ≤ x i ∧ x i ≤ kn.maxLat :=
    chooseLevelsHyst_bounds cfg tp edges tgt win prev hk.maxLat_pos.le c.sync.coe_nonneg i
  refine ⟨hx, fun i j => ?_⟩
  have hfull : |x i - x j| / 2 ≤ (tp).knobs.maxLat / 2 :=
    div_le_div_of_nonneg_right (abs_sub_le_iff.mpr
      ⟨(sub_le_self _ (hx j).1).trans (hx i).2, (sub_le_self _ (hx i).1).trans (hx j).2⟩)
        (by norm_num)
  have hold := ih.2 i j
  rw [command_eq] at hold ⊢
  by_cases hs : 0 < (tp).weights.sync
  · rw [ite_eq_left hs] at hold ⊢
    refine le_min hfull ?_
    have hr := raw_distance dep la c hk edges tgt win prev (fun k => (ih.1 k).1) ht hs i j
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)] at hr ⊢
    refine (chooseLevelsHyst_pair_le cfg tp edges tgt win prev i j).trans (max_le hr ?_)
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp (le_min_iff.mp hold).2
  rw [ite_eq_right hs]
  exact hfull

include hk in
private theorem sender_coordinated (n : ℕ) :
    Coordinated kn.maxLat D (levelListFn kn.maxLat (stAt n).levels) := by
  have hs (m : ℕ) : Coordinated kn.maxLat D (fun i => assocGet (stAt m).levels i 0) := by
    induction m with
    | zero =>
      have hz : stAt 0 = AlgState.init kn.latGrid := by
        simp [senderAt, tightHostStateAt, CodedSolution.states, CodedState.start, State.start,
          runTightHost]; rfl
      rw [hz]
      refine ⟨fun _ => ⟨le_rfl, hk.maxLat_pos.le⟩, fun i j => ?_⟩
      change |(0 : ℝ) - 0| / 2 ≤ D
      rw [sub_self, abs_zero, zero_div]
      exact commandRadius_nonneg cfg tp hk.maxLat_pos.le
    | succ m ih =>
      rcases sender_level_step dep la c kn (W) m with ⟨hl, _⟩ | he
      · rw [show (stAt (m+1)).levels = (stAt m).levels from hl]
        exact ih
      · unfold senderAt
        rw [he]
        exact update_coordinated dep la c hk _ _ _ _ (sender_target dep la c p (m+1)) ih
  have he : levelListFn kn.maxLat (stAt n).levels = fun i => assocGet (stAt n).levels i 0 := by
    funext i
    exact (congrArg (max 0) (min_eq_left ((hs n).1 i).2)).trans (max_eq_right ((hs n).1 i).1)
  rw [he]
  exact hs n

include hk in
private theorem history_coordinated (hR : 0 < R) (m : ℕ) :
    ∀ e ∈ tightEpochHist dep la c kn (W) la m, Coordinated kn.maxLat D e.lv := by
  induction m with
  | zero => intro e he; exact (List.not_mem_nil he).elim
  | succ m ih =>
    intro e he
    rcases (tightEpochHist_step_cases dep la c hk p la hR m).2 with h | ⟨last, h, _⟩
    · exact ih e (h ▸ he)
    rw [h, List.mem_append, List.mem_singleton] at he
    rcases he with he | he
    · exact ih e he
    subst e
    have ht := (tightEpochInv_run dep la c hk p la hR (m+1)).sender_at_tip
    rw [dite_eq_left (show tightEpochHist dep la c kn (W) la (m+1) ≠ [] by rw [h]; simp)] at ht
    have hl := ht.2.1
    simp only [h, List.getLast_append_singleton] at hl
    rw [← hl]
    exact sender_coordinated dep la c hk p _

include hk in
/-- At every source frame with a coordinated command, all speakers'
chosen levels fit in one interval of radius `commandRadius`. -/
theorem canonical_levels_le (hR : 0 < R) {n : ℕ} {e : TightEpoch R}
    (he : canonicalEpochAt dep la c kn (W) la n = some e) :
    (∀ i, 0 ≤ e.lv i ∧ e.lv i ≤ kn.maxLat) ∧
      ∃ a : ℝ, ∀ i, |e.lv i - a| ≤ D := by
  have hc : Coordinated kn.maxLat D e.lv := by
    unfold canonicalEpochAt at he
    split at he
    · exact history_coordinated dep la c hk p hR _ e (epochListLookupOpt_mem he)
    · contradiction
  have hne : (univ : Finset (Fin R)).Nonempty := ⟨⟨0,hR⟩, mem_univ _⟩
  obtain ⟨i, _, hmin⟩ := exists_min_image univ e.lv hne
  obtain ⟨j, _, hmax⟩ := exists_max_image univ e.lv hne
  refine ⟨hc.1, (e.lv i + e.lv j) / 2, fun r => ?_⟩
  have h := (div_le_div_of_nonneg_right (le_abs_self _) (by norm_num : (0 : ℝ) ≤ 2)).trans
    (hc.2 j i)
  exact abs_le.mpr ⟨by linarith only [h, hmin r (mem_univ r)],
    by linarith only [h, hmax r (mem_univ r)]⟩

end Unisono.Solutions.Tight.Bellman
