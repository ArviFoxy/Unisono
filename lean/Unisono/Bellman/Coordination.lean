-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Unisono.Bellman.Kernel
public import Unisono.Solutions.Adaptive.UnifiedTightDevL2
public import Unisono.Solutions.Adaptive.UnifiedTightWindowRun
import Unisono.Solutions.Adaptive.UnifiedTightBlockLoss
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
    capPrice cfg p (max 0 (renewalShare p.knobs.ermRoundDur)) prev
      (fun _ => commandLimit cfg p) ≤ holdBudget cfg p := by
  let top := fun _ : Fin R => commandLimit cfg p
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

omit pop in
private theorem anchor_shift {s : ℝ} (hs : 0 < s) (w x : ℝ) :
    w*x ≤ s*x^2 + w^2 / (4*s) := by
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : 0 < 4*s)]
  linarith only [sq_nonneg (2*s*x - w)]

omit pop in
/-- Complete the square once at the selected speaker with coefficient
(R−1)w, and once at each of the others with coefficient −w. -/
private theorem anchor_budget (x : Fin R → ℝ) (i : Fin R) {s a m price : ℝ}
    (hs : 0 < s) (h : ∑ j, (s*(x j - m)^2 + a*x j) ≤ R*price) :
    a*x i ≤ price + ((R-1 : ℕ) : ℝ)*a^2 / (4*s) := by
  let f j := s*(x j - m)^2 + a*x j
  let rest := univ.erase i
  have hR : 1 ≤ R := Fin.pos i
  have card : (rest.card : ℝ) = (R : ℝ) - 1 := by
    rw [show rest.card = R - 1 by simp [rest], Nat.cast_sub hR, Nat.cast_one]
  have other : ∑ _j ∈ rest, (a*m - a^2/(4*s)) ≤ ∑ j ∈ rest, f j := by
    apply sum_le_sum
    intro j _
    unfold f
    have hh := anchor_shift hs (-a) (x j - m)
    rw [neg_sq] at hh
    linarith only [hh]
  rw [sum_const, nsmul_eq_mul, card] at other
  have own := anchor_shift hs (((R : ℝ)-1)*a) (x i - m)
  change ∑ j, f j ≤ _ at h
  rw [← sum_erase_add _ f (mem_univ i)] at h
  change (∑ j ∈ rest, f j) + (s*(x i - m)^2 + a*x i) ≤ _ at h
  rw [Nat.cast_sub hR, Nat.cast_one]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Fin.pos i) : (0 : ℝ) < R)
  simp only [div_eq_mul_inv] at other own ⊢
  linarith only [other, own, h]

omit pop in
private theorem priceLimit_eq (count : ℕ) (a s z : ℝ) :
    commandPriceLimit count a s z =
      if 0 < s then min ((count : ℝ)*z) (z + ((count-1 : ℕ) : ℝ)*a^2/(4*s))
      else (count : ℝ)*z := by
  unfold commandPriceLimit
  dsimp only
  simp only [show (AlgScalar.lt s0 s = true) = (0 < s) from propext decide_eq_true_iff]
  rw [show (4 : ℝ) = (1+1)*(1+1) by norm_num, pow_two]
  rfl

omit pop in
private theorem limit_eq (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) :
    commandLimit cfg p = if 0 < p.weights.latency ∧ p.weights.tracking ≤ 0 then
      min p.knobs.maxLat (commandPriceLimit R p.weights.latency p.weights.sync
        (forecastMissPrice cfg p) / p.weights.latency) else p.knobs.maxLat := by
  unfold commandLimit
  dsimp only
  simp only [Bool.and_eq_true, show (AlgScalar.lt s0 p.weights.latency = true) =
      (0 < p.weights.latency) from propext decide_eq_true_iff,
    show (AlgScalar.le p.weights.tracking s0 = true) =
      (p.weights.tracking ≤ 0) from propext decide_eq_true_iff]
  rfl

omit pop in
theorem commandLimit_bounds (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (hm : 0 ≤ p.knobs.maxLat) (hp : 0 ≤ forecastMissPrice cfg p) :
    0 ≤ commandLimit cfg p ∧ commandLimit cfg p ≤ p.knobs.maxLat := by
  rw [limit_eq]
  split
  · next h =>
      refine ⟨le_min hm (div_nonneg ?_ h.1.le), min_le_left ..⟩
      rw [priceLimit_eq]
      split <;> positivity
  · exact ⟨hm, le_rfl⟩

section Offers

variable [DecidableEq H] [TimingSupport pop] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
  (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ) (win : Fin R → AlgSpeakerStats ℝ)

local notation "table" => fun r => speakerMissFactor cfg p edges tgt r (win r)

/-- At the observed target the all-zero deadline and zero anchor give
a feasible forecast. Bound a single proposed latency charge by its
share of that budget, including the cost of departing from the anchor. -/
theorem proposal_price_le (hm : 0 ≤ p.knobs.maxLat) (hs : 0 ≤ p.weights.sync)
    (ha : 0 ≤ p.weights.latency) (hb : 0 ≤ p.weights.tracking)
    (hp : 0 ≤ forecastMissPrice cfg p) (i : Fin R) :
    p.weights.latency * chooseBayesErm cfg p edges tgt win i ≤
      commandPriceLimit R p.weights.latency p.weights.sync
        (forecastMissPrice cfg p + p.weights.tracking * tgt^2) := by
  let x := chooseBayesErm cfg p edges tgt win
  let w := p.weights
  let price := forecastMissPrice cfg p
  let z := price + w.tracking*tgt^2
  let g := max 1 p.knobs.latGrid
  have hzero : gridPoint g p.knobs.maxLat 0 = 0 := by
    change p.knobs.maxLat * (((0 : ℕ) : ℝ) / (max 1 g : ℕ) * (↑(0 : ℕ) / (max 1 g : ℕ))) = 0
    simp
  obtain ⟨m, j, hj, h⟩ :=
    chooseBayesErm_total_le cfg p edges tgt win (j₀ := 0) (Nat.zero_le _) hs
  let f r := w.sync * (x r - m)^2 + w.latency*x r
  have budget : ∑ r, f r ≤ R*z := by
    calc
      _ ≤ ∑ r, (f r + w.tracking*(x r - tgt)^2 + price*((table) r).getD (j r) 1) := by
        refine sum_le_sum fun r _ => le_add_of_le_of_nonneg
          (le_add_of_nonneg_right (mul_nonneg hb (sq_nonneg _))) (mul_nonneg hp ?_)
        exact (speakerMissFactor_bounds cfg p edges tgt r (win r) (hj r).2).1
      _ ≤ ∑ r, (w.latency*gridPoint g p.knobs.maxLat 0 +
          w.tracking*(gridPoint g p.knobs.maxLat 0 - tgt)^2 + price*((table) r).getD 0 1) := h
      _ ≤ ∑ _r : Fin R, z := by
        rw [hzero, mul_zero, zero_add, zero_sub, neg_sq]
        refine sum_le_sum fun r _ => ?_
        unfold z
        rw [add_comm price]
        exact add_le_add le_rfl (mul_le_of_le_one_right hp
          (speakerMissFactor_bounds cfg p edges tgt r (win r) (Nat.zero_le _)).2)
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have alone : w.latency * x i ≤ R*z := by
    refine le_trans (b := f i) (le_add_of_nonneg_left (mul_nonneg hs (sq_nonneg _)))
      ((single_le_sum (f := f) ?_ (mem_univ i)).trans budget)
    intro r _
    refine add_nonneg (mul_nonneg hs (sq_nonneg _)) (mul_nonneg ha ?_)
    exact (drain_grid_bounds p hm (hj r).2).1.trans_eq (hj r).1.symm
  rw [priceLimit_eq]
  split
  · next hpos => exact le_min alone (anchor_budget x i hpos (m := m) budget)
  · exact alone

theorem proposal_le_limit (hm : 0 ≤ p.knobs.maxLat) (hs : 0 ≤ p.weights.sync)
    (ha : 0 ≤ p.weights.latency) (hb : 0 ≤ p.weights.tracking)
    (hp : 0 ≤ forecastMissPrice cfg p) (i : Fin R) :
    chooseBayesErm cfg p edges tgt win i ≤ commandLimit cfg p := by
  obtain ⟨_, j, hj, _⟩ :=
    chooseBayesErm_total_le cfg p edges tgt win (j₀ := 0) (Nat.zero_le _) hs
  have hmax := (hj i).1.le.trans (drain_grid_bounds p hm (hj i).2).2
  rw [limit_eq]
  split
  · next h =>
      have hprice := proposal_price_le cfg p edges tgt win hm hs ha hb hp i
      rw [le_antisymm h.2 hb, zero_mul, add_zero] at hprice
      refine le_min hmax ((le_div_iff₀ h.1).mpr ?_)
      rwa [mul_comm]
  · exact hmax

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

/-- Excess over the delivery-weighted offer at a grid point. Each predicted
miss retains only early tracking or timing beyond the miss price. -/
def extraTiming (r : Fin R) (j : ℕ) : ℝ :=
  let L := Gd j
  let T := p.weights.latency * L + p.weights.tracking * (L-tgt)^2
  ((risk) r).getD j 1 * max (p.weights.tracking * (max 0 (tgt-L))^2) (T - forecastMissPrice cfg p)

omit [TimingSupport pop] in
/-- No excess remains when a miss covers the timing cost and the deadline
incurs no early tracking charge. No condition on forecast accuracy is needed. -/
theorem extraTiming_eq_zero (r : Fin R) (j : ℕ)
    (he : p.weights.tracking * (max 0 (tgt-Gd j))^2 = 0)
    (ht : p.weights.latency * Gd j + p.weights.tracking * (Gd j-tgt)^2 ≤ forecastMissPrice cfg p) :
    extraTiming cfg p edges tgt win r j = 0 := by
  unfold extraTiming
  dsimp only
  rw [he, max_eq_left (sub_nonpos.mpr ht), mul_zero]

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
  let share := missPriceShare cfg p tgt L
  let E := max (p.weights.tracking * (max 0 (tgt-L))^2) (T-M)
  have hq : 0 ≤ q := (speakerMissRisk_bounds cfg p edges r (win r) hj).1
  have hf : f = q * share := speakerMissFactor_eq cfg p edges tgt r (win r) hj
  have he : T + M * share = M + E := missPriceShare_score cfg p tgt L hl ha hb hp
  have hE : 0 ≤ E := (mul_nonneg hb (sq_nonneg _)).trans (le_max_left ..)
  have hET : E ≤ T := by
    have h : M * share ≤ M := mul_le_of_le_one_right hp (missPriceShare_bounds cfg p tgt L).2
    linarith only [he, h]
  rw [add_assoc S]
  change S + T + M*f = S + (1-q)*T + M*q + q*E ∧ 0 ≤ q*E ∧ q*E ≤ q*T
  refine ⟨?_, mul_nonneg hq hE, mul_le_mul_of_nonneg_left hET hq⟩
  rw [hf]
  linarith only [congrArg (fun z => q*z) he]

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
      cost i a - cost j b ≤ extra j - extra i + netHoldCharge cfg p edges tgt win prev := by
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
  have h := chooseLevelsHystRaw_score_le_net cfg p edges tgt win prev
  change evalBayesErmScore cfg p (table) tgt raw ≤ _ at h
  rw [eq] at h
  linarith only [h, opt]

omit [TimingSupport pop] in
/-- The incumbent can always be kept. Deducting the improvement after
pricing intermediate deadlines cannot increase the holding allowance. -/
theorem netHold_le (prev : List (Fin R × ℝ)) :
    netHoldCharge cfg p edges tgt win prev ≤ decisionHoldCharge cfg p edges tgt win prev := by
  have h := refineLevels_spec cfg p (probeRenewal cfg p edges) prev
    (chooseBayesErm cfg p edges tgt win) (chooseLevelsHystBase cfg p edges tgt win prev)
    (evalBayesErmScore cfg p (table) tgt)
  exact sub_le_self _ (sub_nonneg.mpr ((le_add_of_nonneg_right h.1).trans h.2.1))

/-- Sum of the speakers' forecast miss probabilities at the last covered
grid points. This uses the delivery probabilities before any pricing. -/
def forecastMisses (x : Fin R → ℝ) : ℝ :=
  ∑ r, ((risk) r).getD (gridFloorIdx (max 1 p.knobs.latGrid) p.knobs.maxLat (x r)) 1

/-- Sync and timing price left in the sender's score after separating
the full price of a forecast miss, including the interruption proxy. -/
def forecastTiming (x : Fin R → ℝ) : ℝ :=
  evalBayesErmScore cfg p (table) tgt x -
    forecastMissPrice cfg p * forecastMisses cfg p edges win x

theorem forecastTiming_nonneg (hm : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync)
    (ha : 0 ≤ p.weights.latency) (hb : 0 ≤ p.weights.tracking)
    (hp : 0 ≤ forecastMissPrice cfg p) {x : Fin R → ℝ} (hx : x ∈ gridCommands p R) :
    0 ≤ forecastTiming cfg p edges tgt win x := by
  obtain ⟨j, hj⟩ := hx
  obtain ⟨a, _, he, _⟩ := evalBayesErmScore_grid_eq cfg p (table) tgt hj hm hs
  unfold forecastTiming forecastMisses
  rw [he, mul_sum, ← sum_sub_distrib]
  refine sum_nonneg fun r _ => sub_nonneg.mpr ?_
  rw [(hj r).1, gridFloorIdx_gridPoint hm (hj r).2]
  have h := deliveryOffer_price cfg p edges tgt win hm ha hb hp r (hj r).2 a
  refine le_trans ?_ h.1.symm.le
  refine le_add_of_le_of_nonneg ?_ h.2.1
  have hq := (speakerMissRisk_bounds cfg p edges r (win r) (hj r).2).2.1
  have hl := (drain_grid_bounds p hm.le (hj r).2).1
  exact le_add_of_nonneg_left (add_nonneg (mul_nonneg hs (sq_nonneg _))
    (mul_nonneg (sub_nonneg.mpr hq) (add_nonneg (mul_nonneg ha hl) (mul_nonneg hb (sq_nonneg _)))))

/-- The continuous descent limit can retain audio longer. Even after
rounding down, it cannot increase the unpriced miss forecast. -/
theorem forecastMisses_drain_le (prev : List (Fin R × ℝ)) (hm : 0 < p.knobs.maxLat)
    (hs : 0 ≤ p.weights.sync) :
    forecastMisses cfg p edges win (chooseLevelsHyst cfg p edges tgt win prev) ≤
      forecastMisses cfg p edges win (chooseLevelsHystRaw cfg p edges tgt win prev) := by
  obtain ⟨j, hj⟩ := chooseLevelsHystRaw_grid_mem cfg p edges tgt win prev hs
  refine sum_le_sum fun r _ => ?_
  let i := reachableIndex cfg p prev r (j r)
  have h := reachableIndex_grid cfg p prev hm _ hj r
  have hi : i ≤ max 1 p.knobs.latGrid := h.2
  have hji : j r ≤ i := by
    unfold i reachableIndex
    split
    · exact le_rfl
    · exact le_max_left ..
  let idx := gridFloorIdx (max 1 p.knobs.latGrid) p.knobs.maxLat
  let x := chooseLevelsHyst cfg p edges tgt win prev r
  have he : gridSnap p x = Gd i := (chooseLevelsGrid_eq cfg p edges tgt win prev hm hs r).trans h.1
  have hidx : idx x = i := by
    have ht : idx (Gd (idx x)) = idx (Gd i) := congrArg idx he
    rw [show idx (Gd (idx x)) = idx x from gridFloorIdx_gridPoint hm (gridFloorIdx_bound p x),
      show idx (Gd i) = i from gridFloorIdx_gridPoint hm hi] at ht
    exact ht
  change ((risk) r).getD (idx x) 1 ≤ _
  rw [hidx, (hj r).1, gridFloorIdx_gridPoint hm (hj r).2,
    speakerMissRisk_getD_eq cfg p edges r (win r) hi,
    speakerMissRisk_getD_eq cfg p edges r (win r) (hj r).2]
  exact add_le_add (speakerEmpProbAt_antitone _ _ hji)
    (modelMissRisk_antitone cfg p edges r (win r) hm hji)

/-- Compare the issued deadlines against any joint grid offer. Only
the difference in retained timing prices and the net hold can fund
additional predicted misses. No accuracy assumption enters the comparison.
Keep the price as a multiplier so zero weights are allowed. -/
theorem applied_miss_price_le (prev : List (Fin R × ℝ)) (hm : 0 < p.knobs.maxLat)
    (hs : 0 ≤ p.weights.sync) (hp : 0 ≤ forecastMissPrice cfg p)
    {y : Fin R → ℝ} (hy : y ∈ gridCommands p R) :
    let raw := chooseLevelsHystRaw cfg p edges tgt win prev
    let applied := chooseLevelsHyst cfg p edges tgt win prev
    let misses := forecastMisses cfg p edges win
    let timing := forecastTiming cfg p edges tgt win
    forecastMissPrice cfg p * (misses applied - misses y) ≤
      timing y - timing raw + netHoldCharge cfg p edges tgt win prev := by
  intro raw applied misses timing
  obtain ⟨j, hj⟩ := hy
  have h := (chooseLevelsHystRaw_score_le_net cfg p edges tgt win prev).trans
    (add_le_add (forecast_min_le cfg p edges tgt win y hj hm hs) le_rfl)
  have hq := mul_le_mul_of_nonneg_left (forecastMisses_drain_le cfg p edges tgt win prev hm hs) hp
  unfold timing forecastTiming misses raw applied
  rw [mul_sub]
  linarith only [h, hq]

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
    exact speakerMissFactor_antitone cfg p edges tgt r (win r) hm hab (hj b)
  have diff (r a b : Fin R) : q r a - q r b ≤ 1 :=
    (sub_le_self _ (speakerMissFactor_bounds cfg p edges tgt r (win r) (hj b)).1).trans
      (speakerMissFactor_bounds cfg p edges tgt r (win r) (hj a)).2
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
      missSpreadBudget cfg p + netHoldCharge cfg p edges tgt win prev := by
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
    refine (chooseLevelsHystRaw_score_le_net cfg p edges tgt win prev).trans (add_le_add ?_ le_rfl)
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

omit pop in
/-- A partial upward move rounds down. A partial downward move rounds
up, but the old command is itself a feasible grid ceiling. -/
private theorem partial_step_le (p : DerivedParams ℝ) (hm : 0 < p.knobs.maxLat)
    (hd : 0 ≤ drainStep p) {x old : ℝ} {j : ℕ}
    (hj : j ≤ max 1 p.knobs.latGrid)
    (ho : old = gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat j)
    (hx : x ≤ p.knobs.maxLat) :
    let g := max 1 p.knobs.latGrid
    let step := drainStep p
    let d := x-old
    (if AlgScalar.lt step (AlgScalar.abs d) then
      if AlgScalar.le s0 d then gridSnap p (old+step)
      else gridPoint g p.knobs.maxLat (min g (gridBucket g p.knobs.maxLat (old-step)))
    else x) ≤ max x old := by
  intro g step d
  split
  next h =>
    split
    next hdir =>
      have hd' : 0 ≤ d := of_decide_eq_true hdir
      have hstep : step < |d| := of_decide_eq_true h
      rw [abs_of_nonneg hd'] at hstep
      have hs : old + step ≤ x := le_sub_iff_add_le'.mp hstep.le
      have hn : 0 ≤ old := ho.symm ▸ (drain_grid_bounds p hm.le hj).1
      exact ((gridSnap_spec p hm (add_nonneg hn hd) (hs.trans hx)).1.trans hs).trans
        (le_max_left ..)
    next =>
      have he : old-step ≤ gridPoint g p.knobs.maxLat j := (sub_le_self _ hd).trans_eq ho
      refine le_max_of_le_right (le_trans ?_ ho.ge)
      exact drain_grid_mono p hm.le (min_le_of_right_le ((gridBucket_le_iff hm hj).mpr he))
  next => exact le_max_left ..

section Retention
variable [DecidableEq H] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
  (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ) (win : Fin R → AlgSpeakerStats ℝ)
  (prev : List (Fin R × ℝ))

private theorem base_le_max (hm : 0 < p.knobs.maxLat) (hd : 0 ≤ drainStep p)
    (i : Fin R) (hx : chooseBayesErm cfg p edges tgt win i ≤ p.knobs.maxLat)
    (hn : 0 ≤ assocGet prev i 0) :
    chooseLevelsHystBase cfg p edges tgt win prev i ≤
      max (chooseBayesErm cfg p edges tgt win i) (assocGet prev i 0) := by
  let v := max 0 (min (assocGet prev i 0) p.knobs.maxLat)
  have hv : v ≤ p.knobs.maxLat := max_le hm.le (min_le_right ..)
  have ho : previousGrid p prev i ≤ assocGet prev i 0 :=
    (gridSnap_spec p hm (le_max_left _ _) hv).1.trans (max_le hn (min_le_left ..))
  unfold chooseLevelsHystBase
  dsimp only
  split_ifs
  · exact le_max_left ..
  · exact le_max_left ..
  · exact le_max_left ..
  · exact (partial_step_le p hm hd (gridFloorIdx_bound p v)
      (old := previousGrid p prev i) rfl hx).trans (max_le_max le_rfl ho)
  · exact le_max_of_le_right ho

/-- Neither the cap search nor the continuous descent limiter can
raise a speaker above both its old level and its proposed deadline. -/
theorem command_le_max (hm : 0 < p.knobs.maxLat) (hd : 0 ≤ drainStep p)
    (i : Fin R) (hx : chooseBayesErm cfg p edges tgt win i ≤ p.knobs.maxLat)
    (hn : 0 ≤ assocGet prev i 0) :
    chooseLevelsHyst cfg p edges tgt win prev i ≤
      max (chooseBayesErm cfg p edges tgt win i) (assocGet prev i 0) := by
  have hbase := base_le_max cfg p edges tgt win prev hm hd i hx hn
  have raw : chooseLevelsHystRaw cfg p edges tgt win prev i ≤
      max (chooseBayesErm cfg p edges tgt win i) (assocGet prev i 0) := by
    unfold chooseLevelsHystRaw refineLevels
    dsimp only
    split_ifs
    · exact le_max_of_le_left (min_le_left _ _)
    · exact hbase
    · exact hbase
  unfold chooseLevelsHyst
  split
  · exact raw
  · refine max_le raw (le_max_of_le_right ?_)
    exact max_le hn (min_le_of_right_le ((sub_le_self _ hd).trans (min_le_left ..)))

end Retention

private def slope (p : DerivedParams ℝ) (count : ℕ) : ℝ :=
  (p.weights.latency + 2 * p.weights.tracking * p.knobs.maxLat) *
    Real.sqrt ((count : ℝ) * ((count - 1 : ℕ) : ℝ))

private def commandBudget (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) : ℝ :=
  min (syncQuadraticCost p.weights.sync (slope p R) (holdBudget cfg p))
    (missSpreadBudget cfg p + holdBudget cfg p)

private theorem command_eq (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) :
    commandRadius cfg p =
      if 0 < p.weights.sync then min (commandLimit cfg p / 2)
        (Real.sqrt (commandBudget cfg p / (2 * p.weights.sync)))
      else commandLimit cfg p / 2 := by
  unfold commandRadius commandBudget syncQuadraticCost slope
  dsimp only
  simp only [show (AlgScalar.lt s0 p.weights.sync = true) = (0 < p.weights.sync) from
    propext decide_eq_true_iff, ← (one_add_one_eq_two : (1 : ℝ) + 1 = 2), pow_two]
  rfl

theorem commandRadius_nonneg (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (hm : 0 ≤ commandLimit cfg p) : 0 ≤ commandRadius cfg p := by
  rw [command_eq]
  split <;> positivity

variable [DecidableEq H] [TimingSupport pop]
  (dep : Deployment H R) (la : ℕ+) (c : Weights) {kn : TightKnobs ℝ}
  (hk : TightKnobsValid kn) (p : UnifiedSpace H R)

local notation "cfg" => AlgConfig.ofDeployment dep
local notation "tp" => tightParamsOfDeployment dep la c kn
local notation "U" => commandLimit (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn)
local notation "D" => commandRadius (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep la c kn)
local notation "W" => unifiedWorld dep p
local notation "S" => unifiedTightSolution dep la c kn
local notation "stAt" => senderAt dep la c kn (unifiedWorld dep p)

omit pop [DecidableEq H] [TimingSupport pop] in
private theorem miss_nonneg : 0 ≤ forecastMissPrice cfg tp :=
  add_nonneg (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)
    (mul_nonneg c.discontinuities.coe_nonneg
      (div_nonneg dep.rate_pos.le (Nat.cast_nonneg (α := ℝ) (cfg).capBlock)))

include hk in
omit pop [DecidableEq H] [TimingSupport pop] in
theorem commandLimit_valid : 0 ≤ U ∧ U ≤ kn.maxLat :=
  commandLimit_bounds cfg tp hk.maxLat_pos.le (miss_nonneg dep la c)

include hk in
/-- At a commitment on any UnifiedWorld trajectory, the same switch
allowance pays for the posted fill and the excess predicted misses after
crediting timing. The history is the sender's actual report window. -/
theorem sender_miss_price_le (n : ℕ) {y : Fin R → ℝ} (hy : y ∈ gridCommands tp R) :
    let s := stAt n
    let t := stAt (n+1)
    let win := decisionStats tp s t
    let misses := forecastMisses cfg tp t.edges win
    let timing := forecastTiming cfg tp t.edges t.lastTarget win
    let raw := chooseLevelsHystRaw cfg tp t.edges t.lastTarget win s.levels
    let posted := largeStepPrice cfg tp (probeRenewal cfg tp t.edges) s.levels raw
    committed s t = true →
      0 ≤ timing raw ∧
      forecastMissPrice cfg tp * (misses (fun r => assocGet t.levels r 0) - misses y) +
        timing raw - timing y + posted ≤ switchAllowance cfg tp t.edges t.lastTarget win s.levels := by
  intro s t win misses timing raw posted hc
  have hp := miss_nonneg dep la c (kn := kn)
  have hs : 0 ≤ (tp).weights.sync := c.sync.coe_nonneg
  have hx : raw ∈ gridCommands tp R := chooseLevelsHystRaw_grid_mem cfg tp t.edges t.lastTarget win s.levels hs
  refine ⟨forecastTiming_nonneg cfg tp t.edges t.lastTarget win hk.maxLat_pos hs
    c.latency.coe_nonneg c.tracking.coe_nonneg hp hx, ?_⟩
  have he : (fun r => assocGet t.levels r 0) =
      chooseLevelsHyst cfg tp t.edges t.lastTarget win s.levels :=
    sender_commit_eq dep la c kn W n hc
  rw [he]
  refine le_trans (add_le_add ?_ le_rfl)
    (hold_add_largeStep_le dep la c hk t.edges t.lastTarget win s.levels)
  have h := applied_miss_price_le cfg tp t.edges t.lastTarget win s.levels hk.maxLat_pos hs hp hy
  unfold misses timing raw
  linarith only [h]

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
  have hmp := miss_nonneg dep la c (kn := kn)
  have levels := proposal_le_limit cfg tp edges tgt win hk.maxLat_pos.le hs.le
    c.latency.coe_nonneg c.tracking.coe_nonneg hmp
  have hh := (decisionHoldCharge_le_cap cfg tp edges tgt win prev hp
    (top := fun _ => commandLimit cfg tp) levels).trans (hold_le cfg tp prev hn hp)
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
    have hn := (netHold_le cfg tp edges tgt win prev).trans hh
    exact half_distance raw hs (ha.trans (add_le_add le_rfl hn)) i j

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
    (ih : Coordinated U D (fun i => assocGet prev i 0)) :
    Coordinated U D (chooseLevelsHyst cfg tp edges tgt win prev) := by
  let x := chooseLevelsHyst cfg tp edges tgt win prev
  have hx (i) : 0 ≤ x i ∧ x i ≤ U := by
    have hb := proposal_le_limit cfg tp edges tgt win hk.maxLat_pos.le c.sync.coe_nonneg
      c.latency.coe_nonneg c.tracking.coe_nonneg (miss_nonneg dep la c) i
    refine ⟨(chooseLevelsHyst_bounds cfg tp edges tgt win prev hk.maxLat_pos.le
      c.sync.coe_nonneg i).1, ?_⟩
    exact (command_le_max cfg tp edges tgt win prev hk.maxLat_pos (drain_nonneg dep la c hk)
      i (hb.trans (commandLimit_valid dep la c hk).2) (ih.1 i).1).trans (max_le hb (ih.1 i).2)
  refine ⟨hx, fun i j => ?_⟩
  have hfull : |x i - x j| / 2 ≤ U / 2 :=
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
    Coordinated U D (levelListFn kn.maxLat (stAt n).levels) := by
  have hs (m : ℕ) : Coordinated U D (fun i => assocGet (stAt m).levels i 0) := by
    induction m with
    | zero =>
      have hz : stAt 0 = AlgState.init kn.latGrid := by
        simp [senderAt, tightHostStateAt, CodedSolution.states, CodedState.start, State.start,
          runTightHost]; rfl
      rw [hz]
      refine ⟨fun _ => ⟨le_rfl, (commandLimit_valid dep la c hk).1⟩, fun i j => ?_⟩
      change |(0 : ℝ) - 0| / 2 ≤ D
      rw [sub_self, abs_zero, zero_div]
      exact commandRadius_nonneg cfg tp (commandLimit_valid dep la c hk).1
    | succ m ih =>
      rcases sender_level_step dep la c kn (W) m with ⟨hl, _⟩ | he
      · rw [show (stAt (m+1)).levels = (stAt m).levels from hl]
        exact ih
      · unfold senderAt
        rw [he]
        exact update_coordinated dep la c hk _ _ _ _ (sender_target dep la c p (m+1)) ih
  have he : levelListFn kn.maxLat (stAt n).levels = fun i => assocGet (stAt n).levels i 0 := by
    funext i
    exact (congrArg (max 0) (min_eq_left (((hs n).1 i).2.trans
      (commandLimit_valid dep la c hk).2))).trans (max_eq_right ((hs n).1 i).1)
  rw [he]
  exact hs n

include hk in
private theorem history_coordinated (hR : 0 < R) (m : ℕ) :
    ∀ e ∈ tightEpochHist dep la c kn (W) la m, Coordinated U D e.lv := by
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
    (∀ i, 0 ≤ e.lv i ∧ e.lv i ≤ U) ∧
      ∃ a : ℝ, ∀ i, |e.lv i - a| ≤ D := by
  have hc : Coordinated U D e.lv := by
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
