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
When the sync weight dominates the discrete timing price, every
proposal agrees and all later updates preserve that agreement. Otherwise
unequal proposals are confined to a computable initial interval of the
grid. When rounding preserves that interval, intersect its width with
the diameter bound from the hold price. Propagate the result through
the sender history used on a played frame.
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

/-- All terms of the jump price depend only on changes, including
the free portion of a transition and the reserve beyond the window. -/
private theorem jump_shift (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (prev : List (Fin R × ℝ)) (x : Fin R → ℝ) :
    jumpThreshold cfg p prev x =
      jumpThreshold cfg p [] (fun r => x r - assocGet prev r 0) := by
  have he (r : Fin R) : assocGet ([] : List (Fin R × ℝ)) r 0 = 0 := rfl
  simp only [jumpThreshold_eq, transitionPrice_eq, retentionPrice_eq,
    retentionReserve_eq, bufferCost_eq, bridgeReserve_eq, bridgePrice_eq, he, sub_zero]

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
    refine add_le_add (add_le_add (max_le_max ?_ (transitionPrice_mono cfg p [] hp h))
      (retentionPrice_mono cfg p [] hp h)) (bridgeReserve_mono cfg p [] h)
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
        (p.weights.missed * cfg.rate) / p.weights.latency) else p.knobs.maxLat := by
  unfold commandLimit
  dsimp only
  simp only [Bool.and_eq_true, show (AlgScalar.lt s0 p.weights.latency = true) =
      (0 < p.weights.latency) from propext decide_eq_true_iff,
    show (AlgScalar.le p.weights.tracking s0 = true) =
      (p.weights.tracking ≤ 0) from propext decide_eq_true_iff]
  rfl

omit pop in
theorem commandLimit_bounds (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (hm : 0 ≤ p.knobs.maxLat) (hp : 0 ≤ p.weights.missed * cfg.rate) :
    0 ≤ commandLimit cfg p ∧ commandLimit cfg p ≤ p.knobs.maxLat := by
  rw [limit_eq]
  split
  · next h =>
      refine ⟨le_min hm (div_nonneg ?_ h.1.le), min_le_left ..⟩
      rw [priceLimit_eq]
      split <;> positivity
  · exact ⟨hm, le_rfl⟩

section Agreement

omit pop in
/-- For distinct grid indices i < j, the step is at least L/g² and
the ratio of the sum of the two deadlines to their difference is at
most j. The second fact avoids charging the largest tracking slope
on the smallest step, which occurs at the opposite end of the grid. -/
private theorem grid_step {g i j : ℕ} {L : ℝ} (hL : 0 < L) (hij : i < j) (hj : j ≤ g) :
    let x := gridPoint g L i
    let y := gridPoint g L j
    1 ≤ ((g : ℝ)^2 / L) * (y-x) ∧ x+y ≤ (g : ℝ) * (y-x) := by
  intro x y
  have hg : 0 < g := lt_of_lt_of_le (Nat.zero_lt_of_lt hij) hj
  have hg' : 0 < (g : ℝ) := Nat.cast_pos.mpr hg
  have he (k : ℕ) : gridPoint g L k = L / (g : ℝ)^2 * (k : ℝ)^2 := by
    unfold gridPoint
    rw [max_eq_right hg]
    change L * (((k : ℝ) / g) * ((k : ℝ) / g)) = _
    ring
  have hstep : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg _
  have hd : 1 ≤ (j : ℝ)^2 - (i : ℝ)^2 := by
    nlinarith only [hi, pow_le_pow_left₀ (by positivity) hstep 2]
  have hsum : (i : ℝ)^2 + (j : ℝ)^2 ≤ g * ((j : ℝ)^2 - (i : ℝ)^2) := by
    calc
      _ ≤ (j : ℝ) * (i + (j : ℝ)) := by
        nlinarith only [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij.le : (i : ℝ) ≤ j) hi]
      _ ≤ _ := by
        have hs : 0 ≤ (i : ℝ) + (j : ℝ) := by positivity
        exact mul_le_mul (Nat.cast_le.mpr hj)
          (by nlinarith only [mul_le_mul_of_nonneg_right hstep hs]) hs hg'.le
  dsimp only [x, y]
  rw [he, he, ← mul_sub, ← mul_add]
  constructor
  · rwa [← mul_assoc, div_mul_div_cancel₀ hL.ne', div_self (by positivity), one_mul]
  · rw [mul_left_comm (g : ℝ)]
    exact mul_le_mul_of_nonneg_left hsum (by positivity)

omit pop in
private theorem grid_price_eq (p : DerivedParams ℝ) :
    let g : ℝ := ↑(max 1 p.knobs.latGrid)
    gridTimingPrice p =
      p.weights.latency * (g^2 / p.knobs.maxLat) + p.weights.tracking * g := by
  intro g
  rw [pow_two]
  rfl

omit pop in
/-- Bound the signed change at zero target. The anchor can lie on
either side of a speaker's proposed command. -/
private theorem grid_timing_le (p : DerivedParams ℝ) (hm : 0 < p.knobs.maxLat)
    (hl : 0 ≤ p.weights.latency) (ht : 0 ≤ p.weights.tracking)
    (i : ℕ) {j : ℕ} (hj : j ≤ max 1 p.knobs.latGrid) :
    let G := gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat
    p.weights.latency * (G j-G i) + p.weights.tracking * ((G j)^2-(G i)^2) ≤
      gridTimingPrice p * (G j-G i)^2 := by
  intro G
  rw [grid_price_eq]
  rcases le_or_gt j i with h | h
  · have hji : G j ≤ G i := drain_grid_mono p hm.le h
    have hsq := pow_le_pow_left₀ (drain_grid_bounds p hm.le hj).1 hji 2
    exact (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hl (sub_nonpos.mpr hji))
      (mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr hsq))).trans (by positivity)
  obtain ⟨hmin, hsum⟩ := grid_step hm h hj
  have hd : 0 ≤ G j - G i := sub_nonneg.mpr (drain_grid_mono p hm.le h.le)
  have ha := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmin hd) hl
  have hb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum hd) ht
  dsimp only [G] at ha hb ⊢
  linarith only [ha,hb]

omit pop in
/-- Compare the forecast optimum to giving every speaker the command
of speaker i. The latter's own timing and delivery costs do not change.
Every other increase can be paid from the deviations of just that pair. -/
private theorem zero_spread (i : Fin R) (d f : Fin R → ℝ) {price sync : ℝ}
    (hp : 0 ≤ price) (hs : ((R-1 : ℕ) : ℝ) * price < sync)
    (hd : ∀ r, 0 ≤ d r) (hi : f i = 0)
    (hf : ∀ r, f r ≤ price * (d i + d r))
    (h : ∑ r, sync * d r ≤ ∑ r, f r) (k : Fin R) : d k = 0 := by
  have hsum : ∑ r, f r ≤ ((R-1 : ℕ) : ℝ) * price * ∑ r, d r := by
    rw [← add_sum_erase univ f (mem_univ i), hi, zero_add]
    refine le_trans (b := ∑ _ ∈ univ.erase i, price * ∑ r, d r) ?_ ?_
    · refine sum_le_sum fun r hr => (hf r).trans (mul_le_mul_of_nonneg_left ?_ hp)
      have hir := (mem_erase.mp hr).1.symm
      rw [← sum_pair (f := d) hir]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hd j)
    · rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_assoc]
  rw [← mul_sum] at h
  refine le_antisymm (le_of_not_gt fun hk => ?_) (hd k)
  have hpos := hk.trans_le (single_le_sum (f := d) (fun r _ => hd r) (mem_univ k))
  exact (mul_lt_mul_of_pos_right hs hpos).not_ge (h.trans hsum)

omit pop in
private theorem split_nonneg (count : ℕ) (p : DerivedParams ℝ) :
    0 ≤ splitCeiling count p := by
  unfold splitCeiling
  dsimp only
  generalize List.range _ = l
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    simp only [List.foldr_cons]
    split
    · exact ih
    · exact le_max_of_le_right ih

omit pop in
private theorem split_covers (count : ℕ) (p : DerivedParams ℝ) (i : ℕ)
    (hi : i < max 1 p.knobs.latGrid) :
    let G := gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat
    let w := p.weights
    w.sync * (G (i+1) - G i) ≤
        2 * ((count-1 : ℕ) : ℝ) * (w.latency + w.tracking * (G (i+1) + G (i+1))) →
      G (i+1) ≤ splitCeiling count p := by
  intro G w h
  have hmem : i ∈ List.range (max 1 p.knobs.latGrid) := List.mem_range.mpr hi
  unfold splitCeiling
  dsimp only
  generalize List.range _ = l at hmem ⊢
  induction l with
  | nil => exact (List.not_mem_nil hmem).elim
  | cons j l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hmem with rfl | hm
    · split
      next ht =>
        let total := ((count-1 : ℕ) : ℝ) * (w.latency + w.tracking * (G (i+1) + G (i+1)))
        have hlt : total + total < w.sync * (G (i+1) - G i) := of_decide_eq_true ht
        unfold total at hlt
        linarith only [hlt,h]
      next => exact le_max_left ..
    · split
      · exact ih hm
      · exact le_max_of_le_right (ih hm)

omit pop in
/-- At a nonzero spread, the two extreme speakers alone pay at least
half its square. At most R-1 timing costs change in the comparison. -/
private theorem spread_price (x : Fin R → ℝ) (a i : Fin R) {z s l t b : ℝ}
    (hs : 0 ≤ s) (hl : 0 ≤ l) (ht : 0 ≤ t) (hb : 0 ≤ b)
    (hn : 0 ≤ x i) (ha : ∀ r, x a ≤ x r) (hi : ∀ r, x r ≤ x i) (hd : x a < x i)
    (h : ∑ r, s * (x r - z)^2 ≤
      ∑ r, (l * (x i - x r) + b * ((x i - t)^2 - (x r - t)^2))) :
    s * (x i - x a) ≤ 2 * ((R-1 : ℕ) : ℝ) * (l + b * (x i + x i)) := by
  let f r := l * (x i - x r) + b * ((x i - t)^2 - (x r - t)^2)
  let S := l + b * (x i + x i)
  have hu : ∑ r, f r ≤ ((R-1 : ℕ) : ℝ) * S * (x i - x a) := by
    rw [← add_sum_erase univ f (mem_univ i), show f i = 0 by
      simp only [f, sub_self, mul_zero, add_zero], zero_add]
    refine le_trans (b := ∑ _ ∈ univ.erase i, S * (x i - x a)) ?_ ?_
    · refine sum_le_sum fun r _ => le_trans (b := S * (x i - x r)) ?_
        (mul_le_mul_of_nonneg_left (sub_le_sub_left (ha r) _) (by unfold S; positivity))
      have hr := sub_nonneg.mpr (hi r)
      have hpos := mul_nonneg (mul_nonneg hb hr) (add_nonneg hr (add_nonneg ht ht))
      unfold f S
      linarith only [hpos]
    · rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_assoc]
  have hai : a ≠ i := fun he => hd.ne (congrArg x he)
  have hlo : s * (x a - z)^2 + s * (x i - z)^2 ≤ ((R-1 : ℕ) : ℝ) * S * (x i - x a) := by
    rw [← sum_pair (f := fun r => s * (x r - z)^2) hai]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
      mul_nonneg hs (sq_nonneg _))).trans (h.trans hu)
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hd)
  unfold S at hlo
  linarith only [hlo, mul_nonneg hs (sq_nonneg (x i + x a - 2*z))]

end Agreement

section Offers

variable [DecidableEq H] [TimingSupport pop] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
  (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ) (win : Fin R → AlgSpeakerStats ℝ)

local notation "table" => fun r => speakerMissFactor cfg p edges tgt r (win r)

/-- The computed forecast optimum competes with a common deadline at
the latest proposed grid point. Moving to that point cannot increase
any miss forecast, leaving only timing charges on the right. -/
private theorem proposal_common (hm : 0 < p.knobs.maxLat) (hp : 0 ≤ forecastMissPrice cfg p)
    (hsync : 0 ≤ p.weights.sync) (k : Fin R) :
    let x := chooseBayesErm cfg p edges tgt win
    let g := max 1 p.knobs.latGrid
    let G := gridPoint g p.knobs.maxLat
    let w := p.weights
    ∃ m ≤ g, ∃ j : Fin R → ℕ, (∀ r, x r = G (j r) ∧ j r ≤ g) ∧
      ∃ i, (∀ r ∈ univ, j r ≤ j i) ∧
        ∑ r, w.sync * (x r - G m)^2 ≤
          ∑ r, (w.latency * (x i - x r) + w.tracking * ((x i - tgt)^2 - (x r - tgt)^2)) := by
  intro x g G w
  let price := forecastMissPrice cfg p
  obtain ⟨m, hm', j, hj, hopt⟩ :=
    chooseIndexedLevels_minimum cfg p (table) tgt (fun _ n => n) hsync
  change ∀ r, x r = G (j r) ∧ j r ≤ max 1 p.knobs.latGrid at hj
  obtain ⟨i, _, hmax⟩ := exists_max_image univ j ⟨k, mem_univ k⟩
  let d r := (x r - G m)^2
  let f r := w.latency * (x i - x r) + w.tracking * ((x i - tgt)^2 - (x r - tgt)^2)
  let cost r := w.latency * x r + w.tracking * (x r - tgt)^2 + price * ((table) r).getD (j r) 1
  have h : ∑ r, (w.sync * d r + cost r) ≤ ∑ r, (f r + cost r) := by
    have ho := hopt (j i) (hj i).2 (fun _ => j i) (fun _ => (hj i).2)
    refine le_trans ?_ (ho.trans ?_)
    · refine sum_le_sum fun r _ => ?_
      simp only [cost, d, add_assoc]
      exact le_rfl
    · refine sum_le_sum fun r _ => ?_
      change w.sync * (G (j i) - G (j i))^2 + w.latency * G (j i) +
        w.tracking * (G (j i) - tgt)^2 + price * ((table) r).getD (j i) 1 ≤ f r + cost r
      rw [← (hj i).1, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add]
      have hmiss := mul_le_mul_of_nonneg_left
        (speakerMissFactor_antitone cfg p edges tgt r (win r) hm (hmax r (mem_univ r)) (hj i).2) hp
      dsimp only [cost, f, price]
      linarith only [hmiss]
  simp only [sum_add_distrib] at h
  exact ⟨m, hm', j, hj, i, hmax, le_of_add_le_add_right h⟩

/-- Compare with the largest proposed deadline, moving the zero-target
timing cost via the optimal grid anchor. A nonnegative target reduces
the increase, and every miss forecast weakly decreases. -/
theorem proposal_agrees (hm : 0 < p.knobs.maxLat) (ht : 0 ≤ tgt)
    (hl : 0 ≤ p.weights.latency) (hb : 0 ≤ p.weights.tracking)
    (hp : 0 ≤ forecastMissPrice cfg p)
    (hs : ((R-1 : ℕ) : ℝ) * gridTimingPrice p < p.weights.sync) (k l : Fin R) :
    chooseBayesErm cfg p edges tgt win k = chooseBayesErm cfg p edges tgt win l := by
  let x := chooseBayesErm cfg p edges tgt win
  let G := gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat
  let w := p.weights
  have hn : 0 ≤ gridTimingPrice p := by rw [grid_price_eq]; positivity
  have hsync := (mul_nonneg (Nat.cast_nonneg _) hn).trans hs.le
  obtain ⟨m, hm', j, hj, i, hmax, h⟩ :=
    proposal_common cfg p edges tgt win hm hp hsync k
  change ∀ r, x r = G (j r) ∧ j r ≤ max 1 p.knobs.latGrid at hj
  let d r := (x r - G m)^2
  let f r := w.latency * (x i - x r) + w.tracking * ((x i - tgt)^2 - (x r - tgt)^2)
  have hf (r) : f r ≤ gridTimingPrice p * (d i + d r) := by
    have ha := grid_timing_le p hm hl hb m (hj i).2
    have hr := grid_timing_le p hm hl hb (j r) hm'
    have hx : x r ≤ x i := by
      rw [(hj r).1, (hj i).1]
      exact drain_grid_mono p hm.le (hmax r (mem_univ r))
    have hgain := mul_nonneg (mul_nonneg hb ht) (sub_nonneg.mpr hx)
    dsimp only [f, d, w]
    rw [(hj i).1, (hj r).1] at hgain ⊢
    linarith only [ha, hr, hgain]
  have hz := zero_spread i d f hn hs (fun _ => sq_nonneg _)
    (by simp only [f, sub_self, mul_zero, zero_add]) hf h
  have he (r) : x r = G m := sub_eq_zero.mp (sq_eq_zero_iff.mp (hz r))
  exact (he k).trans (he l).symm

/-- Unless two proposed deadlines agree, *both* are in the initial
part of the actual grid where the timing price can pay for a split. -/
theorem proposal_split (hm : 0 < p.knobs.maxLat) (ht : 0 ≤ tgt)
    (hl : 0 ≤ p.weights.latency) (hb : 0 ≤ p.weights.tracking)
    (hp : 0 ≤ forecastMissPrice cfg p) (hs : 0 ≤ p.weights.sync) (k l : Fin R) :
    let x := chooseBayesErm cfg p edges tgt win
    x k = x l ∨ x k ≤ splitCeiling R p ∧ x l ≤ splitCeiling R p := by
  intro x
  by_cases he : x k = x l
  · exact Or.inl he
  obtain ⟨m, _, j, hj, i, hmax, h⟩ := proposal_common cfg p edges tgt win hm hp hs k
  obtain ⟨a, _, hmin⟩ := exists_min_image univ x ⟨k, mem_univ k⟩
  let G := gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat
  change ∀ r, x r = G (j r) ∧ j r ≤ max 1 p.knobs.latGrid at hj
  have hi (r) : x r ≤ x i := by
    rw [(hj r).1, (hj i).1]
    exact drain_grid_mono p hm.le (hmax r (mem_univ r))
  have ha (r) := hmin r (mem_univ r)
  have hd : x a < x i := lt_of_not_ge fun hn =>
    he (le_antisymm ((hi k).trans (hn.trans (ha l))) ((hi l).trans (hn.trans (ha k))))
  have hji : j a < j i := by
    apply lt_of_not_ge
    intro hh
    exact hd.not_ge ((hj i).1.le.trans ((drain_grid_mono p hm.le hh).trans (hj a).1.ge))
  have hn : 0 ≤ x i := (drain_grid_bounds p hm.le (hj i).2).1.trans_eq (hj i).1.symm
  have hw := spread_price x a i hs hl ht hb hn ha hi hd h
  let q := j i - 1
  have hq : j i = q+1 := by omega
  have hu : q < max 1 p.knobs.latGrid := by
    have hjg := (hj i).2
    omega
  have htop : x i = G (q+1) := (hj i).1.trans (congrArg G hq)
  have hlo : x a ≤ G q := (hj a).1.le.trans (drain_grid_mono p hm.le (by omega))
  have hcap : x i ≤ splitCeiling R p := by
    rw [htop] at hw ⊢
    exact split_covers R p q hu
      ((mul_le_mul_of_nonneg_left (sub_le_sub_left hlo _) hs).trans hw)
  exact Or.inr ⟨(hi k).trans hcap, (hi l).trans hcap⟩

/-- An interruption is worth paying for only while playback has
remaining value. This bound includes the interruption price, even at
zero miss weight or zero total price. -/
theorem miss_charge_le_silence (hmute : 0 ≤ p.weights.missed * cfg.rate)
    (hstop : 0 ≤ p.weights.discontinuities * (cfg.rate / (cfg.capBlock : ℝ)))
    (r : Fin R) {j : ℕ} (hj : j ≤ max 1 p.knobs.latGrid) :
    forecastMissPrice cfg p * ((table) r).getD j 1 ≤ p.weights.missed * cfg.rate := by
  let b := gridShare cfg p tgt j
  let d := breakPriceShare cfg p
  have hp : 0 ≤ forecastMissPrice cfg p := add_nonneg hmute hstop
  have hq := speakerMissRisk_bounds cfg p edges r (win r) hj
  have hd : 0 ≤ d := (breakPriceShare_bounds cfg p).1
  have hb : 0 ≤ b := (missPriceShare_bounds ..).1
  have hs : b + d ≤ 1 := missPriceShare_sum ..
  have h := (entryFactor_bounds (a := linkedShare cfg p r (win r) j) hb hd
    (show ((speakerMissRisk cfg p edges r (win r)).getD j 1) ∈ Set.Icc (0 : ℝ) 1 from
      ⟨hq.1,hq.2.1⟩)).2
  rw [speakerMissFactor_eq cfg p edges tgt r (win r) hj]
  refine (mul_le_mul_of_nonneg_left (h.trans (le_sub_iff_add_le.mpr hs)) hp).trans_eq ?_
  rw [mul_sub,mul_one,show forecastMissPrice cfg p * d = _ from
    breakPriceShare_scale cfg p hmute hstop]
  exact add_sub_cancel_right _ _

/-- At the observed target the all-zero deadline and zero anchor give
a feasible forecast. Bound a single proposed latency charge by its
share of that budget, including the cost of departing from the anchor. -/
theorem proposal_price_le (hm : 0 ≤ p.knobs.maxLat) (hs : 0 ≤ p.weights.sync)
    (ha : 0 ≤ p.weights.latency) (hb : 0 ≤ p.weights.tracking)
    (hmute : 0 ≤ p.weights.missed * cfg.rate)
    (hstop : 0 ≤ p.weights.discontinuities * (cfg.rate / (cfg.capBlock : ℝ))) (i : Fin R) :
    p.weights.latency * chooseBayesErm cfg p edges tgt win i ≤
      commandPriceLimit R p.weights.latency p.weights.sync
        (p.weights.missed * cfg.rate + p.weights.tracking * tgt^2) := by
  let x := chooseBayesErm cfg p edges tgt win
  let w := p.weights
  let price := forecastMissPrice cfg p
  have hp : 0 ≤ price := add_nonneg hmute hstop
  let z := w.missed * cfg.rate + w.tracking*tgt^2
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
        rw [add_comm (w.missed * cfg.rate)]
        exact add_le_add le_rfl
          (miss_charge_le_silence cfg p edges tgt win hmute hstop r (Nat.zero_le _))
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
    (hmute : 0 ≤ p.weights.missed * cfg.rate)
    (hstop : 0 ≤ p.weights.discontinuities * (cfg.rate / (cfg.capBlock : ℝ))) (i : Fin R) :
    chooseBayesErm cfg p edges tgt win i ≤ commandLimit cfg p := by
  obtain ⟨_, j, hj, _⟩ :=
    chooseBayesErm_total_le cfg p edges tgt win (j₀ := 0) (Nat.zero_le _) hs
  have hmax := (hj i).1.le.trans (drain_grid_bounds p hm (hj i).2).2
  rw [limit_eq]
  split
  · next h =>
      have hprice := proposal_price_le cfg p edges tgt win hm hs ha hb hmute hstop i
      rw [le_antisymm h.2 hb, zero_mul, add_zero] at hprice
      refine le_min hmax ((le_div_iff₀ h.1).mpr ?_)
      rwa [mul_comm]
  · exact hmax

section Delivered

local notation "Gd" => gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat
local notation "risk" => fun r => speakerMissRisk cfg p edges r (win r)

/-- Sender-side comparison with timing charged only on forecast delivery.
The break term prices entry into a missing run after playback. -/
def deliveryOffer (r : Fin R) (j a : ℕ) : ℝ :=
  let L := Gd j
  let q := ((risk) r).getD j 1
  let T := p.weights.latency * L + p.weights.tracking * (L-tgt)^2
  p.weights.sync * (L - Gd a)^2 + (1-q)*T + p.weights.missed * cfg.rate * q +
    issuedBreaks cfg p tgt L q (linkedShare cfg p r (win r) j)

/-- Excess over the delivery-weighted offer at a grid point. Each predicted
miss retains only early tracking or timing beyond the miss price. -/
def extraTiming (r : Fin R) (j : ℕ) : ℝ :=
  let L := Gd j
  let T := p.weights.latency * L + p.weights.tracking * (L-tgt)^2
  ((risk) r).getD j 1 * max (p.weights.tracking * (max 0 (tgt-L))^2) (T - p.weights.missed * cfg.rate)

omit [TimingSupport pop] in
/-- No excess remains when a miss covers the timing cost and the deadline
incurs no early tracking charge. No condition on forecast accuracy is needed. -/
theorem extraTiming_eq_zero (r : Fin R) (j : ℕ)
    (he : p.weights.tracking * (max 0 (tgt-Gd j))^2 = 0)
    (ht : p.weights.latency * Gd j + p.weights.tracking * (Gd j-tgt)^2 ≤ p.weights.missed * cfg.rate) :
    extraTiming cfg p edges tgt win r j = 0 := by
  unfold extraTiming
  dsimp only
  rw [he, max_eq_left (sub_nonpos.mpr ht), mul_zero]

/-- The sender's price covers the delivery-weighted price at every
deadline. The excess is at most the timing charge on predicted misses. -/
theorem deliveryOffer_price (hm : 0 < p.knobs.maxLat) (ha : 0 ≤ p.weights.latency)
    (hb : 0 ≤ p.weights.tracking) (hmute : 0 ≤ p.weights.missed * cfg.rate)
    (hstop : 0 ≤ p.weights.discontinuities * (cfg.rate / (cfg.capBlock : ℝ)))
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
  let B := p.weights.missed * cfg.rate
  let M := forecastMissPrice cfg p
  let S := p.weights.sync * (L - Gd a)^2
  have hl : 0 ≤ L := (drain_grid_bounds p hm.le hj).1
  let share := missPriceShare cfg p tgt L
  let E := max (p.weights.tracking * (max 0 (tgt-L))^2) (T-B)
  have hq : 0 ≤ q := (speakerMissRisk_bounds cfg p edges r (win r) hj).1
  have hf : f = entryFactor share (breakPriceShare cfg p) q (linkedShare cfg p r (win r) j) :=
    speakerMissFactor_eq cfg p edges tgt r (win r) hj
  have he : T + M * share = B + E := missPriceShare_score cfg p tgt L hl ha hb hmute hstop
  have hE : 0 ≤ E := (mul_nonneg hb (sq_nonneg _)).trans (le_max_left ..)
  have hET : E ≤ T := by
    have h : M * share ≤ B := by
      have hp : 0 ≤ M := add_nonneg hmute hstop
      have h := mul_le_of_le_one_right hp (missPriceShare_sum cfg p tgt L)
      rw [mul_add,breakPriceShare_scale cfg p hmute hstop] at h
      exact le_of_add_le_add_right h
    linarith only [he, h]
  rw [add_assoc S]
  change S + T + M*f = S + (1-q)*T + B*q + issuedBreaks cfg p tgt L q (linkedShare cfg p r (win r) j) + q*E ∧
    0 ≤ q*E ∧ q*E ≤ q*T
  refine ⟨?_, mul_nonneg hq hE, mul_le_mul_of_nonneg_left hET hq⟩
  rw [hf,entryFactor_real,mul_add]
  let stop := entryShare share (breakPriceShare cfg p) q (linkedShare cfg p r (win r) j)
  change S + T + (M*(q*share) + M*stop) = S + (1-q)*T + B*q + M*stop + q*E
  linarith only [congrArg (fun z => q*z) he]

/-- Compare the actual proposal before the descent limiter with any grid
offer, including distinct deadlines for different remote receivers. Excess
timing on the proposal is deducted from the competitor's allowance. This
controls a decision error under the sender's forecasts only. -/
theorem raw_deliveryOffer_le (prev : List (Fin R × ℝ)) (hm : 0 < p.knobs.maxLat)
    (hs : 0 ≤ p.weights.sync) (ha : 0 ≤ p.weights.latency) (hb : 0 ≤ p.weights.tracking)
    (hmute : 0 ≤ p.weights.missed * cfg.rate)
    (hstop : 0 ≤ p.weights.discontinuities * (cfg.rate / (cfg.capBlock : ℝ))) :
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
  have price := deliveryOffer_price cfg p edges tgt win hm ha hb hmute hstop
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

/-- Timing, sync and interruptions remaining after subtracting the
price of missing samples. -/
def forecastTiming (x : Fin R → ℝ) : ℝ :=
  evalBayesErmScore cfg p (table) tgt x -
    p.weights.missed * cfg.rate * forecastMisses cfg p edges win x

theorem forecastTiming_nonneg (hm : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync)
    (ha : 0 ≤ p.weights.latency) (hb : 0 ≤ p.weights.tracking)
    (hmute : 0 ≤ p.weights.missed * cfg.rate)
    (hstop : 0 ≤ p.weights.discontinuities * (cfg.rate / (cfg.capBlock : ℝ))) {x : Fin R → ℝ} (hx : x ∈ gridCommands p R) :
    0 ≤ forecastTiming cfg p edges tgt win x := by
  obtain ⟨j, hj⟩ := hx
  obtain ⟨a, _, he, _⟩ := evalBayesErmScore_grid_eq cfg p (table) tgt hj hm hs
  unfold forecastTiming forecastMisses
  rw [he, mul_sum, ← sum_sub_distrib]
  refine sum_nonneg fun r _ => sub_nonneg.mpr ?_
  rw [(hj r).1, gridFloorIdx_gridPoint hm (hj r).2]
  have h := deliveryOffer_price cfg p edges tgt win hm ha hb hmute hstop r (hj r).2 a
  refine le_trans ?_ h.1.symm.le
  refine le_add_of_le_of_nonneg ?_ h.2.1
  have hq := (speakerMissRisk_bounds cfg p edges r (win r) (hj r).2).2.1
  have hl := (drain_grid_bounds p hm.le (hj r).2).1
  refine le_add_of_le_of_nonneg (le_add_of_nonneg_left (add_nonneg
    (mul_nonneg hs (sq_nonneg _)) (mul_nonneg (sub_nonneg.mpr hq)
      (add_nonneg (mul_nonneg ha hl) (mul_nonneg hb (sq_nonneg _)))))) ?_
  have hd := (breakPriceShare_bounds cfg p).1
  exact mul_nonneg (add_nonneg hmute hstop) (le_min (mul_nonneg
    (le_max_left (0 : ℝ) _) hd)
    (mul_nonneg (sub_nonneg.mpr hq) (le_min (missPriceShare_bounds ..).1 hd)))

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
    (hs : 0 ≤ p.weights.sync) (hmute : 0 ≤ p.weights.missed * cfg.rate)
    {y : Fin R → ℝ} (hy : y ∈ gridCommands p R) :
    let raw := chooseLevelsHystRaw cfg p edges tgt win prev
    let applied := chooseLevelsHyst cfg p edges tgt win prev
    let misses := forecastMisses cfg p edges win
    let timing := forecastTiming cfg p edges tgt win
    p.weights.missed * cfg.rate * (misses applied - misses y) ≤
      timing y - timing raw + netHoldCharge cfg p edges tgt win prev := by
  intro raw applied misses timing
  obtain ⟨j, hj⟩ := hy
  have h := (chooseLevelsHystRaw_score_le_net cfg p edges tgt win prev).trans
    (add_le_add (forecast_min_le cfg p edges tgt win y hj hm hs) le_rfl)
  have hq := mul_le_mul_of_nonneg_left (forecastMisses_drain_le cfg p edges tgt win prev hm hs) hmute
  unfold timing forecastTiming misses raw applied
  rw [mul_sub]
  linarith only [h, hq]

end Delivered

/-- Only the receiver with a shorter new deadline can incur an
increase in miss charges, bounded by that receiver's silence price. -/
private theorem pair_change (hm : 0 < p.knobs.maxLat) (hmute : 0 ≤ p.weights.missed * cfg.rate)
    (hstop : 0 ≤ p.weights.discontinuities * (cfg.rate / (cfg.capBlock : ℝ)))
    (j : Fin R → ℕ) (hj : ∀ r, j r ≤ max 1 p.knobs.latGrid) (i k : Fin R) :
    let q := fun r t => forecastMissPrice cfg p * ((table) r).getD (j t) 1
    q k i - q k k + (q i k - q i i) ≤ p.weights.missed * cfg.rate := by
  intro q
  have hp : 0 ≤ forecastMissPrice cfg p := add_nonneg hmute hstop
  have mono (r a b : Fin R) (hab : j a ≤ j b) : q r b ≤ q r a :=
    mul_le_mul_of_nonneg_left (speakerMissFactor_antitone cfg p edges tgt r (win r) hm hab (hj b)) hp
  have diff (r a b : Fin R) : q r a - q r b ≤ p.weights.missed * cfg.rate :=
    (sub_le_self _ (mul_nonneg hp (speakerMissFactor_bounds cfg p edges tgt r (win r) (hj b)).1)).trans
      (miss_charge_le_silence cfg p edges tgt win hmute hstop r (hj a))
  rcases le_total (j i) (j k) with h | h
  · exact add_le_of_le_of_nonpos (diff k i k) (sub_nonpos.mpr (mono i i k h))
  · exact add_le_of_nonpos_of_le (sub_nonpos.mpr (mono k k i h)) (diff i k i)

/-- The latency and tracking prices of swapping two raw commands
cancel. Consequently this comparison does not need a bound on the
target, the grid spacing, or the size of either timing weight. -/
theorem raw_sync_le_misses (prev : List (Fin R × ℝ)) (hR : 0 < R)
    (hm : 0 < p.knobs.maxLat) (hs : 0 ≤ p.weights.sync)
    (hmute : 0 ≤ p.weights.missed * cfg.rate)
    (hstop : 0 ≤ p.weights.discontinuities * (cfg.rate / (cfg.capBlock : ℝ))) :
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
  have budget : missSpreadBudget cfg p =
      ((R-1 : ℕ) : ℝ) * (p.weights.missed * cfg.rate) / 2 := by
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
    have h := pair_change cfg p edges tgt win hm hmute hstop j (fun r => (hj r).2) i k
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

section Rounding
omit pop

/-- A bound on the span alone can grow under rounding. Instead keep
track of where unequal commands occur. -/
private def Together (b x y : ℝ) : Prop := x = y ∨ x ≤ b ∧ y ≤ b

private theorem Together.inf {b x y v w : ℝ} (h : Together b x y) (k : Together b v w) :
    Together b (min x v) (min y w) := by
  rcases h with rfl | ⟨hx, hy⟩
  · rcases k with rfl | ⟨hv, hw⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨min_le_of_right_le hv, min_le_of_right_le hw⟩
  · exact Or.inr ⟨min_le_of_left_le hx, min_le_of_left_le hy⟩

private theorem Together.sup {b x y v w : ℝ} (h : Together b x y) (k : Together b v w) :
    Together b (max x v) (max y w) := by
  rcases h with rfl | ⟨hx, hy⟩ <;> rcases k with rfl | ⟨hv, hw⟩
  · exact Or.inl rfl
  · rcases le_total x b with h | h
    · exact Or.inr ⟨max_le h hv, max_le h hw⟩
    · exact Or.inl ((max_eq_left (hv.trans h)).trans (max_eq_left (hw.trans h)).symm)
  · rcases le_total v b with h | h
    · exact Or.inr ⟨max_le hx h, max_le hy h⟩
    · exact Or.inl ((max_eq_right (hx.trans h)).trans (max_eq_right (hy.trans h)).symm)
  · exact Or.inr ⟨max_le hx hv, max_le hy hw⟩

private theorem Together.distance {b x y : ℝ} (h : Together b x y)
    (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) : |x - y| / 2 ≤ b / 2 := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rcases h with rfl | ⟨hu, hv⟩
  · rwa [sub_self, abs_zero]
  · exact abs_sub_le_iff.mpr ⟨(sub_le_self _ hy).trans hu, (sub_le_self _ hx).trans hv⟩

private def lowerStep (p : DerivedParams ℝ) (old : ℝ) : ℝ :=
  let g := max 1 p.knobs.latGrid
  gridPoint g p.knobs.maxLat (min g (gridBucket g p.knobs.maxLat (old - drainStep p)))

private def upperStep (p : DerivedParams ℝ) (old : ℝ) : ℝ :=
  gridSnap p (min (old + drainStep p) p.knobs.maxLat)

private theorem lower_le (p : DerivedParams ℝ) (hm : 0 < p.knobs.maxLat)
    {old x : ℝ} {j : ℕ} (hj : j ≤ max 1 p.knobs.latGrid)
    (hx : x = gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat j)
    (h : old - drainStep p ≤ x) : lowerStep p old ≤ x := by
  exact (drain_grid_mono p hm.le
    (min_le_of_right_le ((gridBucket_le_iff hm hj).mpr (h.trans_eq hx)))).trans_eq hx.symm

/-- The rounded partial move is projection onto the reachable grid
interval. The comparison holds also when either endpoint is hit exactly. -/
private theorem partial_clamp (p : DerivedParams ℝ) (hm : 0 < p.knobs.maxLat)
    (hd : 0 ≤ drainStep p) {x old : ℝ} {i j : ℕ}
    (hi : i ≤ max 1 p.knobs.latGrid)
    (ho : old = gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat i)
    (hj : j ≤ max 1 p.knobs.latGrid)
    (hx : x = gridPoint (max 1 p.knobs.latGrid) p.knobs.maxLat j) :
    let step := drainStep p
    let d := x-old
    (if AlgScalar.lt step (AlgScalar.abs d) then
      if AlgScalar.le s0 d then gridSnap p (old+step) else lowerStep p old
    else x) = min (max x (lowerStep p old)) (upperStep p old) := by
  intro step d
  have hlo : lowerStep p old ≤ old := lower_le p hm hi ho (sub_le_self _ hd)
  have hn : 0 ≤ old := (drain_grid_bounds p hm.le hi).1.trans_eq ho.symm
  have hu : x ≤ p.knobs.maxLat := hx.le.trans (drain_grid_bounds p hm.le hj).2
  have hs := gridSnap_spec p hm (le_min (add_nonneg hn hd) hm.le) (min_le_right ..)
  have ht : old ≤ upperStep p old := ho.le.trans (hs.2 i
    (ho.ge.trans (le_min (le_add_of_nonneg_right hd) (ho.le.trans (drain_grid_bounds p hm.le hi).2))))
  split
  next h =>
    have hs' : step < |d| := of_decide_eq_true h
    split
    next hdir =>
      have he : 0 ≤ d := of_decide_eq_true hdir
      rw [abs_of_nonneg he] at hs'
      have ha : old + step ≤ x := le_sub_iff_add_le'.mp hs'.le
      have hb : upperStep p old ≤ x := hs.1.trans (min_le_of_left_le ha)
      rw [min_eq_right (hb.trans (le_max_left ..))]
      unfold upperStep
      rw [min_eq_left (ha.trans hu)]
    next hdir =>
      have he : d < 0 := lt_of_not_ge fun hh => hdir (decide_eq_true hh)
      rw [abs_of_neg he] at hs'
      have hlt : x < old - drainStep p := by
        change drainStep p < -(x - old) at hs'
        linarith only [hs']
      have hidx := lt_of_not_ge (fun hh => hlt.not_ge
        (((gridBucket_le_iff hm hj).mp hh).trans_eq hx.symm))
      have hlow : x ≤ lowerStep p old :=
        hx.le.trans (drain_grid_mono p hm.le (le_min hj hidx.le))
      rw [max_eq_right hlow, min_eq_left (hlo.trans ht)]
  next h =>
    have hle : |d| ≤ step := le_of_not_gt fun hh => h (decide_eq_true hh)
    obtain ⟨hl, hr⟩ := abs_le.mp hle
    have ha : old - step ≤ x := by unfold d at hl; linarith only [hl]
    have hb : x ≤ upperStep p old :=
      hx.le.trans (hs.2 j (hx.ge.trans (le_min (sub_le_iff_le_add'.mp hr) hu)))
    rw [max_eq_left (lower_le p hm hj hx ha), min_eq_left hb]

private theorem snap_mono (p : DerivedParams ℝ) (hm : 0 < p.knobs.maxLat)
    {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ p.knobs.maxLat) :
    gridSnap p x ≤ gridSnap p y :=
  (gridSnap_spec p hm (hx.trans h) hy).2 _ ((gridSnap_spec p hm hx (h.trans hy)).1.trans h)

/-- When a rise can leave the interval, the two endpoint rises must
round to the same point. Monotonicity then forces agreement throughout. -/
private theorem upper_together (p : DerivedParams ℝ) (hm : 0 < p.knobs.maxLat)
    (hd : 0 ≤ drainStep p) {x y b : ℝ} (hp : preservesSplit p b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : Together b x y) :
    Together b (upperStep p x) (upperStep p y) := by
  rcases h with rfl | ⟨hxb, hyb⟩
  · exact Or.inl rfl
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hp
  have hm' : b + drainStep p ≤ p.knobs.maxLat := of_decide_eq_true h₁
  have hu : gridSnap p (b + drainStep p) ≤ max b (gridSnap p (drainStep p)) := of_decide_eq_true h₂
  have hwin (v : ℝ) (hv : 0 ≤ v) (hvb : v ≤ b) :
      gridSnap p (drainStep p) ≤ upperStep p v ∧
      upperStep p v ≤ max b (gridSnap p (drainStep p)) := by
    have hle := add_le_add_left hvb (drainStep p)
    unfold upperStep
    rw [min_eq_left (hle.trans hm')]
    exact ⟨snap_mono p hm hd (le_add_of_nonneg_left hv) (hle.trans hm'),
      (snap_mono p hm (add_nonneg hv hd) hle hm').trans hu⟩
  have h1 := hwin x hx hxb
  have h2 := hwin y hy hyb
  rcases le_total (gridSnap p (drainStep p)) b with hl | hl
  · rw [max_eq_left hl] at h1 h2
    exact Or.inr ⟨h1.2, h2.2⟩
  · rw [max_eq_right hl] at h1 h2
    exact Or.inl (le_antisymm (h1.2.trans h2.1) (h2.2.trans h1.1))

end Rounding

section Retention
variable [DecidableEq H] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
  (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ) (win : Fin R → AlgSpeakerStats ℝ)
  (prev : List (Fin R × ℝ))

/-- Step rounding, the common cap search and continuous descent all
preserve pairwise equality. This includes a fractional previous level. -/
private theorem command_pair_eq (i j : Fin R)
    (he : chooseBayesErm cfg p edges tgt win i = chooseBayesErm cfg p edges tgt win j)
    (ho : assocGet prev i 0 = assocGet prev j 0) :
    chooseLevelsHyst cfg p edges tgt win prev i = chooseLevelsHyst cfg p edges tgt win prev j := by
  have hold : assocGet prev i s0 = assocGet prev j s0 := ho
  have hg : previousGrid p prev i = previousGrid p prev j := by
    unfold previousGrid
    rw [hold]
  have hb : chooseLevelsHystBase cfg p edges tgt win prev i =
      chooseLevelsHystBase cfg p edges tgt win prev j := by
    unfold chooseLevelsHystBase
    dsimp only
    split
    · exact he
    split
    · exact he
    split
    · exact he
    split
    · dsimp only
      rw [he,hg]
    · exact hg
  have hr : chooseLevelsHystRaw cfg p edges tgt win prev i =
      chooseLevelsHystRaw cfg p edges tgt win prev j := by
    unfold chooseLevelsHystRaw refineLevels
    dsimp only
    split_ifs
    · simp only [cappedLevels, he, hg]
    · exact hb
    · exact hb
  unfold chooseLevelsHyst
  split
  · exact hr
  · simp only [drainFloor, hr, hold]

private theorem command_pair_split (hm : 0 < p.knobs.maxLat) (hd : 0 ≤ drainStep p)
    (hs : 0 ≤ p.weights.sync) {b : ℝ} (hp : preservesSplit p b)
    (hn : ∀ r, 0 ≤ assocGet prev r 0) (i j : Fin R)
    (he : Together b (chooseBayesErm cfg p edges tgt win i) (chooseBayesErm cfg p edges tgt win j))
    (ho : Together b (assocGet prev i 0) (assocGet prev j 0)) :
    Together b (chooseLevelsHyst cfg p edges tgt win prev i)
      (chooseLevelsHyst cfg p edges tgt win prev j) := by
  let v r := max 0 (min (assocGet prev r 0) p.knobs.maxLat)
  let old := previousGrid p prev
  have hv (r) : old r ≤ assocGet prev r 0 :=
    (gridSnap_spec p hm (x := v r) (le_max_left ..) (max_le hm.le (min_le_right ..))).1.trans
      (max_le (hn r) (min_le_left ..))
  have hprev : Together b (old i) (old j) := by
    rcases ho with h | ⟨ha,hb⟩
    · exact Or.inl (congrArg (gridSnap p) (show v i = v j by unfold v; rw [h]))
    · exact Or.inr ⟨(hv i).trans ha, (hv j).trans hb⟩
  have hbase : Together b (chooseLevelsHystBase cfg p edges tgt win prev i)
      (chooseLevelsHystBase cfg p edges tgt win prev j) := by
    unfold chooseLevelsHystBase
    dsimp only
    split_ifs
    · exact he
    · exact he
    · exact he
    · obtain ⟨_, _, hx, _⟩ :=
        chooseBayesErm_total_le cfg p edges tgt win (j₀ := 0) (Nat.zero_le _) hs
      have hlow (r) : lowerStep p (old r) ≤ old r :=
        lower_le p hm (gridFloorIdx_bound p (v r)) rfl (sub_le_self _ hd)
      have hl : Together b (lowerStep p (old i)) (lowerStep p (old j)) := by
        rcases hprev with h | ⟨ha,hb⟩
        · exact Or.inl (congrArg _ h)
        · exact Or.inr ⟨(hlow i).trans ha, (hlow j).trans hb⟩
      have hnn (r) : 0 ≤ old r := (drain_grid_bounds p hm.le (gridFloorIdx_bound p (v r))).1
      have hhi := upper_together p hm hd hp (hnn i) (hnn j) hprev
      have hstep (r) := partial_clamp p hm hd (old := old r)
        (gridFloorIdx_bound p (v r)) rfl (hx r).2 (hx r).1
      have hh := (he.sup hl).inf hhi
      rw [← hstep i, ← hstep j] at hh
      exact hh
    · exact hprev
  have hraw : Together b (chooseLevelsHystRaw cfg p edges tgt win prev i)
      (chooseLevelsHystRaw cfg p edges tgt win prev j) := by
    unfold chooseLevelsHystRaw refineLevels
    dsimp only
    split_ifs
    · exact he.inf (hprev.sup (Or.inl rfl))
    · exact hbase
    · exact hbase
  unfold chooseLevelsHyst
  split
  · exact hraw
  · apply hraw.sup
    have hle (r) : drainFloor p prev r ≤ assocGet prev r 0 :=
      max_le (hn r) (min_le_of_right_le ((sub_le_self _ hd).trans (min_le_left ..)))
    rcases ho with h | ⟨ha,hb⟩
    · change assocGet prev i s0 = assocGet prev j s0 at h
      exact Or.inl (by unfold drainFloor; rw [h])
    · exact Or.inr ⟨(hle i).trans ha, (hle j).trans hb⟩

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
      if ((R-1 : ℕ) : ℝ) * gridTimingPrice p < p.weights.sync then 0
      else if preservesSplit p (splitCeiling R p) then
        min (commandRadiusCap cfg p) (splitCeiling R p / 2)
      else commandRadiusCap cfg p := by
  unfold commandRadius
  dsimp only
  simp only [show ∀ x : ℝ, (AlgScalar.lt x p.weights.sync = true) = (x < p.weights.sync)
    from fun _ => propext decide_eq_true_iff, ← (one_add_one_eq_two : (1 : ℝ) + 1 = 2)]
  rfl

private theorem cap_eq (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ) :
    commandRadiusCap cfg p =
      if 0 < p.weights.sync then min (commandLimit cfg p / 2)
        (Real.sqrt (commandBudget cfg p / (2 * p.weights.sync)))
      else commandLimit cfg p / 2 := by
  unfold commandRadiusCap commandBudget syncQuadraticCost slope
  dsimp only
  simp only [show ∀ x : ℝ, (AlgScalar.lt x p.weights.sync = true) = (x < p.weights.sync)
    from fun _ => propext decide_eq_true_iff, ← (one_add_one_eq_two : (1 : ℝ) + 1 = 2), pow_two]
  rfl

theorem commandRadius_nonneg (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (hm : 0 ≤ commandLimit cfg p) : 0 ≤ commandRadius cfg p := by
  have hn := split_nonneg R p
  rw [command_eq, cap_eq]
  split_ifs <;> positivity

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
private theorem stop_nonneg :
    0 ≤ (tp).weights.discontinuities * ((cfg).rate / ((cfg).capBlock : ℝ)) :=
  mul_nonneg c.discontinuities.coe_nonneg
    (div_nonneg dep.rate_pos.le (Nat.cast_nonneg (α := ℝ) (cfg).capBlock))

omit pop [DecidableEq H] [TimingSupport pop] in
private theorem miss_nonneg : 0 ≤ forecastMissPrice cfg tp :=
  add_nonneg (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le) (stop_nonneg dep la c)

include hk in
omit pop [DecidableEq H] [TimingSupport pop] in
theorem commandLimit_valid : 0 ≤ U ∧ U ≤ kn.maxLat :=
  commandLimit_bounds cfg tp hk.maxLat_pos.le (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)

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
      (tp).weights.missed * (cfg).rate * (misses (fun r => assocGet t.levels r 0) - misses y) +
        timing raw - timing y + posted ≤ switchAllowance cfg tp t.edges t.lastTarget win s.levels := by
  intro s t win misses timing raw posted hc
  have hp : 0 ≤ (tp).weights.missed * (cfg).rate := mul_nonneg c.missed.coe_nonneg dep.rate_pos.le
  have hs : 0 ≤ (tp).weights.sync := c.sync.coe_nonneg
  have hx : raw ∈ gridCommands tp R := chooseLevelsHystRaw_grid_mem cfg tp t.edges t.lastTarget win s.levels hs
  refine ⟨forecastTiming_nonneg cfg tp t.edges t.lastTarget win hk.maxLat_pos hs
    c.latency.coe_nonneg c.tracking.coe_nonneg hp (mul_nonneg c.discontinuities.coe_nonneg
      (div_nonneg dep.rate_pos.le (Nat.cast_nonneg (α := ℝ) (cfg).capBlock))) hx, ?_⟩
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
    c.latency.coe_nonneg c.tracking.coe_nonneg hmiss (stop_nonneg dep la c)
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
    obtain ⟨a, ha⟩ := raw_sync_le_misses cfg tp edges tgt win prev (Fin.pos i) hk.maxLat_pos hs.le
      hmiss (stop_nonneg dep la c)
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

private def SplitInvariant (p : DerivedParams ℝ) (x : Fin R → ℝ) : Prop :=
  preservesSplit p (splitCeiling R p) → ∀ i j, Together (splitCeiling R p) (x i) (x j)

omit pop in
private theorem refine_radius {a e cap b : ℝ} {flag : Bool}
    (hold : a ≤ if flag then min cap (b / 2) else cap)
    (htight : flag → e ≤ b / 2) (hbase : a ≤ cap → e ≤ cap) :
    e ≤ if flag then min cap (b / 2) else cap := by
  split_ifs at hold ⊢
  next h => exact le_min (hbase (le_min_iff.mp hold).1) (htight h)
  next => exact hbase hold

include hk in
private theorem update_coordinated (edges : List (H × AlgEdgeEst ℝ)) (tgt : ℝ)
    (win : Fin R → AlgSpeakerStats ℝ) (prev : List (Fin R × ℝ)) (ht : 0 ≤ tgt)
    (state : Coordinated U D (fun i => assocGet prev i 0) ∧
      SplitInvariant tp (fun i => assocGet prev i 0)) :
    Coordinated U D (chooseLevelsHyst cfg tp edges tgt win prev) ∧
      SplitInvariant tp (chooseLevelsHyst cfg tp edges tgt win prev) := by
  obtain ⟨ih, hprev⟩ := state
  let x := chooseLevelsHyst cfg tp edges tgt win prev
  have hx (i) : 0 ≤ x i ∧ x i ≤ U := by
    have hb := proposal_le_limit cfg tp edges tgt win hk.maxLat_pos.le c.sync.coe_nonneg
      c.latency.coe_nonneg c.tracking.coe_nonneg (mul_nonneg c.missed.coe_nonneg dep.rate_pos.le)
      (stop_nonneg dep la c) i
    refine ⟨(chooseLevelsHyst_bounds cfg tp edges tgt win prev hk.maxLat_pos.le
      c.sync.coe_nonneg i).1, ?_⟩
    exact (command_le_max cfg tp edges tgt win prev hk.maxLat_pos (drain_nonneg dep la c hk)
      i (hb.trans (commandLimit_valid dep la c hk).2) (ih.1 i).1).trans (max_le hb (ih.1 i).2)
  have hnext : SplitInvariant tp x := by
    intro hp i j
    exact command_pair_split cfg tp edges tgt win prev hk.maxLat_pos (drain_nonneg dep la c hk)
      c.sync.coe_nonneg hp (fun r => (ih.1 r).1) i j
      (proposal_split cfg tp edges tgt win hk.maxLat_pos ht c.latency.coe_nonneg
        c.tracking.coe_nonneg (miss_nonneg dep la c) c.sync.coe_nonneg i j) (hprev hp i j)
  refine ⟨⟨hx, fun i j => ?_⟩, hnext⟩
  have hfull : |x i - x j| / 2 ≤ U / 2 :=
    div_le_div_of_nonneg_right (abs_sub_le_iff.mpr
      ⟨(sub_le_self _ (hx j).1).trans (hx i).2, (sub_le_self _ (hx i).1).trans (hx j).2⟩)
        (by norm_num)
  have hold := ih.2 i j
  rw [command_eq] at hold ⊢
  by_cases hg : ((R-1 : ℕ) : ℝ) * gridTimingPrice tp < (tp).weights.sync
  · rw [ite_eq_left hg] at hold ⊢
    have ho : assocGet prev i 0 = assocGet prev j 0 := by
      apply sub_eq_zero.mp
      exact abs_nonpos_iff.mp (by linarith only [hold])
    have he := proposal_agrees cfg tp edges tgt win hk.maxLat_pos ht c.latency.coe_nonneg
      c.tracking.coe_nonneg (miss_nonneg dep la c) hg i j
    rw [command_pair_eq cfg tp edges tgt win prev i j he ho, sub_self, abs_zero, zero_div]
  rw [ite_eq_right hg] at hold ⊢
  refine refine_radius hold (fun hp =>
    (hnext hp i j).distance (split_nonneg R tp) (hx i).1 (hx j).1) ?_
  intro hcap
  rw [cap_eq] at hcap ⊢
  by_cases hs : 0 < (tp).weights.sync
  · rw [ite_eq_left hs] at hcap ⊢
    refine le_min hfull ?_
    have hr := raw_distance dep la c hk edges tgt win prev (fun k => (ih.1 k).1) ht hs i j
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)] at hr ⊢
    refine (chooseLevelsHyst_pair_le cfg tp edges tgt win prev i j).trans (max_le hr ?_)
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp (le_min_iff.mp hcap).2
  rw [ite_eq_right hs]
  exact hfull

include hk in
private theorem sender_coordinated (n : ℕ) :
    Coordinated U D (levelListFn kn.maxLat (stAt n).levels) := by
  have hs (m : ℕ) : Coordinated U D (fun i => assocGet (stAt m).levels i 0) ∧
      SplitInvariant tp (fun i => assocGet (stAt m).levels i 0) := by
    induction m with
    | zero =>
      have hz : stAt 0 = AlgState.init kn.latGrid := by
        simp [senderAt, tightHostStateAt, CodedSolution.states, CodedState.start, State.start,
          runTightHost]; rfl
      rw [hz]
      refine ⟨⟨fun _ => ⟨le_rfl, (commandLimit_valid dep la c hk).1⟩, fun i j => ?_⟩,
        fun _ _ _ => Or.inl rfl⟩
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
    exact (congrArg (max 0) (min_eq_left (((hs n).1.1 i).2.trans
      (commandLimit_valid dep la c hk).2))).trans (max_eq_right ((hs n).1.1 i).1)
  rw [he]
  exact (hs n).1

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

include hk in
/-- Zero command spread at every source frame assigned an epoch.
Receivers can still play at different physical times due to local
clock estimation, device readings and the playout guard. -/
theorem canonical_levels_agree {n : ℕ} {e : TightEpoch R}
    (he : canonicalEpochAt dep la c kn (W) la n = some e)
    (hs : ((R-1 : ℕ) : ℝ) * gridTimingPrice tp < (c.sync : ℝ)) (i j : Fin R) :
    e.lv i = e.lv j := by
  obtain ⟨a, ha⟩ := (canonical_levels_le dep la c hk p (Fin.pos i) he).2
  have hz : D = 0 := by
    rw [command_eq]
    exact ite_eq_left (show ((R-1 : ℕ) : ℝ) * gridTimingPrice tp < (tp).weights.sync from hs)
  rw [hz] at ha
  have eq (r) : e.lv r = a := sub_eq_zero.mp (abs_nonpos_iff.mp (ha r))
  exact (eq i).trans (eq j).symm

end Unisono.Solutions.Tight.Bellman
