/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Objectives
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Buffer levels of all speakers on a grid, chosen together

Each speaker `r` of `R` plays at a buffer level `L r`: its latency, in
seconds. For weights `c`, a target latency `L_tgt` and, for each speaker, a
cost `D r` of playing at a level (the price of the samples it misses there,
which can only fall as the level rises), the levels are charged

    coupledObj = c.sync · varFin L + (1/R) Σ_r (levelPenalty c L_tgt (L r) + D r (L r)),

where `varFin L` is the variance of the levels, the synchronization cost of
`Spec.World.syncCost` when every speaker plays the frame (`varFin_eq_pairs`),
and `levelPenalty` charges latency and the squared distance from the target
as `Spec.World.latencyCost` and `Spec.World.trackingCost` do.

The variance couples the speakers. It is the least mean squared distance of
the levels from one centre `μ` (`varFin_eq_min_mean`), so for a fixed centre
the problem falls apart into one problem per speaker. The search
`coupledGridIdx` tries every centre of a grid `G` of `K + 1` levels and, for
each, the best grid level of every speaker: `O(R K²)` evaluations of costs,
in place of the `(K + 1)^R` assignments of levels.

* `coupledIdx_le`: the search finds the exact least value of the problem with
  the centre on the grid.
* `coupledObj_coupledGridOpt_le`: against EVERY choice of levels in the range
  of the grid, the levels found cost at most `gridDiscErr` more, for any
  monotone grid whose steps are at most `Δ`, with no assumption on `D r` but
  that it does not rise with the level. With `top` the highest grid level,
  `gridDiscErr` is
  `c.latency Δ + 2 c.tracking max (top - L_tgt) 0 Δ + c.sync Δ² / 2`.
* `coupledGridOpt_const_of_sync_large`: the levels found lie within
  `2 R κ / c.sync` of each other, where `κ = levelSlopeBound` bounds the
  slope of the level cost on the grid; a large weight on synchronization
  brings the speakers together.

The search is written once over any linear order (`coupledIdx`), so it runs
on rationals (`coupledGridIdxRat`); `coupledGridIdx_eq_rat` shows that the
run on rationals returns the levels of the search over the reals.

A speaker's delays over a sliding window of `N` observations are kept as
`K + 1` counts, one per grid point (`HistDelayCurve`), updated in `O(K)` per
observation (`HistDelayCurve.ofWindow_slide`). The fraction of the window
above each grid point does not rise along the grid
(`histTailCurve_antitone`), lies in `[0, 1]`, and is within `t` of the mean
tail probability at every grid point at once except with probability
`2 (K + 1) B exp (-2 n t²)`, when the window splits into `B` classes of at
least `n` mutually independent observations
(`histTailCurve_concentration`): one class for independent delays
(`histTailCurve_concentration_indep`), the residue classes modulo `m + 1`
when the delays of each residue class are independent
(`histTailCurve_concentration_residue`).

What this file does not show: the results are about the choice of levels
against `coupledObj` and about the counts of a window; they are not bounds on
`Solution.cost` in a named model of the specification. `D r` is supplied;
which cost of missed samples it stands for is for the caller to state.
-/

/-! ## The computable search -/

@[expose] public section

namespace Unisono.Solutions.Optimal.V2

section Search

variable {α : Type*} [LinearOrder α]

/-- One step of the search for a least value of `f`: keep the index `b` found
so far, unless `f j` is strictly smaller. -/
def minStep {ι : Type*} (f : ι → α) (b j : ι) : ι := if f j < f b then j else b

/-- The first index of `Fin (n + 1)` at which `f` is least, found by one pass
over the indices in increasing order. -/
def argminFin {n : ℕ} (f : Fin (n + 1) → α) : Fin (n + 1) :=
  (List.finRange (n + 1)).foldl (minStep f) 0

/-- A pass of `minStep` over a list ends at an index whose value is at most
the starting one and at most the value at every index of the list. -/
theorem foldl_minStep_le {ι : Type*} (f : ι → α) (l : List ι) (b : ι) :
    f (l.foldl (minStep f) b) ≤ f b ∧ ∀ j ∈ l, f (l.foldl (minStep f) b) ≤ f j := by
  induction l generalizing b with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := ih (minStep f b a)
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    by_cases h : f a < f b
    · have hs : minStep f b a = a := by simp [minStep, h]
      rw [hs] at h1 h2 ⊢
      exact ⟨h1.trans h.le, h1, h2⟩
    · have hs : minStep f b a = b := by simp [minStep, h]
      rw [hs] at h1 h2 ⊢
      exact ⟨h1, h1.trans (not_lt.mp h), h2⟩

/-- `argminFin f` is an index at which `f` is least. -/
theorem argminFin_le {n : ℕ} (f : Fin (n + 1) → α) (j : Fin (n + 1)) :
    f (argminFin f) ≤ f j :=
  (foldl_minStep_le f _ 0).2 j (List.mem_finRange j)

/-- The search depends only on the order of the values: composing with a
strictly increasing map leaves the index found unchanged. -/
theorem argminFin_comp {β : Type*} [LinearOrder β] {n : ℕ} (φ : α → β) (hφ : StrictMono φ)
    (f : Fin (n + 1) → α) : argminFin (fun j => φ (f j)) = argminFin f := by
  unfold argminFin
  congr 1
  funext b j
  simp only [minStep, hφ.lt_iff_lt]

variable [AddCommMonoid α]

/-- For the centre with index `m`, the index of the best level of speaker
`r`: the first grid index at which its cost `cost r m` is least. -/
def bestLevelIdx {R K : ℕ} (cost : Fin R → Fin (K + 1) → Fin (K + 1) → α) (m : Fin (K + 1))
    (r : Fin R) : Fin (K + 1) :=
  argminFin (cost r m)

/-- The cost of all speakers for the centre with index `m`, each at its best
level for that centre. -/
def centreCost {R K : ℕ} (cost : Fin R → Fin (K + 1) → Fin (K + 1) → α) (m : Fin (K + 1)) :
    α :=
  ∑ r, cost r m (bestLevelIdx cost m r)

/-- The index of the centre of least cost. -/
def bestCentreIdx {R K : ℕ} (cost : Fin R → Fin (K + 1) → Fin (K + 1) → α) : Fin (K + 1) :=
  argminFin (centreCost cost)

/-- **The coupled search.** The grid index of the level of every speaker: the
best level of each speaker for the centre of least cost. It evaluates
`cost` `O(R (K + 1)²)` times. -/
def coupledIdx {R K : ℕ} (cost : Fin R → Fin (K + 1) → Fin (K + 1) → α) : Fin R → Fin (K + 1) :=
  bestLevelIdx cost (bestCentreIdx cost)

/-- **The search is exact.** No centre `m` and no assignment `j` of levels
costs less than the centre and levels found. -/
theorem coupledIdx_le [AddLeftMono α] {R K : ℕ} (cost : Fin R → Fin (K + 1) → Fin (K + 1) → α)
    (m : Fin (K + 1)) (j : Fin R → Fin (K + 1)) :
    ∑ r, cost r (bestCentreIdx cost) (coupledIdx cost r) ≤ ∑ r, cost r m (j r) :=
  calc ∑ r, cost r (bestCentreIdx cost) (coupledIdx cost r)
      = centreCost cost (bestCentreIdx cost) := rfl
    _ ≤ centreCost cost m := argminFin_le _ m
    _ ≤ ∑ r, cost r m (j r) := Finset.sum_le_sum fun r _ => argminFin_le _ (j r)

/-- The search returns the same levels for costs carried over by a strictly
increasing additive map, such as the inclusion of the rationals in the
reals. -/
theorem coupledIdx_map {β : Type*} [LinearOrder β] [AddCommMonoid β] (φ : α →+ β)
    (hφ : StrictMono φ) {R K : ℕ} (cost : Fin R → Fin (K + 1) → Fin (K + 1) → α) :
    coupledIdx (fun r m j => φ (cost r m j)) = coupledIdx cost := by
  have hbest : ∀ m r, bestLevelIdx (fun r m j => φ (cost r m j)) m r = bestLevelIdx cost m r :=
    fun m r => argminFin_comp φ hφ (cost r m)
  have hcentre : ∀ m, centreCost (fun r m j => φ (cost r m j)) m = φ (centreCost cost m) := by
    intro m
    simp only [centreCost, hbest, map_sum]
  have hc : bestCentreIdx (fun r m j => φ (cost r m j)) = bestCentreIdx cost := by
    unfold bestCentreIdx
    rw [show centreCost (fun r m j => φ (cost r m j)) = fun m => φ (centreCost cost m) from
      funext hcentre]
    exact argminFin_comp φ hφ _
  unfold coupledIdx
  rw [hc]
  funext r
  exact hbest _ r

end Search

/-! ### The search on rationals -/

/-- The cost table of the search with every number rational: the weights of
synchronization, latency and tracking, the target latency, the grid, and the
cost `Dtab r j` of speaker `r` at grid level `j`. -/
def gridCostRat {R K : ℕ} (wSync wLat wTrack L_tgt : ℚ) (G : Fin (K + 1) → ℚ)
    (Dtab : Fin R → Fin (K + 1) → ℚ) (r : Fin R) (m j : Fin (K + 1)) : ℚ :=
  wSync * (G j - G m) ^ 2 + (wLat * G j + wTrack * (G j - L_tgt) ^ 2) + Dtab r j

/-- The coupled search on rationals. -/
def coupledGridIdxRat {R K : ℕ} (wSync wLat wTrack L_tgt : ℚ) (G : Fin (K + 1) → ℚ)
    (Dtab : Fin R → Fin (K + 1) → ℚ) : Fin R → Fin (K + 1) :=
  coupledIdx (gridCostRat wSync wLat wTrack L_tgt G Dtab)

/- Three speakers on the grid `0, 1, …, 4`; the second misses samples below
level 2. With a large weight on synchronization all three take level 2;
with a small one the other two stay at level 0. The kernel evaluates the
search. -/
example : coupledGridIdxRat (R := 3) (K := 4) 10 1 0 0 ![0, 1, 2, 3, 4]
    ![![0, 0, 0, 0, 0], ![9, 9, 0, 0, 0], ![0, 0, 0, 0, 0]] = ![2, 2, 2] := by
  decide +kernel

example : coupledGridIdxRat (R := 3) (K := 4) (1 / 100) 1 0 0 ![0, 1, 2, 3, 4]
    ![![0, 0, 0, 0, 0], ![9, 9, 0, 0, 0], ![0, 0, 0, 0, 0]] = ![0, 2, 0] := by
  decide +kernel

/-! ### Delays over a sliding window, as counts on the grid -/

section Histogram

variable {α : Type*} [LinearOrder α]

/-- The number of observations of the window `obs` that lie above grid point
`j`. -/
def tailCount {K N : ℕ} (G : Fin (K + 1) → α) (obs : Fin N → α) (j : Fin (K + 1)) : ℕ :=
  ∑ i, if G j < obs i then 1 else 0

/-- A speaker's delays over a window of observations, kept as one count per
grid point: `counts j` of the `window` observations lie above grid point `j`.
It holds `K + 2` natural numbers, however long the window is. -/
structure HistDelayCurve (K : ℕ) where
  /-- The number of observations in the window. -/
  window : ℕ
  /-- For each grid point, how many observations of the window lie above
  it. -/
  counts : Fin (K + 1) → ℕ

/-- The counts of the window `obs` on the grid `G`. -/
def HistDelayCurve.ofWindow {K N : ℕ} (G : Fin (K + 1) → α) (obs : Fin N → α) :
    HistDelayCurve K :=
  ⟨N, tailCount G obs⟩

/-- The counts after the window slides by one observation: `old` leaves it
and `new` enters it. It takes `O(K)` comparisons. -/
def HistDelayCurve.slide {K : ℕ} (G : Fin (K + 1) → α) (h : HistDelayCurve K) (old new : α) :
    HistDelayCurve K :=
  ⟨h.window, fun j => h.counts j - (if G j < old then 1 else 0) + (if G j < new then 1 else 0)⟩

/-- Sliding the counts gives the counts of the slid window, which drops the
oldest observation `obs 0` and appends `new`. -/
theorem HistDelayCurve.ofWindow_slide {K n : ℕ} (G : Fin (K + 1) → α) (obs : Fin (n + 1) → α)
    (new : α) :
    HistDelayCurve.ofWindow G (Fin.snoc (Fin.tail obs) new : Fin (n + 1) → α)
      = (HistDelayCurve.ofWindow G obs).slide G (obs 0) new := by
  simp only [HistDelayCurve.ofWindow, HistDelayCurve.slide, HistDelayCurve.mk.injEq, true_and]
  funext j
  simp only [tailCount]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (f := fun i => if G j < obs i then 1 else 0)]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.tail]
  omega

/-- At most the whole window lies above a grid point. -/
theorem tailCount_le {K N : ℕ} (G : Fin (K + 1) → α) (obs : Fin N → α) (j : Fin (K + 1)) :
    tailCount G obs j ≤ N := by
  calc tailCount G obs j ≤ ∑ _i : Fin N, 1 :=
        Finset.sum_le_sum fun i _ => by split_ifs <;> simp
    _ = N := by simp

/-- On a monotone grid, the counts do not rise along the grid. -/
theorem tailCount_antitone {K N : ℕ} {G : Fin (K + 1) → α} (hG : Monotone G)
    (obs : Fin N → α) : Antitone (tailCount G obs) := by
  intro j j' hjj'
  refine Finset.sum_le_sum fun i _ => ?_
  have := hG hjj'
  split_ifs with h1 h2 <;> first | omega | exact absurd (lt_of_le_of_lt this h1) h2

/-- The number of grid points at or below `x`. -/
def countAtOrBelow {K : ℕ} (G : Fin (K + 1) → α) (x : α) : ℕ :=
  ∑ j, if G j ≤ x then 1 else 0

/-- At most all `K + 1` grid points lie at or below a level. -/
theorem countAtOrBelow_le {K : ℕ} (G : Fin (K + 1) → α) (x : α) :
    countAtOrBelow G x ≤ K + 1 := by
  calc countAtOrBelow G x ≤ ∑ _j : Fin (K + 1), 1 :=
        Finset.sum_le_sum fun j _ => by split_ifs <;> simp
    _ = K + 1 := by simp

/-- The index `countAtOrBelow G x - 1`, the first index when no grid point is
at or below `x`. On a monotone grid the grid points at or below `x` are the
first `countAtOrBelow G x`, and this is the index of the highest of them. -/
def roundDownIdx {K : ℕ} (G : Fin (K + 1) → α) (x : α) : Fin (K + 1) :=
  ⟨countAtOrBelow G x - 1, by have := countAtOrBelow_le G x; omega⟩

/-- The index of the grid point at or below a level does not fall as the
level rises. -/
theorem roundDownIdx_mono {K : ℕ} (G : Fin (K + 1) → α) : Monotone (roundDownIdx G) := by
  intro x y hxy
  have h : countAtOrBelow G x ≤ countAtOrBelow G y :=
    Finset.sum_le_sum fun j _ => by
      split_ifs with h1 h2 <;> first | omega | exact absurd (h1.trans hxy) h2
  change countAtOrBelow G x - 1 ≤ countAtOrBelow G y - 1
  omega

/-- The fraction of the window that lies above grid point `j`. -/
def histTailCurve {β : Type*} [DivisionRing β] {K : ℕ} (h : HistDelayCurve K)
    (j : Fin (K + 1)) : β :=
  (h.counts j : β) / h.window

/-- The fraction of the window above the grid point of index
`roundDownIdx G x`: `histTailCurve` extended from the grid to every level `x`
as a step function, which does not rise with the level
(`tailAt_antitone`). -/
def HistDelayCurve.tailAt {β : Type*} [DivisionRing β] {K : ℕ} (G : Fin (K + 1) → α)
    (h : HistDelayCurve K) (x : α) : β :=
  histTailCurve h (roundDownIdx G x)

variable {β : Type*} [Field β] [LinearOrder β] [IsStrictOrderedRing β]

/-- The fraction of the window above a grid point is not negative. -/
theorem histTailCurve_nonneg {K : ℕ} (h : HistDelayCurve K) (j : Fin (K + 1)) :
    (0 : β) ≤ histTailCurve h j := by
  unfold histTailCurve
  positivity

/-- **The fraction above a grid point is at most one.** -/
theorem histTailCurve_le_one {K N : ℕ} (G : Fin (K + 1) → α) (obs : Fin N → α)
    (j : Fin (K + 1)) : histTailCurve (β := β) (HistDelayCurve.ofWindow G obs) j ≤ 1 := by
  unfold histTailCurve HistDelayCurve.ofWindow
  dsimp only
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp
  · rw [div_le_one (by exact_mod_cast hN)]
    exact_mod_cast tailCount_le G obs j

/-- **The fraction above a grid point does not rise along a monotone
grid.** -/
theorem histTailCurve_antitone {K N : ℕ} {G : Fin (K + 1) → α} (hG : Monotone G)
    (obs : Fin N → α) :
    Antitone (histTailCurve (β := β) (HistDelayCurve.ofWindow G obs)) := by
  intro j j' hjj'
  unfold histTailCurve HistDelayCurve.ofWindow
  dsimp only
  exact div_le_div_of_nonneg_right (by exact_mod_cast tailCount_antitone hG obs hjj')
    (Nat.cast_nonneg N)

/-- The fraction of the window above a level does not rise with the level,
so a nonnegative multiple of it is a cost `D r` for the search. -/
theorem tailAt_antitone {K N : ℕ} {G : Fin (K + 1) → α} (hG : Monotone G) (obs : Fin N → α) :
    Antitone ((HistDelayCurve.ofWindow G obs).tailAt (β := β) G) :=
  fun _ _ hxy => histTailCurve_antitone hG obs (roundDownIdx_mono G hxy)

end Histogram

end Unisono.Solutions.Optimal.V2

end

/-! ## The objective over the reals -/

@[expose] public noncomputable section

namespace Unisono.Solutions.Optimal.V2

open Unisono.Spec Finset

/-- The cost of one speaker that plays at the level `L`, its latency in
seconds: the latency weighted by `c.latency` plus the squared distance from
the target latency `L_tgt` weighted by `c.tracking`, which is what
`Spec.World.latencyCost` and `Spec.World.trackingCost` charge a frame that
the speaker plays with latency `L`. Low-latency mode has `c.tracking = 0`,
lip-sync mode `c.latency = 0`; nothing below assumes either. -/
def levelPenalty (c : Weights) (L_tgt L : ℝ) : ℝ :=
  (c.latency : ℝ) * L + (c.tracking : ℝ) * (L - L_tgt) ^ 2

/-- The mean of the levels of the speakers. -/
def meanFin {R : ℕ} (L : Fin R → ℝ) : ℝ := (R : ℝ)⁻¹ * ∑ r, L r

/-- The variance of the levels of the speakers: the mean squared distance of
the levels from their mean. -/
def varFin {R : ℕ} (L : Fin R → ℝ) : ℝ := (R : ℝ)⁻¹ * ∑ r, (L r - meanFin L) ^ 2

/-- The cost of the levels `L` of the `R` speakers, for weights `c`, target
latency `L_tgt` and the cost `D r` of speaker `r` at a level: the
synchronization weight times the variance of the levels, plus the mean over
the speakers of their level costs. -/
def coupledObj (R : ℕ) (c : Weights) (L_tgt : ℝ) (D : Fin R → ℝ → ℝ) (L : Fin R → ℝ) : ℝ :=
  (c.sync : ℝ) * varFin L + (R : ℝ)⁻¹ * ∑ r, (levelPenalty c L_tgt (L r) + D r (L r))

/-- The variance is not negative. -/
theorem varFin_nonneg {R : ℕ} (L : Fin R → ℝ) : 0 ≤ varFin L := by
  unfold varFin
  positivity

/-- The deviations of the levels from their mean add up to zero. -/
theorem sum_sub_meanFin {R : ℕ} (hR : 0 < R) (L : Fin R → ℝ) : ∑ r, (L r - meanFin L) = 0 := by
  have hR' : (R : ℝ) ≠ 0 := by positivity
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, meanFin]
  field_simp
  ring

/-- The mean squared distance of the levels from any centre `μ` is their
variance plus the squared distance of `μ` from their mean. -/
theorem meanSq_eq_varFin_add {R : ℕ} (hR : 0 < R) (L : Fin R → ℝ) (μ : ℝ) :
    (R : ℝ)⁻¹ * ∑ r, (L r - μ) ^ 2 = varFin L + (meanFin L - μ) ^ 2 := by
  have hR' : (R : ℝ) ≠ 0 := by positivity
  have h0 := sum_sub_meanFin hR L
  have hsplit : ∀ r, (L r - μ) ^ 2 = (L r - meanFin L) ^ 2
      + 2 * (meanFin L - μ) * (L r - meanFin L) + (meanFin L - μ) ^ 2 := fun r => by ring
  simp only [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, h0, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, varFin]
  field_simp
  ring

/-- The variance is at most the mean squared distance from any centre. -/
theorem varFin_le_meanSq {R : ℕ} (L : Fin R → ℝ) (μ : ℝ) :
    varFin L ≤ (R : ℝ)⁻¹ * ∑ r, (L r - μ) ^ 2 := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [varFin]
  rw [meanSq_eq_varFin_add hR]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- **The variance decouples through one centre.** For `R > 0` speakers the
variance is the mean squared distance from the mean, at most the mean
squared distance from any centre `μ`, and exactly that less
`(meanFin L - μ)²`. So minimising `c.sync · varFin L + …` over the levels is
minimising `c.sync · (1/R) Σ_r (L r - μ)² + …` over the levels and `μ`
together, and for a fixed `μ` that is one problem per speaker. -/
theorem varFin_eq_min_mean {R : ℕ} (hR : 0 < R) (L : Fin R → ℝ) :
    varFin L = (R : ℝ)⁻¹ * ∑ r, (L r - meanFin L) ^ 2 ∧
      (∀ μ : ℝ, varFin L ≤ (R : ℝ)⁻¹ * ∑ r, (L r - μ) ^ 2) ∧
      ∀ μ : ℝ, (R : ℝ)⁻¹ * ∑ r, (L r - μ) ^ 2 = varFin L + (meanFin L - μ) ^ 2 :=
  ⟨rfl, varFin_le_meanSq L, meanSq_eq_varFin_add hR L⟩

/-- The variance as a sum over ordered pairs of speakers. -/
theorem varFin_eq_double_sum {R : ℕ} (L : Fin R → ℝ) :
    varFin L = (2 * (R : ℝ) ^ 2)⁻¹ * ∑ r, ∑ r', (L r - L r') ^ 2 := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [varFin]
  have hR' : (R : ℝ) ≠ 0 := by positivity
  have hd : ∑ r, ∑ r', (L r - L r') ^ 2 = 2 * R * ∑ r, L r ^ 2 - 2 * (∑ r, L r) ^ 2 := by
    have h : ∀ r r', (L r - L r') ^ 2 = L r ^ 2 + L r' ^ 2 - 2 * L r * L r' :=
      fun r r' => by ring
    simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hm : ∑ r, L r = R * meanFin L := by
    unfold meanFin
    field_simp
  have hv : ∑ r, (L r - meanFin L) ^ 2 = ∑ r, L r ^ 2 - (∑ r, L r) ^ 2 / R := by
    have h : ∀ r, (L r - meanFin L) ^ 2 = L r ^ 2 + meanFin L ^ 2 - 2 * meanFin L * L r :=
      fun r => by ring
    rw [Finset.sum_congr rfl fun r _ => h r, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hm]
    field_simp
    ring
  rw [varFin, hv, hd]
  field_simp

/-- **The variance is the synchronization cost of the specification.** It is
the sum of the squared differences over the pairs of speakers, divided by
the square of the number of speakers: `Spec.World.syncCost` of a frame that
every speaker plays, when speaker `r` plays it `L r` after its capture. -/
theorem varFin_eq_pairs {R : ℕ} (L : Fin R → ℝ) :
    varFin L = ((R : ℝ) ^ 2)⁻¹ *
      ∑ p ∈ Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2), (L p.1 - L p.2) ^ 2 := by
  set g : Fin R × Fin R → ℝ := fun p => (L p.1 - L p.2) ^ 2 with hg
  have hpt : ∀ p : Fin R × Fin R,
      g p = (if p.1 < p.2 then g p else 0) + (if p.2 < p.1 then g p else 0) := by
    intro p
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · simp [h, not_lt.mpr h.le]
    · simp [hg, h]
    · simp [h, not_lt.mpr h.le]
  have hswap : ∑ p : Fin R × Fin R, (if p.2 < p.1 then g p else 0)
      = ∑ p : Fin R × Fin R, (if p.1 < p.2 then g p else 0) := by
    refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun p => ?_
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, hg]
    split_ifs <;> ring
  have htwo : ∑ r, ∑ r', (L r - L r') ^ 2
      = 2 * ∑ p ∈ Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2), g p := by
    rw [← Fintype.sum_prod_type' (fun r r' => (L r - L r') ^ 2)]
    change ∑ p : Fin R × Fin R, g p = _
    rw [Fintype.sum_congr _ _ hpt, Finset.sum_add_distrib, hswap, Finset.sum_filter]
    ring
  rw [varFin_eq_double_sum, htwo]
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp
  have hR' : (R : ℝ) ≠ 0 := by positivity
  field_simp

/-- A map that does not stretch distances does not raise the variance. -/
theorem varFin_comp_le {R : ℕ} (L : Fin R → ℝ) (f : ℝ → ℝ)
    (hf : ∀ a b, |f a - f b| ≤ |a - b|) : varFin (fun r => f (L r)) ≤ varFin L := by
  rw [varFin_eq_double_sum, varFin_eq_double_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun r' _ => ?_)
    (by positivity)
  rw [← sq_abs (f (L r) - f (L r')), ← sq_abs (L r - L r')]
  exact pow_le_pow_left₀ (abs_nonneg _) (hf _ _) 2

/-- The mean of levels within an interval lies in it. -/
theorem meanFin_mem_Icc {R : ℕ} (hR : 0 < R) {L : Fin R → ℝ} {a b : ℝ}
    (h : ∀ r, a ≤ L r ∧ L r ≤ b) : a ≤ meanFin L ∧ meanFin L ≤ b := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hlo : (R : ℝ) * a ≤ ∑ r, L r := by
    have := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => (h r).1
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using this
  have hhi : ∑ r, L r ≤ (R : ℝ) * b := by
    have := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => (h r).2
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using this
  unfold meanFin
  constructor
  · rw [le_inv_mul_iff₀ hR']
    exact hlo
  · rw [inv_mul_le_iff₀ hR']
    exact hhi

/-! ## The search over the reals -/

/-- The cost of speaker `r` at grid level `j` when the centre is grid level
`m`: its synchronization cost about the centre, its level cost, and `D r`. -/
def gridCost {R K : ℕ} (c : Weights) (L_tgt : ℝ) (G : Fin (K + 1) → ℝ) (D : Fin R → ℝ → ℝ)
    (r : Fin R) (m j : Fin (K + 1)) : ℝ :=
  (c.sync : ℝ) * (G j - G m) ^ 2 + levelPenalty c L_tgt (G j) + D r (G j)

/-- The grid indices of the levels that the coupled search chooses. -/
def coupledGridIdx {R K : ℕ} (c : Weights) (L_tgt : ℝ) (G : Fin (K + 1) → ℝ)
    (D : Fin R → ℝ → ℝ) : Fin R → Fin (K + 1) :=
  coupledIdx (gridCost c L_tgt G D)

/-- **The levels that the coupled search chooses**, one grid level per
speaker. -/
def coupledGridOpt {R K : ℕ} (c : Weights) (L_tgt : ℝ) (G : Fin (K + 1) → ℝ)
    (D : Fin R → ℝ → ℝ) : Fin R → ℝ :=
  fun r => G (coupledGridIdx c L_tgt G D r)

/-- What restricting the levels to a grid with steps of at most `Δ` and top
level `top` can cost: `c.latency Δ` for levels raised by up to `Δ`;
`2 c.tracking max (top - L_tgt) 0 Δ` for the squared distance from the
target, which such a rise below `top` increases by at most
`2 max (top - L_tgt) 0 Δ`; and `c.sync Δ² / 2` for putting the levels and
their centre on the grid. -/
def gridDiscErr (c : Weights) (L_tgt top Δ : ℝ) : ℝ :=
  (c.latency : ℝ) * Δ + 2 * (c.tracking : ℝ) * max (top - L_tgt) 0 * Δ
    + (c.sync : ℝ) * Δ ^ 2 / 2

/-- An upper bound on the slope of `levelPenalty` at levels up to `top`:
raising a level below `top` by one unit raises its level cost by at most
this (`levelPenalty_le_add`). -/
def levelSlopeBound (c : Weights) (L_tgt top : ℝ) : ℝ :=
  (c.latency : ℝ) + 2 * (c.tracking : ℝ) * max (top - L_tgt) 0

/-- The cost of the grid is not negative. -/
theorem gridDiscErr_nonneg (c : Weights) (L_tgt top : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    0 ≤ gridDiscErr c L_tgt top Δ := by
  have := le_max_right (top - L_tgt) 0
  unfold gridDiscErr
  positivity

/-- The bound on the slope of the level cost is not negative. -/
theorem levelSlopeBound_nonneg (c : Weights) (L_tgt top : ℝ) : 0 ≤ levelSlopeBound c L_tgt top := by
  have := le_max_right (top - L_tgt) 0
  unfold levelSlopeBound
  positivity

/-- Raising a level `y` to `ℓ ≤ top` raises its level cost by at most
`levelSlopeBound` times the rise. -/
theorem levelPenalty_le_add (c : Weights) (L_tgt : ℝ) {y ℓ top : ℝ} (hyℓ : y ≤ ℓ)
    (hℓ : ℓ ≤ top) :
    levelPenalty c L_tgt ℓ ≤ levelPenalty c L_tgt y + levelSlopeBound c L_tgt top * (ℓ - y) := by
  have hτ : (0 : ℝ) ≤ c.tracking := c.tracking.2
  have hM : top - L_tgt ≤ max (top - L_tgt) 0 := le_max_left _ _
  have h1 : 0 ≤ ℓ - y := by linarith
  have h2 : (ℓ - L_tgt) ^ 2 - (y - L_tgt) ^ 2 ≤ 2 * max (top - L_tgt) 0 * (ℓ - y) := by
    have : (ℓ - L_tgt) ^ 2 - (y - L_tgt) ^ 2 = (ℓ - y) * (ℓ + y - 2 * L_tgt) := by ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left (show ℓ + y - 2 * L_tgt ≤ 2 * max (top - L_tgt) 0 by
      linarith) h1]
  unfold levelPenalty levelSlopeBound
  nlinarith [mul_le_mul_of_nonneg_left h2 hτ]

/-- The levels found cost at most the search's cost for any centre `m` and
any grid levels `j`: the variance is at most the mean squared distance from
the grid centre that the search chose, and the search is exact. -/
theorem coupledObj_coupledGridOpt_le_centre {R K : ℕ} (c : Weights) (L_tgt : ℝ)
    (G : Fin (K + 1) → ℝ) (D : Fin R → ℝ → ℝ) (m : Fin (K + 1)) (j : Fin R → Fin (K + 1)) :
    coupledObj R c L_tgt D (coupledGridOpt c L_tgt G D)
      ≤ (R : ℝ)⁻¹ * ∑ r, gridCost c L_tgt G D r m (j r) := by
  have hR : (0 : ℝ) ≤ (R : ℝ)⁻¹ := by positivity
  have hσ : (0 : ℝ) ≤ c.sync := c.sync.2
  have h1 := varFin_le_meanSq (coupledGridOpt c L_tgt G D)
    (G (bestCentreIdx (gridCost c L_tgt G D)))
  have h2 := coupledIdx_le (gridCost c L_tgt G D) m j
  calc coupledObj R c L_tgt D (coupledGridOpt c L_tgt G D)
      ≤ (c.sync : ℝ) * ((R : ℝ)⁻¹ * ∑ r, (coupledGridOpt c L_tgt G D r
          - G (bestCentreIdx (gridCost c L_tgt G D))) ^ 2)
        + (R : ℝ)⁻¹ * ∑ r, (levelPenalty c L_tgt (coupledGridOpt c L_tgt G D r)
          + D r (coupledGridOpt c L_tgt G D r)) := by
        unfold coupledObj
        gcongr
    _ = (R : ℝ)⁻¹ * ∑ r, gridCost c L_tgt G D r (bestCentreIdx (gridCost c L_tgt G D))
          (coupledIdx (gridCost c L_tgt G D) r) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [gridCost, coupledGridOpt, coupledGridIdx]
        ring
    _ ≤ (R : ℝ)⁻¹ * ∑ r, gridCost c L_tgt G D r m (j r) := mul_le_mul_of_nonneg_left h2 hR

/-- On a monotone grid whose steps are at most `Δ`, every level `y` in its
range lies between two grid points at most `Δ` apart. -/
theorem exists_bracket {K : ℕ} {G : Fin (K + 1) → ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hstep : ∀ i : Fin K, G i.succ - G i.castSucc ≤ Δ) {y : ℝ} (hy0 : G 0 ≤ y)
    (hy1 : y ≤ G (Fin.last K)) :
    ∃ a b : Fin (K + 1), G a ≤ y ∧ y ≤ G b ∧ G b - G a ≤ Δ := by
  classical
  set S := Finset.univ.filter (fun j : Fin (K + 1) => G j ≤ y) with hS
  have h0 : (0 : Fin (K + 1)) ∈ S := by simp [hS, hy0]
  set a := S.max' ⟨0, h0⟩ with ha
  have haS : a ∈ S := Finset.max'_mem _ _
  have hay : G a ≤ y := (Finset.mem_filter.mp haS).2
  by_cases hlt : a.val < K
  · refine ⟨a, ⟨a.val + 1, by omega⟩, hay, ?_, ?_⟩
    · by_contra hcon
      have hmem : (⟨a.val + 1, by omega⟩ : Fin (K + 1)) ∈ S := by
        simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (not_le.mp hcon).le
      have hle := Finset.le_max' S _ hmem
      rw [← ha, Fin.le_iff_val_le_val] at hle
      simp at hle
    · have h1 : (⟨a.val, hlt⟩ : Fin K).castSucc = a := Fin.ext rfl
      have h2 : (⟨a.val, hlt⟩ : Fin K).succ = ⟨a.val + 1, by omega⟩ := Fin.ext rfl
      have := hstep ⟨a.val, hlt⟩
      rw [h1, h2] at this
      exact this
  · have hlast : a = Fin.last K := by
      ext
      simp only [Fin.val_last]
      omega
    refine ⟨a, a, hay, ?_, by simp [hΔ]⟩
    rw [hlast]
    exact hy1

/-- Every level in the range of the grid is within `Δ / 2` of a grid
point. -/
theorem exists_near {K : ℕ} {G : Fin (K + 1) → ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hstep : ∀ i : Fin K, G i.succ - G i.castSucc ≤ Δ) {y : ℝ} (hy0 : G 0 ≤ y)
    (hy1 : y ≤ G (Fin.last K)) : ∃ i : Fin (K + 1), (y - G i) ^ 2 ≤ Δ ^ 2 / 4 := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_bracket hΔ hstep hy0 hy1
  by_cases h : y - G a ≤ Δ / 2
  · exact ⟨a, by nlinarith⟩
  · exact ⟨b, by nlinarith⟩

/-- Of two points `p ≤ m ≤ q`, a quadratic with curvature `A ≥ 0` is at one
of them at most its value at `m` plus `A (q - p)² / 4`. -/
theorem quad_two_point {A B C p q m : ℝ} (hA : 0 ≤ A) (hpm : p ≤ m) (hmq : m ≤ q) :
    min (A * p ^ 2 + B * p + C) (A * q ^ 2 + B * q + C)
      ≤ A * m ^ 2 + B * m + C + A * (q - p) ^ 2 / 4 := by
  set Q : ℝ → ℝ := fun y => A * y ^ 2 + B * y + C with hQ
  change min (Q p) (Q q) ≤ Q m + A * (q - p) ^ 2 / 4
  have hamgm : (m - p) * (q - m) ≤ (q - p) ^ 2 / 4 := by nlinarith [sq_nonneg (m - p - (q - m))]
  have hgap : A * ((m - p) * (q - m)) ≤ A * ((q - p) ^ 2 / 4) :=
    mul_le_mul_of_nonneg_left hamgm hA
  rcases eq_or_lt_of_le (hpm.trans hmq) with hpq | hpq
  · have hm : m = p := le_antisymm (hpq ▸ hmq) hpm
    subst hm
    have : q = m := hpq.symm
    subst this
    simp
  rcases le_total (Q p) (Q q) with h | h
  · rw [min_eq_left h]
    have key : (q - p) * (Q p - Q m - A * ((m - p) * (q - m))) = (m - p) * (Q p - Q q) := by
      simp only [hQ]
      ring
    have hneg : (q - p) * (Q p - Q m - A * ((m - p) * (q - m))) ≤ 0 := by
      rw [key]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have := nonpos_of_mul_nonpos_right hneg (by linarith : 0 < q - p)
    linarith
  · rw [min_eq_right h]
    have key : (q - p) * (Q q - Q m - A * ((m - p) * (q - m))) = (q - m) * (Q q - Q p) := by
      simp only [hQ]
      ring
    have hneg : (q - p) * (Q q - Q m - A * ((m - p) * (q - m))) ≤ 0 := by
      rw [key]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have := nonpos_of_mul_nonpos_right hneg (by linarith : 0 < q - p)
    linarith

/-- **One speaker on the grid.** For any centre `ctr` and any level `x` in
the range of the grid, some grid level costs at most the synchronization
cost of the level `min (x + Δ) top` about `ctr` plus `c.sync Δ² / 4`, plus
the level cost and `D r` of `x` itself, plus `c.latency Δ` and
`2 c.tracking max (top - L_tgt) 0 Δ`, where `top` is the top grid level.
Only grid levels at or above `x` are used, so `D r` needs only to fall with
the level. -/
theorem exists_grid_level_le {K : ℕ} {G : Fin (K + 1) → ℝ} (hG : Monotone G) {Δ : ℝ}
    (hΔ : 0 ≤ Δ) (hstep : ∀ i : Fin K, G i.succ - G i.castSucc ≤ Δ) (c : Weights) (L_tgt : ℝ)
    {Dr : ℝ → ℝ} (hD : AntitoneOn Dr (Set.Icc (G 0) (G (Fin.last K)))) (ctr : ℝ) {x : ℝ}
    (hx0 : G 0 ≤ x) (hx1 : x ≤ G (Fin.last K)) :
    ∃ j : Fin (K + 1),
      (c.sync : ℝ) * (G j - ctr) ^ 2 + levelPenalty c L_tgt (G j) + Dr (G j)
        ≤ (c.sync : ℝ) * ((min (x + Δ) (G (Fin.last K)) - ctr) ^ 2 + Δ ^ 2 / 4)
          + (levelPenalty c L_tgt x + Dr x)
          + ((c.latency : ℝ) * Δ
            + 2 * (c.tracking : ℝ) * max (G (Fin.last K) - L_tgt) 0 * Δ) := by
  set T := G (Fin.last K) with hT
  have hσ : (0 : ℝ) ≤ c.sync := c.sync.2
  have hlat : (0 : ℝ) ≤ c.latency := c.latency.2
  have hτ : (0 : ℝ) ≤ c.tracking := c.tracking.2
  have hmem : ∀ j, G j ∈ Set.Icc (G 0) T := fun j => ⟨hG (Fin.zero_le _), hG (Fin.le_last _)⟩
  have hxmem : x ∈ Set.Icc (G 0) T := ⟨hx0, hx1⟩
  set M := max (T - L_tgt) 0 with hM
  have hM0 : 0 ≤ M := le_max_right _ _
  have hMT : T - L_tgt ≤ M := le_max_left _ _
  rcases le_or_gt T (x + Δ) with htop | hlow
  · -- the top grid point, at most `Δ` above `x`
    refine ⟨Fin.last K, ?_⟩
    rw [min_eq_right htop]
    have hDle : Dr T ≤ Dr x := hD hxmem (hmem _) hx1
    have hpen := levelPenalty_le_add c L_tgt hx1 (le_refl T)
    have hlin : levelSlopeBound c L_tgt T * (T - x)
        ≤ (c.latency : ℝ) * Δ + 2 * (c.tracking : ℝ) * M * Δ := by
      have h1 : T - x ≤ Δ := by linarith
      have h2 : 0 ≤ levelSlopeBound c L_tgt T := levelSlopeBound_nonneg c L_tgt T
      calc levelSlopeBound c L_tgt T * (T - x) ≤ levelSlopeBound c L_tgt T * Δ :=
            mul_le_mul_of_nonneg_left h1 h2
        _ = (c.latency : ℝ) * Δ + 2 * (c.tracking : ℝ) * M * Δ := by
            simp only [levelSlopeBound, hM]
            ring
    have hsq : (0 : ℝ) ≤ (c.sync : ℝ) * (Δ ^ 2 / 4) := by positivity
    nlinarith
  · -- the two grid points around `x + Δ`, both at or above `x`
    rw [min_eq_left hlow.le]
    obtain ⟨a, b, ha, hb, hab⟩ :=
      exists_bracket hΔ hstep (show G 0 ≤ x + Δ by linarith) hlow.le
    have hxa : x ≤ G a := by linarith
    have hxb : x ≤ G b := by linarith
    have hDa : Dr (G a) ≤ Dr x := hD hxmem (hmem _) hxa
    have hDb : Dr (G b) ≤ Dr x := hD hxmem (hmem _) hxb
    -- the synchronization and level costs together are one quadratic in the level
    set A := (c.sync : ℝ) + (c.tracking : ℝ) with hA
    set B := (c.latency : ℝ) - 2 * (c.sync : ℝ) * ctr - 2 * (c.tracking : ℝ) * L_tgt with hB
    set C := (c.sync : ℝ) * ctr ^ 2 + (c.tracking : ℝ) * L_tgt ^ 2 with hC
    have hquad : ∀ y, (c.sync : ℝ) * (y - ctr) ^ 2 + levelPenalty c L_tgt y
        = A * y ^ 2 + B * y + C := fun y => by
      simp only [levelPenalty, hA, hB, hC]
      ring
    have hA0 : 0 ≤ A := by positivity
    have h2 := quad_two_point (B := B) (C := C) hA0 ha hb
    have hgap : A * (G b - G a) ^ 2 / 4 ≤ A * Δ ^ 2 / 4 := by
      have : (G b - G a) ^ 2 ≤ Δ ^ 2 := pow_le_pow_left₀ (by linarith) hab 2
      have := mul_le_mul_of_nonneg_left this hA0
      linarith
    -- the level cost of `x + Δ` against that of `x`
    have htrack : (c.tracking : ℝ) * ((x + Δ - L_tgt) ^ 2 + Δ ^ 2 / 4)
        ≤ (c.tracking : ℝ) * (x - L_tgt) ^ 2 + 2 * (c.tracking : ℝ) * M * Δ := by
      have h1 : 2 * Δ * (x - L_tgt) + 5 / 4 * Δ ^ 2 ≤ 2 * M * Δ := by
        have : x - L_tgt ≤ M - Δ := by linarith
        nlinarith [mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ 2 * Δ)]
      have h3 : (x + Δ - L_tgt) ^ 2 + Δ ^ 2 / 4
          = (x - L_tgt) ^ 2 + (2 * Δ * (x - L_tgt) + 5 / 4 * Δ ^ 2) := by ring
      rw [h3]
      nlinarith [mul_le_mul_of_nonneg_left h1 hτ]
    have hm : A * (x + Δ) ^ 2 + B * (x + Δ) + C + A * Δ ^ 2 / 4
        = (c.sync : ℝ) * ((x + Δ - ctr) ^ 2 + Δ ^ 2 / 4) + (c.latency : ℝ) * x
          + (c.latency : ℝ) * Δ + (c.tracking : ℝ) * ((x + Δ - L_tgt) ^ 2 + Δ ^ 2 / 4) := by
      simp only [hA, hB, hC]
      ring
    have hpx : levelPenalty c L_tgt x = (c.latency : ℝ) * x + (c.tracking : ℝ) * (x - L_tgt) ^ 2 :=
      rfl
    rcases le_total (A * G a ^ 2 + B * G a + C) (A * G b ^ 2 + B * G b + C) with h | h
    · refine ⟨a, ?_⟩
      rw [min_eq_left h] at h2
      rw [hquad]
      linarith
    · refine ⟨b, ?_⟩
      rw [min_eq_right h] at h2
      rw [hquad]
      linarith

/-- **The levels found are within `gridDiscErr` of the least value of
`coupledObj`.** On a monotone grid
`G` whose steps are at most `Δ`, with costs `D r` that do not rise with the
level on the range of the grid, the levels that the coupled search chooses
cost at most `gridDiscErr c L_tgt (G last) Δ` more than ANY levels `L` in
that range, for every number of speakers, all weights (low-latency,
lip-sync, or any other) and every target latency.

The proof compares with grid levels at or above `L`, so no continuity of
`D r` is needed: each speaker's level is raised by `Δ` (held at the top of
the grid) and then put on one of the two grid points around it, the one
that costs less; the mean of the two choices, weighted to give the raised
level, costs that level's cost plus `c.sync Δ² / 4` and `c.tracking Δ² / 4`
(`exists_grid_level_le`). Raising every level by the same amount, held at
the top, does not raise their variance (`varFin_comp_le`), and the centre is
put on the grid point nearest to the mean (`exists_near`). -/
theorem coupledObj_coupledGridOpt_le {R K : ℕ} (c : Weights) (L_tgt : ℝ)
    {G : Fin (K + 1) → ℝ} (hG : Monotone G) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hstep : ∀ i : Fin K, G i.succ - G i.castSucc ≤ Δ) {D : Fin R → ℝ → ℝ}
    (hD : ∀ r, AntitoneOn (D r) (Set.Icc (G 0) (G (Fin.last K)))) (L : Fin R → ℝ)
    (hL : ∀ r, G 0 ≤ L r ∧ L r ≤ G (Fin.last K)) :
    coupledObj R c L_tgt D (coupledGridOpt c L_tgt G D)
      ≤ coupledObj R c L_tgt D L + gridDiscErr c L_tgt (G (Fin.last K)) Δ := by
  have herr := gridDiscErr_nonneg c L_tgt (G (Fin.last K)) hΔ
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [coupledObj, varFin, herr]
  have hR' : (R : ℝ) ≠ 0 := by positivity
  set T := G (Fin.last K) with hT
  have hσ : (0 : ℝ) ≤ c.sync := c.sync.2
  have hG0T : G 0 ≤ T := hG (Fin.zero_le _)
  -- every level raised by `Δ` and held at the top of the grid
  set m : Fin R → ℝ := fun r => min (L r + Δ) T with hm
  have hmI : ∀ r, G 0 ≤ m r ∧ m r ≤ T := fun r =>
    ⟨le_min (by linarith [(hL r).1]) hG0T, min_le_right _ _⟩
  obtain ⟨hlo, hhi⟩ := meanFin_mem_Icc hR hmI
  obtain ⟨i, hi⟩ := exists_near hΔ hstep hlo hhi
  choose j hj using fun r =>
    exists_grid_level_le hG hΔ hstep c L_tgt (hD r) (G i) (hL r).1 (hL r).2
  set E1 := (c.latency : ℝ) * Δ + 2 * (c.tracking : ℝ) * max (T - L_tgt) 0 * Δ with hE1
  have h1 := coupledObj_coupledGridOpt_le_centre c L_tgt G D i j
  have h2 : ∑ r, gridCost c L_tgt G D r i (j r)
      ≤ ∑ r, ((c.sync : ℝ) * ((m r - G i) ^ 2 + Δ ^ 2 / 4)
        + (levelPenalty c L_tgt (L r) + D r (L r)) + E1) :=
    Finset.sum_le_sum fun r _ => hj r
  -- the raised levels vary no more than the levels
  have hlip : ∀ a b : ℝ, |min (a + Δ) T - min (b + Δ) T| ≤ |a - b| := fun a b => by
    have := abs_min_sub_min_le_max (a + Δ) T (b + Δ) T
    simpa using this
  have hvar : varFin m ≤ varFin L := varFin_comp_le L (fun y => min (y + Δ) T) hlip
  have h3 : (R : ℝ)⁻¹ * ∑ r, (m r - G i) ^ 2 ≤ varFin L + Δ ^ 2 / 4 := by
    rw [meanSq_eq_varFin_add hR]
    linarith
  have hsum : (R : ℝ)⁻¹ * ∑ r, ((c.sync : ℝ) * ((m r - G i) ^ 2 + Δ ^ 2 / 4)
        + (levelPenalty c L_tgt (L r) + D r (L r)) + E1)
      = (c.sync : ℝ) * ((R : ℝ)⁻¹ * ∑ r, (m r - G i) ^ 2) + (c.sync : ℝ) * (Δ ^ 2 / 4)
        + (R : ℝ)⁻¹ * ∑ r, (levelPenalty c L_tgt (L r) + D r (L r)) + E1 := by
    simp only [Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    field_simp
  have h4 : (c.sync : ℝ) * ((R : ℝ)⁻¹ * ∑ r, (m r - G i) ^ 2)
      ≤ (c.sync : ℝ) * (varFin L + Δ ^ 2 / 4) := mul_le_mul_of_nonneg_left h3 hσ
  have hR0 : (0 : ℝ) ≤ (R : ℝ)⁻¹ := by positivity
  have h5 := mul_le_mul_of_nonneg_left h2 hR0
  unfold coupledObj at h1 ⊢
  unfold gridDiscErr
  have h6 : (c.sync : ℝ) * (varFin L + Δ ^ 2 / 4) + (c.sync : ℝ) * (Δ ^ 2 / 4)
      = (c.sync : ℝ) * varFin L + (c.sync : ℝ) * Δ ^ 2 / 2 := by ring
  linarith

/-- **A large weight on synchronization brings the speakers together.** With
`κ = levelSlopeBound c L_tgt (G last)`, a bound on the slope of the level
cost on the grid, the levels that the coupled search chooses
have variance at most `R (κ / c.sync)²` and lie within `2 R κ / c.sync` of
each other. The bound holds for any grid and needs no bound on its steps:
the search compares with every speaker at the highest level it chose, which
is on the grid and costs no more in `D r`. -/
theorem coupledGridOpt_const_of_sync_large {R K : ℕ} (c : Weights) (L_tgt : ℝ)
    {G : Fin (K + 1) → ℝ} (hG : Monotone G) {D : Fin R → ℝ → ℝ}
    (hD : ∀ r, AntitoneOn (D r) (Set.Icc (G 0) (G (Fin.last K)))) (hR : 0 < R)
    (hσ : 0 < (c.sync : ℝ)) :
    varFin (coupledGridOpt c L_tgt G D)
        ≤ R * (levelSlopeBound c L_tgt (G (Fin.last K)) / c.sync) ^ 2 ∧
      ∀ r r', |coupledGridOpt c L_tgt G D r - coupledGridOpt c L_tgt G D r'|
        ≤ 2 * R * levelSlopeBound c L_tgt (G (Fin.last K)) / c.sync := by
  set T := G (Fin.last K) with hT
  set κ := levelSlopeBound c L_tgt T with hκ
  have hκ0 : 0 ≤ κ := levelSlopeBound_nonneg c L_tgt T
  set out := coupledGridOpt c L_tgt G D with hout
  set idx := coupledGridIdx c L_tgt G D with hidx
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hmem : ∀ j, G j ∈ Set.Icc (G 0) T := fun j => ⟨hG (Fin.zero_le _), hG (Fin.le_last _)⟩
  obtain ⟨r₀, -, hr₀⟩ := Finset.exists_max_image Finset.univ out
    ⟨⟨0, hR⟩, Finset.mem_univ _⟩
  set ℓ := out r₀ with hℓ
  have hle : ∀ r, out r ≤ ℓ := fun r => hr₀ r (Finset.mem_univ _)
  -- compare with every speaker at the level `ℓ`
  have h1 := coupledObj_coupledGridOpt_le_centre c L_tgt G D (idx r₀) (fun _ => idx r₀)
  have hcost : ∀ r, gridCost c L_tgt G D r (idx r₀) (idx r₀)
      ≤ levelPenalty c L_tgt (out r) + D r (out r) + κ * (ℓ - out r) := by
    intro r
    have hpen := levelPenalty_le_add c L_tgt (hle r) (hmem (idx r₀)).2
    have hDr : D r ℓ ≤ D r (out r) := hD r (hmem _) (hmem _) (hle r)
    simp only [gridCost, sub_self]
    change (c.sync : ℝ) * 0 ^ 2 + levelPenalty c L_tgt ℓ + D r ℓ ≤ _
    nlinarith
  have hsum : (R : ℝ)⁻¹ * ∑ r, gridCost c L_tgt G D r (idx r₀) (idx r₀)
      ≤ (R : ℝ)⁻¹ * ∑ r, (levelPenalty c L_tgt (out r) + D r (out r)) + κ * (ℓ - meanFin out) := by
    have := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hcost r)
      (by positivity : (0 : ℝ) ≤ (R : ℝ)⁻¹)
    have hsplit : (R : ℝ)⁻¹ * ∑ r, (levelPenalty c L_tgt (out r) + D r (out r)
          + κ * (ℓ - out r))
        = (R : ℝ)⁻¹ * ∑ r, (levelPenalty c L_tgt (out r) + D r (out r))
          + κ * (ℓ - meanFin out) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, meanFin]
      field_simp
    linarith
  have hvar : (c.sync : ℝ) * varFin out ≤ κ * (ℓ - meanFin out) := by
    have h := h1.trans hsum
    unfold coupledObj at h
    linarith
  -- one speaker's squared distance from the mean is at most `R` times the variance
  have hone : ∀ r, (out r - meanFin out) ^ 2 ≤ R * varFin out := by
    intro r
    have : R * varFin out = ∑ r, (out r - meanFin out) ^ 2 := by
      unfold varFin
      field_simp
    rw [this]
    exact Finset.single_le_sum (f := fun r => (out r - meanFin out) ^ 2)
      (fun r _ => sq_nonneg _) (Finset.mem_univ r)
  have hs0 : 0 ≤ ℓ - meanFin out := by
    have : meanFin out ≤ ℓ :=
      (meanFin_mem_Icc hR (L := out) (a := G 0) fun r => ⟨(hmem (idx r)).1, hle r⟩).2
    linarith
  -- the highest level is within `R κ / c.sync` of the mean
  have hs : ℓ - meanFin out ≤ R * κ / c.sync := by
    rw [le_div_iff₀ hσ]
    have h2 := hone r₀
    rcases eq_or_lt_of_le hs0 with h0 | h0
    · rw [← h0, zero_mul]
      positivity
    · have h3 : (c.sync : ℝ) * (ℓ - meanFin out) ^ 2 ≤ (c.sync : ℝ) * (R * varFin out) :=
        mul_le_mul_of_nonneg_left h2 hσ.le
      have h4 : (c.sync : ℝ) * (ℓ - meanFin out) ^ 2 ≤ R * (κ * (ℓ - meanFin out)) := by
        nlinarith
      nlinarith
  have hvarle : varFin out ≤ R * (κ / c.sync) ^ 2 := by
    have h5 : (c.sync : ℝ) * varFin out ≤ κ * (R * κ / c.sync) :=
      hvar.trans (mul_le_mul_of_nonneg_left hs hκ0)
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    have h6 : κ * (R * κ / c.sync) * c.sync = R * κ ^ 2 := by
      field_simp
    nlinarith
  refine ⟨hvarle, fun r r' => ?_⟩
  -- every level is within `R κ / c.sync` below the mean
  have hlow : ∀ r, meanFin out - out r ≤ R * κ / c.sync := by
    intro r
    have h2 := hone r
    have h3 : (meanFin out - out r) ^ 2 ≤ (R * κ / c.sync) ^ 2 := by
      have : (R * κ / c.sync) ^ 2 = R * (R * (κ / c.sync) ^ 2) := by ring
      rw [this]
      have := mul_le_mul_of_nonneg_left hvarle hR'.le
      nlinarith
    have hb : 0 ≤ R * κ / c.sync := by positivity
    nlinarith [abs_le_of_sq_le_sq' h3 hb]
  have hr := hlow r
  have hr' := hlow r'
  have h2 : 2 * R * κ / c.sync = 2 * (R * κ / c.sync) := by ring
  rw [abs_le, h2]
  constructor
  · have := hle r'
    linarith
  · have := hle r
    linarith

/-- **The search on rationals is the search over the reals.** When the
weights, the target latency, the grid and the costs at grid levels are
rationals, the search over the reals chooses the grid indices that the
computable search `coupledGridIdxRat` chooses. -/
theorem coupledGridIdx_eq_rat {R K : ℕ} (c : Weights) (L_tgt : ℝ) (G : Fin (K + 1) → ℝ)
    (D : Fin R → ℝ → ℝ) (wSync wLat wTrack tq : ℚ) (Gq : Fin (K + 1) → ℚ)
    (Dq : Fin R → Fin (K + 1) → ℚ) (hs : (c.sync : ℝ) = wSync) (hl : (c.latency : ℝ) = wLat)
    (ht : (c.tracking : ℝ) = wTrack) (htgt : L_tgt = tq) (hG : ∀ j, G j = Gq j)
    (hD : ∀ r j, D r (G j) = Dq r j) :
    coupledGridIdx c L_tgt G D = coupledGridIdxRat wSync wLat wTrack tq Gq Dq := by
  have hcost : gridCost c L_tgt G D
      = fun r m j => ((gridCostRat wSync wLat wTrack tq Gq Dq r m j : ℚ) : ℝ) := by
    funext r m j
    simp only [gridCost, gridCostRat, levelPenalty]
    rw [hD r j]
    simp only [hG, hs, hl, ht, htgt]
    push_cast
    ring
  unfold coupledGridIdx coupledGridIdxRat
  rw [hcost]
  exact coupledIdx_map (Rat.castHom ℝ : ℚ →+* ℝ).toAddMonoidHom Rat.cast_strictMono _

/-! ## How close the counts of a window are to the tail probabilities -/

section Concentration

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The mean over the window of the probability that an observation lies
above grid point `j`; for observations with one law, the probability that a
delay exceeds `G j`. -/
def meanTail (μ : Measure Ω) {K N : ℕ} (G : Fin (K + 1) → ℝ) (X : Fin N → Ω → ℝ)
    (j : Fin (K + 1)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i, μ.real {ω | G j < X i ω}

/-- The fraction of the window above grid point `j`, less its mean, is the
mean of the centred indicators of the observations above it. -/
theorem histTailCurve_sub_meanTail (μ : Measure Ω) {K N : ℕ} (G : Fin (K + 1) → ℝ)
    (X : Fin N → Ω → ℝ) (j : Fin (K + 1)) (ω : Ω) :
    histTailCurve (HistDelayCurve.ofWindow G fun i => X i ω) j - meanTail μ G X j
      = (N : ℝ)⁻¹ * ∑ i, ((if G j < X i ω then 1 else 0) - μ.real {ω | G j < X i ω}) := by
  simp only [histTailCurve, HistDelayCurve.ofWindow, tailCount, meanTail, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_sub_distrib]
  ring

/-- If the sum of `N` numbers is at least `N t` in size, then over some class
of a partition the sum is at least the size of the class times `t`. -/
theorem exists_class_dev {N B : ℕ} (hN : 0 < N) (cls : Fin N → Fin B) (Y : Fin N → ℝ) {t : ℝ}
    (h : (N : ℝ) * t ≤ |∑ i, Y i|) :
    ∃ b, ((Finset.univ.filter fun i => cls i = b).card : ℝ) * t
      ≤ |∑ i ∈ Finset.univ.filter (fun i => cls i = b), Y i| := by
  by_contra hcon
  push Not at hcon
  have hB : (Finset.univ : Finset (Fin B)).Nonempty := ⟨cls ⟨0, hN⟩, Finset.mem_univ _⟩
  have hsum : ∑ i, Y i = ∑ b, ∑ i ∈ Finset.univ.filter (fun i => cls i = b), Y i :=
    (Finset.sum_fiberwise Finset.univ cls Y).symm
  have hcard : (N : ℝ) = ∑ b, ((Finset.univ.filter fun i => cls i = b).card : ℝ) := by
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin N)))
      (t := (Finset.univ : Finset (Fin B))) (f := cls) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have hlt : |∑ i, Y i| < (N : ℝ) * t := by
    rw [hsum, hcard, Finset.sum_mul]
    calc |∑ b, ∑ i ∈ Finset.univ.filter (fun i => cls i = b), Y i|
        ≤ ∑ b, |∑ i ∈ Finset.univ.filter (fun i => cls i = b), Y i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ < ∑ b, ((Finset.univ.filter fun i => cls i = b).card : ℝ) * t :=
          Finset.sum_lt_sum_of_nonempty hB fun b _ => hcon b
  linarith

/-- **Hoeffding's inequality, both sides.** For `n` mutually independent
observations with values in `[0, 1]`, the sum of their deviations from
their means is at least `n t` in size with probability at most
`2 exp (-2 n t²)`. -/
theorem measureReal_abs_sum_dev_le {ι : Type*} [Fintype ι]
    (μ' : Measure Ω) [IsProbabilityMeasure μ'] (Z : ι → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (hind : iIndepFun Z μ') (h01 : ∀ i ω, Z i ω ∈ Set.Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    μ'.real {ω | (Fintype.card ι : ℝ) * t ≤ |∑ i, (Z i ω - μ'[Z i])|}
      ≤ 2 * Real.exp (-2 * Fintype.card ι * t ^ 2) := by
  set n := Fintype.card ι with hn
  have hε : 0 ≤ (n : ℝ) * t := by positivity
  have hsub : ∀ i, HasSubgaussianMGF (fun ω => Z i ω - μ'[Z i]) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) μ' :=
    fun i => hasSubgaussianMGF_of_mem_Icc (hZ i).aemeasurable (ae_of_all _ (h01 i))
  have hind1 : iIndepFun (fun i ω => Z i ω - μ'[Z i]) μ' := by
    have := hind.comp (fun (i : ι) (x : ℝ) => x - ∫ ω, Z i ω ∂μ')
      fun i => measurable_id.sub_const _
    exact this
  have hind2 : iIndepFun (fun i ω => -(Z i ω - μ'[Z i])) μ' := by
    have := hind.comp (fun (i : ι) (x : ℝ) => -(x - ∫ ω, Z i ω ∂μ'))
      fun i => (measurable_id.sub_const _).neg
    exact this
  have hc : ((∑ _i : ι, (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) : ℝ) = n / 4 := by
    simp only [sub_zero, nnNorm_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat, hn]
    ring
  have hexp : Real.exp (-((n : ℝ) * t) ^ 2 / (2 * ((∑ _i : ι, (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal)
      : ℝ))) = Real.exp (-2 * n * t ^ 2) := by
    rw [hc]
    congr 1
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0]
      simp
    · have : (n : ℝ) ≠ 0 := by positivity
      field_simp
      ring
  have hup := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind1
    (s := Finset.univ) (fun i _ => hsub i) hε
  have hdown := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind2
    (s := Finset.univ) (fun i _ => (hsub i).neg) hε
  rw [hexp] at hup hdown
  have hset : {ω | (n : ℝ) * t ≤ |∑ i, (Z i ω - μ'[Z i])|}
      ⊆ {ω | (n : ℝ) * t ≤ ∑ i, (Z i ω - μ'[Z i])}
        ∪ {ω | (n : ℝ) * t ≤ ∑ i, -(Z i ω - μ'[Z i])} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    rcases le_abs'.mp hω with h | h
    · right
      simp only [Set.mem_ofPred_eq, Finset.sum_neg_distrib]
      linarith
    · left
      exact h
  calc μ'.real {ω | (n : ℝ) * t ≤ |∑ i, (Z i ω - μ'[Z i])|}
      ≤ μ'.real ({ω | (n : ℝ) * t ≤ ∑ i, (Z i ω - μ'[Z i])}
          ∪ {ω | (n : ℝ) * t ≤ ∑ i, -(Z i ω - μ'[Z i])}) :=
        measureReal_mono hset (measure_ne_top _ _)
    _ ≤ μ'.real {ω | (n : ℝ) * t ≤ ∑ i, (Z i ω - μ'[Z i])}
          + μ'.real {ω | (n : ℝ) * t ≤ ∑ i, -(Z i ω - μ'[Z i])} := measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-2 * n * t ^ 2) := by
        have h1 : μ'.real {ω | (n : ℝ) * t ≤ ∑ i, (Z i ω - μ'[Z i])}
            ≤ Real.exp (-2 * n * t ^ 2) := by simpa using hup
        have h2 : μ'.real {ω | (n : ℝ) * t ≤ ∑ i, -(Z i ω - μ'[Z i])}
            ≤ Real.exp (-2 * n * t ^ 2) := by simpa using hdown
        linarith

/-- **The counts of a window are close to the tail probabilities at every
grid point at once.** Split the window into `B` classes by `cls`, each of at
least `n` observations that are mutually independent. Then, except with
probability at most `2 (K + 1) B exp (-2 n t²)`, the fraction of the window
above every grid point `G j` is within `t` of the mean probability that an
observation lies above it. The observations need not have one law, and
observations of different classes may depend on each other. -/
theorem histTailCurve_concentration {μ : Measure Ω} [IsProbabilityMeasure μ] {K N B : ℕ}
    (hN : 0 < N) (G : Fin (K + 1) → ℝ) (X : Fin N → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (cls : Fin N → Fin B) (hind : ∀ b, iIndepFun (fun i : {i // cls i = b} => X i) μ) (n : ℕ)
    (hn : ∀ b, n ≤ (Finset.univ.filter fun i => cls i = b).card) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | ∃ j, t ≤ |histTailCurve (HistDelayCurve.ofWindow G fun i => X i ω) j
        - meanTail μ G X j|}
      ≤ 2 * (K + 1) * B * Real.exp (-2 * n * t ^ 2) := by
  classical
  -- the indicator that observation `i` lies above grid point `j`
  set Z : Fin (K + 1) → Fin N → Ω → ℝ := fun j i ω => if G j < X i ω then 1 else 0 with hZ
  have hZm : ∀ j i, Measurable (Z j i) := fun j i =>
    Measurable.ite (measurableSet_lt measurable_const (hX i)) measurable_const measurable_const
  have hZint : ∀ j i, μ[Z j i] = μ.real {ω | G j < X i ω} := by
    intro j i
    have : Z j i = {ω | G j < X i ω}.indicator 1 := by
      funext ω
      simp [hZ, Set.indicator_apply]
    rw [this, integral_indicator_one (measurableSet_lt measurable_const (hX i))]
  -- the deviation of class `b` at grid point `j`
  set E : Fin (K + 1) → Fin B → Set Ω := fun j b =>
    {ω | ((Finset.univ.filter fun i => cls i = b).card : ℝ) * t
      ≤ |∑ i ∈ Finset.univ.filter (fun i => cls i = b), (Z j i ω - μ[Z j i])|} with hE
  have hsub : {ω | ∃ j, t ≤ |histTailCurve (HistDelayCurve.ofWindow G fun i => X i ω) j
      - meanTail μ G X j|} ⊆ ⋃ j, ⋃ b, E j b := by
    intro ω hω
    obtain ⟨j, hj⟩ := hω
    rw [histTailCurve_sub_meanTail] at hj
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hS : ∑ i, ((if G j < X i ω then (1 : ℝ) else 0) - μ.real {ω | G j < X i ω})
        = ∑ i, (Z j i ω - μ[Z j i]) :=
      Finset.sum_congr rfl fun i _ => by rw [hZint]
    rw [hS, abs_mul, abs_inv, abs_of_pos hN', le_inv_mul_iff₀ hN'] at hj
    obtain ⟨b, hb⟩ := exists_class_dev hN cls _ hj
    exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨b, hb⟩⟩
  have hEle : ∀ j b, μ.real (E j b) ≤ 2 * Real.exp (-2 * n * t ^ 2) := by
    intro j b
    have hindZ : iIndepFun (fun i : {i // cls i = b} => Z j i) μ := by
      have := (hind b).comp (fun _ (x : ℝ) => if G j < x then (1 : ℝ) else 0)
        fun _ => Measurable.ite (measurableSet_lt measurable_const measurable_id)
          measurable_const measurable_const
      exact this
    have h01 : ∀ (i : {i // cls i = b}) ω, Z j i ω ∈ Set.Icc (0 : ℝ) 1 := by
      intro i ω
      simp only [hZ, Set.mem_Icc]
      split_ifs <;> norm_num
    have hcls := measureReal_abs_sum_dev_le μ (fun i : {i // cls i = b} => Z j i)
      (fun i => hZm j i) hindZ h01 ht
    have hcard : (Fintype.card {i // cls i = b} : ℝ)
        = ((Finset.univ.filter fun i => cls i = b).card : ℝ) := by
      rw [Fintype.card_subtype]
    have hsum : ∀ ω, ∑ i ∈ Finset.univ.filter (fun i => cls i = b), (Z j i ω - μ[Z j i])
        = ∑ i : {i // cls i = b}, (Z j i ω - μ[Z j i]) := fun ω =>
      Finset.sum_subtype _ (fun x => by simp) (fun i => Z j i ω - μ[Z j i])
    have hEeq : E j b = {ω | (Fintype.card {i // cls i = b} : ℝ) * t
        ≤ |∑ i : {i // cls i = b}, (Z j i ω - μ[Z j i])|} := by
      ext ω
      simp only [hE, Set.mem_ofPred_eq, hsum, hcard]
    rw [hEeq]
    refine hcls.trans ?_
    have hle : (n : ℝ) ≤ Fintype.card {i // cls i = b} := by
      rw [hcard]
      exact_mod_cast hn b
    have : -2 * (Fintype.card {i // cls i = b} : ℝ) * t ^ 2 ≤ -2 * n * t ^ 2 := by
      nlinarith [sq_nonneg t]
    have := Real.exp_le_exp.mpr this
    linarith
  calc μ.real {ω | ∃ j, t ≤ |histTailCurve (HistDelayCurve.ofWindow G fun i => X i ω) j
        - meanTail μ G X j|}
      ≤ μ.real (⋃ j, ⋃ b, E j b) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ j, μ.real (⋃ b, E j b) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ j, ∑ b, μ.real (E j b) :=
        Finset.sum_le_sum fun j _ => measureReal_iUnion_fintype_le _
    _ ≤ ∑ _j : Fin (K + 1), ∑ _b : Fin B, 2 * Real.exp (-2 * n * t ^ 2) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun b _ => hEle j b
    _ = 2 * (K + 1) * B * Real.exp (-2 * n * t ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- **Independent delays.** For mutually independent observations, the
fraction of the window above every grid point is within `t` of the mean
tail probability except with probability at most
`2 (K + 1) exp (-2 N t²)`. -/
theorem histTailCurve_concentration_indep {μ : Measure Ω} [IsProbabilityMeasure μ] {K N : ℕ}
    (hN : 0 < N) (G : Fin (K + 1) → ℝ) (X : Fin N → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | ∃ j, t ≤ |histTailCurve (HistDelayCurve.ofWindow G fun i => X i ω) j
        - meanTail μ G X j|}
      ≤ 2 * (K + 1) * Real.exp (-2 * N * t ^ 2) := by
  have h := histTailCurve_concentration hN G X hX (fun _ => (0 : Fin 1))
    (fun _ => hind.precomp Subtype.val_injective) N
    (fun b => by
      have hb : b = 0 := Subsingleton.elim _ _
      subst hb
      simp) ht
  simpa using h

/-- With observations of one law, the mean tail probability is the
probability that a delay exceeds the grid point. -/
theorem meanTail_eq_of_forall_eq (μ : Measure Ω) {K N : ℕ} (hN : 0 < N)
    (G : Fin (K + 1) → ℝ) (X : Fin N → Ω → ℝ) (j : Fin (K + 1)) {p : ℝ}
    (hp : ∀ i, μ.real {ω | G j < X i ω} = p) : meanTail μ G X j = p := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  simp only [meanTail, hp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- The residue of an observation's index modulo `m + 1`. -/
def residueClass {N : ℕ} (m : ℕ) (i : Fin N) : Fin (m + 1) :=
  ⟨i.val % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩

/-- Each residue class modulo `m + 1` of a window of `N` observations has at
least `N / (m + 1)` of them. -/
theorem card_residueClass_ge (N m : ℕ) (b : Fin (m + 1)) :
    N / (m + 1) ≤ (Finset.univ.filter fun i : Fin N => residueClass m i = b).card := by
  rcases Nat.eq_zero_or_pos (N / (m + 1)) with h0 | hpos
  · rw [h0]
    exact Nat.zero_le _
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h, Nat.zero_div] at hpos
      exact absurd hpos (lt_irrefl 0)
    · exact h
  have hlt : ∀ k, k < N / (m + 1) → b.val + k * (m + 1) < N := by
    intro k hk
    have h1 : (k + 1) * (m + 1) ≤ N :=
      calc (k + 1) * (m + 1) ≤ N / (m + 1) * (m + 1) := Nat.mul_le_mul_right _ hk
        _ ≤ N := Nat.div_mul_le_self N (m + 1)
    have h2 : (k + 1) * (m + 1) = k * (m + 1) + (m + 1) := by ring
    have h3 := b.isLt
    omega
  have := Finset.card_le_card_of_injOn (s := Finset.range (N / (m + 1)))
    (t := Finset.univ.filter fun i : Fin N => residueClass m i = b)
    (fun k => (⟨(b.val + k * (m + 1)) % N, Nat.mod_lt _ hN⟩ : Fin N)) ?_ ?_
  · simpa using this
  · intro k hk
    have hk' : k < N / (m + 1) := by simpa using hk
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    apply Fin.ext
    simp only [residueClass, Nat.mod_eq_of_lt (hlt k hk'), Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt b.isLt]
  · intro k hk k' hk' heq
    have hk1 : k < N / (m + 1) := by simpa using hk
    have hk2 : k' < N / (m + 1) := by simpa using hk'
    have := congrArg Fin.val heq
    simp only [Nat.mod_eq_of_lt (hlt k hk1), Nat.mod_eq_of_lt (hlt k' hk2)] at this
    have h4 : k * (m + 1) = k' * (m + 1) := by omega
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos m) h4

/-- **Delays independent within each residue class.** When the observations
of each residue class modulo `m + 1` are mutually independent, the fraction
of the window above every grid point is within `t` of the mean tail
probability except with probability at most
`2 (K + 1) (m + 1) exp (-2 ⌊N / (m + 1)⌋ t²)`. The hypothesis holds for an
`m`-dependent window, in which the observations up to any index are
independent of all those more than `m` after it; that implication is the
standard one and is not proved here. -/
theorem histTailCurve_concentration_residue {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K N : ℕ} (hN : 0 < N) (m : ℕ) (G : Fin (K + 1) → ℝ) (X : Fin N → Ω → ℝ)
    (hX : ∀ i, Measurable (X i))
    (hind : ∀ b, iIndepFun (fun i : {i : Fin N // residueClass m i = b} => X i) μ) {t : ℝ}
    (ht : 0 ≤ t) :
    μ.real {ω | ∃ j, t ≤ |histTailCurve (HistDelayCurve.ofWindow G fun i => X i ω) j
        - meanTail μ G X j|}
      ≤ 2 * (K + 1) * (m + 1) * Real.exp (-2 * (N / (m + 1) : ℕ) * t ^ 2) := by
  have h := histTailCurve_concentration hN G X hX (residueClass m) hind (N / (m + 1))
    (card_residueClass_ge N m) ht
  simpa using h

end Concentration

/-! ## Finite-grid Epoch ERM excess risk, one-sided concentration, and uniform grids -/

section EpochErm

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- **Deterministic ERM + hysteresis excess-risk bound (one-sided)**
(`erm_excess_risk_le_of_oneSided`): any `g_hat` within `hyst` of `i_ref` on the empirical
objective `J_emp` has true objective `J_true g_hat` within `hyst + 2 * ε` of `J_true i_ref`,
requiring only the lower error bound at `g_hat` and the upper error bound at `i_ref`. -/
theorem erm_excess_risk_le_of_oneSided {ι : Type*} {J_true J_emp : ι → ℝ} {g_hat i_ref : ι}
    {hyst ε : ℝ} (hopt : J_emp g_hat ≤ J_emp i_ref + hyst)
    (hlo : J_true g_hat - J_emp g_hat ≤ ε) (hhi : J_emp i_ref - J_true i_ref ≤ ε) :
    J_true g_hat ≤ J_true i_ref + hyst + 2 * ε := by
  linarith

/-- **Deterministic ERM + hysteresis excess-risk bound (supremum error)**
(`erm_excess_risk_le_of_sup_err`): if `g_hat` minimizes `J_emp` up to hysteresis `hyst` over `ι`
and `|J_emp i - J_true i| ≤ ε` for every `i`, then
`J_true g_hat ≤ J_true i_ref + hyst + 2 * ε` for every reference index `i_ref`. -/
theorem erm_excess_risk_le_of_sup_err {ι : Type*} {J_true J_emp : ι → ℝ} {g_hat i_ref : ι}
    {hyst ε : ℝ} (hopt : ∀ i, J_emp g_hat ≤ J_emp i + hyst)
    (herr : ∀ i, |J_emp i - J_true i| ≤ ε) :
    J_true g_hat ≤ J_true i_ref + hyst + 2 * ε :=
  erm_excess_risk_le_of_oneSided (hopt i_ref) (abs_sub_le_iff.mp (herr g_hat)).2
    (abs_sub_le_iff.mp (herr i_ref)).1

/-- Pointwise comparison of `coupledObj` under two speaker delay-cost curves `D₁`, `D₂`. -/
theorem coupledObj_sub_le_of_curve_sub_le {R : ℕ} (c : Weights) (L_tgt : ℝ)
    {D₁ D₂ : Fin R → ℝ → ℝ} (L : Fin R → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hD : ∀ r, D₁ r (L r) - D₂ r (L r) ≤ ε) :
    coupledObj R c L_tgt D₁ L - coupledObj R c L_tgt D₂ L ≤ ε := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [coupledObj, varFin, hε]
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  unfold coupledObj
  have hdiff : ((c.sync : ℝ) * varFin L
      + (R : ℝ)⁻¹ * ∑ r, (levelPenalty c L_tgt (L r) + D₁ r (L r)))
      - ((c.sync : ℝ) * varFin L + (R : ℝ)⁻¹ * ∑ r, (levelPenalty c L_tgt (L r) + D₂ r (L r)))
      = (R : ℝ)⁻¹ * ∑ r, (D₁ r (L r) - D₂ r (L r)) := by
    rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hdiff]
  calc (R : ℝ)⁻¹ * ∑ r : Fin R, (D₁ r (L r) - D₂ r (L r))
      ≤ (R : ℝ)⁻¹ * ∑ _r : Fin R, ε :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hD r) (by positivity)
    _ = ε := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hR'.ne']

/-- Uniform perturbation bound on `coupledObj` under `|D₁ r (L r) - D₂ r (L r)| ≤ ε`. -/
theorem abs_coupledObj_sub_le_of_curve_err {R : ℕ} (c : Weights) (L_tgt : ℝ)
    {D₁ D₂ : Fin R → ℝ → ℝ} (L : Fin R → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hD : ∀ r, |D₁ r (L r) - D₂ r (L r)| ≤ ε) :
    |coupledObj R c L_tgt D₁ L - coupledObj R c L_tgt D₂ L| ≤ ε := by
  rw [abs_le]
  refine ⟨?_, coupledObj_sub_le_of_curve_sub_le c L_tgt L hε fun r => (abs_le.mp (hD r)).2⟩
  have h2 := coupledObj_sub_le_of_curve_sub_le c L_tgt L hε (D₁ := D₂) (D₂ := D₁) fun r => by
    linarith [(abs_le.mp (hD r)).1]
  linarith

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem measure_le_ofReal_of_measureReal_le {P : Measure Ω} [IsProbabilityMeasure P]
    {s : Set Ω} {B : ℝ} (h : P.real s ≤ B) : P s ≤ ENNReal.ofReal B := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top P s)]
  exact ENNReal.ofReal_le_ofReal h

/-- **Expected ERM excess risk (`∫⁻`, general bad-event form)**
(`lintegral_erm_trueObj_le_of_event`): if `J_true ω (g_hat ω) ≤ J_true ω (i_ref ω) + hyst + 2 * ε`
outside a concentration-failure event `E_bad` of measure at most `ofReal p_fail`, and
`J_true ω (g_hat ω) ≤ M_cap` everywhere, then the `∫⁻` expectation of `ofReal (J_true (g_hat))`
exceeds that of `i_ref` by at most `ofReal (hyst + 2 * ε + M_cap * p_fail)`. Uses `toMeasurable`
so no measurability hypothesis on `E_bad`, `J_true`, or `J_emp` is required. -/
theorem lintegral_erm_trueObj_le_of_event {ι : Type*} {P : Measure Ω} [IsProbabilityMeasure P]
    {J_true : Ω → ι → ℝ} {g_hat i_ref : Ω → ι} {E_bad : Set Ω}
    {hyst ε M_cap p_fail : ℝ} (hhyst : 0 ≤ hyst) (hε : 0 ≤ ε) (hM : 0 ≤ M_cap)
    (hp : 0 ≤ p_fail) (hcap : ∀ ω, J_true ω (g_hat ω) ≤ M_cap)
    (hgood : ∀ ω, ω ∉ E_bad → J_true ω (g_hat ω) ≤ J_true ω (i_ref ω) + hyst + 2 * ε)
    (hbad : P E_bad ≤ ENNReal.ofReal p_fail) :
    ∫⁻ ω, ENNReal.ofReal (J_true ω (g_hat ω)) ∂P
      ≤ (∫⁻ ω, ENNReal.ofReal (J_true ω (i_ref ω)) ∂P)
        + ENNReal.ofReal (hyst + 2 * ε + M_cap * p_fail) := by
  set S := toMeasurable P E_bad
  have hSm : MeasurableSet S := measurableSet_toMeasurable P E_bad
  have hpt : ∀ ω, ENNReal.ofReal (J_true ω (g_hat ω))
      ≤ ENNReal.ofReal (J_true ω (i_ref ω)) + ENNReal.ofReal (hyst + 2 * ε)
        + S.indicator (fun _ => ENNReal.ofReal M_cap) ω := fun ω => by
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω]
      exact (ENNReal.ofReal_le_ofReal (hcap ω)).trans le_add_self
    · rw [Set.indicator_of_notMem hω, add_zero]
      have hnot : ω ∉ E_bad := fun h => hω (subset_toMeasurable P E_bad h)
      have hle : J_true ω (g_hat ω) ≤ J_true ω (i_ref ω) + (hyst + 2 * ε) := by
        linarith [hgood ω hnot]
      exact (ENNReal.ofReal_le_ofReal hle).trans ENNReal.ofReal_add_le
  have hS : P S ≤ ENNReal.ofReal p_fail := by rwa [measure_toMeasurable]
  calc ∫⁻ ω, ENNReal.ofReal (J_true ω (g_hat ω)) ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal (J_true ω (i_ref ω)) + ENNReal.ofReal (hyst + 2 * ε)
          + S.indicator (fun _ => ENNReal.ofReal M_cap) ω) ∂P := lintegral_mono hpt
    _ = (∫⁻ ω, ENNReal.ofReal (J_true ω (i_ref ω)) ∂P)
          + ENNReal.ofReal (hyst + 2 * ε) + ENNReal.ofReal M_cap * P S := by
        rw [lintegral_add_right _ (measurable_const.indicator hSm),
          lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_indicator_const hSm]
    _ ≤ (∫⁻ ω, ENNReal.ofReal (J_true ω (i_ref ω)) ∂P)
          + ENNReal.ofReal (hyst + 2 * ε) + ENNReal.ofReal M_cap * ENNReal.ofReal p_fail := by
        gcongr
    _ = (∫⁻ ω, ENNReal.ofReal (J_true ω (i_ref ω)) ∂P)
          + ENNReal.ofReal (hyst + 2 * ε + M_cap * p_fail) := by
        rw [add_assoc, ← ENNReal.ofReal_mul hM,
          ← ENNReal.ofReal_add (by linarith) (mul_nonneg hM hp)]

/-- **Expected ERM excess risk (`∫⁻`, one-sided + reference-point error event)**
(`lintegral_erm_trueObj_le_of_oneSided`). -/
theorem lintegral_erm_trueObj_le_of_oneSided {ι : Type*} {P : Measure Ω} [IsProbabilityMeasure P]
    {J_true J_emp : Ω → ι → ℝ} {g_hat i_ref : Ω → ι} {hyst ε M_cap p_fail : ℝ}
    (hhyst : 0 ≤ hyst) (hε : 0 ≤ ε) (hM : 0 ≤ M_cap) (hp : 0 ≤ p_fail)
    (hopt : ∀ ω, J_emp ω (g_hat ω) ≤ J_emp ω (i_ref ω) + hyst)
    (hbound : ∀ ω i, 0 ≤ J_true ω i ∧ J_true ω i ≤ M_cap)
    (hbad : P {ω | (∃ i : ι, ε < J_true ω i - J_emp ω i)
        ∨ ε < J_emp ω (i_ref ω) - J_true ω (i_ref ω)} ≤ ENNReal.ofReal p_fail) :
    ∫⁻ ω, ENNReal.ofReal (J_true ω (g_hat ω)) ∂P
      ≤ (∫⁻ ω, ENNReal.ofReal (J_true ω (i_ref ω)) ∂P)
        + ENNReal.ofReal (hyst + 2 * ε + M_cap * p_fail) :=
  lintegral_erm_trueObj_le_of_event hhyst hε hM hp (fun ω => (hbound ω (g_hat ω)).2)
    (fun ω hnot => by
      simp only [Set.mem_ofPred_eq, not_or, not_exists, not_lt] at hnot
      exact erm_excess_risk_le_of_oneSided (hopt ω) (hnot.1 (g_hat ω)) hnot.2) hbad

/-- **Expected ERM excess risk (`∫⁻`, supremum-error form)** (`lintegral_erm_trueObj_le`):
if `g_hat` beats `i_ref` up to `hyst` on `J_emp`, `0 ≤ J_true ≤ M_cap`, and the supremum
empirical error exceeds `ε` with probability at most `ofReal p_fail`, then
`∫⁻ ω, ofReal (J_true ω (g_hat ω)) ∂P` is at most
`∫⁻ ω, ofReal (J_true ω (i_ref ω)) ∂P + ofReal (hyst + 2 * ε + M_cap * p_fail)`. -/
theorem lintegral_erm_trueObj_le {ι : Type*} {P : Measure Ω} [IsProbabilityMeasure P]
    {J_true J_emp : Ω → ι → ℝ} {g_hat i_ref : Ω → ι} {hyst ε M_cap p_fail : ℝ}
    (hhyst : 0 ≤ hyst) (hε : 0 ≤ ε) (hM : 0 ≤ M_cap) (hp : 0 ≤ p_fail)
    (hopt : ∀ ω, J_emp ω (g_hat ω) ≤ J_emp ω (i_ref ω) + hyst)
    (hbound : ∀ ω i, 0 ≤ J_true ω i ∧ J_true ω i ≤ M_cap)
    (hbad : P {ω | ∃ i : ι, ε < |J_emp ω i - J_true ω i|} ≤ ENNReal.ofReal p_fail) :
    ∫⁻ ω, ENNReal.ofReal (J_true ω (g_hat ω)) ∂P
      ≤ (∫⁻ ω, ENNReal.ofReal (J_true ω (i_ref ω)) ∂P)
        + ENNReal.ofReal (hyst + 2 * ε + M_cap * p_fail) :=
  lintegral_erm_trueObj_le_of_oneSided hhyst hε hM hp hopt hbound
    ((measure_mono fun ω h => by
      rcases h with ⟨i, hi⟩ | hi
      · exact ⟨i, lt_of_lt_of_le hi (neg_sub (J_emp ω i) (J_true ω i) ▸ neg_le_abs _)⟩
      · exact ⟨i_ref ω, lt_of_lt_of_le hi (le_abs_self _)⟩).trans hbad)

/-- **Expected ERM excess risk (`∫`, general bad-event form)**
(`integral_erm_trueObj_le_of_event`): Bochner-integral counterpart of
`lintegral_erm_trueObj_le_of_event`. -/
theorem integral_erm_trueObj_le_of_event {ι : Type*} {P : Measure Ω} [IsProbabilityMeasure P]
    {J_true : Ω → ι → ℝ} {g_hat i_ref : Ω → ι} {E_bad : Set Ω}
    {hyst ε M_cap p_fail : ℝ} (hhyst : 0 ≤ hyst) (hε : 0 ≤ ε) (hM : 0 ≤ M_cap)
    (hp : 0 ≤ p_fail) (hghat_int : Integrable (fun ω => J_true ω (g_hat ω)) P)
    (href_int : Integrable (fun ω => J_true ω (i_ref ω)) P)
    (href_nn : ∀ ω, 0 ≤ J_true ω (i_ref ω)) (hcap : ∀ ω, J_true ω (g_hat ω) ≤ M_cap)
    (hgood : ∀ ω, ω ∉ E_bad → J_true ω (g_hat ω) ≤ J_true ω (i_ref ω) + hyst + 2 * ε)
    (hbad : P E_bad ≤ ENNReal.ofReal p_fail) :
    ∫ ω, J_true ω (g_hat ω) ∂P
      ≤ (∫ ω, J_true ω (i_ref ω) ∂P) + hyst + 2 * ε + M_cap * p_fail := by
  set S := toMeasurable P E_bad
  have hSm : MeasurableSet S := measurableSet_toMeasurable P E_bad
  have hpt : ∀ ω, J_true ω (g_hat ω)
      ≤ J_true ω (i_ref ω) + (hyst + 2 * ε) + S.indicator (fun _ => M_cap) ω := fun ω => by
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω]
      linarith [hcap ω, href_nn ω]
    · rw [Set.indicator_of_notMem hω, add_zero]
      have hnot : ω ∉ E_bad := fun h => hω (subset_toMeasurable P E_bad h)
      linarith [hgood ω hnot]
  have hint_const : Integrable (fun _ : Ω => hyst + 2 * ε) P := integrable_const _
  have hint_sum : Integrable (fun ω => J_true ω (i_ref ω) + (hyst + 2 * ε)) P :=
    href_int.add hint_const
  have hint_ind : Integrable (S.indicator fun _ : Ω => M_cap) P :=
    (integrable_const M_cap).indicator hSm
  have hS_real : P.real S ≤ p_fail := by
    have hS : P S ≤ ENNReal.ofReal p_fail := by rwa [measure_toMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hS).trans_eq (ENNReal.toReal_ofReal hp)
  have hind_eq : ∫ ω, S.indicator (fun _ => M_cap) ω ∂P = P.real S * M_cap := by
    rw [integral_indicator_const _ hSm, smul_eq_mul]
  calc ∫ ω, J_true ω (g_hat ω) ∂P
      ≤ ∫ ω, (J_true ω (i_ref ω) + (hyst + 2 * ε) + S.indicator (fun _ => M_cap) ω) ∂P :=
        integral_mono hghat_int (hint_sum.add hint_ind) hpt
    _ = (∫ ω, J_true ω (i_ref ω) ∂P) + (hyst + 2 * ε) + P.real S * M_cap := by
        rw [integral_add hint_sum hint_ind, integral_add href_int hint_const, integral_const,
          probReal_univ, one_smul, hind_eq]
    _ ≤ (∫ ω, J_true ω (i_ref ω) ∂P) + hyst + 2 * ε + M_cap * p_fail := by
        nlinarith [mul_le_mul_of_nonneg_right hS_real hM]

/-- **Expected ERM excess risk (`∫`, one-sided + reference-point error event)**
(`integral_erm_trueObj_le_of_oneSided`). -/
theorem integral_erm_trueObj_le_of_oneSided {ι : Type*} {P : Measure Ω} [IsProbabilityMeasure P]
    {J_true J_emp : Ω → ι → ℝ} {g_hat i_ref : Ω → ι} {hyst ε M_cap p_fail : ℝ}
    (hhyst : 0 ≤ hyst) (hε : 0 ≤ ε) (hM : 0 ≤ M_cap) (hp : 0 ≤ p_fail)
    (hghat_int : Integrable (fun ω => J_true ω (g_hat ω)) P)
    (href_int : Integrable (fun ω => J_true ω (i_ref ω)) P)
    (hopt : ∀ ω, J_emp ω (g_hat ω) ≤ J_emp ω (i_ref ω) + hyst)
    (hbound : ∀ ω i, 0 ≤ J_true ω i ∧ J_true ω i ≤ M_cap)
    (hbad : P {ω | (∃ i : ι, ε < J_true ω i - J_emp ω i)
        ∨ ε < J_emp ω (i_ref ω) - J_true ω (i_ref ω)} ≤ ENNReal.ofReal p_fail) :
    ∫ ω, J_true ω (g_hat ω) ∂P
      ≤ (∫ ω, J_true ω (i_ref ω) ∂P) + hyst + 2 * ε + M_cap * p_fail :=
  integral_erm_trueObj_le_of_event hhyst hε hM hp hghat_int href_int
    (fun ω => (hbound ω (i_ref ω)).1) (fun ω => (hbound ω (g_hat ω)).2)
    (fun ω hnot => by
      simp only [Set.mem_ofPred_eq, not_or, not_exists, not_lt] at hnot
      exact erm_excess_risk_le_of_oneSided (hopt ω) (hnot.1 (g_hat ω)) hnot.2) hbad

/-- **Expected ERM excess risk (`∫`, supremum-error form)** (`integral_erm_trueObj_le`). -/
theorem integral_erm_trueObj_le {ι : Type*} {P : Measure Ω} [IsProbabilityMeasure P]
    {J_true J_emp : Ω → ι → ℝ} {g_hat i_ref : Ω → ι} {hyst ε M_cap p_fail : ℝ}
    (hhyst : 0 ≤ hyst) (hε : 0 ≤ ε) (hM : 0 ≤ M_cap) (hp : 0 ≤ p_fail)
    (hghat_int : Integrable (fun ω => J_true ω (g_hat ω)) P)
    (href_int : Integrable (fun ω => J_true ω (i_ref ω)) P)
    (hopt : ∀ ω, J_emp ω (g_hat ω) ≤ J_emp ω (i_ref ω) + hyst)
    (hbound : ∀ ω i, 0 ≤ J_true ω i ∧ J_true ω i ≤ M_cap)
    (hbad : P {ω | ∃ i : ι, ε < |J_emp ω i - J_true ω i|} ≤ ENNReal.ofReal p_fail) :
    ∫ ω, J_true ω (g_hat ω) ∂P
      ≤ (∫ ω, J_true ω (i_ref ω) ∂P) + hyst + 2 * ε + M_cap * p_fail :=
  integral_erm_trueObj_le_of_oneSided hhyst hε hM hp hghat_int href_int hopt hbound
    ((measure_mono fun ω h => by
      rcases h with ⟨i, hi⟩ | hi
      · exact ⟨i, lt_of_lt_of_le hi (neg_sub (J_emp ω i) (J_true ω i) ▸ neg_le_abs _)⟩
      · exact ⟨i_ref ω, lt_of_lt_of_le hi (le_abs_self _)⟩).trans hbad)

/-- Empirical average `N⁻¹ ∑_{k < N} I k j ω` of `N` `[0, 1]`-valued random variables at grid
index `j : Fin M`. -/
def empTailAvg {N M : ℕ} (I : Fin N → Fin M → Ω → ℝ) (ω : Ω) (j : Fin M) : ℝ :=
  (N : ℝ)⁻¹ * ∑ k : Fin N, I k j ω

/-- Window mean `N⁻¹ ∑_{k < N} E[I k j]` at grid index `j : Fin M`. -/
def meanTailAvg (P : Measure Ω) {N M : ℕ} (I : Fin N → Fin M → Ω → ℝ) (j : Fin M) : ℝ :=
  (N : ℝ)⁻¹ * ∑ k : Fin N, P[I k j]

/-- For identically distributed observations with common mean `p`, `meanTailAvg P I j = p`. -/
theorem meanTailAvg_eq_of_forall_eq (P : Measure Ω) {N M : ℕ} (hN : 0 < N)
    (I : Fin N → Fin M → Ω → ℝ) (j : Fin M) {p : ℝ} (hp : ∀ k, P[I k j] = p) :
    meanTailAvg P I j = p := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  simp only [meanTailAvg, hp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN']

/-- One-sided fiberwise pigeonhole lemma: if `N * t ≤ ∑ k, Y k`, then some class `b` of `cls`
satisfies `card b * t ≤ ∑ k ∈ filter b, Y k`. -/
theorem exists_class_dev_upper {N B : ℕ} (hN : 0 < N) (cls : Fin N → Fin B) (Y : Fin N → ℝ)
    {t : ℝ} (h : (N : ℝ) * t ≤ ∑ i, Y i) :
    ∃ b, ((Finset.univ.filter fun i => cls i = b).card : ℝ) * t
      ≤ ∑ i ∈ Finset.univ.filter (fun i => cls i = b), Y i := by
  by_contra hcon
  push Not at hcon
  have hB : (Finset.univ : Finset (Fin B)).Nonempty := ⟨cls ⟨0, hN⟩, Finset.mem_univ _⟩
  have hsum : ∑ i, Y i = ∑ b, ∑ i ∈ Finset.univ.filter (fun i => cls i = b), Y i :=
    (Finset.sum_fiberwise Finset.univ cls Y).symm
  have hcard : (N : ℝ) = ∑ b, ((Finset.univ.filter fun i => cls i = b).card : ℝ) := by
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin N)))
      (t := (Finset.univ : Finset (Fin B))) (f := cls) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have hlt : ∑ i, Y i < (N : ℝ) * t := by
    rw [hsum, hcard, Finset.sum_mul]
    exact Finset.sum_lt_sum_of_nonempty hB fun b _ => hcon b
  linarith

/-- **One-sided upper Hoeffding inequality** (`measureReal_sum_dev_ge_le`): for `n` mutually
independent `[0, 1]`-valued random variables, `∑ (Z i - E[Z i]) ≥ n t` with probability at most
`exp (-2 n t²)`. -/
theorem measureReal_sum_dev_ge_le {ι : Type*} [Fintype ι] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ι → Ω → ℝ) (hZ : ∀ i, AEMeasurable (Z i) P) (hind : iIndepFun Z P)
    (h01 : ∀ i ω, Z i ω ∈ Set.Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (Fintype.card ι : ℝ) * t ≤ ∑ i, (Z i ω - P[Z i])}
      ≤ Real.exp (-2 * Fintype.card ι * t ^ 2) := by
  set n := Fintype.card ι with hn
  have hε : 0 ≤ (n : ℝ) * t := by positivity
  have hsub : ∀ i, HasSubgaussianMGF (fun ω => Z i ω - P[Z i]) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) P :=
    fun i => hasSubgaussianMGF_of_mem_Icc (hZ i) (ae_of_all _ (h01 i))
  have hind1 : iIndepFun (fun i ω => Z i ω - P[Z i]) P :=
    hind.comp (fun (i : ι) (x : ℝ) => x - ∫ ω, Z i ω ∂P) fun _ => measurable_id.sub_const _
  have hc : ((∑ _i : ι, (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) : ℝ) = n / 4 := by
    simp only [sub_zero, nnNorm_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat, hn]
    ring
  have hexp : Real.exp (-((n : ℝ) * t) ^ 2 / (2 * ((∑ _i : ι, (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal)
      : ℝ))) = Real.exp (-2 * n * t ^ 2) := by
    rw [hc]
    congr 1
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0]; simp
    · have : (n : ℝ) ≠ 0 := by positivity
      field_simp; ring
  have hup := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind1
    (s := Finset.univ) (fun i _ => hsub i) hε
  rw [hexp] at hup
  simpa using hup

/-- **One-sided lower Hoeffding inequality** (`measureReal_sum_neg_dev_ge_le`): for `n` mutually
independent `[0, 1]`-valued random variables, `∑ (E[Z i] - Z i) ≥ n t` with probability at most
`exp (-2 n t²)`. -/
theorem measureReal_sum_neg_dev_ge_le {ι : Type*} [Fintype ι] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : ι → Ω → ℝ) (hZ : ∀ i, AEMeasurable (Z i) P)
    (hind : iIndepFun Z P) (h01 : ∀ i ω, Z i ω ∈ Set.Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (Fintype.card ι : ℝ) * t ≤ ∑ i, (P[Z i] - Z i ω)}
      ≤ Real.exp (-2 * Fintype.card ι * t ^ 2) := by
  set n := Fintype.card ι with hn
  have hε : 0 ≤ (n : ℝ) * t := by positivity
  have hsub : ∀ i, HasSubgaussianMGF (fun ω => Z i ω - P[Z i]) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) P :=
    fun i => hasSubgaussianMGF_of_mem_Icc (hZ i) (ae_of_all _ (h01 i))
  have hind2 : iIndepFun (fun i ω => -(Z i ω - P[Z i])) P :=
    hind.comp (fun (i : ι) (x : ℝ) => -(x - ∫ ω, Z i ω ∂P)) fun _ =>
      (measurable_id.sub_const _).neg
  have hc : ((∑ _i : ι, (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal) : ℝ) = n / 4 := by
    simp only [sub_zero, nnNorm_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat, hn]
    ring
  have hexp : Real.exp (-((n : ℝ) * t) ^ 2 / (2 * ((∑ _i : ι, (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : NNReal)
      : ℝ))) = Real.exp (-2 * n * t ^ 2) := by
    rw [hc]
    congr 1
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0]; simp
    · have : (n : ℝ) ≠ 0 := by positivity
      field_simp; ring
  have hdown := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind2
    (s := Finset.univ) (fun i _ => (hsub i).neg) hε
  rw [hexp] at hdown
  have hEq : {ω | (n : ℝ) * t ≤ ∑ i, (P[Z i] - Z i ω)}
      = {ω | (n : ℝ) * t ≤ ∑ i, -(Z i ω - P[Z i])} := by
    ext ω; simp [neg_sub]
  rw [hEq]
  simpa using hdown

private theorem measureReal_empTail_residue_upper {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} (hN : 0 < N) (mres : ℕ) (Z : Fin N → Ω → ℝ) (hZ : ∀ k, AEMeasurable (Z k) P)
    (h01 : ∀ k ω, Z k ω ∈ Set.Icc (0 : ℝ) 1)
    (hind : ∀ b : Fin (mres + 1),
      iIndepFun (fun k : {k : Fin N // residueClass mres k = b} => Z k) P)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ (N : ℝ)⁻¹ * ∑ k, Z k ω - (N : ℝ)⁻¹ * ∑ k, P[Z k]}
      ≤ ((mres : ℝ) + 1) * Real.exp (-2 * (N / (mres + 1) : ℕ) * ε ^ 2) := by
  classical
  set E : Fin (mres + 1) → Set Ω := fun b =>
    {ω | ((Finset.univ.filter fun k : Fin N => residueClass mres k = b).card : ℝ) * ε
      ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin N => residueClass mres k = b), (Z k ω - P[Z k])}
  have hsub : {ω | ε ≤ (N : ℝ)⁻¹ * ∑ k, Z k ω - (N : ℝ)⁻¹ * ∑ k, P[Z k]} ⊆ ⋃ b, E b := by
    intro ω hω
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hdev : (N : ℝ) * ε ≤ ∑ k : Fin N, (Z k ω - P[Z k]) := by
      have h1 : ε ≤ (N : ℝ)⁻¹ * ∑ k, (Z k ω - P[Z k]) := by
        simpa [Finset.sum_sub_distrib, mul_sub] using hω
      rwa [le_inv_mul_iff₀ hN'] at h1
    obtain ⟨b, hb⟩ := exists_class_dev_upper hN (residueClass mres) _ hdev
    exact Set.mem_iUnion.mpr ⟨b, hb⟩
  have hEle : ∀ b, P.real (E b) ≤ Real.exp (-2 * (N / (mres + 1) : ℕ) * ε ^ 2) := fun b => by
    have hcls := measureReal_sum_dev_ge_le P
      (fun k : {k : Fin N // residueClass mres k = b} => Z k) (fun k => hZ k) (hind b)
      (fun k ω => h01 k ω) hε
    have hcard : (Fintype.card {k : Fin N // residueClass mres k = b} : ℝ)
        = ((Finset.univ.filter fun k : Fin N => residueClass mres k = b).card : ℝ) := by
      rw [Fintype.card_subtype]
    have hsum : ∀ ω, ∑ k ∈ Finset.univ.filter (fun k : Fin N => residueClass mres k = b),
          (Z k ω - P[Z k])
        = ∑ k : {k : Fin N // residueClass mres k = b}, (Z k ω - P[Z k]) := fun ω =>
      Finset.sum_subtype _ (fun _ => by simp) (fun k => Z k ω - P[Z k])
    have hEeq : E b = {ω | (Fintype.card {k : Fin N // residueClass mres k = b} : ℝ) * ε
        ≤ ∑ k : {k : Fin N // residueClass mres k = b}, (Z k ω - P[Z k])} := by
      ext ω; simp only [E, Set.mem_ofPred_eq, hsum, hcard]
    rw [hEeq]
    refine hcls.trans (Real.exp_le_exp.mpr ?_)
    have hge : ((N / (mres + 1) : ℕ) : ℝ)
        ≤ Fintype.card {k : Fin N // residueClass mres k = b} := by
      rw [hcard]; exact_mod_cast card_residueClass_ge N mres b
    nlinarith [sq_nonneg ε]
  calc P.real {ω | ε ≤ (N : ℝ)⁻¹ * ∑ k, Z k ω - (N : ℝ)⁻¹ * ∑ k, P[Z k]}
      ≤ P.real (⋃ b, E b) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ b, P.real (E b) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _b : Fin (mres + 1), Real.exp (-2 * (N / (mres + 1) : ℕ) * ε ^ 2) :=
        Finset.sum_le_sum fun b _ => hEle b
    _ = ((mres : ℝ) + 1) * Real.exp (-2 * (N / (mres + 1) : ℕ) * ε ^ 2) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem measureReal_empTail_residue_lower {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} (hN : 0 < N) (mres : ℕ) (Z : Fin N → Ω → ℝ) (hZ : ∀ k, AEMeasurable (Z k) P)
    (h01 : ∀ k ω, Z k ω ∈ Set.Icc (0 : ℝ) 1)
    (hind : ∀ b : Fin (mres + 1),
      iIndepFun (fun k : {k : Fin N // residueClass mres k = b} => Z k) P)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ (N : ℝ)⁻¹ * ∑ k, P[Z k] - (N : ℝ)⁻¹ * ∑ k, Z k ω}
      ≤ ((mres : ℝ) + 1) * Real.exp (-2 * (N / (mres + 1) : ℕ) * ε ^ 2) := by
  classical
  set E : Fin (mres + 1) → Set Ω := fun b =>
    {ω | ((Finset.univ.filter fun k : Fin N => residueClass mres k = b).card : ℝ) * ε
      ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin N => residueClass mres k = b), (P[Z k] - Z k ω)}
  have hsub : {ω | ε ≤ (N : ℝ)⁻¹ * ∑ k, P[Z k] - (N : ℝ)⁻¹ * ∑ k, Z k ω} ⊆ ⋃ b, E b := by
    intro ω hω
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hdev : (N : ℝ) * ε ≤ ∑ k : Fin N, (P[Z k] - Z k ω) := by
      have h1 : ε ≤ (N : ℝ)⁻¹ * ∑ k, (P[Z k] - Z k ω) := by
        simpa [Finset.sum_sub_distrib, mul_sub] using hω
      rwa [le_inv_mul_iff₀ hN'] at h1
    obtain ⟨b, hb⟩ := exists_class_dev_upper hN (residueClass mres) _ hdev
    exact Set.mem_iUnion.mpr ⟨b, hb⟩
  have hEle : ∀ b, P.real (E b) ≤ Real.exp (-2 * (N / (mres + 1) : ℕ) * ε ^ 2) := fun b => by
    have hcls := measureReal_sum_neg_dev_ge_le P
      (fun k : {k : Fin N // residueClass mres k = b} => Z k) (fun k => hZ k) (hind b)
      (fun k ω => h01 k ω) hε
    have hcard : (Fintype.card {k : Fin N // residueClass mres k = b} : ℝ)
        = ((Finset.univ.filter fun k : Fin N => residueClass mres k = b).card : ℝ) := by
      rw [Fintype.card_subtype]
    have hsum : ∀ ω, ∑ k ∈ Finset.univ.filter (fun k : Fin N => residueClass mres k = b),
          (P[Z k] - Z k ω)
        = ∑ k : {k : Fin N // residueClass mres k = b}, (P[Z k] - Z k ω) := fun ω =>
      Finset.sum_subtype _ (fun _ => by simp) (fun k => P[Z k] - Z k ω)
    have hEeq : E b = {ω | (Fintype.card {k : Fin N // residueClass mres k = b} : ℝ) * ε
        ≤ ∑ k : {k : Fin N // residueClass mres k = b}, (P[Z k] - Z k ω)} := by
      ext ω; simp only [E, Set.mem_ofPred_eq, hsum, hcard]
    rw [hEeq]
    refine hcls.trans (Real.exp_le_exp.mpr ?_)
    have hge : ((N / (mres + 1) : ℕ) : ℝ)
        ≤ Fintype.card {k : Fin N // residueClass mres k = b} := by
      rw [hcard]; exact_mod_cast card_residueClass_ge N mres b
    nlinarith [sq_nonneg ε]
  calc P.real {ω | ε ≤ (N : ℝ)⁻¹ * ∑ k, P[Z k] - (N : ℝ)⁻¹ * ∑ k, Z k ω}
      ≤ P.real (⋃ b, E b) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ b, P.real (E b) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _b : Fin (mres + 1), Real.exp (-2 * (N / (mres + 1) : ℕ) * ε ^ 2) :=
        Finset.sum_le_sum fun b _ => hEle b
    _ = ((mres : ℝ) + 1) * Real.exp (-2 * (N / (mres + 1) : ℕ) * ε ^ 2) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Single-index upper-tail Hoeffding bound across `mres + 1` residue classes**
(`measure_empTailAvg_sub_mean_ge_le`). -/
theorem measure_empTailAvg_sub_mean_ge_le {P : Measure Ω} [IsProbabilityMeasure P]
    {N M : ℕ} (hN : 0 < N) (mres : ℕ) (I : Fin N → Fin M → Ω → ℝ) (j : Fin M)
    (hI : ∀ k, AEMeasurable (I k j) P) (h01 : ∀ k ω, I k j ω ∈ Set.Icc (0 : ℝ) 1)
    (hind : ∀ b : Fin (mres + 1),
      iIndepFun (fun k : {k : Fin N // residueClass mres k = b} => I k j) P)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P {ω | ε ≤ empTailAvg I ω j - meanTailAvg P I j}
      ≤ ENNReal.ofReal (((mres : ℝ) + 1) * Real.exp (-2 * (N / (mres + 1) : ℕ) * ε ^ 2)) :=
  measure_le_ofReal_of_measureReal_le
    (measureReal_empTail_residue_upper hN mres (fun k => I k j) hI h01 hind hε)

/-- **Single-index lower-tail Hoeffding bound across `mres + 1` residue classes**
(`measure_mean_sub_empTailAvg_ge_le`). -/
theorem measure_mean_sub_empTailAvg_ge_le {P : Measure Ω} [IsProbabilityMeasure P]
    {N M : ℕ} (hN : 0 < N) (mres : ℕ) (I : Fin N → Fin M → Ω → ℝ) (j : Fin M)
    (hI : ∀ k, AEMeasurable (I k j) P) (h01 : ∀ k ω, I k j ω ∈ Set.Icc (0 : ℝ) 1)
    (hind : ∀ b : Fin (mres + 1),
      iIndepFun (fun k : {k : Fin N // residueClass mres k = b} => I k j) P)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P {ω | ε ≤ meanTailAvg P I j - empTailAvg I ω j}
      ≤ ENNReal.ofReal (((mres : ℝ) + 1) * Real.exp (-2 * (N / (mres + 1) : ℕ) * ε ^ 2)) :=
  measure_le_ofReal_of_measureReal_le
    (measureReal_empTail_residue_lower hN mres (fun k => I k j) hI h01 hind hε)

/-- **Finite-grid two-sided Hoeffding union bound across `mres + 1` residue classes**
(`measure_sup_empTail_sub_gt_le`): for `N` `[0, 1]`-valued random variables at each of `M` grid
points, independent within each residue class modulo `mres + 1`,
`P {ω | ∃ j : Fin M, ε < |empTailAvg I ω j - trueTail j|}` is at most
`ofReal (2 * M * (mres + 1) * exp (-2 * ⌊N / (mres + 1)⌋ * ε²))`. -/
theorem measure_sup_empTail_sub_gt_le {P : Measure Ω} [IsProbabilityMeasure P]
    {N M : ℕ} (hN : 0 < N) (mres : ℕ) (I : Fin N → Fin M → Ω → ℝ)
    (hI : ∀ k j, AEMeasurable (I k j) P) (h01 : ∀ k j ω, I k j ω ∈ Set.Icc (0 : ℝ) 1)
    (hind : ∀ (j : Fin M) (b : Fin (mres + 1)),
      iIndepFun (fun k : {k : Fin N // residueClass mres k = b} => I k j) P)
    {trueTail : Fin M → ℝ} (htrue : ∀ j, trueTail j = meanTailAvg P I j)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P {ω | ∃ j : Fin M, ε < |empTailAvg I ω j - trueTail j|}
      ≤ ENNReal.ofReal
          (2 * (M : ℝ) * ((mres : ℝ) + 1) * Real.exp (-2 * (N / (mres + 1) : ℕ) * ε ^ 2)) := by
  refine measure_le_ofReal_of_measureReal_le ?_
  have hsub : {ω | ∃ j : Fin M, ε < |empTailAvg I ω j - trueTail j|}
      ⊆ ⋃ j : Fin M, ({ω | ε ≤ empTailAvg I ω j - meanTailAvg P I j}
          ∪ {ω | ε ≤ meanTailAvg P I j - empTailAvg I ω j}) := by
    intro ω ⟨j, hj⟩
    rw [htrue j] at hj
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    rcases le_abs'.mp hj.le with h | h
    · exact Or.inr (show ε ≤ meanTailAvg P I j - empTailAvg I ω j by linarith)
    · exact Or.inl h
  calc P.real {ω | ∃ j : Fin M, ε < |empTailAvg I ω j - trueTail j|}
      ≤ P.real (⋃ j : Fin M, ({ω | ε ≤ empTailAvg I ω j - meanTailAvg P I j}
          ∪ {ω | ε ≤ meanTailAvg P I j - empTailAvg I ω j})) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ j : Fin M, P.real ({ω | ε ≤ empTailAvg I ω j - meanTailAvg P I j}
          ∪ {ω | ε ≤ meanTailAvg P I j - empTailAvg I ω j}) :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ j : Fin M, (P.real {ω | ε ≤ empTailAvg I ω j - meanTailAvg P I j}
          + P.real {ω | ε ≤ meanTailAvg P I j - empTailAvg I ω j}) :=
        Finset.sum_le_sum fun j _ => measureReal_union_le _ _
    _ ≤ ∑ _j : Fin M, (2 * ((mres : ℝ) + 1) * Real.exp (-2 * (N / (mres + 1) : ℕ) * ε ^ 2)) :=
        Finset.sum_le_sum fun j _ => by
          have h1 : P.real {ω | ε ≤ empTailAvg I ω j - meanTailAvg P I j}
              ≤ ((mres : ℝ) + 1) * Real.exp (-2 * (N / (mres + 1) : ℕ) * ε ^ 2) :=
            measureReal_empTail_residue_upper hN mres (fun k => I k j)
              (fun k => hI k j) (fun k => h01 k j) (hind j) hε
          have h2 : P.real {ω | ε ≤ meanTailAvg P I j - empTailAvg I ω j}
              ≤ ((mres : ℝ) + 1) * Real.exp (-2 * (N / (mres + 1) : ℕ) * ε ^ 2) :=
            measureReal_empTail_residue_lower hN mres (fun k => I k j)
              (fun k => hI k j) (fun k => h01 k j) (hind j) hε
          linarith
    _ = 2 * (M : ℝ) * ((mres : ℝ) + 1) * Real.exp (-2 * (N / (mres + 1) : ℕ) * ε ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **Sharpened one-sided + reference-point Hoeffding union bound**
(`measure_oneSided_empTail_gt_le`): bounds the `M` lower-tail deviations on `empTailAvg` plus the
single upper-tail deviation at `j_ref`, cutting the union factor from `2 M` to `M + 1`. -/
theorem measure_oneSided_empTail_gt_le {P : Measure Ω} [IsProbabilityMeasure P]
    {N M : ℕ} (hN : 0 < N) (mres : ℕ) (I : Fin N → Fin M → Ω → ℝ)
    (hI : ∀ k j, AEMeasurable (I k j) P) (h01 : ∀ k j ω, I k j ω ∈ Set.Icc (0 : ℝ) 1)
    (hind : ∀ (j : Fin M) (b : Fin (mres + 1)),
      iIndepFun (fun k : {k : Fin N // residueClass mres k = b} => I k j) P)
    {trueTail : Fin M → ℝ} (htrue : ∀ j, trueTail j = meanTailAvg P I j)
    (j_ref : Fin M) {ε : ℝ} (hε : 0 ≤ ε) :
    P {ω | (∃ j : Fin M, ε < trueTail j - empTailAvg I ω j)
        ∨ ε < empTailAvg I ω j_ref - trueTail j_ref}
      ≤ ENNReal.ofReal
          (((M : ℝ) + 1) * ((mres : ℝ) + 1) * Real.exp (-2 * (N / (mres + 1) : ℕ) * ε ^ 2)) := by
  refine measure_le_ofReal_of_measureReal_le ?_
  have hsub : {ω | (∃ j : Fin M, ε < trueTail j - empTailAvg I ω j)
        ∨ ε < empTailAvg I ω j_ref - trueTail j_ref}
      ⊆ (⋃ j : Fin M, {ω | ε ≤ meanTailAvg P I j - empTailAvg I ω j})
          ∪ {ω | ε ≤ empTailAvg I ω j_ref - meanTailAvg P I j_ref} := by
    intro ω hω
    rcases hω with ⟨j, hj⟩ | hj
    · rw [htrue j] at hj
      exact Or.inl (Set.mem_iUnion.mpr ⟨j, hj.le⟩)
    · rw [htrue j_ref] at hj
      exact Or.inr hj.le
  have hup := measureReal_empTail_residue_upper hN mres (fun k => I k j_ref)
    (fun k => hI k j_ref) (fun k => h01 k j_ref) (hind j_ref) hε
  calc P.real {ω | (∃ j : Fin M, ε < trueTail j - empTailAvg I ω j)
          ∨ ε < empTailAvg I ω j_ref - trueTail j_ref}
      ≤ P.real ((⋃ j : Fin M, {ω | ε ≤ meanTailAvg P I j - empTailAvg I ω j})
          ∪ {ω | ε ≤ empTailAvg I ω j_ref - meanTailAvg P I j_ref}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ P.real (⋃ j : Fin M, {ω | ε ≤ meanTailAvg P I j - empTailAvg I ω j})
          + P.real {ω | ε ≤ empTailAvg I ω j_ref - meanTailAvg P I j_ref} :=
        measureReal_union_le _ _
    _ ≤ (∑ j : Fin M, P.real {ω | ε ≤ meanTailAvg P I j - empTailAvg I ω j})
          + P.real {ω | ε ≤ empTailAvg I ω j_ref - meanTailAvg P I j_ref} :=
        add_le_add (measureReal_iUnion_fintype_le _) le_rfl
    _ ≤ (∑ _j : Fin M, ((mres : ℝ) + 1) * Real.exp (-2 * (N / (mres + 1) : ℕ) * ε ^ 2))
          + ((mres : ℝ) + 1) * Real.exp (-2 * (N / (mres + 1) : ℕ) * ε ^ 2) :=
        add_le_add (Finset.sum_le_sum fun j _ =>
          measureReal_empTail_residue_lower hN mres (fun k => I k j)
            (fun k => hI k j) (fun k => h01 k j) (hind j) hε) hup
    _ = ((M : ℝ) + 1) * ((mres : ℝ) + 1) * Real.exp (-2 * (N / (mres + 1) : ℕ) * ε ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **Combined one-sided Epoch ERM + Hoeffding excess-risk bound (`∫⁻`)**
(`lintegral_erm_empTail_le`): for `J_true ω j = pen ω j + wTail * trueTail j` and
`J_emp ω j = pen ω j + wTail * empTailAvg I ω j` with `0 ≤ wTail`, the `∫⁻` excess risk of any
hysteresis-approximate empirical minimizer `g_hat` over a reference grid index `j_ref` is at most
`ofReal (hyst + 2 * wTail * ε + M_cap * ((M + 1) * (mres + 1) * exp (-2 ⌊N/(mres+1)⌋ ε²)))`. -/
theorem lintegral_erm_empTail_le {P : Measure Ω} [IsProbabilityMeasure P]
    {N M : ℕ} (hN : 0 < N) (mres : ℕ) (I : Fin N → Fin M → Ω → ℝ)
    (hI : ∀ k j, AEMeasurable (I k j) P) (h01 : ∀ k j ω, I k j ω ∈ Set.Icc (0 : ℝ) 1)
    (hind : ∀ (j : Fin M) (b : Fin (mres + 1)),
      iIndepFun (fun k : {k : Fin N // residueClass mres k = b} => I k j) P)
    {trueTail : Fin M → ℝ} (htrue : ∀ j, trueTail j = meanTailAvg P I j)
    (pen : Ω → Fin M → ℝ) {wTail hyst ε M_cap : ℝ}
    (hw : 0 ≤ wTail) (hhyst : 0 ≤ hyst) (hε : 0 ≤ ε) (hM : 0 ≤ M_cap)
    (g_hat : Ω → Fin M) (j_ref : Fin M)
    (hopt : ∀ ω, pen ω (g_hat ω) + wTail * empTailAvg I ω (g_hat ω)
      ≤ pen ω j_ref + wTail * empTailAvg I ω j_ref + hyst)
    (hbound : ∀ ω j, 0 ≤ pen ω j + wTail * trueTail j ∧ pen ω j + wTail * trueTail j ≤ M_cap) :
    ∫⁻ ω, ENNReal.ofReal (pen ω (g_hat ω) + wTail * trueTail (g_hat ω)) ∂P
      ≤ (∫⁻ ω, ENNReal.ofReal (pen ω j_ref + wTail * trueTail j_ref) ∂P)
        + ENNReal.ofReal (hyst + 2 * (wTail * ε)
            + M_cap * (((M : ℝ) + 1) * ((mres : ℝ) + 1)
                * Real.exp (-2 * (N / (mres + 1) : ℕ) * ε ^ 2))) := by
  have hp0 : 0 ≤ ((M : ℝ) + 1) * ((mres : ℝ) + 1)
      * Real.exp (-2 * (N / (mres + 1) : ℕ) * ε ^ 2) := by positivity
  refine lintegral_erm_trueObj_le_of_oneSided
    (J_true := fun ω j => pen ω j + wTail * trueTail j)
    (J_emp := fun ω j => pen ω j + wTail * empTailAvg I ω j)
    (i_ref := fun _ => j_ref) hhyst (mul_nonneg hw hε) hM hp0 hopt hbound ?_
  refine (measure_mono fun ω h => ?_).trans
    (measure_oneSided_empTail_gt_le hN mres I hI h01 hind htrue j_ref hε)
  rcases h with ⟨j, hj⟩ | hj
  · have hlt : wTail * ε < wTail * (trueTail j - empTailAvg I ω j) := by linarith
    rcases eq_or_lt_of_le hw with rfl | hwpos
    · simp at hlt
    · exact Or.inl ⟨j, lt_of_mul_lt_mul_left hlt hw⟩
  · have hlt : wTail * ε < wTail * (empTailAvg I ω j_ref - trueTail j_ref) := by linarith
    rcases eq_or_lt_of_le hw with rfl | hwpos
    · simp at hlt
    · exact Or.inr (lt_of_mul_lt_mul_left hlt hw)

/-- **Combined one-sided Epoch ERM + Hoeffding excess-risk bound (`∫`)**
(`integral_erm_empTail_le`): Bochner-integral counterpart of `lintegral_erm_empTail_le`. -/
theorem integral_erm_empTail_le {P : Measure Ω} [IsProbabilityMeasure P]
    {N M : ℕ} (hN : 0 < N) (mres : ℕ) (I : Fin N → Fin M → Ω → ℝ)
    (hI : ∀ k j, AEMeasurable (I k j) P) (h01 : ∀ k j ω, I k j ω ∈ Set.Icc (0 : ℝ) 1)
    (hind : ∀ (j : Fin M) (b : Fin (mres + 1)),
      iIndepFun (fun k : {k : Fin N // residueClass mres k = b} => I k j) P)
    {trueTail : Fin M → ℝ} (htrue : ∀ j, trueTail j = meanTailAvg P I j)
    (pen : Ω → Fin M → ℝ) {wTail hyst ε M_cap : ℝ}
    (hw : 0 ≤ wTail) (hhyst : 0 ≤ hyst) (hε : 0 ≤ ε) (hM : 0 ≤ M_cap)
    (g_hat : Ω → Fin M) (j_ref : Fin M)
    (hghat_int : Integrable (fun ω => pen ω (g_hat ω) + wTail * trueTail (g_hat ω)) P)
    (href_int : Integrable (fun ω => pen ω j_ref + wTail * trueTail j_ref) P)
    (hopt : ∀ ω, pen ω (g_hat ω) + wTail * empTailAvg I ω (g_hat ω)
      ≤ pen ω j_ref + wTail * empTailAvg I ω j_ref + hyst)
    (hbound : ∀ ω j, 0 ≤ pen ω j + wTail * trueTail j ∧ pen ω j + wTail * trueTail j ≤ M_cap) :
    ∫ ω, (pen ω (g_hat ω) + wTail * trueTail (g_hat ω)) ∂P
      ≤ (∫ ω, (pen ω j_ref + wTail * trueTail j_ref) ∂P) + hyst + 2 * (wTail * ε)
        + M_cap * (((M : ℝ) + 1) * ((mres : ℝ) + 1)
            * Real.exp (-2 * (N / (mres + 1) : ℕ) * ε ^ 2)) := by
  have hp0 : 0 ≤ ((M : ℝ) + 1) * ((mres : ℝ) + 1)
      * Real.exp (-2 * (N / (mres + 1) : ℕ) * ε ^ 2) := by positivity
  refine integral_erm_trueObj_le_of_oneSided
    (J_true := fun ω j => pen ω j + wTail * trueTail j)
    (J_emp := fun ω j => pen ω j + wTail * empTailAvg I ω j)
    (i_ref := fun _ => j_ref) hhyst (mul_nonneg hw hε) hM hp0 hghat_int href_int hopt hbound ?_
  refine (measure_mono fun ω h => ?_).trans
    (measure_oneSided_empTail_gt_le hN mres I hI h01 hind htrue j_ref hε)
  rcases h with ⟨j, hj⟩ | hj
  · have hlt : wTail * ε < wTail * (trueTail j - empTailAvg I ω j) := by linarith
    rcases eq_or_lt_of_le hw with rfl | hwpos
    · simp at hlt
    · exact Or.inl ⟨j, lt_of_mul_lt_mul_left hlt hw⟩
  · have hlt : wTail * ε < wTail * (empTailAvg I ω j_ref - trueTail j_ref) := by linarith
    rcases eq_or_lt_of_le hw with rfl | hwpos
    · simp at hlt
    · exact Or.inr (lt_of_mul_lt_mul_left hlt hw)

/-! ### Uniform fine grid and discretization bounds -/

/-- **Uniform fine grid** (`uniformGrid`): `M + 1` equally spaced buffer levels from `0` to
`maxLat`, with uniform step `maxLat / M`. -/
def uniformGrid (maxLat : ℝ) (M : ℕ) (j : Fin (M + 1)) : ℝ :=
  (j : ℝ) / (M : ℝ) * maxLat

/-- The bottom point of `uniformGrid maxLat M` is `0`. -/
theorem uniformGrid_zero (maxLat : ℝ) (M : ℕ) : uniformGrid maxLat M 0 = 0 := by
  simp [uniformGrid]

/-- For `M > 0`, the top point of `uniformGrid maxLat M` is `maxLat`. -/
theorem uniformGrid_last {maxLat : ℝ} {M : ℕ} (hM : 0 < M) :
    uniformGrid maxLat M (Fin.last M) = maxLat := by
  have hM' : (M : ℝ) ≠ 0 := by positivity
  unfold uniformGrid
  simp only [Fin.val_last]
  field_simp [hM']

/-- For `0 ≤ maxLat`, `uniformGrid maxLat M` is monotone. -/
theorem uniformGrid_mono {maxLat : ℝ} (hmax : 0 ≤ maxLat) (M : ℕ) :
    Monotone (uniformGrid maxLat M) := by
  intro i j hij
  unfold uniformGrid
  have hle : (i : ℝ) ≤ j := by exact_mod_cast hij
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle (Nat.cast_nonneg M)) hmax

/-- Every consecutive step of `uniformGrid maxLat M` equals `maxLat / M` when `M > 0`. -/
theorem uniformGrid_step {maxLat : ℝ} {M : ℕ} (hM : 0 < M) (i : Fin M) :
    uniformGrid maxLat M i.succ - uniformGrid maxLat M i.castSucc = maxLat / (M : ℝ) := by
  have hM' : (M : ℝ) ≠ 0 := by positivity
  unfold uniformGrid
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  field_simp [hM']
  ring

/-- **Uniform fine-grid discretization bound for `coupledGridOpt`**
(`coupledObj_coupledGridOpt_uniformGrid_le`): for any `0 < M`, `0 ≤ maxLat`, antitone speaker
curves `D r` on `[0, maxLat]`, and any level vector `L` in `[0, maxLat]`,
`coupledObj R c L_tgt D (coupledGridOpt c L_tgt (uniformGrid maxLat M) D)` is within
`gridDiscErr c L_tgt maxLat (maxLat / M)` of `coupledObj R c L_tgt D L`. -/
theorem coupledObj_coupledGridOpt_uniformGrid_le {R M : ℕ} (hM : 0 < M) (c : Weights) (L_tgt : ℝ)
    {maxLat : ℝ} (hmax : 0 ≤ maxLat) {D : Fin R → ℝ → ℝ}
    (hD : ∀ r, AntitoneOn (D r) (Set.Icc 0 maxLat)) (L : Fin R → ℝ)
    (hL : ∀ r, 0 ≤ L r ∧ L r ≤ maxLat) :
    coupledObj R c L_tgt D (coupledGridOpt c L_tgt (uniformGrid maxLat M) D)
      ≤ coupledObj R c L_tgt D L + gridDiscErr c L_tgt maxLat (maxLat / (M : ℝ)) := by
  have h0 : uniformGrid maxLat M 0 = 0 := uniformGrid_zero maxLat M
  have h1 : uniformGrid maxLat M (Fin.last M) = maxLat := uniformGrid_last hM
  have hstep : ∀ i : Fin M,
      uniformGrid maxLat M i.succ - uniformGrid maxLat M i.castSucc ≤ maxLat / (M : ℝ) :=
    fun i => (uniformGrid_step hM i).le
  have h := coupledObj_coupledGridOpt_le c L_tgt (uniformGrid_mono hmax M)
    (by positivity : 0 ≤ maxLat / (M : ℝ)) hstep
    (by simpa only [h0, h1] using hD) L (fun r => by simpa only [h0, h1] using hL r)
  simpa only [h1] using h

/-- **Uniform fine-grid discretization bound at a common level** (`exists_uniformGrid_const_le`):
for any common target level `L₀ ∈ [0, maxLat]` and antitone speaker curves `D r` on `[0, maxLat]`,
some grid point `j : Fin (M + 1)` satisfies
`coupledObj R c L_tgt D (fun _ => uniformGrid maxLat M j)` is at most
`coupledObj R c L_tgt D (fun _ => L₀) + levelSlopeBound c L_tgt maxLat * (maxLat / M)`
(with zero synchronization discretization cost because `varFin = 0` at every common level). -/
theorem exists_uniformGrid_const_le {R M : ℕ} (hM : 0 < M) (c : Weights) (L_tgt : ℝ)
    {maxLat L₀ : ℝ} (hmax : 0 ≤ maxLat) (hL0 : 0 ≤ L₀) (hL1 : L₀ ≤ maxLat)
    {D : Fin R → ℝ → ℝ} (hD : ∀ r, AntitoneOn (D r) (Set.Icc 0 maxLat)) :
    ∃ j : Fin (M + 1),
      coupledObj R c L_tgt D (fun _ => uniformGrid maxLat M j)
        ≤ coupledObj R c L_tgt D (fun _ => L₀)
          + levelSlopeBound c L_tgt maxLat * (maxLat / (M : ℝ)) := by
  have hΔ0 : 0 ≤ maxLat / (M : ℝ) := by positivity
  have h0 : uniformGrid maxLat M 0 = 0 := uniformGrid_zero maxLat M
  have h1 : uniformGrid maxLat M (Fin.last M) = maxLat := uniformGrid_last hM
  obtain ⟨a, b, ha, hb, hab⟩ := exists_bracket hΔ0
    (fun i => (uniformGrid_step hM i).le) (h0.symm ▸ hL0) (h1.symm ▸ hL1)
  refine ⟨b, ?_⟩
  have hb_top : uniformGrid maxLat M b ≤ maxLat :=
    (uniformGrid_mono hmax M (Fin.le_last b)).trans_eq h1
  have hb_step : uniformGrid maxLat M b - L₀ ≤ maxLat / (M : ℝ) := by linarith
  have hpen : levelPenalty c L_tgt (uniformGrid maxLat M b)
      ≤ levelPenalty c L_tgt L₀ + levelSlopeBound c L_tgt maxLat * (maxLat / (M : ℝ)) :=
    (levelPenalty_le_add c L_tgt hb hb_top).trans
      (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hb_step (levelSlopeBound_nonneg c L_tgt maxLat)))
  have hvar0 : ∀ x : ℝ, varFin (fun _ : Fin R => x) = 0 := fun x => by
    rcases Nat.eq_zero_or_pos R with rfl | hR
    · simp [varFin]
    · have hR' : (R : ℝ) ≠ 0 := by positivity
      have hmean : meanFin (fun _ : Fin R => x) = x := by
        unfold meanFin
        simp [Finset.sum_const, nsmul_eq_mul, hR']
      unfold varFin; simp [hmean]
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · have hnn : 0 ≤ levelSlopeBound c L_tgt maxLat * (maxLat / (M : ℝ)) :=
      mul_nonneg (levelSlopeBound_nonneg c L_tgt maxLat) hΔ0
    simp [coupledObj, varFin, hnn]
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  unfold coupledObj
  rw [hvar0, hvar0, mul_zero, zero_add, zero_add]
  have hsum : ∑ r : Fin R, (levelPenalty c L_tgt (uniformGrid maxLat M b)
        + D r (uniformGrid maxLat M b))
      ≤ ∑ r : Fin R, ((levelPenalty c L_tgt L₀ + D r L₀)
        + levelSlopeBound c L_tgt maxLat * (maxLat / (M : ℝ))) :=
    Finset.sum_le_sum fun r _ => by
      have hDr : D r (uniformGrid maxLat M b) ≤ D r L₀ :=
        hD r ⟨hL0, hL1⟩ ⟨le_trans hL0 hb, hb_top⟩ hb
      linarith
  calc (R : ℝ)⁻¹ * ∑ r : Fin R, (levelPenalty c L_tgt (uniformGrid maxLat M b)
          + D r (uniformGrid maxLat M b))
      ≤ (R : ℝ)⁻¹ * ∑ r : Fin R, ((levelPenalty c L_tgt L₀ + D r L₀)
          + levelSlopeBound c L_tgt maxLat * (maxLat / (M : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (R : ℝ)⁻¹ * ∑ r : Fin R, (levelPenalty c L_tgt L₀ + D r L₀)
          + levelSlopeBound c L_tgt maxLat * (maxLat / (M : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_add]
        congr 1
        field_simp [hR'.ne']

end EpochErm

end Unisono.Solutions.Optimal.V2

end

@[expose] public section

namespace Unisono.Solutions.Optimal.V2

/-- Computable rational uniform fine grid `j / M * maxLat` matching `uniformGrid`. -/
def uniformGridRat (maxLat : ℚ) (M : ℕ) (j : Fin (M + 1)) : ℚ :=
  (j : ℚ) / (M : ℚ) * maxLat

/-- `uniformGrid (maxLat : ℝ) M` agrees pointwise with `uniformGridRat maxLat M`. -/
theorem uniformGrid_eq_rat (maxLat : ℚ) (M : ℕ) (j : Fin (M + 1)) :
    uniformGrid (maxLat : ℝ) M j = (uniformGridRat maxLat M j : ℝ) := by
  simp [uniformGrid, uniformGridRat]

end Unisono.Solutions.Optimal.V2

end
