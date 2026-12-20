/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Spec.Held
public import Unisono.Spec.Skips
public import Unisono.Spec.ShiftCost

@[expose] public noncomputable section

namespace Unisono.Spec

open scoped ENNReal NNReal
open Filter Topology

variable {H : Type} {R : ℕ}

/-- One if the playback never plays frame `n`, zero if it plays it. -/
def unplayedAt (plays : ℕ → Option ℝ) (n : ℕ) : ℕ := by
  classical
  exact if PlaysFrame plays n then 0 else 1

theorem unplayedAt_of {plays : ℕ → Option ℝ} {n : ℕ} (h : PlaysFrame plays n) :
    unplayedAt plays n = 0 := by
  classical
  unfold unplayedAt
  rw [ite_eq_left h]

theorem unplayedAt_of_not {plays : ℕ → Option ℝ} {n : ℕ} (h : ¬ PlaysFrame plays n) :
    unplayedAt plays n = 1 := by
  classical
  unfold unplayedAt
  rw [ite_eq_right h]

/-- The frames among the first `N` that are never played, counted one by
one. -/
theorem neverPlayed_eq_sum (plays : ℕ → Option ℝ) (N : ℕ) :
    neverPlayed plays N = ∑ n ∈ Finset.range N, unplayedAt plays n := by
  classical
  unfold neverPlayed
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases h : PlaysFrame plays n
  · rw [unplayedAt_of h]
    simp [h]
  · rw [unplayedAt_of_not h]
    simp [h]

/-- A speaker plays a frame at some time exactly when a step of continuous
playback passes the frame. -/
theorem playTime_isSome_iff (out : ℕ → Time) (plays : ℕ → Option ℝ) (n : ℕ) :
    (playTime out plays n).isSome ↔ PlaysFrame plays n := by
  classical
  unfold playTime
  split_ifs with h
  · obtain ⟨x, y, hx, hy, -⟩ := Nat.find_spec h
    rw [hx, hy]
    exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun hs => absurd hs (by simp), fun hp => absurd hp h⟩

/-- The positive part of a sum is at most the sum of the positive parts. -/
theorem ofReal_sum_le {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    ENNReal.ofReal (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ENNReal.ofReal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl ih)

/-- What a shift `x` of the speakers' play times costs at one frame through
speaker `r`, for weights `c`: `c.tracking` times the square of the speaker's
shift, plus `c.sync` times the mean, over the speakers, of the square of the
difference between its shift and theirs. It is what the frame's cost can
fall by, times the number of speakers, when speaker `r` does not play the
frame. -/
def speakerShiftCost (c : Weights) (x : Fin R → ℝ) (r : Fin R) : ℝ :=
  (c.tracking : ℝ) * x r ^ 2 + (c.sync : ℝ) * ((∑ r', (x r - x r') ^ 2) / R)

theorem speakerShiftCost_nonneg (c : Weights) (x : Fin R → ℝ) (r : Fin R) :
    0 ≤ speakerShiftCost c x r := by
  unfold speakerShiftCost
  have h1 : 0 ≤ (∑ r', (x r - x r') ^ 2) / (R : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg R)
  have hs : (0 : ℝ) ≤ c.sync := c.sync.coe_nonneg
  have ht : (0 : ℝ) ≤ c.tracking := c.tracking.coe_nonneg
  positivity

/-- **Two speakers in the two worlds.** If both play the frame, the squares
of the differences of their play times in the two worlds add up to at least
twice the square of the difference of their half shifts. -/
theorem World.pairCost_add_ge (w w' : World H R) (plays : Fin R → ℕ → Option ℝ)
    (x : Fin R → ℝ) (n : ℕ)
    (hshift : ∀ r, w'.playTime plays r n = (w.playTime plays r n).map (· + 2 * x r))
    (a b : Fin R) :
    ENNReal.ofReal (2 * (x a - x b) ^ 2
        - 2 * ((unplayedAt (plays a) n : ℝ) + unplayedAt (plays b) n) * (x a - x b) ^ 2)
      ≤ w.pairCost plays a b n + w'.pairCost plays a b n := by
  have hsq : 0 ≤ (x a - x b) ^ 2 := sq_nonneg _
  by_cases ha : PlaysFrame (plays a) n
  · by_cases hb : PlaysFrame (plays b) n
    · have hsa : (w.playTime plays a n).isSome :=
        (playTime_isSome_iff (w.speaker a).out (plays a) n).mpr ha
      have hsb : (w.playTime plays b n).isSome :=
        (playTime_isSome_iff (w.speaker b).out (plays b) n).mpr hb
      obtain ⟨ta, hta⟩ := Option.isSome_iff_exists.mp hsa
      obtain ⟨tb, htb⟩ := Option.isSome_iff_exists.mp hsb
      have e1 : w.pairCost plays a b n = ENNReal.ofReal ((ta - tb) ^ 2) := by
        simp only [World.pairCost, hta, htb]
      have e2 : w'.pairCost plays a b n
          = ENNReal.ofReal ((ta + 2 * x a - (tb + 2 * x b)) ^ 2) := by
        simp only [World.pairCost, hshift, hta, htb, Option.map_some]
      rw [e1, e2, unplayedAt_of ha, unplayedAt_of hb,
        ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      push_cast
      nlinarith [sq_nonneg (ta - tb + (x a - x b))]
    · rw [unplayedAt_of ha, unplayedAt_of_not hb]
      have hle : 2 * (x a - x b) ^ 2
          - 2 * (((0 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) * (x a - x b) ^ 2 ≤ 0 := by
        push_cast
        linarith
      rw [ENNReal.ofReal_of_nonpos hle]
      exact zero_le
  · rw [unplayedAt_of_not ha]
    have hub : (0 : ℝ) ≤ unplayedAt (plays b) n := Nat.cast_nonneg _
    have hle : 2 * (x a - x b) ^ 2
        - 2 * (((1 : ℕ) : ℝ) + unplayedAt (plays b) n) * (x a - x b) ^ 2 ≤ 0 := by
      push_cast
      nlinarith
    rw [ENNReal.ofReal_of_nonpos hle]
    exact zero_le

/-- **One speaker in the two worlds.** If it plays the frame, the squares of
its tracking errors in the two worlds add up to at least twice the square of
its half shift. -/
theorem World.trackingAt_add_ge (w w' : World H R) (plays : Fin R → ℕ → Option ℝ)
    (x : Fin R → ℝ) (n : ℕ) (hsrc : w'.source = w.source) (htgt : w'.target = w.target)
    (hshift : ∀ r, w'.playTime plays r n = (w.playTime plays r n).map (· + 2 * x r))
    (r : Fin R) :
    ENNReal.ofReal (2 * x r ^ 2 - 2 * (unplayedAt (plays r) n : ℝ) * x r ^ 2)
      ≤ w.trackingAt plays r n + w'.trackingAt plays r n := by
  by_cases hr : PlaysFrame (plays r) n
  · have hs : (w.playTime plays r n).isSome :=
      (playTime_isSome_iff (w.speaker r).out (plays r) n).mpr hr
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hs
    have e1 : w.trackingAt plays r n
        = ENNReal.ofReal ((t - w.source.capture n - w.target n) ^ 2) := by
      simp [World.trackingAt, World.latency, ht]
    have e2 : w'.trackingAt plays r n
        = ENNReal.ofReal ((t + 2 * x r - w.source.capture n - w.target n) ^ 2) := by
      simp [World.trackingAt, World.latency, hshift, ht, hsrc, htgt]
    rw [e1, e2, unplayedAt_of hr, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    nlinarith [sq_nonneg (t - w.source.capture n - w.target n + x r)]
  · rw [unplayedAt_of_not hr]
    have hle : 2 * x r ^ 2 - 2 * ((1 : ℕ) : ℝ) * x r ^ 2 ≤ 0 := by
      push_cast
      linarith
    rw [ENNReal.ofReal_of_nonpos hle]
    exact zero_le

/-- **One frame in the two worlds.** Let the same playback run in two worlds
with the same source and targets, in the second of which every speaker `r`
plays each frame `2 * x r` later. The weighted synchronization and tracking
of a frame in the two worlds add up to at least twice the cost of the shift
`x`, minus twice `speakerShiftCost c x r / R` for each speaker `r` that does
not play the frame. -/
theorem World.frame_add_ge (w w' : World H R) (plays : Fin R → ℕ → Option ℝ) (c : Weights)
    (hR : 0 < R) (x : Fin R → ℝ) (n : ℕ) (hsrc : w'.source = w.source)
    (htgt : w'.target = w.target)
    (hshift : ∀ r, w'.playTime plays r n = (w.playTime plays r n).map (· + 2 * x r)) :
    ENNReal.ofReal (2 * shiftCost c x
        - 2 * ∑ r, (unplayedAt (plays r) n : ℝ) * (speakerShiftCost c x r / R))
      ≤ (c.sync : ℝ≥0∞) * (w.syncCost plays n + w'.syncCost plays n)
        + (c.tracking : ℝ≥0∞) * (w.trackingCost plays n + w'.trackingCost plays n) := by
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  have hR0 : (R : ℝ) ≠ 0 := hRpos.ne'
  let u : Fin R → ℝ := fun r => unplayedAt (plays r) n
  -- The sums of the real lower bounds.
  have hD := sum_pairs_sq_eq_var hR x
  have hU : ∑ p ∈ Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2),
        (u p.1 + u p.2) * (x p.1 - x p.2) ^ 2
      = ∑ a, u a * ∑ b, (x a - x b) ^ 2 := by
    have h2 := two_mul_sum_pairs (fun a b => (u a + u b) * (x a - x b) ^ 2)
      (fun a b => by ring) (fun a => by ring)
    have hsplit : ∑ a, ∑ b, (u a + u b) * (x a - x b) ^ 2
        = (∑ a, u a * ∑ b, (x a - x b) ^ 2) + ∑ a, u a * ∑ b, (x a - x b) ^ 2 := by
      have h3 : ∑ a, ∑ b, u b * (x a - x b) ^ 2 = ∑ a, u a * ∑ b, (x a - x b) ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
      have h4 : ∑ a, ∑ b, u a * (x a - x b) ^ 2 = ∑ a, u a * ∑ b, (x a - x b) ^ 2 :=
        Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      have h5 : ∑ a, ∑ b, (u a + u b) * (x a - x b) ^ 2
          = (∑ a, ∑ b, u a * (x a - x b) ^ 2) + ∑ a, ∑ b, u b * (x a - x b) ^ 2 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b _ => by ring
      rw [h5, h4, h3]
    linarith
  have hS₁ : ∑ p ∈ Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2),
        (2 * (x p.1 - x p.2) ^ 2 - 2 * (u p.1 + u p.2) * (x p.1 - x p.2) ^ 2)
      = 2 * ((R : ℝ) ^ 2 * varFin x) - 2 * ∑ a, u a * ∑ b, (x a - x b) ^ 2 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hD, ← hU, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun p _ => by ring
  have hS₂ : ∑ r, (2 * x r ^ 2 - 2 * u r * x r ^ 2)
      = 2 * ∑ r, x r ^ 2 - 2 * ∑ r, u r * x r ^ 2 := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun r _ => by ring
  have hshare : ∑ r, u r * (speakerShiftCost c x r / R)
      = ((c.tracking : ℝ) * ∑ r, u r * x r ^ 2
          + (c.sync : ℝ) * (∑ a, u a * ∑ b, (x a - x b) ^ 2) / R) / R := by
    unfold speakerShiftCost
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    field_simp
  -- The bounds for the pairs and for the speakers, in the two worlds.
  have h1 : ENNReal.ofReal (2 * ((R : ℝ) ^ 2 * varFin x) - 2 * ∑ a, u a * ∑ b, (x a - x b) ^ 2)
      ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin R × Fin R => p.1 < p.2),
          (w.pairCost plays p.1 p.2 n + w'.pairCost plays p.1 p.2 n) := by
    rw [← hS₁]
    exact (ofReal_sum_le _ _).trans
      (Finset.sum_le_sum fun p _ => w.pairCost_add_ge w' plays x n hshift p.1 p.2)
  have h2 : ENNReal.ofReal (2 * ∑ r, x r ^ 2 - 2 * ∑ r, u r * x r ^ 2)
      ≤ ∑ r, (w.trackingAt plays r n + w'.trackingAt plays r n) := by
    rw [← hS₂]
    exact (ofReal_sum_le _ _).trans
      (Finset.sum_le_sum fun r _ => w.trackingAt_add_ge w' plays x n hsrc htgt hshift r)
  -- The weights and the averages.
  have hcs : (c.sync : ℝ≥0∞) = ENNReal.ofReal (c.sync : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
  have hct : (c.tracking : ℝ≥0∞) = ENNReal.ofReal (c.tracking : ℝ) :=
    (ENNReal.ofReal_coe_nnreal).symm
  have hinv2 : ((R : ℝ≥0∞) ^ 2)⁻¹ = ENNReal.ofReal (((R : ℝ) ^ 2)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow hRpos.le,
      ENNReal.ofReal_natCast]
  have hinv1 : (R : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((R : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos hRpos, ENNReal.ofReal_natCast]
  have hsync : ENNReal.ofReal ((c.sync : ℝ) * (((R : ℝ) ^ 2)⁻¹
        * (2 * ((R : ℝ) ^ 2 * varFin x) - 2 * ∑ a, u a * ∑ b, (x a - x b) ^ 2)))
      ≤ (c.sync : ℝ≥0∞) * (w.syncCost plays n + w'.syncCost plays n) := by
    rw [ENNReal.ofReal_mul c.sync.coe_nonneg, ENNReal.ofReal_mul (by positivity), ← hcs, ← hinv2]
    unfold World.syncCost
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact mul_le_mul_right (mul_le_mul_right h1 _) _
  have htrack : ENNReal.ofReal ((c.tracking : ℝ) * ((R : ℝ)⁻¹
        * (2 * ∑ r, x r ^ 2 - 2 * ∑ r, u r * x r ^ 2)))
      ≤ (c.tracking : ℝ≥0∞) * (w.trackingCost plays n + w'.trackingCost plays n) := by
    rw [ENNReal.ofReal_mul c.tracking.coe_nonneg, ENNReal.ofReal_mul (by positivity), ← hct,
      ← hinv1]
    unfold World.trackingCost
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact mul_le_mul_right (mul_le_mul_right h2 _) _
  have hreal : 2 * shiftCost c x - 2 * ∑ r, u r * (speakerShiftCost c x r / R)
      = (c.sync : ℝ) * (((R : ℝ) ^ 2)⁻¹
          * (2 * ((R : ℝ) ^ 2 * varFin x) - 2 * ∑ a, u a * ∑ b, (x a - x b) ^ 2))
        + (c.tracking : ℝ) * ((R : ℝ)⁻¹
          * (2 * ∑ r, x r ^ 2 - 2 * ∑ r, u r * x r ^ 2)) := by
    rw [hshare]
    unfold shiftCost
    field_simp
    ring
  show ENNReal.ofReal (2 * shiftCost c x - 2 * ∑ r, u r * (speakerShiftCost c x r / R)) ≤ _
  rw [hreal]
  exact ENNReal.ofReal_add_le.trans (add_le_add hsync htrack)

/-- A cost of the frames accrued until `T`, as a finite sum, when frames are
captured without end. -/
theorem World.accruedFrames_eq_sum (w : World H R) (cost : ℕ → ℝ≥0∞) {T : Time}
    (hex : ∃ n, T ≤ w.source.capture n) :
    w.accruedFrames cost T = ∑ n ∈ Finset.range (Nat.find hex),
      cost n * ENNReal.ofReal (w.source.capture (n + 1) - w.source.capture n) := by
  unfold World.accruedFrames
  rw [tsum_eq_sum (s := Finset.range (Nat.find hex))]
  · refine Finset.sum_congr rfl fun n hn => ?_
    have hlt : w.source.capture n < T := not_le.mp (Nat.find_min hex (Finset.mem_range.mp hn))
    simp [hlt]
  · intro n hn
    have hge : Nat.find hex ≤ n := by simpa using hn
    have hT : T ≤ w.source.capture n :=
      (Nat.find_spec hex).trans (w.source.capture_strictMono.monotone hge)
    simp [not_lt.mpr hT]

/-- Two worlds with the same capture device accrue the same cost of the
frames. -/
theorem World.accruedFrames_congr_source {w w' : World H R} (h : w'.source = w.source)
    (cost : ℕ → ℝ≥0∞) (T : Time) : w'.accruedFrames cost T = w.accruedFrames cost T := by
  unfold World.accruedFrames
  rw [h]

/-- **What the missed samples have paid until a time**, as the number of
missed samples counted at the output samples that left before it. -/
theorem World.weighted_missed_eq (v : World H R) (plays : Fin R → ℕ → Option ℝ) (c : Weights)
    (hR : 0 < R) {T : Time} (hex : ∀ r, ∃ k, T ≤ (v.speaker r).out k) :
    (c.missed : ℝ≥0∞) * v.accruedOutputs (fun r k => (missedAt (plays r) k : ℝ≥0∞)) T
      = ENNReal.ofReal ((c.missed : ℝ) / R
          * ∑ r, (missedBefore (plays r) (Nat.find (hex r)) : ℝ)) := by
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR
  rw [v.accruedOutputs_eq_sum _ hex]
  have hinner : ∀ r, ∑ k ∈ Finset.range (Nat.find (hex r)), ((missedAt (plays r) k : ℕ) : ℝ≥0∞)
      = ENNReal.ofReal (missedBefore (plays r) (Nat.find (hex r)) : ℝ) := by
    intro r
    rw [ENNReal.ofReal_natCast]
    unfold missedBefore
    push_cast
    rfl
  rw [Finset.sum_congr rfl fun r _ => hinner r,
    ← ENNReal.ofReal_sum_of_nonneg (fun r _ => Nat.cast_nonneg _)]
  have hinv : (R : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((R : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos hRpos, ENNReal.ofReal_natCast]
  have hcm : (c.missed : ℝ≥0∞) = ENNReal.ofReal (c.missed : ℝ) :=
    (ENNReal.ofReal_coe_nnreal).symm
  rw [hinv, hcm, ← ENNReal.ofReal_mul (inv_nonneg.mpr hRpos.le),
    ← ENNReal.ofReal_mul c.missed.coe_nonneg]
  congr 1
  rw [div_eq_mul_inv]
  ring

variable [DecidableEq H] {Msg : Type}

/-- A solution plays the source only at positions that are at least zero. -/
theorem Solution.nonneg_of_plays (σ : Solution H R Msg) (w : World H R) (lookahead : ℕ+)
    {r : Fin R} {k : ℕ} {x : ℝ} (h : σ.plays w lookahead r k = some x) : 0 ≤ x := by
  obtain ⟨b, n, hkb, hnb, hearly, hact⟩ := exists_asked_of_plays_some σ w lookahead h
  have hp := σ.plays_of_asked_step_of_lt w lookahead hnb hearly hkb
    (σ.asked_lt_out_of_plays w lookahead hkb h)
  rw [h, hact] at hp
  simp only [playable] at hp
  split_ifs at hp with hc
  exact hc.1

/-- **A run that stops decides nothing more.** If no event of the run comes
after the true time `T`, a speaker plays nothing at the output samples of the
blocks that its device requests after `T`. -/
theorem Solution.plays_eq_none_of_stalled (σ : Solution H R Msg) (w : World H R)
    (lookahead : ℕ+) {T : Time} (hT : ∀ n, σ.eventTime w lookahead n ≤ T) (r : Fin R)
    {b₀ : ℕ} (hb₀ : T < (w.speaker r).asked b₀) {k : ℕ} (hk : (w.speaker r).first b₀ ≤ k) :
    σ.plays w lookahead r k = none := by
  by_contra hne
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hne
  obtain ⟨b, n, hkb, -, hearly, -⟩ := exists_asked_of_plays_some σ w lookahead hx
  have hev : σ.eventTime w lookahead n = (w.speaker r).asked b := by
    unfold Solution.eventTime
    rw [hearly]
    rfl
  have hlt : (w.speaker r).asked b < (w.speaker r).asked b₀ :=
    lt_of_le_of_lt (hev ▸ hT n) hb₀
  have hbb : b < b₀ := by
    by_contra hge
    exact absurd ((w.speaker r).asked_mono (not_lt.mp hge)) (not_le.mpr hlt)
  have hfirst : (w.speaker r).first (b + 1) ≤ (w.speaker r).first b₀ :=
    (w.speaker r).first_strictMono.monotone hbb
  unfold PlaybackDevice.block at hkb
  rw [List.mem_range'_1] at hkb
  have := (w.speaker r).first_strictMono (Nat.lt_succ_self b)
  omega

end Unisono.Spec
