/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.UnifiedBaselines
public import Unisono.Solutions.Adaptive.UnifiedRegimes
public import Unisono.Spec.Models.UnifiedWorldLower

/-!
# Long-Run `UnifiedWorld` Lower Bounds for `TargetBlind` (`FixedDelay`) and `NoArq` Baselines

Upgrades the single-event barriers of `UnifiedBaselines` into unconditional long-run
`leastExpectedCost` lower bounds on `UnifiedWorld`, establishing strict quantitative separation
barriers against static-target (`FixedDelay`) and handover-only (`NoArq`) baselines:

1. **Universal causal & `WithinStep u` coverage-vs-missed-samples tradeoff (`Section 1`):**
   - `codedSolution_plays_capture_lt_out`: for ANY `CodedSolution τ`, EVERY played output sample
     `τ.plays w lookahead r k = some x` satisfies `0 ≤ x` and
     `w.source.capture ⌊x⌋.toNat < (w.speaker r).out k`.
   - `withinStep_missed_jump_bounds`: across any gap `j < k` between consecutive played samples of
     a `WithinStep u` playback (`0 ≤ u < 1`), `(1 - u) * (k - j) - (y - x) ≤ 2 * ∑_{Ioc j k} missed`
     and uncovered integers in `[x, y]` are bounded by `3 * ∑_{Ioc j k} missed`.
   - `withinStep_covered_add_missed_ge`: for ANY causal `WithinStep u` (`u < 1`) coded solution on
     `UnifiedWorld` and any horizon `T`, the covered frame count before `T` plus `5 * missed` is
     at least `(1 / 4) * (1 - u) * exp (-maxClockLogRate) * dep.rate * T` (for `T` past startup).
2. **`TargetBlind` (`FixedDelay`) long-run tracking-vs-missed floor (`Section 2`):**
   - `TargetBlind`: coded solutions whose actions ignore the live `World.target` field of `.handed`.
   - `fixedDelay_targetBlind`: `(FixedDelay.solution p).toCoded` is `TargetBlind` for ANY fixed
     latency `L : ℝ`, `copies : ℕ`, `period : ℝ`, `slew : ℝ`.
   - `unifiedTargetBlindFloor` (`unifiedTargetBlindFloor_pos` when `0 < R`, `0 < c.tracking`,
     `0 < c.missed`, `u < 1`) and **`unified_targetBlind_leastExpectedCost_ge`**: EVERY
     `TargetBlind` coded solution with a.s. `WithinStep u` pays at least
     `unifiedTargetBlindFloor dep c u > 0` on `UnifiedWorld` (even on a quiet wired LAN!).
3. **`NoArq` (handover-only) pure-missed outage floor (`Section 3`):**
   - `unifiedNoArqMissedFloor` (`unifiedNoArqMissedFloor_pos` when `∃ r, dep.host r ≠ dep.sender`,
     `0 < c.missed`, `u < 1`) and **`unified_noArq_outage_missed_lower_bound`**: EVERY
     `UnifiedHandoverOnly` coded solution (including `FixedDelay` for arbitrary `copies` and
     arbitrary buffer latency `L`) pays at least `unifiedNoArqMissedFloor dep c u > 0` from the
     **`c.missed` term alone** (even when `c.latency = 0` and `c.tracking = 0`!).
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive.Unified

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld

variable {H : Type} {R : ℕ}

/-! ## Section 1: Universal causal & `WithinStep u` coverage-vs-missed-samples tradeoff -/

section CoverageVsMissed

private theorem codedState_sendAll_plays_eq'' [DecidableEq H] {Msg : Type} (w : World H R)
    (src : H) (t : Time) (held : Finset ℕ) (sends : List (H × Msg × CodedSend))
    (st : CodedState H R Msg) :
    (st.sendAll w src t held sends).plays = st.plays := by
  induction sends generalizing st with
  | nil => rfl
  | cons _ _ ih => simp only [CodedState.sendAll, List.foldl_cons]; exact ih _

/-- **Universal causal playout inequality (`codedSolution_plays_capture_lt_out`):**
for EVERY `CodedSolution τ`, EVERY `w : World H R`, and EVERY played sample
`τ.plays w lookahead r k = some x`, we have `0 ≤ x` and
`w.source.capture ⌊x⌋.toNat < (w.speaker r).out k`. -/
theorem codedSolution_plays_capture_lt_out [DecidableEq H] {Msg : Type}
    (τ : CodedSolution H R Msg) (w : World H R) (lookahead : ℕ+) (r : Fin R) (k : ℕ) {x : ℝ}
    (hx : τ.plays w lookahead r k = some x) :
    0 ≤ x ∧ w.source.capture ⌊x⌋.toNat < (w.speaker r).out k := by
  have hstep : ∀ step : ℕ, (τ.states w lookahead step).plays r k = some x →
      0 ≤ x ∧ w.source.capture ⌊x⌋.toNat < (w.speaker r).out k := by
    intro step
    induction step with
    | zero => intro h0; cases h0
    | succ step ih =>
        intro h1
        dsimp only [CodedSolution.states] at h1
        set st := τ.states w lookahead step
        unfold CodedState.step at h1
        cases he : earliest (st.toState.key w) st.toState.due with
        | none => rw [he] at h1; exact ih h1
        | some due =>
            rw [he] at h1
            cases due with
            | handed b' =>
                dsimp only [CodedState.handle] at h1
                rw [codedState_sendAll_plays_eq''] at h1
                exact ih h1
            | arrival idx =>
                dsimp only at h1
                cases hget : st.inFlight[idx]? with
                | none => rw [hget] at h1; exact ih h1
                | some m =>
                    rw [hget] at h1
                    dsimp only [CodedState.handle] at h1
                    rw [codedState_sendAll_plays_eq''] at h1
                    exact ih h1
            | timer idx =>
                dsimp only at h1
                cases hget : st.timers[idx]? with
                | none => rw [hget] at h1; exact ih h1
                | some u =>
                    rw [hget] at h1
                    dsimp only [CodedState.handle] at h1
                    rw [codedState_sendAll_plays_eq''] at h1
                    exact ih h1
            | asked r' b' =>
                dsimp only [CodedState.handle] at h1
                rw [codedState_sendAll_plays_eq''] at h1
                split_ifs at h1 with hrk hlt
                · obtain ⟨rfl, _⟩ := hrk
                  cases hact : (τ (w.host r) _).plays k with
                  | none => rw [hact] at h1; simp [playable] at h1
                  | some y =>
                      rw [hact] at h1
                      dsimp only [playable] at h1
                      split_ifs at h1 with hcond
                      · simp only [Option.some.injEq] at h1
                        subst y
                        have hx0 : 0 ≤ x := hcond.1
                        have hfl_nn : (0 : ℤ) ≤ ⌊x⌋ := Int.floor_nonneg.mpr hx0
                        have hcast : ((⌊x⌋.toNat : ℕ) : ℝ) = (⌊x⌋ : ℝ) := by
                          exact_mod_cast Int.toNat_of_nonneg hfl_nn
                        have hdist : |((⌊x⌋.toNat : ℕ) : ℝ) - x| < ((lookahead : ℕ) : ℝ) := by
                          rw [hcast, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x))]
                          have h1la : (1 : ℝ) ≤ ((lookahead : ℕ) : ℝ) := by
                            exact_mod_cast lookahead.pos
                          linarith [Int.lt_floor_add_one x]
                        have hmem : ⌊x⌋.toNat ∈ st.held (w.host r) := by
                          have hm := hcond.2 ⌊x⌋.toNat hdist
                          simpa [Observation.frames] using hm
                        obtain ⟨bc, hbc, j, hj, hchain⟩ :=
                          coded_held_implies_causal_arrival τ w lookahead hmem
                        have hcap_le_hand : w.source.capture ⌊x⌋.toNat ≤ w.source.handed bc := by
                          have hmem_blk : ⌊x⌋.toNat ≤ w.source.first (bc + 1) - 1 := by
                            simp only [CaptureDevice.block, List.mem_range'] at hbc
                            obtain ⟨m, hm, hmeq⟩ := hbc
                            have hlt_f : w.source.first bc < w.source.first (bc + 1) :=
                              w.source.first_strictMono (Nat.lt_succ_self bc)
                            omega
                          exact (w.source.capture_strictMono.monotone hmem_blk).trans
                            (w.source.handed_after bc)
                        have hhand_le_ev : w.source.handed bc ≤ τ.eventTime w lookahead j :=
                          Chain.le hchain
                        have hev_le_step : τ.eventTime w lookahead j
                            ≤ τ.eventTime w lookahead step :=
                          τ.eventTime_mono w lookahead hj.le
                        have hstep_eq : τ.eventTime w lookahead step = (w.speaker r).asked b' := by
                          unfold CodedSolution.eventTime
                          change (match earliest (st.toState.key w) st.toState.due with
                            | some e => (st.toState.key w e).1 | none => 0) = _
                          rw [he]; rfl
                        exact ⟨hx0, lt_of_le_of_lt
                          (hcap_le_hand.trans (hhand_le_ev.trans (hev_le_step.trans hstep_eq.le)))
                          hlt⟩
                · exact ih h1
  unfold CodedSolution.plays at hx
  split_ifs at hx with hex
  · exact hstep (Nat.find hex) hx

/-- Exact formula for `∑ m ∈ Finset.Ioc j k, missedAt plays m` across a gap `j < k` between two
consecutive played samples (`plays j = some x`, `plays k = some y`, all `m ∈ Ioo j k` `none`). -/
theorem sum_missedAt_Ioc_eq {plays : ℕ → Option ℝ} {j k : ℕ} {x y : ℝ}
    (hjk : j < k) (hj : plays j = some x) (hk : plays k = some y)
    (hmid : ∀ m, j < m → m < k → plays m = none) :
    ∑ m ∈ Finset.Ioc j k, missedAt plays m
      = (k - 1 - j) + (⌊y - x - 1⌋ - ((k - 1 - j : ℕ) : ℤ)).toNat + ⌊1 - (y - x)⌋.toNat := by
  have hsplit : Finset.Ioc j k = insert k (Finset.Ioo j k) := by
    ext m; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ioo]; omega
  have hknot : k ∉ Finset.Ioo j k := by simp
  rw [hsplit, Finset.sum_insert hknot]
  have hmid_sum : ∑ m ∈ Finset.Ioo j k, missedAt plays m = k - 1 - j := by
    have heq : ∀ m ∈ Finset.Ioo j k, missedAt plays m = 1 := fun m hm => by
      have hmn := hmid m (Finset.mem_Ioo.mp hm).1 (Finset.mem_Ioo.mp hm).2
      unfold missedAt; simp [hmn]
    rw [Finset.sum_congr rfl heq, Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Ioo]
    omega
  have hfg : Nat.findGreatest (fun m => (plays m).isSome) (k - 1) = j := by
    refine le_antisymm ?_ ?_
    · by_contra hgt
      push Not at hgt
      set m := Nat.findGreatest (fun m => (plays m).isSome) (k - 1)
      have hm_le : m ≤ k - 1 := Nat.findGreatest_le (k - 1)
      have hm_some : (plays m).isSome = true :=
        Nat.findGreatest_spec (P := fun m => (plays m).isSome) (m := j) (by omega)
          (by simp [hj])
      rw [hmid m hgt (by omega)] at hm_some
      simp at hm_some
    · exact Nat.le_findGreatest (by omega) (by simp [hj])
  have hex : ∃ m < k, (plays m).isSome := ⟨j, hjk, by simp [hj]⟩
  have hmk : missedAt plays k
      = (⌊y - x - 1⌋ - ((k - 1 - j : ℕ) : ℤ)).toNat + ⌊1 - (y - x)⌋.toNat := by
    unfold missedAt
    rw [hk]
    dsimp only
    rw [ite_eq_left hex, hfg, hj]
  rw [hmid_sum, hmk]
  omega

/-- **Step-level advance vs missed-samples bound (`withinStep_Ioc_advance_bound`):**
for any consecutive played pair `j < k` (`plays j = some x`, `plays k = some y`, all in-between
`none`) of a `WithinStep u` (`0 ≤ u < 1`) playback,
`(1 - u) * (k - j) - (y - x) ≤ 2 * (∑ m ∈ Finset.Ioc j k, missedAt plays m)`. -/
theorem withinStep_Ioc_advance_bound {plays : ℕ → Option ℝ} {u : ℝ} (hu0 : 0 ≤ u)
    (hstep : ∀ m a b, plays m = some a → plays (m + 1) = some b → a < b → b < a + 2 →
      |b - a - 1| ≤ u)
    {j k : ℕ} {x y : ℝ} (hjk : j < k) (hj : plays j = some x) (hk : plays k = some y)
    (hmid : ∀ m, j < m → m < k → plays m = none) :
    (1 - u) * ((k - j : ℕ) : ℝ) - (y - x)
      ≤ 2 * ((∑ m ∈ Finset.Ioc j k, missedAt plays m : ℕ) : ℝ) := by
  rw [sum_missedAt_Ioc_eq hjk hj hk hmid]
  set gap : ℕ := k - 1 - j
  set back : ℕ := ⌊1 - (y - x)⌋.toNat
  have hcast_back : (⌊1 - (y - x)⌋ : ℝ) ≤ (back : ℝ) := by
    dsimp only [back]
    rcases le_total (0 : ℤ) ⌊1 - (y - x)⌋ with h0 | h0
    · exact_mod_cast (Int.toNat_of_nonneg h0).ge
    · have : (⌊1 - (y - x)⌋ : ℝ) ≤ 0 := by exact_mod_cast h0
      linarith [Nat.cast_nonneg (α := ℝ) ⌊1 - (y - x)⌋.toNat]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hjk) with rfl | hgap_pos
  · -- Adjacent played samples (`k = j + 1`, `gap = 0`).
    have hkj : ((j + 1 - j : ℕ) : ℝ) = 1 := by simp
    rw [hkj, mul_one]
    by_cases hcont : x < y ∧ y < x + 2
    · have hs := (abs_le.mp (hstep j x y hj hk hcont.1 hcont.2)).1
      have hnn : (0 : ℝ) ≤ 2 * (((gap + (⌊y - x - 1⌋ - (gap : ℤ)).toNat + back : ℕ) : ℝ)) := by
        positivity
      linarith
    · rcases le_or_gt (x + 2) y with hge2 | hlt2
      · have hnn : (0 : ℝ) ≤ 2 * (((gap + (⌊y - x - 1⌋ - (gap : ℤ)).toNat + back : ℕ) : ℝ)) := by
          positivity
        linarith
      · have hle : y ≤ x := by
          by_contra hgt; exact hcont ⟨not_le.mp hgt, hlt2⟩
        have hfl_ge1 : (1 : ℝ) ≤ (⌊1 - (y - x)⌋ : ℝ) := by
          exact_mod_cast Int.le_floor.mpr (by push_cast; linarith)
        have hfl_lt : 1 - (y - x) < (⌊1 - (y - x)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
        have hback_le : (back : ℝ) ≤ ((gap + (⌊y - x - 1⌋ - (gap : ℤ)).toNat + back : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_add_left back _
        linarith
  · -- Non-adjacent (`k ≥ j + 2`, so `gap ≥ 1`).
    have hgap1 : 1 ≤ gap := by omega
    have hkj : k - j = gap + 1 := by omega
    have hkj_le : ((k - j : ℕ) : ℝ) ≤ 2 * (gap : ℝ) := by
      have hgap1r : (1 : ℝ) ≤ (gap : ℝ) := by exact_mod_cast hgap1
      rw [hkj]; push_cast; linarith
    have hfl_lt : -(y - x) < (⌊1 - (y - x)⌋ : ℝ) := by linarith [Int.lt_floor_add_one (1 - (y - x))]
    have hsum_ge : (gap : ℝ) + (back : ℝ)
        ≤ ((gap + (⌊y - x - 1⌋ - (gap : ℤ)).toNat + back : ℕ) : ℝ) := by
      exact_mod_cast (show gap + back ≤ gap + (⌊y - x - 1⌋ - (gap : ℤ)).toNat + back by omega)
    have h1u : (1 - u) * ((k - j : ℕ) : ℝ) ≤ 2 * (gap : ℝ) := by
      calc (1 - u) * ((k - j : ℕ) : ℝ) ≤ 1 * ((k - j : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
        _ = ((k - j : ℕ) : ℝ) := one_mul _
        _ ≤ 2 * (gap : ℝ) := hkj_le
    linarith

/-- **Step-level uncovered-integer count bound (`uncovered_Ioc_card_le`):**
for any consecutive played pair `j < k` (`plays j = some x`, `plays k = some y`, all in-between
`none`) and any finite set `S : Finset ℕ` of integers NOT covered by step `j`
(`∀ n ∈ S, ¬ Covers plays j n`),
`(S.filter fun n => x ≤ (n : ℝ) ∧ (n : ℝ) < y).card`
`≤ 3 * ∑ m ∈ Finset.Ioc j k, missedAt plays m`. -/
theorem uncovered_Ioc_card_le {plays : ℕ → Option ℝ} {j k : ℕ} {x y : ℝ}
    (hjk : j < k) (hj : plays j = some x) (hk : plays k = some y)
    (hmid : ∀ m, j < m → m < k → plays m = none)
    (S : Finset ℕ) (hS : ∀ n ∈ S, ¬ Covers plays j n) :
    (S.filter fun (n : ℕ) => x ≤ (n : ℝ) ∧ (n : ℝ) < y).card
      ≤ 3 * ∑ m ∈ Finset.Ioc j k, missedAt plays m := by
  set F : Finset ℕ := S.filter fun (n : ℕ) => x ≤ (n : ℝ) ∧ (n : ℝ) < y
  by_cases hF : F.Nonempty
  · have hxy : x < y := by
      obtain ⟨n, hn⟩ := hF
      have ⟨h1, h2⟩ := (Finset.mem_filter.mp hn).2
      linarith
    have hmin_mem : F.min' hF ∈ F := Finset.min'_mem F hF
    have hmax_mem : F.max' hF ∈ F := Finset.max'_mem F hF
    have hlo : x ≤ (F.min' hF : ℝ) := (Finset.mem_filter.mp hmin_mem).2.1
    have hhi : (F.max' hF : ℝ) < y := (Finset.mem_filter.mp hmax_mem).2.2
    have hcard_le : F.card ≤ F.max' hF - F.min' hF + 1 := by
      have hsub : F ⊆ Finset.Icc (F.min' hF) (F.max' hF) := fun n hn =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le F n hn, Finset.le_max' F n hn⟩
      have hmn : F.min' hF ≤ F.max' hF := Finset.min'_le F _ hmax_mem
      have h1 := (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc])
      omega
    have hmin_le_max : F.min' hF ≤ F.max' hF := Finset.min'_le F _ hmax_mem
    have hreal_diff : ((F.card : ℕ) : ℝ) < y - x + 1 := by
      have h1 : ((F.card : ℕ) : ℝ) ≤ (F.max' hF : ℝ) - (F.min' hF : ℝ) + 1 := by
        have hcast : ((F.max' hF - F.min' hF + 1 : ℕ) : ℝ)
            = (F.max' hF : ℝ) - (F.min' hF : ℝ) + 1 := by
          rw [Nat.cast_add, Nat.cast_sub hmin_le_max, Nat.cast_one]
        rw [← hcast]
        exact_mod_cast hcard_le
      linarith
    rw [sum_missedAt_Ioc_eq hjk hj hk hmid]
    set gap : ℕ := k - 1 - j
    have hskip_ge : ⌊y - x - 1⌋ ≤ ((gap + (⌊y - x - 1⌋ - (gap : ℤ)).toNat : ℕ) : ℤ) := by
      omega
    have hcard_int : (F.card : ℤ) ≤ ⌊y - x - 1⌋ + 2 := by
      have hlt : ((F.card : ℤ) : ℝ) - 2 < y - x - 1 := by push_cast; linarith
      have hfl : (F.card : ℤ) - 2 ≤ ⌊y - x - 1⌋ := by
        have : ((F.card : ℤ) - 2 : ℤ) ≤ ⌊y - x - 1⌋ := Int.le_floor.mpr (by push_cast; linarith)
        exact this
      omega
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hjk) with rfl | hgap_pos
    · -- `k = j + 1`: since `F` is nonempty and `¬ Covers plays j (F.min' hF)`, `y ≥ x + 2`!
      have hy2 : x + 2 ≤ y := by
        by_contra hlt2
        push Not at hlt2
        have hnS : F.min' hF ∈ S := (Finset.mem_filter.mp hmin_mem).1
        exact hS (F.min' hF) hnS ⟨x, y, hj, hk, hxy, hlt2, hlo,
          (Finset.mem_filter.mp hmin_mem).2.2.le⟩
      have hfl1 : (1 : ℤ) ≤ ⌊y - x - 1⌋ := Int.le_floor.mpr (by push_cast; linarith)
      omega
    · -- `k ≥ j + 2`: `gap ≥ 1`, so `gap + (⌊y - x - 1⌋ - gap).toNat ≥ max 1 ⌊y - x - 1⌋`.
      have hgap1 : 1 ≤ gap := by omega
      omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.card_empty]
    exact Nat.zero_le _

/-- **Horizon-level `WithinStep u` playback structure lemma (`withinStep_played_range_bounds`):**
for ANY playback `plays : ℕ → Option ℝ` satisfying `WithinStep u` (`0 ≤ u < 1`), nonnegativity
(`∀ k x, plays k = some x → 0 ≤ x`), and horizon `K ≥ 1`, let
`M := ∑ k ∈ Finset.range K, missedAt plays k`.
Then EITHER `M = K` (no sample in `Finset.range K` is played), OR there exist `k₀ ≤ k_s < K` and
`x₀, x_s ≥ 0` with `plays k₀ = some x₀`, `plays k_s = some x_s`, such that:
1. `k₀ ≤ M`,
2. `(1 - u) * ((K - 1 : ℕ) : ℝ) - x_s ≤ 2 * (M : ℝ)`, and
3. for EVERY `S : Finset ℕ` with `∀ n ∈ S, ¬ ∃ k < K, Covers plays k n`,
   `(S.filter fun n => x₀ ≤ (n : ℝ) ∧ (n : ℝ) < x_s).card ≤ 3 * M`! -/
theorem withinStep_played_range_bounds {plays : ℕ → Option ℝ} {u : ℝ} (hu0 : 0 ≤ u) (_hu1 : u < 1)
    (hstep : ∀ m a b, plays m = some a → plays (m + 1) = some b → a < b → b < a + 2 →
      |b - a - 1| ≤ u)
    (hnn : ∀ k x, plays k = some x → 0 ≤ x) (K : ℕ) :
    let M := ∑ k ∈ Finset.range K, missedAt plays k
    M = K ∨ ∃ k₀ k_s x₀ x_s, k₀ ≤ k_s ∧ k_s < K
      ∧ plays k₀ = some x₀ ∧ plays k_s = some x_s
      ∧ k₀ ≤ M
      ∧ (1 - u) * ((K - 1 : ℕ) : ℝ) - x_s ≤ 2 * (M : ℝ)
      ∧ ∀ S : Finset ℕ, (∀ n ∈ S, ¬ ∃ k < K, Covers plays k n) →
          (S.filter fun (n : ℕ) => x₀ ≤ (n : ℝ) ∧ (n : ℝ) < x_s).card ≤ 3 * M := by
  intro M
  set P := (Finset.range K).filter fun k => (plays k).isSome
  by_cases hP : P.Nonempty
  · right
    -- Prove the telescoping property for every prefix `Finset.range (k_s + 1)` by induction on `P`.
    have haux : ∀ (l : List ℕ), l.Pairwise (· < ·) → (∀ k ∈ l, (plays k).isSome ∧ k < K) →
        ∀ k₀ x₀, l.head? = some k₀ → plays k₀ = some x₀ →
        ∀ k_s x_s, l.getLast? = some k_s → plays k_s = some x_s →
        (∀ m, k₀ < m → m < k_s → (plays m).isSome → m ∈ l) →
        (1 - u) * ((k_s - k₀ : ℕ) : ℝ) - (x_s - x₀)
            ≤ 2 * ((∑ m ∈ Finset.Ioc k₀ k_s, missedAt plays m : ℕ) : ℝ)
          ∧ ∀ S : Finset ℕ, (∀ n ∈ S, ¬ ∃ k < K, Covers plays k n) →
              (S.filter fun (n : ℕ) => x₀ ≤ (n : ℝ) ∧ (n : ℝ) < x_s).card
                ≤ 3 * ∑ m ∈ Finset.Ioc k₀ k_s, missedAt plays m := by
      intro l
      induction l with
      | nil => intro _ _ _ _ h; simp at h
      | cons a rest ih =>
          intro hpw hmem k₀ x₀ hhd hk₀ k_s x_s hlast hk_s hfull
          simp only [List.head?_cons, Option.some.injEq] at hhd
          subst hhd
          cases rest with
          | nil =>
              simp only [List.getLast?_singleton, Option.some.injEq] at hlast
              subst hlast
              rw [hk₀] at hk_s; injection hk_s with hxe; subst hxe
              refine ⟨by simp, fun S _ => ?_⟩
              have hemp : (S.filter fun (n : ℕ) => x₀ ≤ (n : ℝ) ∧ (n : ℝ) < x₀) = ∅ := by
                ext n; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and,
                  not_lt]
                intro _ h; exact h
              rw [hemp, Finset.card_empty]; exact Nat.zero_le _
          | cons b rest' =>
              have hab : a < b := (List.pairwise_cons.mp hpw).1 b List.mem_cons_self
              have hpw' : (b :: rest').Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
              have hb_some : (plays b).isSome :=
                (hmem b (List.mem_cons_of_mem _ List.mem_cons_self)).1
              obtain ⟨xb, hxb⟩ := Option.isSome_iff_exists.mp hb_some
              have hlast' : (b :: rest').getLast? = some k_s := by
                rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hlast ⊢
                simpa [List.getLast_cons (List.cons_ne_nil b rest')] using hlast
              have hmid_ab : ∀ m, a < m → m < b → plays m = none := fun m hma hmb => by
                by_contra hne
                have hsm : (plays m).isSome := Option.isSome_iff_ne_none.mpr hne
                have hbs : b ≤ k_s := by
                  have hmem_last : k_s ∈ b :: rest' := List.mem_of_getLast? hlast'
                  rcases List.mem_cons.mp hmem_last with rfl | hmr
                  · exact le_rfl
                  · exact ((List.pairwise_cons.mp hpw').1 k_s hmr).le
                have hml : m ∈ a :: b :: rest' := hfull m hma (lt_of_lt_of_le hmb hbs) hsm
                rcases List.mem_cons.mp hml with rfl | hml'
                · omega
                · rcases List.mem_cons.mp hml' with rfl | hml''
                  · omega
                  · have := (List.pairwise_cons.mp hpw').1 m hml''; omega
              have hfull' : ∀ m, b < m → m < k_s → (plays m).isSome → m ∈ b :: rest' := by
                intro m hbm hmk hsm
                have hml := hfull m (hab.trans hbm) hmk hsm
                rcases List.mem_cons.mp hml with rfl | hml'
                · omega
                · exact hml'
              have ⟨hih_adv, hih_card⟩ := ih hpw'
                (fun k hk => hmem k (List.mem_cons_of_mem _ hk))
                b xb rfl hxb k_s x_s hlast' hk_s hfull'
              have hbk_le : b ≤ k_s := by
                have hml := List.mem_of_getLast? hlast'
                rcases List.mem_cons.mp hml with rfl | hm
                · exact le_rfl
                · exact ((List.pairwise_cons.mp hpw').1 k_s hm).le
              have hIoc_split : Finset.Ioc a k_s = Finset.Ioc a b ∪ Finset.Ioc b k_s := by
                ext m; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
              have hIoc_disj : Disjoint (Finset.Ioc a b) (Finset.Ioc b k_s) := by
                rw [Finset.disjoint_left]
                intro m hm1 hm2
                simp only [Finset.mem_Ioc] at hm1 hm2; omega
              have hsum_split : ∑ m ∈ Finset.Ioc a k_s, missedAt plays m
                  = (∑ m ∈ Finset.Ioc a b, missedAt plays m)
                    + ∑ m ∈ Finset.Ioc b k_s, missedAt plays m := by
                rw [hIoc_split, Finset.sum_union hIoc_disj]
              have hstep_ab := withinStep_Ioc_advance_bound hu0 hstep hab hk₀ hxb hmid_ab
              have hcard_ab := fun S (hS : ∀ n ∈ S, ¬ ∃ k < K, Covers plays k n) =>
                uncovered_Ioc_card_le hab hk₀ hxb hmid_ab S
                  (fun n hn hc => hS n hn ⟨a, (hmem a List.mem_cons_self).2, hc⟩)
              constructor
              · rw [hsum_split, Nat.cast_add]
                have hcast_k : ((k_s - a : ℕ) : ℝ) = ((b - a : ℕ) : ℝ) + ((k_s - b : ℕ) : ℝ) := by
                  exact_mod_cast (show k_s - a = (b - a) + (k_s - b) by omega)
                rw [hcast_k]
                linarith
              · intro S hS
                have hsub : (S.filter fun (n : ℕ) => x₀ ≤ (n : ℝ) ∧ (n : ℝ) < x_s)
                    ⊆ (S.filter fun (n : ℕ) => x₀ ≤ (n : ℝ) ∧ (n : ℝ) < xb)
                      ∪ (S.filter fun (n : ℕ) => xb ≤ (n : ℝ) ∧ (n : ℝ) < x_s) := by
                  intro n hn
                  simp only [Finset.mem_filter, Finset.mem_union] at hn ⊢
                  rcases lt_or_ge (n : ℝ) xb with hlt | hge
                  · exact Or.inl ⟨hn.1, hn.2.1, hlt⟩
                  · exact Or.inr ⟨hn.1, hge, hn.2.2⟩
                calc (S.filter fun (n : ℕ) => x₀ ≤ (n : ℝ) ∧ (n : ℝ) < x_s).card
                    ≤ ((S.filter fun (n : ℕ) => x₀ ≤ (n : ℝ) ∧ (n : ℝ) < xb)
                        ∪ (S.filter fun (n : ℕ) => xb ≤ (n : ℝ) ∧ (n : ℝ) < x_s)).card :=
                        Finset.card_le_card hsub
                  _ ≤ (S.filter fun (n : ℕ) => x₀ ≤ (n : ℝ) ∧ (n : ℝ) < xb).card
                        + (S.filter fun (n : ℕ) => xb ≤ (n : ℝ) ∧ (n : ℝ) < x_s).card :=
                        Finset.card_union_le _ _
                  _ ≤ 3 * (∑ m ∈ Finset.Ioc a b, missedAt plays m)
                        + 3 * (∑ m ∈ Finset.Ioc b k_s, missedAt plays m) :=
                        Nat.add_le_add (hcard_ab S hS) (hih_card S hS)
                  _ = 3 * ∑ m ∈ Finset.Ioc a k_s, missedAt plays m := by rw [hsum_split]; ring
    set l := P.sort (· ≤ ·)
    have hl_ne : l ≠ [] := by
      intro hemp
      obtain ⟨k, hk⟩ := hP
      have : k ∈ l := (Finset.mem_sort (· ≤ ·)).mpr hk
      rw [hemp] at this; cases this
    have hpw : l.Pairwise (· < ·) := by
      have h1 := P.pairwise_sort (· ≤ ·)
      have hnd := P.sort_nodup (· ≤ ·)
      exact (List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
        have hle := List.pairwise_iff_getElem.mp h1 i j hi hj hij
        have hne := List.pairwise_iff_getElem.mp hnd i j hi hj hij
        exact lt_of_le_of_ne hle hne)
    set k₀ := P.min' hP
    set k_s := P.max' hP
    have hk₀_mem : k₀ ∈ P := Finset.min'_mem P hP
    have hk_s_mem : k_s ∈ P := Finset.max'_mem P hP
    obtain ⟨x₀, hx₀⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hk₀_mem).2
    obtain ⟨x_s, hx_s⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hk_s_mem).2
    have hhd : l.head? = some k₀ := by
      cases hl : l with
      | nil => exact absurd hl hl_ne
      | cons a tl =>
          simp only [List.head?_cons, Option.some.injEq]
          have haP : a ∈ P :=
            (Finset.mem_sort (· ≤ ·)).mp (show a ∈ l by rw [hl]; exact List.mem_cons_self)
          have hle1 : k₀ ≤ a := Finset.min'_le P a haP
          have hle2 : a ≤ k₀ := by
            have hk0l : k₀ ∈ a :: tl := by rw [← hl]; exact (Finset.mem_sort (· ≤ ·)).mpr hk₀_mem
            rcases List.mem_cons.mp hk0l with rfl | hm
            · exact le_rfl
            · rw [hl] at hpw; exact ((List.pairwise_cons.mp hpw).1 k₀ hm).le
          omega
    have hlast : l.getLast? = some k_s := by
      have hgl : l.getLast hl_ne ∈ P :=
        (Finset.mem_sort (· ≤ ·)).mp (List.getLast_mem hl_ne)
      rw [List.getLast?_eq_some_getLast hl_ne, Option.some.injEq]
      refine le_antisymm (Finset.le_max' P _ hgl) ?_
      have hksl : k_s ∈ l := (Finset.mem_sort (· ≤ ·)).mpr hk_s_mem
      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hksl
      rw [← heq, List.getLast_eq_getElem]
      rcases eq_or_lt_of_le (Nat.le_pred_of_lt hi) with rfl | hlt
      · exact le_rfl
      · exact (List.pairwise_iff_getElem.mp hpw i (l.length - 1) hi
          (Nat.pred_lt (List.length_pos_iff.mpr hl_ne).ne') hlt).le
    have hk₀_le_ks : k₀ ≤ k_s := Finset.min'_le P k_s hk_s_mem
    have hks_lt : k_s < K := Finset.mem_range.mp (Finset.mem_filter.mp hk_s_mem).1
    have ⟨hadv, hcard⟩ := haux l hpw
      (fun k hk => by
        have hp := (Finset.mem_sort (· ≤ ·)).mp hk
        exact ⟨(Finset.mem_filter.mp hp).2, Finset.mem_range.mp (Finset.mem_filter.mp hp).1⟩)
      k₀ x₀ hhd hx₀ k_s x_s hlast hx_s
      (fun m _ hmk hsm => (Finset.mem_sort (· ≤ ·)).mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hmk.trans hks_lt), hsm⟩))
    -- Split `M = M_pre + M_mid + M_post`.
    have hpre_eq : ∑ m ∈ Finset.range k₀, missedAt plays m = k₀ := by
      have h1 : ∀ m ∈ Finset.range k₀, missedAt plays m = 1 := fun m hm => by
        have hmk : m < k₀ := Finset.mem_range.mp hm
        have hnone : plays m = none := by
          by_contra hne
          have hmemP : m ∈ P := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (hmk.trans (hk₀_le_ks.trans_lt hks_lt)),
              Option.isSome_iff_ne_none.mpr hne⟩
          exact (Finset.min'_le P m hmemP).not_gt hmk
        unfold missedAt; simp [hnone]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_range]
    have hpost_eq : ∑ m ∈ Finset.Ioc k_s (K - 1), missedAt plays m = K - 1 - k_s := by
      have h1 : ∀ m ∈ Finset.Ioc k_s (K - 1), missedAt plays m = 1 := fun m hm => by
        have ⟨hm1, hm2⟩ := Finset.mem_Ioc.mp hm
        have hnone : plays m = none := by
          by_contra hne
          have hmemP : m ∈ P := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), Option.isSome_iff_ne_none.mpr hne⟩
          exact (Finset.le_max' P m hmemP).not_gt hm1
        unfold missedAt; simp [hnone]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Ioc]
    have hdisj1 : Disjoint (Finset.range k₀) (Finset.Ioc k₀ k_s) := by
      rw [Finset.disjoint_left]; intro m hm1 hm2
      simp only [Finset.mem_range, Finset.mem_Ioc] at hm1 hm2; omega
    have hdisj2 : Disjoint (Finset.range k₀ ∪ Finset.Ioc k₀ k_s) (Finset.Ioc k_s (K - 1)) := by
      rw [Finset.disjoint_left]; intro m hm1 hm2
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ioc] at hm1 hm2; omega
    have hsubM : Finset.range k₀ ∪ Finset.Ioc k₀ k_s ∪ Finset.Ioc k_s (K - 1) ⊆ Finset.range K := by
      intro m hm
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ioc] at hm ⊢; omega
    have hM_ge : k₀ + (∑ m ∈ Finset.Ioc k₀ k_s, missedAt plays m) + (K - 1 - k_s) ≤ M := by
      calc k₀ + (∑ m ∈ Finset.Ioc k₀ k_s, missedAt plays m) + (K - 1 - k_s)
          = (∑ m ∈ Finset.range k₀, missedAt plays m)
            + (∑ m ∈ Finset.Ioc k₀ k_s, missedAt plays m)
            + (∑ m ∈ Finset.Ioc k_s (K - 1), missedAt plays m) := by rw [hpre_eq, hpost_eq]
        _ = ∑ m ∈ Finset.range k₀ ∪ Finset.Ioc k₀ k_s ∪ Finset.Ioc k_s (K - 1),
              missedAt plays m := by
            rw [← Finset.sum_union hdisj1, ← Finset.sum_union hdisj2]
        _ ≤ ∑ m ∈ Finset.range K, missedAt plays m :=
            Finset.sum_le_sum_of_subset hsubM
    have hM_mid_le : ∑ m ∈ Finset.Ioc k₀ k_s, missedAt plays m ≤ M := by omega
    refine ⟨k₀, k_s, x₀, x_s, hk₀_le_ks, hks_lt, hx₀, hx_s, by omega, ?_, fun S hS => ?_⟩
    · have hx0_nn : 0 ≤ x₀ := hnn k₀ x₀ hx₀
      have hcast_K : ((K - 1 : ℕ) : ℝ)
          = (k₀ : ℝ) + ((k_s - k₀ : ℕ) : ℝ) + ((K - 1 - k_s : ℕ) : ℝ) := by
        exact_mod_cast (show K - 1 = k₀ + (k_s - k₀) + (K - 1 - k_s) by omega)
      have hM_ge_r : (k₀ : ℝ) + ((∑ m ∈ Finset.Ioc k₀ k_s, missedAt plays m : ℕ) : ℝ)
            + ((K - 1 - k_s : ℕ) : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast hM_ge
      rw [hcast_K]
      nlinarith
    · exact (hcard S hS).trans (Nat.mul_le_mul_left 3 hM_mid_le)
  · left
    have hnone : ∀ k ∈ Finset.range K, missedAt plays k = 1 := fun k hk => by
      have hkn : plays k = none := by
        by_contra hne
        exact hP ⟨k, Finset.mem_filter.mpr ⟨hk, Option.isSome_iff_ne_none.mpr hne⟩⟩
      unfold missedAt; simp [hkn]
    dsimp only [M]
    rw [Finset.sum_congr rfl hnone, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_range]

/-- **Universal covered-frames-plus-missed-samples lower bound on `UnifiedWorld`:**
for ANY `CodedSolution τ` with `WithinStep u` (`0 ≤ u < 1`), on `p ∈ startGoodSet dep M₀`
and any horizon `T` with `16 * (M₀ + 2 / dep.rate) ≤ (1 - u) * exp (-2 * maxClockLogRate) * T`:
`#({n | capture n < T ∧ (w.latency plays r n).isSome}) + 7 * M_T`
`≥ (1 / 4) * (1 - u) * exp (-maxClockLogRate) * dep.rate * T`! -/
theorem unifiedWorld_covered_add_missed_ge [DecidableEq H] (dep : Deployment H R) (lookahead : ℕ+)
    {Msg : Type} (τ : CodedSolution H R Msg) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (p : UnifiedSpace H R) (hstep : τ.WithinStep (unifiedWorld dep p) lookahead u)
    (r : Fin R) {M₀ T : ℝ} (hM₀ : 0 ≤ M₀) (hstart : p ∈ startGoodSet dep M₀)
    (hT : 0 < T)
    (hT_big : 16 * (M₀ + 2 / dep.rate) ≤ (1 - u) * Real.exp (-2 * maxClockLogRate) * T) :
    let w := unifiedWorld dep p
    let plays := τ.plays w lookahead
    let K := speakerSampleCount dep p r T
    let M := ∑ k ∈ Finset.range K, missedAt (plays r) k
    let N := Nat.ceil (Real.exp maxClockLogRate * dep.rate * T) + 1
    let Cov := (Finset.range N).filter fun n =>
      w.source.capture n < T ∧ (w.latency plays r n).isSome
    (1 / 4 : ℝ) * (1 - u) * Real.exp (-maxClockLogRate) * dep.rate * T
      ≤ (Cov.card : ℝ) + 7 * (M : ℝ) := by
  classical
  intro w plays K M N Cov
  have hreg := extractRegular p.1 p.2
  have hK_lo : Real.exp (-maxClockLogRate) * dep.rate * (T - M₀) - 1 ≤ (K : ℝ) := by
    have hb := (speakerSampleCount_bounds dep p r hT).1
    have hs : max 0 (PathSample.devStartTime (extractDyn p.2) (dep.device r)) ≤ M₀ :=
      max_le hM₀ (hstart r)
    have hmul : Real.exp (-maxClockLogRate) * dep.rate * (T - M₀)
        ≤ Real.exp (-maxClockLogRate) * dep.rate
          * (T - max 0 (PathSample.devStartTime (extractDyn p.2) (dep.device r))) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (Real.exp_pos _).le dep.rate_pos.le)
    linarith
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by
    have h1 : Real.exp (-2 * maxClockLogRate) ≤ Real.exp (-maxClockLogRate) :=
      Real.exp_le_exp.mpr (by linarith [maxClockLogRate_pos])
    have h2 : 16 * (M₀ + 2 / dep.rate) ≤ Real.exp (-maxClockLogRate) * T := by
      have h1u : (1 - u) * Real.exp (-2 * maxClockLogRate) * T
          ≤ 1 * Real.exp (-maxClockLogRate) * T := by
        have hprod : (1 - u) * Real.exp (-2 * maxClockLogRate) ≤ 1 * Real.exp (-maxClockLogRate) :=
          mul_le_mul (by linarith) h1 (Real.exp_pos _).le zero_le_one
        exact mul_le_mul_of_nonneg_right hprod hT.le
      linarith
    have hTM : T / 2 ≤ T - M₀ := by
      have hle : Real.exp (-maxClockLogRate) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [maxClockLogRate_pos])
      have hM : 16 * M₀ ≤ T := by
        have hpos : 0 < 2 / dep.rate := div_pos two_pos dep.rate_pos
        nlinarith
      linarith
    have h3 : 32 / dep.rate ≤ Real.exp (-maxClockLogRate) * T := by
      have hpos : 0 ≤ M₀ := hM₀
      have h32 : 32 / dep.rate = 16 * (2 / dep.rate) := by ring
      linarith
    have h4 : Real.exp (-maxClockLogRate) * dep.rate * (T / 2) ≥ 16 := by
      have hr : dep.rate * (32 / dep.rate) = 32 := mul_div_cancel₀ _ dep.rate_pos.ne'
      have h5 : Real.exp (-maxClockLogRate) * dep.rate * T ≥ 32 := by
        calc (32 : ℝ) = dep.rate * (32 / dep.rate) := hr.symm
          _ ≤ dep.rate * (Real.exp (-maxClockLogRate) * T) :=
              mul_le_mul_of_nonneg_left h3 dep.rate_pos.le
          _ = Real.exp (-maxClockLogRate) * dep.rate * T := by ring
      linarith
    have h5 : Real.exp (-maxClockLogRate) * dep.rate * (T / 2)
        ≤ Real.exp (-maxClockLogRate) * dep.rate * (T - M₀) :=
      mul_le_mul_of_nonneg_left hTM (mul_nonneg (Real.exp_pos _).le dep.rate_pos.le)
    linarith
  have hK_pos : 1 ≤ K := by exact_mod_cast hK_ge1
  have hK_rate_lo :
      (3 / 4 : ℝ) * Real.exp (-maxClockLogRate) * dep.rate * T ≤ ((K - 1 : ℕ) : ℝ) := by
    have hcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by rw [Nat.cast_sub hK_pos, Nat.cast_one]
    rw [hcast]
    have hex1 : Real.exp (-2 * maxClockLogRate) ≤ Real.exp (-maxClockLogRate) :=
      Real.exp_le_exp.mpr (by linarith [maxClockLogRate_pos])
    have hle1 : Real.exp (-maxClockLogRate) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [maxClockLogRate_pos])
    have hM0_small : M₀ ≤ (1 / 16 : ℝ) * T := by
      have hpos : 0 < 2 / dep.rate := div_pos two_pos dep.rate_pos
      have h1u : (1 - u) * Real.exp (-2 * maxClockLogRate) ≤ 1 :=
        (mul_le_mul (by linarith) (hex1.trans hle1) (Real.exp_pos _).le zero_le_one).trans
          (by norm_num)
      nlinarith
    have h2_small : 2 ≤ (1 / 8 : ℝ) * Real.exp (-maxClockLogRate) * dep.rate * T := by
      have h1 : 32 / dep.rate ≤ Real.exp (-maxClockLogRate) * T := by
        have h1u : (1 - u) * Real.exp (-2 * maxClockLogRate) * T
            ≤ 1 * Real.exp (-maxClockLogRate) * T :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (by linarith) hex1 (Real.exp_pos _).le zero_le_one) hT.le
        have h32 : 32 / dep.rate = 16 * (2 / dep.rate) := by ring
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 dep.rate_pos.le
      have hr : dep.rate * (32 / dep.rate) = 32 := mul_div_cancel₀ _ dep.rate_pos.ne'
      have h3 : 32 ≤ Real.exp (-maxClockLogRate) * dep.rate * T := by
        calc (32 : ℝ) = dep.rate * (32 / dep.rate) := hr.symm
          _ ≤ dep.rate * (Real.exp (-maxClockLogRate) * T) := h2
          _ = Real.exp (-maxClockLogRate) * dep.rate * T := by ring
      linarith
    have h3 : (1 / 16 : ℝ) * Real.exp (-maxClockLogRate) * dep.rate * T
        ≥ Real.exp (-maxClockLogRate) * dep.rate * M₀ := by
      have hmul := mul_le_mul_of_nonneg_left hM0_small
        (mul_nonneg (Real.exp_pos (-maxClockLogRate)).le dep.rate_pos.le)
      linarith
    have hdist : Real.exp (-maxClockLogRate) * dep.rate * (T - M₀)
        = Real.exp (-maxClockLogRate) * dep.rate * T
          - Real.exp (-maxClockLogRate) * dep.rate * M₀ := by ring
    linarith
  have hstep_r : ∀ m a b, plays r m = some a → plays r (m + 1) = some b →
      a < b → b < a + 2 → |b - a - 1| ≤ u := fun m a b ha hb h1 h2 => hstep r m a b ha hb h1 h2
  have hnn_r : ∀ k x, plays r k = some x → 0 ≤ x := fun k x hx =>
    (codedSolution_plays_capture_lt_out τ w lookahead r k hx).1
  rcases withinStep_played_range_bounds hu0 hu1 hstep_r hnn_r K with hM_eq | ⟨k₀, k_s, x₀, x_s,
      hk₀_le, hks_lt, hx₀, hx_s, hk₀_le_M, hadv, huncov⟩
  · -- All `K` samples muted: `M = K`, trivially huge!
    have hM_eq' : M = K := hM_eq
    rw [hM_eq']
    have hK_ge : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.sub_le K 1
    have hCov_nn : (0 : ℝ) ≤ (Cov.card : ℝ) := Nat.cast_nonneg _
    have h1u : (1 - u) ≤ 1 := by linarith
    have hrate_nn : 0 ≤ Real.exp (-maxClockLogRate) * dep.rate * T := by
      have := dep.rate_pos; positivity
    nlinarith
  · -- Played range `[x₀, x_s]`!
    -- Step A: Upper bound `x₀` in terms of `k₀` via `codedSolution_plays_capture_lt_out`!
    have hcap_x0 : w.source.capture ⌊x₀⌋.toNat < (w.speaker r).out k₀ :=
      (codedSolution_plays_capture_lt_out τ w lookahead r k₀ hx₀).2
    have hout_k0 :
        (w.speaker r).out k₀ ≤ M₀ + Real.exp maxClockLogRate * ((k₀ : ℝ) / dep.rate) := by
      have hb := (outAt_sub_bounds (extractHyper p.1) (extractDyn p.2) hreg dep r k₀).2
      have hs : PathSample.devStartTime (extractDyn p.2) (dep.device r) ≤ M₀ := hstart r
      change PathSample.outAt (extractHyper p.1) (extractDyn p.2) dep r k₀ ≤ _
      linarith
    have hcap_lo_all : ∀ n : ℕ,
        Real.exp (-maxClockLogRate) * ((n : ℝ) / dep.rate) ≤ w.source.capture n := fun n => by
      have h1 := (devTimeOf_sub_bounds (extractHyper p.1) (extractDyn p.2) hreg dep none 0
        (div_nonneg (Nat.cast_nonneg n) dep.rate_pos.le)).1
      have h0 : PathSample.devTimeOf (extractHyper p.1) (extractDyn p.2) dep none 0 0 = 0 :=
        devTimeOf_zero (extractHyper p.1) (extractDyn p.2) hreg dep none 0
      simpa [h0, w, unifiedWorld, Sample.buildWorld, PathSample.buildWorld, PathSample.captureAt]
        using h1
    have hcap_x0_lo : Real.exp (-maxClockLogRate) * ((⌊x₀⌋.toNat : ℝ) / dep.rate)
        ≤ w.source.capture ⌊x₀⌋.toNat := hcap_lo_all ⌊x₀⌋.toNat
    have hmul_exp : Real.exp maxClockLogRate * Real.exp (-maxClockLogRate) = 1 := by
      rw [← Real.exp_add]; simp
    have hx0_le : x₀ ≤ Real.exp maxClockLogRate * dep.rate * M₀
        + Real.exp (2 * maxClockLogRate) * (k₀ : ℝ) + 1 := by
      have hfl : x₀ < (⌊x₀⌋.toNat : ℝ) + 1 := by
        have hnn0 := hnn_r k₀ x₀ hx₀
        have hcast : ((⌊x₀⌋.toNat : ℕ) : ℝ) = (⌊x₀⌋ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hnn0)
        rw [hcast]; exact Int.lt_floor_add_one x₀
      have h1 : Real.exp (-maxClockLogRate) * ((⌊x₀⌋.toNat : ℝ) / dep.rate)
          ≤ M₀ + Real.exp maxClockLogRate * ((k₀ : ℝ) / dep.rate) :=
        le_trans hcap_x0_lo (le_trans hcap_x0.le hout_k0)
      have h2 := mul_le_mul_of_nonneg_left h1
        (mul_nonneg (Real.exp_pos maxClockLogRate).le dep.rate_pos.le)
      have hlhs : Real.exp maxClockLogRate * dep.rate
            * (Real.exp (-maxClockLogRate) * ((⌊x₀⌋.toNat : ℝ) / dep.rate))
          = (⌊x₀⌋.toNat : ℝ) := by
        have hne : dep.rate ≠ 0 := dep.rate_pos.ne'
        calc Real.exp maxClockLogRate * dep.rate
              * (Real.exp (-maxClockLogRate) * ((⌊x₀⌋.toNat : ℝ) / dep.rate))
            = (Real.exp maxClockLogRate * Real.exp (-maxClockLogRate))
              * (dep.rate * ((⌊x₀⌋.toNat : ℝ) / dep.rate)) := by ring
          _ = 1 * (⌊x₀⌋.toNat : ℝ) := by rw [hmul_exp, mul_div_cancel₀ _ hne]
          _ = (⌊x₀⌋.toNat : ℝ) := one_mul _
      have hrhs : Real.exp maxClockLogRate * dep.rate
            * (M₀ + Real.exp maxClockLogRate * ((k₀ : ℝ) / dep.rate))
          = Real.exp maxClockLogRate * dep.rate * M₀
            + Real.exp (2 * maxClockLogRate) * (k₀ : ℝ) := by
        have h2e : Real.exp maxClockLogRate * Real.exp maxClockLogRate
            = Real.exp (2 * maxClockLogRate) := by rw [← Real.exp_add]; congr 1; ring
        have hne : dep.rate ≠ 0 := dep.rate_pos.ne'
        calc Real.exp maxClockLogRate * dep.rate
              * (M₀ + Real.exp maxClockLogRate * ((k₀ : ℝ) / dep.rate))
            = Real.exp maxClockLogRate * dep.rate * M₀
              + (Real.exp maxClockLogRate * Real.exp maxClockLogRate)
                * (dep.rate * ((k₀ : ℝ) / dep.rate)) := by ring
          _ = Real.exp maxClockLogRate * dep.rate * M₀
              + Real.exp (2 * maxClockLogRate) * (k₀ : ℝ) := by
              rw [h2e, mul_div_cancel₀ _ hne]
      linarith
    -- Step B: Every `n : ℕ` with `x₀ ≤ n < x_s` has `capture n < T` and `n < N`!
    have hks_out_lt : (w.speaker r).out k_s < T := by
      unfold K speakerSampleCount at hks_lt
      exact not_le.mp (Nat.find_min (exists_out_ge dep p r T) hks_lt)
    have hcap_xs : w.source.capture ⌊x_s⌋.toNat < T :=
      (codedSolution_plays_capture_lt_out τ w lookahead r k_s hx_s).2.trans hks_out_lt
    have hxs_lt_N : x_s < (N : ℝ) := by
      have hcap_lo : Real.exp (-maxClockLogRate) * ((⌊x_s⌋.toNat : ℝ) / dep.rate)
          ≤ w.source.capture ⌊x_s⌋.toNat := hcap_lo_all ⌊x_s⌋.toNat
      have hfl_lt : (⌊x_s⌋.toNat : ℝ) < Real.exp maxClockLogRate * dep.rate * T := by
        have h1 : Real.exp (-maxClockLogRate) * ((⌊x_s⌋.toNat : ℝ) / dep.rate) < T :=
          lt_of_le_of_lt hcap_lo hcap_xs
        have h2 := mul_lt_mul_of_pos_left h1 (mul_pos (Real.exp_pos maxClockLogRate) dep.rate_pos)
        have hlhs : Real.exp maxClockLogRate * dep.rate
              * (Real.exp (-maxClockLogRate) * ((⌊x_s⌋.toNat : ℝ) / dep.rate))
            = (⌊x_s⌋.toNat : ℝ) := by
          have hne : dep.rate ≠ 0 := dep.rate_pos.ne'
          calc Real.exp maxClockLogRate * dep.rate
                * (Real.exp (-maxClockLogRate) * ((⌊x_s⌋.toNat : ℝ) / dep.rate))
              = (Real.exp maxClockLogRate * Real.exp (-maxClockLogRate))
                * (dep.rate * ((⌊x_s⌋.toNat : ℝ) / dep.rate)) := by ring
            _ = 1 * (⌊x_s⌋.toNat : ℝ) := by rw [hmul_exp, mul_div_cancel₀ _ hne]
            _ = (⌊x_s⌋.toNat : ℝ) := one_mul _
        linarith
      have hfl : x_s < (⌊x_s⌋.toNat : ℝ) + 1 := by
        have hcast : ((⌊x_s⌋.toNat : ℕ) : ℝ) = (⌊x_s⌋ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (hnn_r k_s x_s hx_s))
        rw [hcast]; exact Int.lt_floor_add_one x_s
      have hceil : Real.exp maxClockLogRate * dep.rate * T
          ≤ (Nat.ceil (Real.exp maxClockLogRate * dep.rate * T) : ℝ) := Nat.le_ceil _
      dsimp only [N]; push_cast; linarith
    -- Step C: Partition integers in `[x₀, x_s)` into `Cov` and `Uncov`!
    set All : Finset ℕ := (Finset.range N).filter fun (n : ℕ) => x₀ ≤ (n : ℝ) ∧ (n : ℝ) < x_s
    set Uncov : Finset ℕ := (Finset.range N).filter fun (n : ℕ) => ¬ ∃ k < K, Covers (plays r) k n
    have hpart : All ⊆ Cov ∪ (Uncov.filter fun (n : ℕ) => x₀ ≤ (n : ℝ) ∧ (n : ℝ) < x_s) := by
      intro n hn
      simp only [All, Finset.mem_filter] at hn
      by_cases hcov : ∃ k < K, Covers (plays r) k n
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn.1, ?_, ?_⟩)
        · have hn_le : n ≤ ⌊x_s⌋.toNat := by
            have h1 : (n : ℤ) ≤ ⌊x_s⌋ := Int.le_floor.mpr (by exact_mod_cast hn.2.2.le)
            omega
          exact (w.source.capture_strictMono.monotone hn_le).trans_lt hcap_xs
        · obtain ⟨k, _, hck⟩ := hcov
          unfold World.latency World.playTime Spec.playTime
          have hex : ∃ k, Covers (plays r) k n := ⟨k, hck⟩
          rw [dite_eq_left hex]
          have hspec := Nat.find_spec hex
          obtain ⟨a, b, ha, hb, _, _, _, _⟩ := hspec
          simp only [ha, hb, Option.map_some, Option.isSome_some]
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨hn.1, hcov⟩, hn.2⟩)
    have hUncov_card : (Uncov.filter fun (n : ℕ) => x₀ ≤ (n : ℝ) ∧ (n : ℝ) < x_s).card ≤ 3 * M :=
      huncov Uncov (fun n hn => (Finset.mem_filter.mp hn).2)
    have hAll_card : x_s - x₀ - 1 ≤ (All.card : ℝ) := by
      rcases le_or_gt x_s (x₀ + 1) with hle | hgt
      · have : (0 : ℝ) ≤ (All.card : ℝ) := Nat.cast_nonneg _; linarith
      · set lo : ℕ := Nat.ceil x₀
        set hi : ℕ := Nat.ceil x_s
        have hlo_ge : x₀ ≤ (lo : ℝ) := Nat.le_ceil x₀
        have hlo_lt : (lo : ℝ) < x₀ + 1 := Nat.ceil_lt_add_one (hnn_r k₀ x₀ hx₀)
        have hhi_ge : x_s ≤ (hi : ℝ) := Nat.le_ceil x_s
        have hsub : Finset.Ico lo hi ⊆ All := by
          intro n hn
          have ⟨h1, h2⟩ := Finset.mem_Ico.mp hn
          have hn_lt_xs : (n : ℝ) < x_s := Nat.lt_ceil.mp h2
          have hn_lt_N : n < N := by exact_mod_cast hn_lt_xs.trans hxs_lt_N
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn_lt_N,
            hlo_ge.trans (by exact_mod_cast h1), hn_lt_xs⟩
        have hle_c := Finset.card_le_card hsub
        rw [Nat.card_Ico] at hle_c
        have hlo_le_hi : lo ≤ hi := Nat.ceil_mono (by linarith)
        have hcast : ((hi - lo : ℕ) : ℝ) = (hi : ℝ) - (lo : ℝ) := Nat.cast_sub hlo_le_hi
        have h2 : (hi : ℝ) - (lo : ℝ) ≤ (All.card : ℝ) := by
          rw [← hcast]; exact_mod_cast hle_c
        linarith
    -- Step D: Combine `All.card ≤ Cov.card + 3 * M`, `hadv`, and `hx0_le`!
    have hCov_ge : x_s - x₀ - 1 ≤ (Cov.card : ℝ) + 3 * (M : ℝ) := by
      have h1 : All.card ≤ Cov.card + 3 * M :=
        (Finset.card_le_card hpart).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_left hUncov_card _))
      have h1r : (All.card : ℝ) ≤ (Cov.card : ℝ) + 3 * (M : ℝ) := by exact_mod_cast h1
      linarith
    have h2k_le : Real.exp (2 * maxClockLogRate) ≤ 1002 / 1000 := by
      have h1 : 2 * maxClockLogRate = 1 / 1000 := by unfold maxClockLogRate; norm_num
      rw [h1]
      have hneg : 1 - (1 / 1000 : ℝ) ≤ Real.exp (-(1 / 1000 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 1000 : ℝ))]
      have hmul : Real.exp (1 / 1000 : ℝ) * (999 / 1000 : ℝ) ≤ 1 := by
        calc Real.exp (1 / 1000 : ℝ) * (999 / 1000 : ℝ)
            ≤ Real.exp (1 / 1000 : ℝ) * Real.exp (-(1 / 1000 : ℝ)) :=
              mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add]; simp
      linarith
    have hM_term : Real.exp (2 * maxClockLogRate) * (k₀ : ℝ) ≤ (1002 / 1000 : ℝ) * (M : ℝ) := by
      have hk0r : (k₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk₀_le_M
      exact mul_le_mul h2k_le hk0r (Nat.cast_nonneg _) (by norm_num)
    have hM_tot : (Cov.card : ℝ) + 7 * (M : ℝ)
        ≥ (1 - u) * ((K - 1 : ℕ) : ℝ) - Real.exp maxClockLogRate * dep.rate * M₀ - 2 := by
      have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
      linarith
    have hK_scaled : (3 / 4 : ℝ) * (1 - u) * Real.exp (-maxClockLogRate) * dep.rate * T
        ≤ (1 - u) * ((K - 1 : ℕ) : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hK_rate_lo (by linarith : 0 ≤ 1 - u)
      linarith
    have hM0_scaled : Real.exp maxClockLogRate * dep.rate * M₀ + 2
        ≤ (1 / 4 : ℝ) * (1 - u) * Real.exp (-maxClockLogRate) * dep.rate * T := by
      have h1 : Real.exp maxClockLogRate * dep.rate * (M₀ + 2 / dep.rate)
          ≤ (1 / 16 : ℝ) * (1 - u) * Real.exp (-maxClockLogRate) * dep.rate * T := by
        have hmul := mul_le_mul_of_nonneg_left hT_big
          (mul_nonneg (Real.exp_pos maxClockLogRate).le dep.rate_pos.le)
        have hexp_simp : Real.exp maxClockLogRate * Real.exp (-2 * maxClockLogRate)
            = Real.exp (-maxClockLogRate) := by
          rw [← Real.exp_add]; congr 1; ring
        have hrhs : Real.exp maxClockLogRate * dep.rate
              * ((1 - u) * Real.exp (-2 * maxClockLogRate) * T)
            = (1 - u) * Real.exp (-maxClockLogRate) * dep.rate * T := by
          calc Real.exp maxClockLogRate * dep.rate
                * ((1 - u) * Real.exp (-2 * maxClockLogRate) * T)
              = (1 - u) * (Real.exp maxClockLogRate * Real.exp (-2 * maxClockLogRate))
                * dep.rate * T := by ring
            _ = (1 - u) * Real.exp (-maxClockLogRate) * dep.rate * T := by rw [hexp_simp]
        linarith
      have h2 : 2 ≤ Real.exp maxClockLogRate * dep.rate * (2 / dep.rate) := by
        have hne : dep.rate ≠ 0 := dep.rate_pos.ne'
        have hr : dep.rate * (2 / dep.rate) = 2 := mul_div_cancel₀ _ hne
        have he : 1 ≤ Real.exp maxClockLogRate :=
          Real.one_le_exp maxClockLogRate_pos.le
        calc (2 : ℝ) = 1 * 2 := (one_mul 2).symm
          _ ≤ Real.exp maxClockLogRate * 2 := by linarith
          _ = Real.exp maxClockLogRate * (dep.rate * (2 / dep.rate)) := by rw [hr]
          _ = Real.exp maxClockLogRate * dep.rate * (2 / dep.rate) := by ring
      have h3 : (0 : ℝ) ≤ (1 - u) * Real.exp (-maxClockLogRate) * dep.rate * T :=
        mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le) dep.rate_pos.le) hT.le
      linarith
    linarith

end CoverageVsMissed

/-! ## Section 2: `TargetBlind` (`FixedDelay`) long-run tracking-vs-missed floor -/

section TargetBlindLower

/-- Strip the live target-latency field from an observation (setting each frame's target to 0). -/
def stripTargetObs {Msg : Type} : Observation H R Msg → Observation H R Msg
  | .handed frames rep => .handed (frames.map fun p => (p.1, 0)) rep
  | .asked r outs rep => .asked r outs rep
  | .received h m brought stamp => .received h m brought stamp
  | .timer => .timer

/-- Strip the live target-latency field from an event. -/
def stripTargetEvent {Msg : Type} (e : Event H R Msg) : Event H R Msg :=
  ⟨e.reading, stripTargetObs e.observation⟩

/-- A coded solution is **target-blind** if its actions never depend on the live `World.target`
field carried by `.handed` observations (e.g., `FixedDelay.solution` for ANY fixed latency `L`). -/
def TargetBlind {Msg : Type} (τ : CodedSolution H R Msg) : Prop :=
  ∀ h view, τ h view = τ h (view.map stripTargetEvent)

/-- `FixedDelay.solution p` (as a coded solution) is `TargetBlind` for ANY `p : FixedDelay.Params H`
(any fixed latency `L : ℝ`, `copies : ℕ`, `period : ℝ`, `slew : ℝ`). -/
theorem fixedDelay_targetBlind [DecidableEq H] (p : FixedDelay.Params H) :
    TargetBlind (FixedDelay.solution (R := R) p).toCoded := by
  intro h view
  have hmem : ∀ (v : List (Event H R FixedDelay.Payload)) (m : FixedDelay.Memory H R),
      v.foldl (FixedDelay.remember p h) m
        = (v.map stripTargetEvent).foldl (FixedDelay.remember p h) m := by
    intro v
    induction v with
    | nil => intro m; rfl
    | cons e es ih =>
        intro m
        simp only [List.map_cons, List.foldl_cons]
        have hstep : FixedDelay.remember p h m e
            = FixedDelay.remember p h m (stripTargetEvent e) := by
          rcases e with ⟨r, obs⟩
          cases obs with
          | handed frames rep =>
              simp only [stripTargetEvent, stripTargetObs, FixedDelay.remember]
              cases frames <;> simp
          | asked r' outs rep => rfl
          | received orig m' brought stamp => rfl
          | timer => rfl
        rw [hstep]
        exact ih _
  have hstrip_forget : ∀ (v : List (Event H R (FixedDelay.Payload × CodedSend))),
      (v.map stripTargetEvent).map forgetEvent = (v.map forgetEvent).map stripTargetEvent := by
    intro v
    induction v with
    | nil => rfl
    | cons e es ih =>
        simp only [List.map_cons, ih]
        congr 1
        rcases e with ⟨r, obs⟩
        cases obs <;> rfl
  unfold Solution.toCoded FixedDelay.solution
  dsimp only
  rw [hstrip_forget view]
  have hfold := hmem (view.map forgetEvent) FixedDelay.Memory.empty
  -- Both `init` and `getLast?` agree on `FixedDelay.act`!
  have hinit : ((view.map forgetEvent).map stripTargetEvent).dropLast
      = (view.map forgetEvent).dropLast.map stripTargetEvent := by
    rw [List.map_dropLast]
  have hlast : ((view.map forgetEvent).map stripTargetEvent).getLast?
      = (view.map forgetEvent).getLast?.map stripTargetEvent := by
    rw [List.getLast?_map]
  rw [hinit, hlast, ← hmem (view.map forgetEvent).dropLast FixedDelay.Memory.empty]
  cases hgl : (view.map forgetEvent).getLast? with
  | none => rfl
  | some e =>
      simp only [Option.map_some]
      rcases e with ⟨r, obs⟩
      cases obs with
      | handed frames rep =>
          simp only [stripTargetEvent, stripTargetObs, FixedDelay.act]
          split_ifs with hhs
          · cases frames with
            | nil => rfl
            | cons hd tl =>
                simp only [List.map_cons, List.head?_cons, List.map_map]
                rfl
          · rfl
      | asked r' outs rep => rfl
      | received orig m' brought stamp => rfl
      | timer => rfl

/-- Two worlds that agree on every field except `World.target`. -/
structure SameExceptTarget (w₁ w₂ : World H R) : Prop where
  rate : w₁.rate = w₂.rate
  sender : w₁.sender = w₂.sender
  host : w₁.host = w₂.host
  clock : w₁.clock = w₂.clock
  source : w₁.source = w₂.source
  speaker : w₁.speaker = w₂.speaker
  network : w₁.network = w₂.network

/-- Any `TargetBlind` coded solution produces IDENTICAL runs (`plays`) on any two worlds satisfying
`SameExceptTarget`. -/
theorem targetBlind_plays_eq [DecidableEq H] {Msg : Type} {τ : CodedSolution H R Msg}
    (htb : TargetBlind τ) {w₁ w₂ : World H R} (hsim : SameExceptTarget w₁ w₂)
    (lookahead : ℕ+) :
    τ.plays w₁ lookahead = τ.plays w₂ lookahead := by
  obtain ⟨hrate, hsender, hhost, hclock, hsource, hspeaker, hnet⟩ := hsim
  have hhi : ∀ h, w₁.hostIndex h = w₂.hostIndex h := fun h => by
    unfold World.hostIndex; rw [hsender, hhost]
  have hstep : ∀ step : ℕ,
      let s₁ := τ.states w₁ lookahead step
      let s₂ := τ.states w₂ lookahead step
      s₁.handedNext = s₂.handedNext ∧ s₁.askedNext = s₂.askedNext ∧ s₁.inFlight = s₂.inFlight
        ∧ s₁.timers = s₂.timers ∧ s₁.held = s₂.held ∧ s₁.symbols = s₂.symbols
        ∧ s₁.sentCount = s₂.sentCount ∧ s₁.plays = s₂.plays
        ∧ ∀ h, (s₁.views h).map stripTargetEvent = (s₂.views h).map stripTargetEvent := by
    intro step
    induction step with
    | zero => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
    | succ step ih =>
        obtain ⟨hhd, hask, hif, htim, hheld, hsym, hsc, hpl, hvw⟩ := ih
        dsimp only [CodedSolution.states]
        set s₁ := τ.states w₁ lookahead step
        set s₂ := τ.states w₂ lookahead step
        have hdue : s₁.toState.due = s₂.toState.due := by
          unfold State.due; rw [hhd, hask, hif, htim]
        have hkey : s₁.toState.key w₁ = s₂.toState.key w₂ := by
          funext d
          unfold State.key
          cases d with
          | handed b => simp [hsource]
          | asked r b => simp [hspeaker]
          | arrival idx => simp [hif, hhi]
          | timer idx => simp [htim]
        have hsendAll_eq : ∀ (src : H) (t : Time) (held : Finset ℕ)
            (sends : List (H × Msg × CodedSend)) (a₁ a₂ : CodedState H R Msg),
            a₁.handedNext = a₂.handedNext → a₁.askedNext = a₂.askedNext →
            a₁.inFlight = a₂.inFlight → a₁.timers = a₂.timers → a₁.held = a₂.held →
            a₁.symbols = a₂.symbols → a₁.sentCount = a₂.sentCount → a₁.plays = a₂.plays →
            (∀ h, (a₁.views h).map stripTargetEvent = (a₂.views h).map stripTargetEvent) →
            let b₁ := a₁.sendAll w₁ src t held sends
            let b₂ := a₂.sendAll w₂ src t held sends
            b₁.handedNext = b₂.handedNext ∧ b₁.askedNext = b₂.askedNext ∧ b₁.inFlight = b₂.inFlight
              ∧ b₁.timers = b₂.timers ∧ b₁.held = b₂.held ∧ b₁.symbols = b₂.symbols
              ∧ b₁.sentCount = b₂.sentCount ∧ b₁.plays = b₂.plays
              ∧ ∀ h, (b₁.views h).map stripTargetEvent = (b₂.views h).map stripTargetEvent := by
          intro src t held sends
          induction sends with
          | nil =>
              intro a₁ a₂ h1 h2 h3 h4 h5 h6 h7 h8 h9
              exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
          | cons m ms ihs =>
              intro a₁ a₂ h1 h2 h3 h4 h5 h6 h7 h8 h9
              simp only [CodedState.sendAll, List.foldl_cons]
              refine ihs _ _ h1 h2 ?_ h4 h5 h6 ?_ h8 h9
              · unfold CodedState.send; dsimp only; rw [h3, h7, hnet]
              · unfold CodedState.send; dsimp only; rw [h7]
        have hhandle : ∀ (a₁ a₂ : CodedState H R Msg) (h : H) (t : Time)
            (o₁ o₂ : Observation H R (Msg × CodedSend)),
            a₁.handedNext = a₂.handedNext → a₁.askedNext = a₂.askedNext →
            a₁.inFlight = a₂.inFlight → a₁.timers = a₂.timers → a₁.held = a₂.held →
            a₁.symbols = a₂.symbols → a₁.sentCount = a₂.sentCount → a₁.plays = a₂.plays →
            (∀ h', (a₁.views h').map stripTargetEvent = (a₂.views h').map stripTargetEvent) →
            stripTargetObs o₁ = stripTargetObs o₂ →
            o₁.frames = o₂.frames →
            a₁.symbolsAfter h o₁ = a₂.symbolsAfter h o₂ →
            let b₁ := a₁.handle τ w₁ lookahead h t o₁
            let b₂ := a₂.handle τ w₂ lookahead h t o₂
            b₁.handedNext = b₂.handedNext ∧ b₁.askedNext = b₂.askedNext ∧ b₁.inFlight = b₂.inFlight
              ∧ b₁.timers = b₂.timers ∧ b₁.held = b₂.held ∧ b₁.symbols = b₂.symbols
              ∧ b₁.sentCount = b₂.sentCount ∧ b₁.plays = b₂.plays
              ∧ ∀ h', (b₁.views h').map stripTargetEvent = (b₂.views h').map stripTargetEvent := by
          intro a₁ a₂ h t o₁ o₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 hostr hofr hosym
          set ob₁ := a₁.observe w₁ h t o₁
          set ob₂ := a₂.observe w₂ h t o₂
          have hob_vw : ∀ h', (ob₁.views h').map stripTargetEvent
              = (ob₂.views h').map stripTargetEvent := fun h' => by
            dsimp only [ob₁, ob₂, CodedState.observe]
            by_cases hh' : h' = h
            · subst hh'
              simp only [Function.update_self, List.map_append, List.map_singleton, h9 h']
              congr 1; congr 1
              change Event.mk ((w₁.clock h').read t) (stripTargetObs o₁)
                = Event.mk ((w₂.clock h').read t) (stripTargetObs o₂)
              rw [hclock, hostr]
            · simp only [Function.update_of_ne hh']; exact h9 h'
          have hact : τ h (a₁.views h ++ [⟨(w₁.clock h).read t, o₁⟩])
              = τ h (a₂.views h ++ [⟨(w₂.clock h).read t, o₂⟩]) := by
            have hv : (a₁.views h ++ [Event.mk ((w₁.clock h).read t) o₁]).map stripTargetEvent
                = (a₂.views h ++ [Event.mk ((w₂.clock h).read t) o₂]).map stripTargetEvent := by
              simp only [List.map_append, List.map_singleton, h9 h]
              congr 1; congr 1
              change Event.mk ((w₁.clock h).read t) (stripTargetObs o₁)
                = Event.mk ((w₂.clock h).read t) (stripTargetObs o₂)
              rw [hclock, hostr]
            calc τ h (a₁.views h ++ [⟨(w₁.clock h).read t, o₁⟩])
                = τ h ((a₁.views h ++ [Event.mk ((w₁.clock h).read t) o₁]).map stripTargetEvent) :=
                    htb h _
              _ = τ h ((a₂.views h ++ [Event.mk ((w₂.clock h).read t) o₂]).map stripTargetEvent) :=
                    by rw [hv]
              _ = τ h (a₂.views h ++ [⟨(w₂.clock h).read t, o₂⟩]) := (htb h _).symm
          have hob_held : ob₁.held = ob₂.held := by
            dsimp only [ob₁, ob₂, CodedState.observe]; rw [h5, hofr]
          have hob_sym : ob₁.symbols = ob₂.symbols := by
            dsimp only [ob₁, ob₂, CodedState.observe]; rw [h6, hosym]
          have hheld_h : a₁.held h ∪ o₁.frames = a₂.held h ∪ o₂.frames := by rw [h5, hofr]
          have hsA := hsendAll_eq h t (a₁.held h ∪ o₁.frames)
            (τ h (a₁.views h ++ [⟨(w₁.clock h).read t, o₁⟩])).sends ob₁ ob₂
            h1 h2 h3 h4 hob_held hob_sym h7 h8 hob_vw
          unfold CodedState.handle
          dsimp only
          rw [← hact, ← hheld_h]
          refine ⟨hsA.1, hsA.2.1, hsA.2.2.1, ?_, hsA.2.2.2.2.1, hsA.2.2.2.2.2.1,
            hsA.2.2.2.2.2.2.1, ?_, hsA.2.2.2.2.2.2.2.2⟩
          · rw [hsA.2.2.2.1, hclock]
          · cases o₁ <;> cases o₂ <;> simp only [stripTargetObs] at hostr
            all_goals try cases hostr
            · exact hsA.2.2.2.2.2.2.2.1
            · funext r' k; rw [hsA.2.2.2.2.2.2.2.1, hspeaker]
            · exact hsA.2.2.2.2.2.2.2.1
            · exact hsA.2.2.2.2.2.2.2.1
        unfold CodedState.step
        rw [hdue, hkey]
        cases he : earliest (s₂.toState.key w₂) s₂.toState.due with
        | none => exact ⟨hhd, hask, hif, htim, hheld, hsym, hsc, hpl, hvw⟩
        | some due =>
            cases due with
            | handed b =>
                dsimp only
                rw [← hsender, ← hsource]
                have hh := hhandle s₁ s₂ w₁.sender (w₁.source.handed b)
                  (.handed ((w₁.source.brings b).map fun k => (k, w₁.target k))
                    (w₁.source.reported b))
                  (.handed ((w₁.source.brings b).map fun k => (k, w₂.target k))
                    (w₁.source.reported b))
                  hhd hask hif htim hheld hsym hsc hpl hvw
                  (by simp only [stripTargetObs, List.map_map]; rfl)
                  (by simp only [Observation.frames, List.map_map]; rfl)
                  (by simp [CodedState.symbolsAfter, hsym])
                exact ⟨rfl, hh.2.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.1, hh.2.2.2.2.2.1,
                  hh.2.2.2.2.2.2.1, hh.2.2.2.2.2.2.2.1, hh.2.2.2.2.2.2.2.2⟩
            | asked r b =>
                dsimp only
                rw [← hhost, ← hspeaker]
                have hh := hhandle s₁ s₂ (w₁.host r) ((w₁.speaker r).asked b)
                  (.asked r ((w₁.speaker r).block b) ((w₁.speaker r).reported b))
                  (.asked r ((w₁.speaker r).block b) ((w₁.speaker r).reported b))
                  hhd hask hif htim hheld hsym hsc hpl hvw rfl rfl
                  (by simp [CodedState.symbolsAfter, hsym])
                exact ⟨hh.1, by rw [hask], hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.1, hh.2.2.2.2.2.1,
                  hh.2.2.2.2.2.2.1, hh.2.2.2.2.2.2.2.1, hh.2.2.2.2.2.2.2.2⟩
            | arrival idx =>
                dsimp only
                have hget_eq : s₁.inFlight[idx]? = s₂.inFlight[idx]? := by rw [hif]
                rw [hget_eq]
                cases hget : s₂.inFlight[idx]? with
                | none => exact ⟨hhd, hask, hif, htim, hheld, hsym, hsc, hpl, hvw⟩
                | some m =>
                    dsimp only
                    have hbr : s₁.brought m = s₂.brought m := by
                      unfold CodedState.brought; rw [hsym]
                    rw [hbr, hclock]
                    exact hhandle { s₁ with inFlight := s₁.inFlight.eraseIdx idx }
                      { s₂ with inFlight := s₂.inFlight.eraseIdx idx }
                      m.destination m.arrival _ _
                      hhd hask (by simp [hif]) htim hheld hsym hsc hpl hvw rfl rfl
                      (by unfold CodedState.symbolsAfter; rw [hsym])
            | timer idx =>
                dsimp only
                have hget_eq : s₁.timers[idx]? = s₂.timers[idx]? := by rw [htim]
                rw [hget_eq]
                cases hget : s₂.timers[idx]? with
                | none => exact ⟨hhd, hask, hif, htim, hheld, hsym, hsc, hpl, hvw⟩
                | some u =>
                    exact hhandle { s₁ with timers := s₁.timers.eraseIdx idx }
                      { s₂ with timers := s₂.timers.eraseIdx idx }
                      u.host u.time _ _
                      hhd hask hif (by simp [htim]) hheld hsym hsc hpl hvw rfl rfl
                      (by simp [CodedState.symbolsAfter, hsym])
  funext r k
  unfold CodedSolution.plays
  have hpeq : ∀ step, (τ.states w₁ lookahead step).plays r k
      = (τ.states w₂ lookahead step).plays r k := fun step => by
    have h := (hstep step).2.2.2.2.2.2.2.1
    exact congrFun (congrFun h r) k
  have hask_eq : ∀ step, (τ.states w₁ lookahead step).askedNext r
      = (τ.states w₂ lookahead step).askedNext r := fun step =>
    congrFun (hstep step).2.1 r
  have hpred : (fun n => k < (w₁.speaker r).first ((τ.states w₁ lookahead n).askedNext r))
      = (fun n => k < (w₂.speaker r).first ((τ.states w₂ lookahead n).askedNext r)) := by
    funext n; rw [hspeaker, hask_eq]
  split_ifs with h1 h2
  · rw [hpeq]
    have hf : Nat.find h1 = Nat.find h2 :=
      Nat.find_congr' (fun {n} => by rw [hspeaker, hask_eq])
    rw [hf]
  · exact absurd (by rwa [← hpred]) h2
  · exact absurd (by rwa [hpred]) h1
  · rfl

/-- Predicate selecting the active-target base-level coordinates `HyperCoord.targetRegimeParam 0 m`
(which appear ONLY in `World.target` and nowhere else in `UnifiedWorld`). -/
def isTargetBaseCoord (c : HyperCoord H R) : Prop :=
  match c with
  | .targetRegimeParam ⟨0, _⟩ _ => True
  | _ => False

instance : DecidablePred (isTargetBaseCoord (H := H) (R := R)) := fun c => by
  unfold isTargetBaseCoord
  cases c with
  | targetRegimeParam idx m =>
      rcases idx with ⟨v, hv⟩
      cases v with
      | zero => exact isTrue trivial
      | succ _ => exact isFalse id
  | _ => exact isFalse id

/-- Recombining target-base coordinates and all remaining coordinates of `UnifiedSpace H R`. -/
abbrev TargetBaseSpace (H : Type) (R : ℕ) :=
  (c : {c : HyperCoord H R // isTargetBaseCoord c}) → c.1.Val

abbrev NonTargetHyperSpace (H : Type) (R : ℕ) :=
  (c : {c : HyperCoord H R // ¬ isTargetBaseCoord c}) → c.1.Val

abbrev NonTargetSpace (H : Type) (R : ℕ) := NonTargetHyperSpace H R × DynSpace H R

def targetBaseMeasure : Measure (TargetBaseSpace H R) :=
  Measure.infinitePi fun c => hyperCoordLaw c.1

def nonTargetHyperMeasure : Measure (NonTargetHyperSpace H R) :=
  Measure.infinitePi fun c => hyperCoordLaw c.1

def nonTargetMeasure : Measure (NonTargetSpace H R) :=
  nonTargetHyperMeasure.prod dynMeasure

instance : IsProbabilityMeasure (targetBaseMeasure (H := H) (R := R)) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

instance : IsProbabilityMeasure (nonTargetHyperMeasure (H := H) (R := R)) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

instance : IsProbabilityMeasure (nonTargetMeasure (H := H) (R := R)) :=
  Measure.prod.instIsProbabilityMeasure _ _

def splitTargetEquiv : UnifiedSpace H R ≃ᵐ TargetBaseSpace H R × NonTargetSpace H R :=
  ((splitPiEquiv (isTargetBaseCoord (H := H) (R := R)) (HyperCoord.Val (H := H) (R := R))).prodCongr
    (MeasurableEquiv.refl (DynSpace H R))).trans MeasurableEquiv.prodAssoc

theorem measurePreserving_splitTargetEquiv :
    MeasurePreserving (splitTargetEquiv (H := H) (R := R)) unifiedMeasure
      (targetBaseMeasure.prod nonTargetMeasure) := by
  have h1 := measurePreserving_splitPiEquiv (isTargetBaseCoord (H := H) (R := R))
    (hyperCoordLaw (H := H) (R := R))
  have h2 := h1.prod (MeasurePreserving.id (dynMeasure (H := H) (R := R)))
  exact (MeasureTheory.measurePreserving_prodAssoc
    (targetBaseMeasure (H := H) (R := R)) (nonTargetHyperMeasure (H := H) (R := R))
    (dynMeasure (H := H) (R := R))).comp h2

/-- Zero element of `TargetBaseSpace H R` (used as a canonical reference point). -/
def zeroTargetBase : TargetBaseSpace H R := fun c =>
  match c with
  | ⟨.targetRegimeParam ⟨0, _⟩ _, _⟩ => (0 : ℝ)

private theorem switchedCox_congr {sw₁ sw₂ : Time → ℝ} {l₁ l₂ : ℝ}
    {r₁ r₁' r₂ r₂' : ℤ → Time → ℝ} {m₁ m₁' m₂ m₂' : ℤ → ℝ}
    {p₁ p₁' p₂ p₂' : ℤ → Time → ℝ}
    (hsw : sw₁ = sw₂) (hl : l₁ = l₂) (hr₁ : r₁ = r₁') (hr₂ : r₂ = r₂')
    (hm₁ : m₁ = m₁') (hm₂ : m₂ = m₂') (hp₁ : p₁ = p₁') (hp₂ : p₂ = p₂') :
    switchedCox sw₁ l₁ r₁ r₂ m₁ m₂ p₁ p₂ = switchedCox sw₂ l₂ r₁' r₂' m₁' m₂' p₁' p₂' := by
  subst hsw; subst hl; subst hr₁; subst hr₂; subst hm₁; subst hm₂; subst hp₁; subst hp₂; rfl

/-- Changing ONLY `TargetBaseSpace` coordinates leaves EVERY field of `unifiedWorld` except `target`
identically unchanged! -/
theorem unifiedWorld_sameExceptTarget [DecidableEq H] (dep : Deployment H R)
    (tb₁ tb₂ : TargetBaseSpace H R) (rem : NonTargetSpace H R) :
    SameExceptTarget
      (unifiedWorld dep (splitTargetEquiv.symm (tb₁, rem)))
      (unifiedWorld dep (splitTargetEquiv.symm (tb₂, rem))) := by
  set p₁ := splitTargetEquiv.symm (tb₁, rem)
  set p₂ := splitTargetEquiv.symm (tb₂, rem)
  have hdyn : p₁.2 = p₂.2 := rfl
  have hhyp : ∀ c : HyperCoord H R, ¬ isTargetBaseCoord c → p₁.1 c = p₂.1 c := fun c hc => by
    have h1 : p₁.1 c = (if h : isTargetBaseCoord c then tb₁ ⟨c, h⟩ else rem.1 ⟨c, h⟩) := rfl
    have h2 : p₂.1 c = (if h : isTargetBaseCoord c then tb₂ ⟨c, h⟩ else rem.1 ⟨c, h⟩) := rfl
    rw [h1, h2, dite_eq_right hc, dite_eq_right hc]
  have hnot_tb : ∀ c : HyperCoord H R, ¬ isTargetBaseCoord c →
      extractHyper p₁.1 c = extractHyper p₂.1 c := fun c hc => by
    unfold extractHyper; rw [hhyp c hc]
  have hxiNet : ∀ h, PathSample.xiNet (extractHyper p₁.1) h
      = PathSample.xiNet (extractHyper p₂.1) h := fun h => by
    unfold PathSample.xiNet
    rw [hnot_tb .xiGlobalNet (by simp [isTargetBaseCoord]),
      hnot_tb (.xiHostNet h) (by simp [isTargetBaseCoord])]
  have hxiOs : ∀ h, PathSample.xiOs (extractHyper p₁.1) h
      = PathSample.xiOs (extractHyper p₂.1) h := fun h => by
    unfold PathSample.xiOs
    exact hnot_tb (.xiHostOs h) (by simp [isTargetBaseCoord])
  have hxiCh : PathSample.xiCh (extractHyper p₁.1) = PathSample.xiCh (extractHyper p₂.1) := by
    unfold PathSample.xiCh
    exact hnot_tb .xiChannel (by simp [isTargetBaseCoord])
  have hxiPairNet : ∀ i j, PathSample.xiPairNet (extractHyper p₁.1) i j
      = PathSample.xiPairNet (extractHyper p₂.1) i j := fun i j => by
    unfold PathSample.xiPairNet; rw [hxiNet i, hxiNet j]
  have hxiPair : ∀ i j, PathSample.xiPair (extractHyper p₁.1) i j
      = PathSample.xiPair (extractHyper p₂.1) i j := fun i j => by
    unfold PathSample.xiPair; split_ifs with h
    · rfl
    · exact hnot_tb (.xiPairRoute _) (by simp [isTargetBaseCoord])
  have hrawHostLR : ∀ h t, PathSample.rawHostLogRateAt (extractHyper p₁.1) (extractDyn p₁.2) h t
      = PathSample.rawHostLogRateAt (extractHyper p₂.1) (extractDyn p₂.2) h t := fun h t => by
    unfold PathSample.rawHostLogRateAt PathSample.hostSkewScale
      PathSample.hostWanderAmp PathSample.hostWanderTime
    rw [hdyn, hnot_tb (.hostSkewScaleG h) (by simp [isTargetBaseCoord])]
    exact congrArg (_ + ·)
      (Finset.sum_congr rfl fun k _ => by
        rw [hnot_tb (.hostWanderAmpG h k) (by simp [isTargetBaseCoord]),
          hnot_tb (.hostWanderTimeG h k) (by simp [isTargetBaseCoord])])
  have hhostLR : ∀ h t, PathSample.hostLogRateAt (extractHyper p₁.1) (extractDyn p₁.2) h t
      = PathSample.hostLogRateAt (extractHyper p₂.1) (extractDyn p₂.2) h t := fun h t => by
    unfold PathSample.hostLogRateAt; rw [hrawHostLR]
  have hownDevLR : ∀ x t, PathSample.ownDevLogRateAt (extractHyper p₁.1) (extractDyn p₁.2) x t
      = PathSample.ownDevLogRateAt (extractHyper p₂.1) (extractDyn p₂.2) x t := fun x t => by
    unfold PathSample.ownDevLogRateAt PathSample.devSkewScale
      PathSample.devWanderAmp PathSample.devWanderTime
    rw [hdyn, hnot_tb (.devSkewScaleG x) (by simp [isTargetBaseCoord])]
    exact congrArg (_ + ·)
      (Finset.sum_congr rfl fun k _ => by
        rw [hnot_tb (.devWanderAmpG x k) (by simp [isTargetBaseCoord]),
          hnot_tb (.devWanderTimeG x k) (by simp [isTargetBaseCoord])])
  have hdevLR : ∀ x t, PathSample.devLogRateAt (extractHyper p₁.1) (extractDyn p₁.2) dep x t
      = PathSample.devLogRateAt (extractHyper p₂.1) (extractDyn p₂.2) dep x t := fun x t => by
    unfold PathSample.devLogRateAt
    dsimp only
    rw [hnot_tb (.devHostCouplingG x) (by simp [isTargetBaseCoord]), hrawHostLR, hownDevLR]
  have hhostRead : ∀ h t, PathSample.hostReading (extractHyper p₁.1) (extractDyn p₁.2) h t
      = PathSample.hostReading (extractHyper p₂.1) (extractDyn p₂.2) h t := fun h t => by
    unfold PathSample.hostReading PathSample.hostOffsetScale
    rw [hdyn, hnot_tb (.hostOffsetScaleG h) (by simp [isTargetBaseCoord])]
    have hfun : PathSample.hostLogRateAt (extractHyper p₁.1) (extractDyn p₂.2) h
        = PathSample.hostLogRateAt (extractHyper p₂.1) (extractDyn p₂.2) h := by
      funext u; rw [← hdyn]; exact hhostLR h u
    rw [hfun]
  have hdevTime : ∀ x t₀ a, PathSample.devTimeOf (extractHyper p₁.1) (extractDyn p₁.2) dep x t₀ a
      = PathSample.devTimeOf (extractHyper p₂.1) (extractDyn p₂.2) dep x t₀ a := fun x t₀ a => by
    unfold PathSample.devTimeOf
    have hfun : PathSample.devLogRateAt (extractHyper p₁.1) (extractDyn p₁.2) dep x
        = PathSample.devLogRateAt (extractHyper p₂.1) (extractDyn p₂.2) dep x :=
      funext (hdevLR x)
    rw [hfun]
  have hhostSw : ∀ h, PathSample.hostSwRate (extractHyper p₁.1) h
      = PathSample.hostSwRate (extractHyper p₂.1) h := fun h => by
    unfold PathSample.hostSwRate; rw [hnot_tb (.swHostRateG h) (by simp [isTargetBaseCoord])]
  have hlinkSw : ∀ i j, PathSample.linkSwRate (extractHyper p₁.1) i j
      = PathSample.linkSwRate (extractHyper p₂.1) i j := fun i j => by
    unfold PathSample.linkSwRate; rw [hnot_tb (.swLinkRateG i j) (by simp [isTargetBaseCoord])]
  have hchSw : PathSample.chSwRate (extractHyper p₁.1)
      = PathSample.chSwRate (extractHyper p₂.1) := by
    unfold PathSample.chSwRate; rw [hnot_tb .swChannelRateG (by simp [isTargetBaseCoord])]
  have hhostReg : ∀ h t, PathSample.hostRegime (extractHyper p₁.1) h t
      = PathSample.hostRegime (extractHyper p₂.1) h t := fun h t => by
    unfold PathSample.hostRegime
    rw [hnot_tb (.swHostCells h) (by simp [isTargetBaseCoord]), hhostSw h]
  have hlinkReg : ∀ i j t, PathSample.linkRegime (extractHyper p₁.1) i j t
      = PathSample.linkRegime (extractHyper p₂.1) i j t := fun i j t => by
    unfold PathSample.linkRegime
    rw [hnot_tb (.swLinkCells i j) (by simp [isTargetBaseCoord]), hlinkSw i j]
  have hhostGP : ∀ h idx t, PathSample.hostGP (extractHyper p₁.1) h idx t
      = PathSample.hostGP (extractHyper p₂.1) h idx t := fun h idx t => by
    unfold PathSample.hostGP
    rw [hnot_tb (.hostModGP h idx) (by simp [isTargetBaseCoord]),
      hnot_tb (.hostModTimeG h idx) (by simp [isTargetBaseCoord])]
  have hlinkGP : ∀ i j idx t, PathSample.linkGP (extractHyper p₁.1) i j idx t
      = PathSample.linkGP (extractHyper p₂.1) i j idx t := fun i j idx t => by
    unfold PathSample.linkGP
    rw [hnot_tb (.linkModGP i j idx) (by simp [isTargetBaseCoord]),
      hnot_tb (.linkModTimeG i j idx) (by simp [isTargetBaseCoord])]
  have hpairGP : ∀ i j t, PathSample.pairGP (extractHyper p₁.1) i j t
      = PathSample.pairGP (extractHyper p₂.1) i j t := fun i j t => by
    unfold PathSample.pairGP; split_ifs with h
    · rfl
    · dsimp only
      rw [hnot_tb (.pairModGP _) (by simp [isTargetBaseCoord]),
        hnot_tb (.pairModTimeG _) (by simp [isTargetBaseCoord])]
  have hdevGP : ∀ x idx t, PathSample.devGP (extractHyper p₁.1) x idx t
      = PathSample.devGP (extractHyper p₂.1) x idx t := fun x idx t => by
    unfold PathSample.devGP
    rw [hnot_tb (.devModGP x idx) (by simp [isTargetBaseCoord]),
      hnot_tb (.devModTimeG x idx) (by simp [isTargetBaseCoord])]
  have hchGP : ∀ t, PathSample.chGP (extractHyper p₁.1) t
      = PathSample.chGP (extractHyper p₂.1) t := fun t => by
    unfold PathSample.chGP
    rw [hnot_tb .chModGP (by simp [isTargetBaseCoord]),
      hnot_tb .chModTimeG (by simp [isTargetBaseCoord])]
  have hhostBL : ∀ h m t k, PathSample.hostBlockLoad (extractHyper p₁.1) h m t k
      = PathSample.hostBlockLoad (extractHyper p₂.1) h m t k := fun h m t k => by
    unfold PathSample.hostBlockLoad
    simp only [hxiOs, hxiNet, hhostGP,
      hnot_tb (.hostRegimeParam h 0 m) (by simp [isTargetBaseCoord]),
      hnot_tb (.hostRegimeParam h 1 m) (by simp [isTargetBaseCoord]),
      hnot_tb (.hostRegimeParam h 2 m) (by simp [isTargetBaseCoord]),
      hnot_tb (.hostRegimeParam h 3 m) (by simp [isTargetBaseCoord])]
  have hlinkBL : ∀ i j m t k, PathSample.linkBlockLoad (extractHyper p₁.1) i j m t k
      = PathSample.linkBlockLoad (extractHyper p₂.1) i j m t k := fun i j m t k => by
    unfold PathSample.linkBlockLoad
    simp only [hxiPairNet, hlinkGP,
      hnot_tb (.linkRegimeParam i j 0 m) (by simp [isTargetBaseCoord]),
      hnot_tb (.linkRegimeParam i j 1 m) (by simp [isTargetBaseCoord]),
      hnot_tb (.linkRegimeParam i j 2 m) (by simp [isTargetBaseCoord]),
      hnot_tb (.linkRegimeParam i j 3 m) (by simp [isTargetBaseCoord])]
  have hhostPaused : ∀ h, PathSample.hostPaused (extractHyper p₁.1) (extractDyn p₁.2) h
      = PathSample.hostPaused (extractHyper p₂.1) (extractDyn p₂.2) h := fun h => by
    unfold PathSample.hostPaused
    refine switchedCox_congr
      (by rw [hnot_tb (.swHostCells h) (by simp [isTargetBaseCoord])])
      (hhostSw h)
      (funext fun m => funext fun t => by
        unfold PathSample.hostPauseWeight PathSample.hostPauseMean₁ PathSample.hostPauseMean₂
        simp only [hhostBL, hxiOs,
          hnot_tb (.hostRegimeParam h _ _) (by simp [isTargetBaseCoord])])
      (funext fun m => funext fun t => by
        unfold PathSample.hostPauseWeight PathSample.hostPauseMean₁ PathSample.hostPauseMean₂
        simp only [hhostBL, hxiOs,
          hnot_tb (.hostRegimeParam h _ _) (by simp [isTargetBaseCoord])])
      (funext fun m => by
        unfold PathSample.hostPauseMean₁
        simp only [hxiOs, hnot_tb (.hostRegimeParam h _ _) (by simp [isTargetBaseCoord])])
      (funext fun m => by
        unfold PathSample.hostPauseMean₂
        simp only [hxiOs, hnot_tb (.hostRegimeParam h _ _) (by simp [isTargetBaseCoord])])
      (funext fun m => by rw [hdyn])
      (funext fun m => by rw [hdyn])
  have hdevCb : ∀ x b t, PathSample.devCbJitter (extractHyper p₁.1) (extractDyn p₁.2) dep x b t
      = PathSample.devCbJitter (extractHyper p₂.1) (extractDyn p₂.2) dep x b t := fun x b t => by
    unfold PathSample.devCbJitter
    dsimp only
    rw [hdyn, hhostReg, hxiOs, hdevGP]
    simp only [hnot_tb (.devRegimeParam x 0 _) (by simp [isTargetBaseCoord]),
      hnot_tb (.devRegimeParam x 1 _) (by simp [isTargetBaseCoord])]
  have hdevRP_t : ∀ x k t,
      extractHyper p₁.1 (.devRegimeParam x k
          (PathSample.hostRegime (extractHyper p₁.1) (PathSample.devHost dep x) t))
        = extractHyper p₂.1 (.devRegimeParam x k
          (PathSample.hostRegime (extractHyper p₂.1) (PathSample.devHost dep x) t)) := by
    intro x k t
    have hm := hhostReg (PathSample.devHost dep x) t
    generalize PathSample.hostRegime (extractHyper p₁.1) (PathSample.devHost dep x) t = m₁ at hm ⊢
    subst hm; exact hnot_tb _ (by simp [isTargetBaseCoord])
  have hdevBiasEp : ∀ x, PathSample.devBiasEp (extractHyper p₁.1) (extractDyn p₁.2) dep x
      = PathSample.devBiasEp (extractHyper p₂.1) (extractDyn p₂.2) dep x := fun x => by
    unfold PathSample.devBiasEp PathSample.hostSwRate PathSample.devBiasLoad PathSample.devBiasMean
    dsimp only
    have hswC := hnot_tb (.swHostCells (PathSample.devHost dep x)) (by simp [isTargetBaseCoord])
    have hswR := hnot_tb (.swHostRateG (PathSample.devHost dep x)) (by simp [isTargetBaseCoord])
    have h0 : ∀ m, extractHyper p₁.1 (.devBiasParam x 0 m)
        = extractHyper p₂.1 (.devBiasParam x 0 m) := fun m =>
      hnot_tb _ (by simp [isTargetBaseCoord])
    have h1 : ∀ m, extractHyper p₁.1 (.devBiasParam x 1 m)
        = extractHyper p₂.1 (.devBiasParam x 1 m) := fun m =>
      hnot_tb _ (by simp [isTargetBaseCoord])
    simp only [hswC, hswR, hxiOs, h0, h1, hdyn]
  have hdevBiasStep : ∀ x t, PathSample.devBiasStep (extractHyper p₁.1) (extractDyn p₁.2) dep x t
      = PathSample.devBiasStep (extractHyper p₂.1) (extractDyn p₂.2) dep x t := fun x t => by
    unfold PathSample.devBiasStep; dsimp only
    have hm := hhostReg (PathSample.devHost dep x) t
    have h2 : extractHyper p₁.1 (.devBiasParam x 2
          (PathSample.hostRegime (extractHyper p₁.1) (PathSample.devHost dep x) t))
        = extractHyper p₂.1 (.devBiasParam x 2
          (PathSample.hostRegime (extractHyper p₂.1) (PathSample.devHost dep x) t)) := by
      generalize PathSample.hostRegime (extractHyper p₁.1) (PathSample.devHost dep x) t = m₁ at hm ⊢
      subst hm; exact hnot_tb _ (by simp [isTargetBaseCoord])
    have h3 : extractHyper p₁.1 (.devBiasParam x 3
          (PathSample.hostRegime (extractHyper p₁.1) (PathSample.devHost dep x) t))
        = extractHyper p₂.1 (.devBiasParam x 3
          (PathSample.hostRegime (extractHyper p₂.1) (PathSample.devHost dep x) t)) := by
      generalize PathSample.hostRegime (extractHyper p₁.1) (PathSample.devHost dep x) t = m₁ at hm ⊢
      subst hm; exact hnot_tb _ (by simp [isTargetBaseCoord])
    rw [hdevBiasEp, h2, h3]
  have hdevRep : ∀ x b t q,
      PathSample.devTotalReportErr (extractHyper p₁.1) (extractDyn p₁.2) dep x b t q
      = PathSample.devTotalReportErr (extractHyper p₂.1) (extractDyn p₂.2) dep x b t q := by
    intro x b t q
    unfold PathSample.devTotalReportErr
    dsimp only
    simp only [hdevRP_t, hhostPaused, hxiOs, hdevGP, hdevBiasStep]
    simp only [hdyn,
      hnot_tb (.devReportTimeG x) (by simp [isTargetBaseCoord]),
      hnot_tb (.devQuantStepG x) (by simp [isTargetBaseCoord])]
  have hcapAt : ∀ n, PathSample.captureAt (extractHyper p₁.1) (extractDyn p₁.2) dep n
      = PathSample.captureAt (extractHyper p₂.1) (extractDyn p₂.2) dep n :=
    fun n => hdevTime none 0 _
  have houtAt : ∀ r k, PathSample.outAt (extractHyper p₁.1) (extractDyn p₁.2) dep r k
      = PathSample.outAt (extractHyper p₂.1) (extractDyn p₂.2) dep r k := fun r k => by
    unfold PathSample.outAt; rw [hdyn]; exact hdevTime _ _ _
  have hreqAt : ∀ r b, PathSample.requestAt (extractHyper p₁.1) (extractDyn p₁.2) dep r b
      = PathSample.requestAt (extractHyper p₂.1) (extractDyn p₂.2) dep r b := fun r b => by
    unfold PathSample.requestAt; rw [hdyn]; exact hdevTime _ _ _
  have hcapPre : ∀ b, PathSample.capturePrePause (extractHyper p₁.1) (extractDyn p₁.2) dep b
      = PathSample.capturePrePause (extractHyper p₂.1) (extractDyn p₂.2) dep b := fun b => by
    unfold PathSample.capturePrePause
    exact congrArg (fun f => StreamingWorld.fifoMax f b)
      (funext fun b' => by dsimp only; rw [hcapAt, hdevCb])
  have hspkPre : ∀ r b, PathSample.speakerPrePause (extractHyper p₁.1) (extractDyn p₁.2) dep r b
      = PathSample.speakerPrePause (extractHyper p₂.1) (extractDyn p₂.2) dep r b := fun r b => by
    unfold PathSample.speakerPrePause
    exact congrArg (fun f => StreamingWorld.fifoMax f b)
      (funext fun b' => by dsimp only; rw [hreqAt, hdevCb])
  have hnet_eq : (unifiedWorld dep p₁).network = (unifiedWorld dep p₂).network := by
    have hbaseRtt : ∀ i j, PathSample.baseRtt (extractHyper p₁.1) i j
        = PathSample.baseRtt (extractHyper p₂.1) i j := fun i j => by
      unfold PathSample.baseRtt; split_ifs with h
      · rfl
      · dsimp only
        rw [hxiPairNet, hnot_tb (.xiPairRoute _) (by simp [isTargetBaseCoord]),
          hnot_tb (.pairBaseRttG _) (by simp [isTargetBaseCoord])]
    have hbaseSplit : ∀ i j, PathSample.baseSplit (extractHyper p₁.1) (extractDyn p₁.2) i j
        = PathSample.baseSplit (extractHyper p₂.1) (extractDyn p₂.2) i j := fun i j => by
      unfold PathSample.baseSplit PathSample.splitSpread; split_ifs with h
      · rfl
      · dsimp only
        simp only [hdyn, hxiPairNet,
          hnot_tb (.xiPairRoute _) (by simp [isTargetBaseCoord]),
          hnot_tb (.pairSplitSpreadG _) (by simp [isTargetBaseCoord])]
    have hnic : ∀ h, PathSample.hostNicScale (extractHyper p₁.1) h
        = PathSample.hostNicScale (extractHyper p₂.1) h := fun h => by
      unfold PathSample.hostNicScale
      rw [hxiNet, hnot_tb (.hostNicScaleG h) (by simp [isTargetBaseCoord])]
    have htxNic : ∀ h, PathSample.txNicBase (extractHyper p₁.1) (extractDyn p₁.2) h
        = PathSample.txNicBase (extractHyper p₂.1) (extractDyn p₂.2) h := fun h => by
      unfold PathSample.txNicBase; rw [hnic, hdyn]
    have hrxNic : ∀ h, PathSample.rxNicBase (extractHyper p₁.1) (extractDyn p₁.2) h
        = PathSample.rxNicBase (extractHyper p₂.1) (extractDyn p₂.2) h := fun h => by
      unfold PathSample.rxNicBase; rw [hnic, hdyn]
    have hmedStorm : ∀ h, PathSample.mediumStorm (extractHyper p₁.1) (extractDyn p₁.2) h
        = PathSample.mediumStorm (extractHyper p₂.1) (extractDyn p₂.2) h := fun h => by
      unfold PathSample.mediumStorm
      refine switchedCox_congr
        (by rw [hnot_tb (.swHostCells h) (by simp [isTargetBaseCoord])])
        (hhostSw h)
        (funext fun m => funext fun t => by
          unfold PathSample.hostStormWeight PathSample.hostStormMean₁ PathSample.hostStormMean₂
          simp only [hhostBL, hxiNet,
            hnot_tb (.hostRegimeParam h _ _) (by simp [isTargetBaseCoord])])
        (funext fun m => funext fun t => by
          unfold PathSample.hostStormWeight PathSample.hostStormMean₁ PathSample.hostStormMean₂
          simp only [hhostBL, hxiNet,
            hnot_tb (.hostRegimeParam h _ _) (by simp [isTargetBaseCoord])])
        (funext fun m => by
          unfold PathSample.hostStormMean₁
          simp only [hxiNet, hnot_tb (.hostRegimeParam h _ _) (by simp [isTargetBaseCoord])])
        (funext fun m => by
          unfold PathSample.hostStormMean₂
          simp only [hxiNet, hnot_tb (.hostRegimeParam h _ _) (by simp [isTargetBaseCoord])])
        (funext fun m => by rw [hdyn])
        (funext fun m => by rw [hdyn])
    have hlinkPaused : ∀ i j, PathSample.linkPaused (extractHyper p₁.1) (extractDyn p₁.2) i j
        = PathSample.linkPaused (extractHyper p₂.1) (extractDyn p₂.2) i j := fun i j => by
      unfold PathSample.linkPaused
      refine switchedCox_congr
        (by rw [hnot_tb (.swLinkCells i j) (by simp [isTargetBaseCoord])])
        (hlinkSw i j)
        (funext fun m => funext fun t => by
          unfold PathSample.linkPauseWeight PathSample.linkPauseMean₁ PathSample.linkPauseMean₂
          simp only [hlinkBL, hxiPairNet,
            hnot_tb (.linkRegimeParam i j _ _) (by simp [isTargetBaseCoord])])
        (funext fun m => funext fun t => by
          unfold PathSample.linkPauseWeight PathSample.linkPauseMean₁ PathSample.linkPauseMean₂
          simp only [hlinkBL, hxiPairNet,
            hnot_tb (.linkRegimeParam i j _ _) (by simp [isTargetBaseCoord])])
        (funext fun m => by
          unfold PathSample.linkPauseMean₁
          simp only [hxiPairNet, hnot_tb (.linkRegimeParam i j _ _) (by simp [isTargetBaseCoord])])
        (funext fun m => by
          unfold PathSample.linkPauseMean₂
          simp only [hxiPairNet, hnot_tb (.linkRegimeParam i j _ _) (by simp [isTargetBaseCoord])])
        (funext fun m => by rw [hdyn])
        (funext fun m => by rw [hdyn])
    have houtage : ∀ i j, PathSample.outage (extractHyper p₁.1) (extractDyn p₁.2) i j
        = PathSample.outage (extractHyper p₂.1) (extractDyn p₂.2) i j := fun i j => by
      unfold PathSample.outage
      refine switchedCox_congr
        (by rw [hnot_tb (.swLinkCells i j) (by simp [isTargetBaseCoord])])
        (hlinkSw i j)
        (funext fun m => funext fun t => by
          unfold PathSample.outageWeight PathSample.outageMean₁ PathSample.outageMean₂
          simp only [hlinkBL, hxiPairNet,
            hnot_tb (.linkRegimeParam i j _ _) (by simp [isTargetBaseCoord])])
        (funext fun m => funext fun t => by
          unfold PathSample.outageWeight PathSample.outageMean₁ PathSample.outageMean₂
          simp only [hlinkBL, hxiPairNet,
            hnot_tb (.linkRegimeParam i j _ _) (by simp [isTargetBaseCoord])])
        (funext fun m => by
          unfold PathSample.outageMean₁
          simp only [hxiPairNet, hnot_tb (.linkRegimeParam i j _ _) (by simp [isTargetBaseCoord])])
        (funext fun m => by
          unfold PathSample.outageMean₂
          simp only [hxiPairNet, hnot_tb (.linkRegimeParam i j _ _) (by simp [isTargetBaseCoord])])
        (funext fun m => by rw [hdyn])
        (funext fun m => by rw [hdyn])
    have hstormLoss : ∀ i j, PathSample.stormLoss (extractHyper p₁.1) (extractDyn p₁.2) i j
        = PathSample.stormLoss (extractHyper p₂.1) (extractDyn p₂.2) i j := fun i j => by
      unfold PathSample.stormLoss
      refine switchedCox_congr
        (by rw [hnot_tb (.swLinkCells i j) (by simp [isTargetBaseCoord])])
        (hlinkSw i j)
        (funext fun m => funext fun t => by
          simp only [hxiPairNet, hlinkGP,
            hnot_tb (.linkRegimeParam i j _ _) (by simp [isTargetBaseCoord])])
        (funext fun _ => funext fun _ => rfl)
        (funext fun m => by
          simp only [hnot_tb (.linkRegimeParam i j _ _) (by simp [isTargetBaseCoord])])
        (funext fun _ => rfl)
        (funext fun m => by rw [hdyn])
        (funext fun m => by rw [hdyn])
    have hchStorm : PathSample.channelStorm (extractHyper p₁.1) (extractDyn p₁.2)
        = PathSample.channelStorm (extractHyper p₂.1) (extractDyn p₂.2) := by
      unfold PathSample.channelStorm
      refine switchedCox_congr
        (by rw [hnot_tb .swChannelCells (by simp [isTargetBaseCoord])])
        hchSw
        (funext fun m => funext fun t => by
          simp only [hxiCh, hchGP, hnot_tb (.chRegimeParam _ _) (by simp [isTargetBaseCoord])])
        (funext fun m => funext fun t => by
          simp only [hxiCh, hchGP, hnot_tb (.chRegimeParam _ _) (by simp [isTargetBaseCoord])])
        (funext fun m => by
          simp only [hxiCh, hnot_tb (.chRegimeParam _ _) (by simp [isTargetBaseCoord])])
        (funext fun m => by
          simp only [hxiCh, hnot_tb (.chRegimeParam _ _) (by simp [isTargetBaseCoord])])
        (funext fun m => by rw [hdyn])
        (funext fun m => by rw [hdyn])
    have hleaves : ∀ i s, PathSample.leaves (extractHyper p₁.1) (extractDyn p₁.2) i s
        = PathSample.leaves (extractHyper p₂.1) (extractDyn p₂.2) i s := fun i s => by
      unfold PathSample.leaves; rw [hhostPaused]
    have hrel : ∀ i j s, PathSample.released (extractHyper p₁.1) (extractDyn p₁.2) i j s
        = PathSample.released (extractHyper p₂.1) (extractDyn p₂.2) i j s := fun i j s => by
      unfold PathSample.released; rw [hleaves, hlinkPaused]
    have hct : ∀ i s, PathSample.channelTime (extractHyper p₁.1) (extractDyn p₁.2) dep i s
        = PathSample.channelTime (extractHyper p₂.1) (extractDyn p₂.2) dep i s := fun i s => by
      unfold PathSample.channelTime; rw [hleaves, hbaseSplit, hbaseRtt]
    have hrouteJump : ∀ i j, PathSample.routeJumpRate (extractHyper p₁.1) i j
        = PathSample.routeJumpRate (extractHyper p₂.1) i j := fun i j => by
      funext m
      unfold PathSample.routeJumpRate
      simp only [hnot_tb (.linkRegimeParam i j _ _) (by simp [isTargetBaseCoord])]
    have hhostRP : ∀ h k {m₁ m₂ : ℤ}, m₁ = m₂ →
        extractHyper p₁.1 (.hostRegimeParam h k m₁)
          = extractHyper p₂.1 (.hostRegimeParam h k m₂) := by
      rintro h k m _ rfl; exact hnot_tb _ (by simp [isTargetBaseCoord])
    have hlinkRP : ∀ i j k {m₁ m₂ : ℤ}, m₁ = m₂ →
        extractHyper p₁.1 (.linkRegimeParam i j k m₁)
          = extractHyper p₂.1 (.linkRegimeParam i j k m₂) := by
      rintro i j k m _ rfl; exact hnot_tb _ (by simp [isTargetBaseCoord])
    have hhostRP_t : ∀ h k t,
        extractHyper p₁.1 (.hostRegimeParam h k (PathSample.hostRegime (extractHyper p₁.1) h t))
          = extractHyper p₂.1
            (.hostRegimeParam h k (PathSample.hostRegime (extractHyper p₂.1) h t)) :=
      fun h k t => hhostRP h k (hhostReg h t)
    have hhostRP_lv : ∀ h k s,
        extractHyper p₁.1 (.hostRegimeParam h k
            (PathSample.hostRegime (extractHyper p₁.1) h
              (PathSample.leaves (extractHyper p₁.1) (extractDyn p₁.2) h s)))
          = extractHyper p₂.1 (.hostRegimeParam h k
            (PathSample.hostRegime (extractHyper p₂.1) h
              (PathSample.leaves (extractHyper p₂.1) (extractDyn p₂.2) h s))) :=
      fun h k s => hhostRP h k (by rw [hleaves, hhostReg])
    have hlinkRP_rel : ∀ i j k s,
        extractHyper p₁.1 (.linkRegimeParam i j k
            (PathSample.linkRegime (extractHyper p₁.1) i j
              (PathSample.released (extractHyper p₁.1) (extractDyn p₁.2) i j s)))
          = extractHyper p₂.1 (.linkRegimeParam i j k
            (PathSample.linkRegime (extractHyper p₂.1) i j
              (PathSample.released (extractHyper p₂.1) (extractDyn p₂.2) i j s))) :=
      fun i j k s => hlinkRP i j k (by rw [hrel, hlinkReg])
    have hcumEq : ∀ {sw₁ sw₂ : Time → ℝ} {l₁ l₂ : ℝ} {r₁ r₂ : ℤ → ℝ} {t₁ t₂ : Time},
        sw₁ = sw₂ → l₁ = l₂ → r₁ = r₂ → t₁ = t₂ →
        cumIntensity sw₁ l₁ r₁ t₁ = cumIntensity sw₂ l₂ r₂ t₂ := by
      rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl; rfl
    have htxJit : ∀ h t, PathSample.txJitter (extractHyper p₁.1) (extractDyn p₁.2) h t
        = PathSample.txJitter (extractHyper p₂.1) (extractDyn p₂.2) h t := fun h t => by
      unfold PathSample.txJitter
      dsimp only
      have hrate : PathSample.txJitRate (extractHyper p₁.1) h
          = PathSample.txJitRate (extractHyper p₂.1) h := by
        funext m; unfold PathSample.txJitRate; rw [hxiNet, hhostRP h 10 rfl]
      have hclk := hcumEq (hnot_tb (.swHostCells h) (by simp [isTargetBaseCoord]))
        (hhostSw h) hrate (rfl : t = t)
      have hidx : ⌊extractDyn p₁.2 (.txJitCount h)
            (cumIntensity (extractHyper p₁.1 (.swHostCells h))
              (PathSample.hostSwRate (extractHyper p₁.1) h)
              (PathSample.txJitRate (extractHyper p₁.1) h) t)⌋
          = ⌊extractDyn p₂.2 (.txJitCount h)
            (cumIntensity (extractHyper p₂.1 (.swHostCells h))
              (PathSample.hostSwRate (extractHyper p₂.1) h)
              (PathSample.txJitRate (extractHyper p₂.1) h) t)⌋ := by rw [hdyn, hclk]
      have hexp : extractDyn p₁.2 (.txJitExp h
              ⌊extractDyn p₁.2 (.txJitCount h) (cumIntensity (extractHyper p₁.1 (.swHostCells h))
                (PathSample.hostSwRate (extractHyper p₁.1) h)
                (PathSample.txJitRate (extractHyper p₁.1) h) t)⌋)
          = extractDyn p₂.2 (.txJitExp h
              ⌊extractDyn p₂.2 (.txJitCount h) (cumIntensity (extractHyper p₂.1 (.swHostCells h))
                (PathSample.hostSwRate (extractHyper p₂.1) h)
                (PathSample.txJitRate (extractHyper p₂.1) h) t)⌋) := by
        rw [hidx, hdyn]
      simp only [hhostRP_t, hxiNet, hhostGP, hexp]
    have hrxJit : ∀ h t, PathSample.rxJitter (extractHyper p₁.1) (extractDyn p₁.2) h t
        = PathSample.rxJitter (extractHyper p₂.1) (extractDyn p₂.2) h t := fun h t => by
      unfold PathSample.rxJitter
      dsimp only
      have hrate : PathSample.rxJitRate (extractHyper p₁.1) h
          = PathSample.rxJitRate (extractHyper p₂.1) h := by
        funext m; unfold PathSample.rxJitRate; rw [hxiNet, hhostRP h 13 rfl]
      have hclk := hcumEq (hnot_tb (.swHostCells h) (by simp [isTargetBaseCoord]))
        (hhostSw h) hrate (rfl : t = t)
      have hidx : ⌊extractDyn p₁.2 (.rxJitCount h)
            (cumIntensity (extractHyper p₁.1 (.swHostCells h))
              (PathSample.hostSwRate (extractHyper p₁.1) h)
              (PathSample.rxJitRate (extractHyper p₁.1) h) t)⌋
          = ⌊extractDyn p₂.2 (.rxJitCount h)
            (cumIntensity (extractHyper p₂.1 (.swHostCells h))
              (PathSample.hostSwRate (extractHyper p₂.1) h)
              (PathSample.rxJitRate (extractHyper p₂.1) h) t)⌋ := by rw [hdyn, hclk]
      have hexp : extractDyn p₁.2 (.rxJitExp h
              ⌊extractDyn p₁.2 (.rxJitCount h) (cumIntensity (extractHyper p₁.1 (.swHostCells h))
                (PathSample.hostSwRate (extractHyper p₁.1) h)
                (PathSample.rxJitRate (extractHyper p₁.1) h) t)⌋)
          = extractDyn p₂.2 (.rxJitExp h
              ⌊extractDyn p₂.2 (.rxJitCount h) (cumIntensity (extractHyper p₂.1 (.swHostCells h))
                (PathSample.hostSwRate (extractHyper p₂.1) h)
                (PathSample.rxJitRate (extractHyper p₂.1) h) t)⌋) := by
        rw [hidx, hdyn]
      simp only [hhostRP_t, hxiNet, hhostGP, hexp]
    have hownJit : ∀ i j s,
        PathSample.ownJitter (extractHyper p₁.1) (extractDyn p₁.2) i j
            (PathSample.released (extractHyper p₁.1) (extractDyn p₁.2) i j s)
          = PathSample.ownJitter (extractHyper p₂.1) (extractDyn p₂.2) i j
            (PathSample.released (extractHyper p₂.1) (extractDyn p₂.2) i j s) := fun i j s => by
      unfold PathSample.ownJitter
      dsimp only
      have hrate : PathSample.ownJitRate (extractHyper p₁.1) i j
          = PathSample.ownJitRate (extractHyper p₂.1) i j := by
        funext m; unfold PathSample.ownJitRate; rw [hxiPairNet, hlinkRP i j 19 rfl]
      have hclk := hcumEq (hnot_tb (.swLinkCells i j) (by simp [isTargetBaseCoord]))
        (hlinkSw i j) hrate (hrel i j s)
      have hidx : ⌊extractDyn p₁.2 (.ownJitCount i j)
            (cumIntensity (extractHyper p₁.1 (.swLinkCells i j))
              (PathSample.linkSwRate (extractHyper p₁.1) i j)
              (PathSample.ownJitRate (extractHyper p₁.1) i j)
              (PathSample.released (extractHyper p₁.1) (extractDyn p₁.2) i j s))⌋
          = ⌊extractDyn p₂.2 (.ownJitCount i j)
            (cumIntensity (extractHyper p₂.1 (.swLinkCells i j))
              (PathSample.linkSwRate (extractHyper p₂.1) i j)
              (PathSample.ownJitRate (extractHyper p₂.1) i j)
              (PathSample.released (extractHyper p₂.1) (extractDyn p₂.2) i j s))⌋ := by
        rw [hclk, hdyn]
      have hexp : extractDyn p₁.2 (.ownJitExp i j
              ⌊extractDyn p₁.2 (.ownJitCount i j)
                (cumIntensity (extractHyper p₁.1 (.swLinkCells i j))
                  (PathSample.linkSwRate (extractHyper p₁.1) i j)
                  (PathSample.ownJitRate (extractHyper p₁.1) i j)
                  (PathSample.released (extractHyper p₁.1) (extractDyn p₁.2) i j s))⌋)
          = extractDyn p₂.2 (.ownJitExp i j
              ⌊extractDyn p₂.2 (.ownJitCount i j)
                (cumIntensity (extractHyper p₂.1 (.swLinkCells i j))
                  (PathSample.linkSwRate (extractHyper p₂.1) i j)
                  (PathSample.ownJitRate (extractHyper p₂.1) i j)
                  (PathSample.released (extractHyper p₂.1) (extractDyn p₂.2) i j s))⌋) := by
        rw [hidx, hdyn]
      simp only [hlinkRP_rel, hrel, hxiPairNet, hlinkGP, hexp]
    have hdynBase : ∀ i j s,
        PathSample.dynBaseDelay (extractHyper p₁.1) (extractDyn p₁.2) i j
            (PathSample.released (extractHyper p₁.1) (extractDyn p₁.2) i j s)
            (PathSample.channelTime (extractHyper p₁.1) (extractDyn p₁.2) dep i s)
          = PathSample.dynBaseDelay (extractHyper p₂.1) (extractDyn p₂.2) i j
            (PathSample.released (extractHyper p₂.1) (extractDyn p₂.2) i j s)
            (PathSample.channelTime (extractHyper p₂.1) (extractDyn p₂.2) dep i s) := by
      intro i j s
      unfold PathSample.dynBaseDelay
      dsimp only
      have hclk := hcumEq (hnot_tb (.swLinkCells i j) (by simp [isTargetBaseCoord]))
        (hlinkSw i j) (hrouteJump i j) (hrel i j s)
      have hidx : ⌊extractDyn p₁.2 (.routeJumpCount i j)
            (cumIntensity (extractHyper p₁.1 (.swLinkCells i j))
              (PathSample.linkSwRate (extractHyper p₁.1) i j)
              (PathSample.routeJumpRate (extractHyper p₁.1) i j)
              (PathSample.released (extractHyper p₁.1) (extractDyn p₁.2) i j s))⌋
          = ⌊extractDyn p₂.2 (.routeJumpCount i j)
            (cumIntensity (extractHyper p₂.1 (.swLinkCells i j))
              (PathSample.linkSwRate (extractHyper p₂.1) i j)
              (PathSample.routeJumpRate (extractHyper p₂.1) i j)
              (PathSample.released (extractHyper p₂.1) (extractDyn p₂.2) i j s))⌋ := by
        rw [hclk, hdyn]
      have hexp : extractDyn p₁.2 (.routeJumpExp i j
              ⌊extractDyn p₁.2 (.routeJumpCount i j)
                (cumIntensity (extractHyper p₁.1 (.swLinkCells i j))
                  (PathSample.linkSwRate (extractHyper p₁.1) i j)
                  (PathSample.routeJumpRate (extractHyper p₁.1) i j)
                  (PathSample.released (extractHyper p₁.1) (extractDyn p₁.2) i j s))⌋)
          = extractDyn p₂.2 (.routeJumpExp i j
              ⌊extractDyn p₂.2 (.routeJumpCount i j)
                (cumIntensity (extractHyper p₂.1 (.swLinkCells i j))
                  (PathSample.linkSwRate (extractHyper p₂.1) i j)
                  (PathSample.routeJumpRate (extractHyper p₂.1) i j)
                  (PathSample.released (extractHyper p₂.1) (extractDyn p₂.2) i j s))⌋) := by
        rw [hidx, hdyn]
      simp only [hlinkRP_rel, hrel, hct, hxiPairNet, hxiPair, hpairGP, hlinkGP, hexp]
    have hmacHol : ∀ i j, PathSample.macHolPaused (extractHyper p₁.1) (extractDyn p₁.2) i j
        = PathSample.macHolPaused (extractHyper p₂.1) (extractDyn p₂.2) i j := fun i j => by
      unfold PathSample.macHolPaused PathSample.linkSwRate PathSample.macHolLoad
        PathSample.macHolMean
      dsimp only
      have hswC := hnot_tb (.swLinkCells i j) (by simp [isTargetBaseCoord])
      have hswR := hnot_tb (.swLinkRateG i j) (by simp [isTargetBaseCoord])
      have h0 : ∀ m, extractHyper p₁.1 (.linkMacHolParam i j 0 m)
          = extractHyper p₂.1 (.linkMacHolParam i j 0 m) := fun m =>
        hnot_tb _ (by simp [isTargetBaseCoord])
      have h1 : ∀ m, extractHyper p₁.1 (.linkMacHolParam i j 1 m)
          = extractHyper p₂.1 (.linkMacHolParam i j 1 m) := fun m =>
        hnot_tb _ (by simp [isTargetBaseCoord])
      simp only [hswC, hswR, hxiPairNet, h0, h1, hdyn]
    have hbeacon : ∀ i j u, PathSample.beaconWait (extractHyper p₁.1) (extractDyn p₁.2) i j u
        = PathSample.beaconWait (extractHyper p₂.1) (extractDyn p₂.2) i j u := fun i j u => by
      unfold PathSample.beaconWait PathSample.beaconPeriod PathSample.beaconAmp; dsimp only
      have hper := hnot_tb (.linkBeaconPerG i j) (by simp [isTargetBaseCoord])
      have hm : PathSample.linkRegime (extractHyper p₁.1) i j u
          = PathSample.linkRegime (extractHyper p₂.1) i j u := by
        unfold PathSample.linkRegime PathSample.linkSwRate
        rw [hnot_tb (.swLinkCells i j) (by simp [isTargetBaseCoord]),
          hnot_tb (.swLinkRateG i j) (by simp [isTargetBaseCoord])]
      have hamp : extractHyper p₁.1 (.linkBeaconAmpParam i j
            (PathSample.linkRegime (extractHyper p₁.1) i j u))
          = extractHyper p₂.1 (.linkBeaconAmpParam i j
            (PathSample.linkRegime (extractHyper p₂.1) i j u)) := by
        generalize PathSample.linkRegime (extractHyper p₁.1) i j u = m₁ at hm ⊢
        subst hm; exact hnot_tb _ (by simp [isTargetBaseCoord])
      rw [hper, hxiPairNet, hamp, hdyn]
    have harr : ∀ i j s q, PathSample.arrivesAtRx (extractHyper p₁.1) (extractDyn p₁.2) dep i j s q
        = PathSample.arrivesAtRx (extractHyper p₂.1) (extractDyn p₂.2) dep i j s q := by
      intro i j s q
      unfold PathSample.arrivesAtRx PathSample.pktJitter PathSample.macRetryDelay
        PathSample.macFailProb PathSample.macRetrySlot PathSample.stormCouplingAt
        PathSample.stormJitterFactorAt PathSample.channelCouplingAt
        PathSample.channelJitterFactorAt
      dsimp only
      rw [hownJit, hdynBase]
      simp only [hhostRP_lv, hlinkRP_rel, hleaves, hrel, hct, hmacHol, hbeacon, hmedStorm,
        hchStorm, htxNic, hbaseSplit, htxJit, hbaseRtt, hxiNet, hxiPairNet, hhostGP, hlinkGP,
        hchGP]
      rw [hdyn]
    have hreach : PathSample.reaches (extractHyper p₁.1) (extractDyn p₁.2) dep
        = PathSample.reaches (extractHyper p₂.1) (extractDyn p₂.2) dep := by
      funext i j s q
      unfold PathSample.reaches
      rw [harr, hrxNic, hrxJit]
    have hdel : PathSample.delivery (extractHyper p₁.1) (extractDyn p₁.2) dep
        = PathSample.delivery (extractHyper p₂.1) (extractDyn p₂.2) dep := by
      funext i j s q
      unfold PathSample.delivery
      have hlost : PathSample.lost (extractHyper p₁.1) (extractDyn p₁.2) dep i j s q
          ↔ PathSample.lost (extractHyper p₂.1) (extractDyn p₂.2) dep i j s q := by
        unfold PathSample.lost PathSample.macFailProb PathSample.dropProbAt
        dsimp only
        simp only [hlinkRP_rel, hleaves, hrel, hct, hmedStorm, hchStorm, houtage, hstormLoss,
          hxiPairNet, hlinkGP, hchGP]
        rw [hdyn]
      have hobs : PathSample.observed (extractHyper p₁.1) (extractDyn p₁.2) dep i j s q
          = PathSample.observed (extractHyper p₂.1) (extractDyn p₂.2) dep i j s q := by
        unfold PathSample.observed; rw [hreach, hhostPaused]
      simp only [hobs]
      classical
      exact if_congr hlost rfl rfl
    cases h1 : (unifiedWorld dep p₁).network
    cases h2 : (unifiedWorld dep p₂).network
    simp only [unifiedWorld, Sample.buildWorld, PathSample.buildWorld, Network.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    simp only [Network.mk.injEq]
    exact ⟨hdel, hreach⟩
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, hnet_eq⟩
  · funext h
    have hfun : PathSample.hostReading (extractHyper p₁.1) (extractDyn p₁.2) h
        = PathSample.hostReading (extractHyper p₂.1) (extractDyn p₂.2) h := funext (hhostRead h)
    cases hc1 : (unifiedWorld dep p₁).clock h
    cases hc2 : (unifiedWorld dep p₂).clock h
    simp only [unifiedWorld, Sample.buildWorld, PathSample.buildWorld, Clock.mk.injEq] at hc1 hc2
    rw [hc1, hc2] at hfun
    simp only [Clock.mk.injEq]; exact hfun
  · cases hs1 : (unifiedWorld dep p₁).source
    cases hs2 : (unifiedWorld dep p₂).source
    simp only [unifiedWorld, Sample.buildWorld, PathSample.buildWorld] at hs1 hs2
    cases hs1; cases hs2
    simp only [CaptureDevice.mk.injEq]
    refine ⟨funext hcapAt, trivial, ?_, ?_, ?_⟩
    · funext b; rw [hhostPaused, hcapPre]
    · funext b; rw [hcapAt, hcapPre, hhostRead, hdevRep]
    · funext b; rw [hhostPaused, hcapPre, hcapAt]
  · funext r
    cases hsp1 : (unifiedWorld dep p₁).speaker r
    cases hsp2 : (unifiedWorld dep p₂).speaker r
    simp only [unifiedWorld, Sample.buildWorld, PathSample.buildWorld] at hsp1 hsp2
    cases hsp1; cases hsp2
    simp only [PlaybackDevice.mk.injEq]
    refine ⟨funext (houtAt r), trivial, ?_, ?_⟩
    · funext b; rw [hhostPaused, hspkPre]
    · funext b; rw [houtAt, hspkPre, hhostRead, hdevRep]

/-- Uniform positive cap used to truncate per-frame squared tracking error in the `TargetBlind`
lower bound (`exp (-1) * δ² > 0`). -/
def targetBaseSqCap : ℝ :=
  Real.exp (-1) * (((1 / 20 : ℝ) * (Real.exp (7 / 20) - Real.exp (-7 / 20)) / 2) ^ 2)

theorem targetBaseSqCap_pos : 0 < targetBaseSqCap := by
  unfold targetBaseSqCap
  have hdiff : 0 < Real.exp (7 / 20 : ℝ) - Real.exp (-7 / 20 : ℝ) := by
    linarith [Real.exp_lt_exp.mpr (by norm_num : (-7 / 20 : ℝ) < 7 / 20)]
  positivity

/-- Explicit strictly positive conditional squared-tracking error floor for any fixed latency `l`
integrated over the independent target-base coordinate `tb ~ targetBaseMeasure`. -/
def targetBaseSqFloor : ℝ≥0∞ :=
  gaussianReal 0 1 (Set.Ici (1 : ℝ)) * ENNReal.ofReal targetBaseSqCap

theorem targetBaseSqFloor_pos : 0 < targetBaseSqFloor := by
  unfold targetBaseSqFloor
  have h1 : 0 < gaussianReal 0 1 (Set.Ici (1 : ℝ)) := by
    have hsub : Set.Icc (1 : ℝ) 2 ⊆ Set.Ici (1 : ℝ) := fun _ hx => hx.1
    exact lt_of_lt_of_le (gaussianReal_Icc_pos (by norm_num : (1 : ℝ) < 2)) (measure_mono hsub)
  exact ENNReal.mul_pos h1.ne' (ENNReal.ofReal_pos.mpr targetBaseSqCap_pos).ne'

/-- Helper: `targetLatencyAt` at `(tb, rem)` depends on `tb` ONLY through the single active regime
coordinate `tb ⟨.targetRegimeParam 0 m, trivial⟩`. -/
private theorem targetLatencyAt_splitTarget (rem : NonTargetSpace H R) (t : Time)
    (tb : TargetBaseSpace H R) :
    let p0 : UnifiedSpace H R := splitTargetEquiv.symm (zeroTargetBase, rem)
    let m : ℤ := PathSample.targetRegime (extractHyper p0.1) t
    PathSample.targetLatencyAt (extractHyper (splitTargetEquiv.symm (tb, rem)).1) t
      = PathSample.logNorm (Real.log (1 / 20)) (7 / 20)
          (tb ⟨.targetRegimeParam 0 m, trivial⟩) * (1 : ℝ) := by
  intro p0 m
  have hnot : ∀ c : HyperCoord H R, ¬ isTargetBaseCoord c →
      extractHyper (splitTargetEquiv.symm (tb, rem)).1 c = extractHyper p0.1 c := fun c hc => by
    unfold extractHyper
    change extractHyperCoord c (if h : isTargetBaseCoord c then tb ⟨c, h⟩ else rem.1 ⟨c, h⟩)
      = extractHyperCoord c
          (if h : isTargetBaseCoord c then zeroTargetBase ⟨c, h⟩ else rem.1 ⟨c, h⟩)
    rw [dite_eq_right hc, dite_eq_right hc]
  have hreg : PathSample.targetRegime (extractHyper (splitTargetEquiv.symm (tb, rem)).1) t = m := by
    dsimp only [m]
    unfold PathSample.targetRegime PathSample.targetSwRate
    rw [hnot .swTargetCells (by simp [isTargetBaseCoord]),
      hnot .swTargetRateG (by simp [isTargetBaseCoord])]
  unfold PathSample.targetLatencyAt
  dsimp only
  rw [hreg, mul_one]
  rfl

/-- For EVERY fixed `rem : NonTargetSpace H R`, EVERY true time `t : Time`, and EVERY constant
`l : ℝ` (independent of `tb`), the conditional expectation over `tb ~ targetBaseMeasure` of
the capped squared tracking error `min (ofReal targetBaseSqCap) (ofReal ((l - targetLatencyAt t)²))`
is at least `targetBaseSqFloor > 0`! -/
theorem lintegral_targetBase_sq_cap_ge (rem : NonTargetSpace H R) (t : Time) (l : ℝ) :
    targetBaseSqFloor
      ≤ ∫⁻ tb : TargetBaseSpace H R,
          min (ENNReal.ofReal targetBaseSqCap)
            (ENNReal.ofReal ((l - PathSample.targetLatencyAt
              (extractHyper (splitTargetEquiv.symm (tb, rem)).1) t) ^ 2))
        ∂targetBaseMeasure := by
  set p0 : UnifiedSpace H R := splitTargetEquiv.symm (zeroTargetBase, rem)
  set m : ℤ := PathSample.targetRegime (extractHyper p0.1) t
  set α : ℝ := 1
  have hα_ge : Real.exp (-1 / 2 : ℝ) ≤ α := Real.exp_le_one_iff.mpr (by norm_num)
  have hα_pos : 0 < α := by norm_num
  let cm : {c : HyperCoord H R // isTargetBaseCoord c} := ⟨.targetRegimeParam 0 m, trivial⟩
  have hfn : ∀ tb : TargetBaseSpace H R,
      PathSample.targetLatencyAt (extractHyper (splitTargetEquiv.symm (tb, rem)).1) t
        = PathSample.logNorm (Real.log (1 / 20)) (7 / 20) (tb cm) * α :=
    targetLatencyAt_splitTarget rem t
  simp_rw [hfn]
  have hmp : MeasurePreserving (fun tb : TargetBaseSpace H R => tb cm)
      targetBaseMeasure (gaussianReal 0 1) :=
    measurePreserving_eval_infinitePi (fun c : {c : HyperCoord H R // isTargetBaseCoord c} =>
      hyperCoordLaw c.1) cm
  let f : ℝ → ℝ≥0∞ := fun g =>
    min (ENNReal.ofReal targetBaseSqCap)
      (ENNReal.ofReal ((l - PathSample.logNorm (Real.log (1 / 20)) (7 / 20) g * α) ^ 2))
  have hmeas_f : Measurable f :=
    measurable_const.min (ENNReal.measurable_ofReal.comp
      ((measurable_const.sub (((Real.continuous_exp.comp
        (continuous_const.add
          (continuous_const.mul continuous_id))).measurable).mul_const α)).pow_const 2))
  change targetBaseSqFloor ≤ ∫⁻ tb : TargetBaseSpace H R, f (tb cm) ∂targetBaseMeasure
  rw [hmp.lintegral_comp hmeas_f]
  set lo : ℝ := (1 / 20 : ℝ) * Real.exp (-7 / 20)
  set hi : ℝ := (1 / 20 : ℝ) * Real.exp (7 / 20)
  set mid : ℝ := (lo + hi) / 2
  set δ : ℝ := (hi - lo) / 2
  have hcap_eq : targetBaseSqCap = Real.exp (-1) * δ ^ 2 := by
    unfold targetBaseSqCap; dsimp only [δ, lo, hi]; ring
  have hδ_pos : 0 < δ := by
    dsimp only [δ, lo, hi]
    have : Real.exp (-7 / 20 : ℝ) < Real.exp (7 / 20 : ℝ) := Real.exp_lt_exp.mpr (by norm_num)
    linarith
  have hln_eq : ∀ g : ℝ, PathSample.logNorm (Real.log (1 / 20)) (7 / 20) g
      = (1 / 20 : ℝ) * Real.exp ((7 / 20 : ℝ) * g) := fun g => by
    unfold PathSample.logNorm
    rw [Real.exp_add, Real.exp_log (by norm_num)]
  have hsym_meas : gaussianReal 0 1 (Set.Iic (-1 : ℝ)) = gaussianReal 0 1 (Set.Ici (1 : ℝ)) := by
    have hneg : Measure.map (fun g : ℝ => -g) (gaussianReal 0 1) = gaussianReal 0 1 := by
      rw [gaussianReal_map_neg, neg_zero]
    have hpre : (fun g : ℝ => -g) ⁻¹' Set.Ici (1 : ℝ) = Set.Iic (-1 : ℝ) := by
      ext g; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic]
      constructor <;> intro h <;> linarith
    calc gaussianReal 0 1 (Set.Iic (-1 : ℝ))
        = gaussianReal 0 1 ((fun g : ℝ => -g) ⁻¹' Set.Ici (1 : ℝ)) := by rw [hpre]
      _ = (Measure.map (fun g : ℝ => -g) (gaussianReal 0 1)) (Set.Ici (1 : ℝ)) :=
            (Measure.map_apply measurable_neg measurableSet_Ici).symm
      _ = gaussianReal 0 1 (Set.Ici (1 : ℝ)) := by rw [hneg]
  rcases le_or_gt (l / α) mid with hle | hgt
  · calc targetBaseSqFloor
        = ∫⁻ _g in Set.Ici (1 : ℝ), ENNReal.ofReal targetBaseSqCap ∂(gaussianReal 0 1) := by
            rw [setLIntegral_const, mul_comm]; rfl
      _ ≤ ∫⁻ g in Set.Ici (1 : ℝ), f g ∂(gaussianReal 0 1) := by
            refine setLIntegral_mono' measurableSet_Ici fun g hg => le_min le_rfl ?_
            refine ENNReal.ofReal_le_ofReal ?_
            rw [hcap_eq]
            have hge : hi ≤ PathSample.logNorm (Real.log (1 / 20)) (7 / 20) g := by
              rw [hln_eq]
              exact mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (by linarith [Set.mem_Ici.mp hg])) (by norm_num)
            have hdiff : δ ≤ PathSample.logNorm (Real.log (1 / 20)) (7 / 20) g - l / α := by
              dsimp only [δ, mid] at *; linarith
            have hmul : α * δ ≤ PathSample.logNorm (Real.log (1 / 20)) (7 / 20) g * α - l := by
              have h1 := mul_le_mul_of_nonneg_left hdiff hα_pos.le
              have h2 : α * (l / α) = l := mul_div_cancel₀ l hα_pos.ne'
              linarith
            have hsq1 : (α * δ) ^ 2
                ≤ (l - PathSample.logNorm (Real.log (1 / 20)) (7 / 20) g * α) ^ 2 := by
              nlinarith [mul_nonneg hα_pos.le hδ_pos.le]
            have hsq2 : Real.exp (-1) ≤ α ^ 2 := by
              have he : Real.exp (-1 : ℝ) = Real.exp (-1 / 2 : ℝ) ^ 2 := by
                rw [sq, ← Real.exp_add]; congr 1; ring
              rw [he]
              exact pow_le_pow_left₀ (Real.exp_pos _).le hα_ge 2
            nlinarith [sq_nonneg δ]
      _ ≤ _ := setLIntegral_le_lintegral _ _
  · calc targetBaseSqFloor
        = ∫⁻ _g in Set.Iic (-1 : ℝ), ENNReal.ofReal targetBaseSqCap ∂(gaussianReal 0 1) := by
            rw [setLIntegral_const, hsym_meas, mul_comm]; rfl
      _ ≤ ∫⁻ g in Set.Iic (-1 : ℝ), f g ∂(gaussianReal 0 1) := by
            refine setLIntegral_mono' measurableSet_Iic fun g hg => le_min le_rfl ?_
            refine ENNReal.ofReal_le_ofReal ?_
            rw [hcap_eq]
            have hle_b : PathSample.logNorm (Real.log (1 / 20)) (7 / 20) g ≤ lo := by
              rw [hln_eq]
              exact mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (by linarith [Set.mem_Iic.mp hg])) (by norm_num)
            have hdiff : δ ≤ l / α - PathSample.logNorm (Real.log (1 / 20)) (7 / 20) g := by
              dsimp only [δ, mid] at *; linarith
            have hmul : α * δ ≤ l - PathSample.logNorm (Real.log (1 / 20)) (7 / 20) g * α := by
              have h1 := mul_le_mul_of_nonneg_left hdiff hα_pos.le
              have h2 : α * (l / α) = l := mul_div_cancel₀ l hα_pos.ne'
              linarith
            have hsq1 : (α * δ) ^ 2
                ≤ (l - PathSample.logNorm (Real.log (1 / 20)) (7 / 20) g * α) ^ 2 := by
              nlinarith [mul_nonneg hα_pos.le hδ_pos.le]
            have hsq2 : Real.exp (-1) ≤ α ^ 2 := by
              have he : Real.exp (-1 : ℝ) = Real.exp (-1 / 2 : ℝ) ^ 2 := by
                rw [sq, ← Real.exp_add]; congr 1; ring
              rw [he]
              exact pow_le_pow_left₀ (Real.exp_pos _).le hα_ge 2
            nlinarith [sq_nonneg δ]
      _ ≤ _ := setLIntegral_le_lintegral _ _

/-- **Explicit strictly positive tracking-vs-missed floor for ANY `TargetBlind` solution**
(including `FixedDelay.solution` for EVERY fixed latency `L : ℝ`, EVERY `copies : ℕ`) on
`UnifiedWorld`:
`min (c.tracking * targetBaseSqFloor * exp (-maxClockLogRate) / dep.rate, c.missed / 7)`
times `(1 / 4) * (1 - u) * exp (-maxClockLogRate) * dep.rate`! -/
def unifiedTargetBlindFloor (dep : Deployment H R) (c : Weights) (u : ℝ) : ℝ≥0∞ :=
  if 0 < R ∧ u < 1 then
    ENNReal.ofReal ((1 / 4 : ℝ) * (1 - u) * Real.exp (-maxClockLogRate) * dep.rate)
      * min ((c.tracking : ℝ≥0∞) * targetBaseSqFloor
              * ENNReal.ofReal (Real.exp (-maxClockLogRate) / dep.rate))
            ((c.missed : ℝ≥0∞) / 7)
  else 0

theorem unifiedTargetBlindFloor_pos (dep : Deployment H R) {c : Weights} {u : ℝ}
    (hR : 0 < R) (ht : 0 < c.tracking) (hm : 0 < c.missed) (hu : u < 1) :
    0 < unifiedTargetBlindFloor dep c u := by
  unfold unifiedTargetBlindFloor
  rw [ite_eq_left ⟨hR, hu⟩]
  have h1 : 0 < (1 / 4 : ℝ) * (1 - u) * Real.exp (-maxClockLogRate) * dep.rate := by
    have := dep.rate_pos; positivity
  have h2 : 0 < (c.tracking : ℝ≥0∞) * targetBaseSqFloor
      * ENNReal.ofReal (Real.exp (-maxClockLogRate) / dep.rate) :=
    ENNReal.mul_pos (ENNReal.mul_pos (ENNReal.coe_pos.mpr ht).ne' targetBaseSqFloor_pos.ne').ne'
      (ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos _) dep.rate_pos)).ne'
  have h3 : 0 < (c.missed : ℝ≥0∞) / 7 :=
    ENNReal.div_pos (ENNReal.coe_pos.mpr hm).ne' (by norm_num)
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr h1).ne' (lt_min h2 h3).ne'

/-- **`TargetBlind` (`FixedDelay`) long-run `leastExpectedCost` lower bound on `UnifiedWorld`:**
EVERY `TargetBlind` coded solution `τ` (including `FixedDelay.solution p` for ANY fixed latency
`L : ℝ`, ANY `copies : ℕ`, ANY `period`, ANY `slew`) with a.s. `WithinStep u` (`0 ≤ u < 1`)
and measurable accrued cost satisfies
`unifiedTargetBlindFloor dep c u`
`≤ τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c`.
In particular, when `0 < R`, `0 < c.tracking`, `0 < c.missed`, `u < 1`, EVERY `TargetBlind`
solution incurs strictly positive irreducible cost even on a zero-loss wired LAN. -/
theorem unified_targetBlind_leastExpectedCost_ge [DecidableEq H] (dep : Deployment H R)
    {Msg : Type} (τ : CodedSolution H R Msg) (lookahead : ℕ+) (c : Weights) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (htb : TargetBlind τ)
    (hmeas : ∀ T : Time, Measurable fun p : UnifiedSpace H R =>
      (unifiedWorld dep p).accruedCost (τ.plays (unifiedWorld dep p) lookahead) c T)
    (hstep : ∀ᵐ p ∂unifiedMeasure, τ.WithinStep (unifiedWorld dep p) lookahead u) :
    unifiedTargetBlindFloor dep c u
      ≤ τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [unifiedTargetBlindFloor]
  unfold unifiedTargetBlindFloor
  rw [ite_eq_left ⟨hR, hu1⟩]
  set unitMin : ℝ≥0∞ :=
    min ((c.tracking : ℝ≥0∞) * targetBaseSqFloor
          * ENNReal.ofReal (Real.exp (-maxClockLogRate) / dep.rate))
        ((c.missed : ℝ≥0∞) / 7)
  set coeff : ℝ≥0∞ :=
    ENNReal.ofReal ((1 / 4 : ℝ) * (1 - u) * Real.exp (-maxClockLogRate) * dep.rate)
  have hunit_ne_top : coeff * unitMin ≠ ⊤ := by
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    exact ne_top_of_le_ne_top
      (ENNReal.div_ne_top ENNReal.coe_ne_top (by norm_num)) (min_le_right _ _)
  -- Uniform finite cap `B < ⊤` so `obs n p := min B (accruedCost (T n) p / T n)` feeds straight
  -- into `CodedSolution.limsup_lintegral_le_leastExpectedCost_of_part`!
  set B : ℝ≥0∞ :=
    (c.tracking : ℝ≥0∞) * ENNReal.ofReal ((1 + 2 / dep.rate) * targetBaseSqCap) + coeff * unitMin
  have hB_ne_top : B ≠ ⊤ :=
    ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top, hunit_ne_top⟩
  let T : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hT_tend : Tendsto T atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hM₀_bound : ∀ M₀ : ℕ,
      unifiedMeasure (startGoodSet dep (M₀ : ℝ)) * (coeff * unitMin)
        ≤ τ.leastExpectedCost unifiedMeasure (unifiedWorld dep) lookahead c := by
    intro M₀
    let obs : ℕ → UnifiedSpace H R → ℝ≥0∞ := fun n p =>
      min B ((unifiedWorld dep p).accruedCost
        (τ.plays (unifiedWorld dep p) lookahead) c (T n) / ENNReal.ofReal (T n))
    have hobs_bdd : ∀ n p, obs n p ≤ B := fun n p => min_le_left _ _
    have hobs_path : ∀ᵐ p ∂unifiedMeasure, ∀ n,
        obs n p ≤ (unifiedWorld dep p).accruedCost
          (τ.plays (unifiedWorld dep p) lookahead) c (T n) / ENNReal.ofReal (T n) :=
      ae_of_all _ fun _ _ => min_le_right _ _
    have hrf := τ.limsup_lintegral_le_leastExpectedCost_of_part (P := unifiedMeasure)
      (world := unifiedWorld dep) (lookahead := lookahead) (c := c)
      hT_tend hB_ne_top hobs_bdd (fun _ _ => le_rfl) hobs_path
    -- Show `unifiedMeasure (startGoodSet dep M₀) * (coeff * unitMin) ≤ ∫⁻ p, obs n p` eventually.
    have hevent : ∀ᶠ n : ℕ in atTop,
        unifiedMeasure (startGoodSet dep (M₀ : ℝ)) * (coeff * unitMin)
          ≤ ∫⁻ p, obs n p ∂unifiedMeasure := by
      have hden : 0 < (1 - u) * Real.exp (-2 * maxClockLogRate) :=
        mul_pos (by linarith) (Real.exp_pos _)
      obtain ⟨N₀, hN₀⟩ := exists_nat_ge
        (16 * ((M₀ : ℝ) + 2 / dep.rate) / ((1 - u) * Real.exp (-2 * maxClockLogRate)))
      filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
      have hT_ge1 : (1 : ℝ) ≤ T n := by dsimp only [T]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hT_pos : 0 < T n := lt_of_lt_of_le zero_lt_one hT_ge1
      have hT_big : 16 * ((M₀ : ℝ) + 2 / dep.rate)
          ≤ (1 - u) * Real.exp (-2 * maxClockLogRate) * T n := by
        have h1 : 16 * ((M₀ : ℝ) + 2 / dep.rate) / ((1 - u) * Real.exp (-2 * maxClockLogRate))
            ≤ T n := by
          have hn' : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          dsimp only [T]; linarith
        have h2 := mul_le_mul_of_nonneg_left h1 hden.le
        rwa [mul_div_cancel₀ _ hden.ne'] at h2
      have hmp := measurePreserving_splitTargetEquiv (H := H) (R := R)
      have hmeas_obs : Measurable fun x : TargetBaseSpace H R × NonTargetSpace H R =>
          obs n (splitTargetEquiv.symm x) :=
        (measurable_const.min (((hmeas (T n)).div_const _))).comp splitTargetEquiv.symm.measurable
      have hfub : ∫⁻ p, obs n p ∂unifiedMeasure
          = ∫⁻ rem, ∫⁻ tb, obs n (splitTargetEquiv.symm (tb, rem))
            ∂targetBaseMeasure ∂nonTargetMeasure := by
        have h1 := hmp.lintegral_comp (f := fun x => obs n (splitTargetEquiv.symm x)) hmeas_obs
        simp only [MeasurableEquiv.symm_apply_apply] at h1
        rw [h1, lintegral_prod_symm _ hmeas_obs.aemeasurable]
      have hstep_rem : ∀ᵐ rem ∂nonTargetMeasure,
          τ.WithinStep (unifiedWorld dep (splitTargetEquiv.symm (zeroTargetBase, rem)))
            lookahead u := by
        have hmp_inv : MeasurePreserving (splitTargetEquiv (H := H) (R := R)).symm
            (targetBaseMeasure.prod nonTargetMeasure) unifiedMeasure := hmp.symm
        have hstep_prod : ∀ᵐ x ∂(targetBaseMeasure.prod nonTargetMeasure),
            τ.WithinStep (unifiedWorld dep (splitTargetEquiv.symm x)) lookahead u :=
          hmp_inv.quasiMeasurePreserving.ae hstep
        have hswap : ∀ᵐ y ∂(nonTargetMeasure.prod targetBaseMeasure),
            τ.WithinStep (unifiedWorld dep (splitTargetEquiv.symm (Prod.swap y))) lookahead u :=
          (Measure.measurePreserving_swap (μ := nonTargetMeasure)
            (ν := targetBaseMeasure)).quasiMeasurePreserving.ae hstep_prod
        have hcur := Measure.ae_ae_of_ae_prod hswap
        filter_upwards [hcur] with rem htb_ae
        obtain ⟨tb, htb_ok⟩ := htb_ae.exists
        have hpl_eq := targetBlind_plays_eq htb
          (unifiedWorld_sameExceptTarget dep tb zeroTargetBase rem) lookahead
        intro r k x y hx hy h1 h2
        rw [← hpl_eq] at hx hy
        exact htb_ok r k x y hx hy h1 h2
      let startGoodNT : Set (NonTargetSpace H R) :=
        {rem | ∀ r : Fin R, PathSample.devStartTime (extractDyn rem.2) (dep.device r) ≤ (M₀ : ℝ)}
      have hsg_m : MeasurableSet startGoodNT := by
        have heq : startGoodNT = ⋂ r : Fin R,
            {rem : NonTargetSpace H R | (1 / 4 : ℝ) * rem.2 (.devStartG (dep.device r))
              ≤ (M₀ : ℝ)} := by
          ext rem; simp [startGoodNT, PathSample.devStartTime, extractDyn, extractDynCoord]
        rw [heq]
        exact MeasurableSet.iInter fun r => measurableSet_le
          (measurable_const.mul ((measurable_pi_apply (DynCoord.devStartG (dep.device r))).comp
            measurable_snd)) measurable_const
      have hsg_meas :
          nonTargetMeasure startGoodNT = unifiedMeasure (startGoodSet dep (M₀ : ℝ)) := by
        have hpre : splitTargetEquiv ⁻¹' (Set.univ ×ˢ startGoodNT) = startGoodSet dep (M₀ : ℝ) := by
          ext p
          simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and,
            startGoodNT, startGoodSet, Set.mem_ofPred_eq]
          rfl
        rw [← hpre, hmp.measure_preimage (MeasurableSet.univ.prod hsg_m).nullMeasurableSet,
          Measure.prod_prod, measure_univ, one_mul]
      have hfiber : ∀ᵐ rem ∂nonTargetMeasure, rem ∈ startGoodNT →
          coeff * unitMin ≤ ∫⁻ tb, obs n (splitTargetEquiv.symm (tb, rem)) ∂targetBaseMeasure := by
        filter_upwards [hstep_rem] with rem hstep_r hrem_sg
        set p0 : UnifiedSpace H R := splitTargetEquiv.symm (zeroTargetBase, rem)
        set w0 := unifiedWorld dep p0
        set plays0 := τ.plays w0 lookahead
        set N := Nat.ceil (Real.exp maxClockLogRate * dep.rate * T n) + 1
        have hsim_all : ∀ tb,
            SameExceptTarget (unifiedWorld dep (splitTargetEquiv.symm (tb, rem))) w0 :=
          fun tb => unifiedWorld_sameExceptTarget dep tb zeroTargetBase rem
        have hpl_all : ∀ tb,
            τ.plays (unifiedWorld dep (splitTargetEquiv.symm (tb, rem))) lookahead = plays0 :=
          fun tb => targetBlind_plays_eq htb (hsim_all tb) lookahead
        set M : Fin R → ℕ := fun r =>
          ∑ k ∈ Finset.range (speakerSampleCount dep p0 r (T n)), missedAt (plays0 r) k
        set missedAvg : ℝ≥0∞ :=
          ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (c.missed : ℝ≥0∞) * (M r : ℝ≥0∞)) / ENNReal.ofReal (T n)
        -- Split into two cases on `missedAvg` (independent of `tb`) so `min B` drops cleanly.
        by_cases hmis_big : coeff * unitMin ≤ missedAvg
        · -- Case 1: `missedAvg ≥ coeff * unitMin` already, independently of `tb`!
          have hpt : ∀ tb : TargetBaseSpace H R,
              coeff * unitMin ≤ obs n (splitTargetEquiv.symm (tb, rem)) := fun tb => by
            dsimp only [obs]
            refine le_min (le_add_self) (hmis_big.trans (ENNReal.div_le_div_right ?_ _))
            rw [hpl_all tb]
            set w := unifiedWorld dep (splitTargetEquiv.symm (tb, rem))
            have hspk_eq : w.speaker = w0.speaker := (hsim_all tb).speaker
            have hmis_le : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (c.missed : ℝ≥0∞) * (M r : ℝ≥0∞)
                ≤ (c.missed : ℝ≥0∞) * w.accruedOutputs
                    (fun r k => (missedAt (plays0 r) k : ℝ≥0∞)) (T n) := by
              unfold World.accruedOutputs
              conv_rhs => rw [mul_left_comm, Finset.mul_sum]
              refine mul_le_mul_right (Finset.sum_le_sum fun r _ => mul_le_mul_right ?_ _) _
              dsimp only [M]; rw [Nat.cast_sum]
              refine (Finset.sum_le_sum fun k hk => ?_).trans (sum_le_tsum _)
              have hout_lt : (w.speaker r).out k < T n := by
                rw [hspk_eq]
                exact not_le.mp
                  (Nat.find_min (exists_out_ge dep p0 r (T n)) (Finset.mem_range.mp hk))
              rw [ite_eq_left hout_lt]
            unfold World.accruedCost
            exact hmis_le.trans (le_trans le_add_self (le_add_right le_rfl))
          calc coeff * unitMin = ∫⁻ _tb, coeff * unitMin ∂targetBaseMeasure := by
                rw [lintegral_const, measure_univ, mul_one]
            _ ≤ _ := lintegral_mono hpt
        · -- Case 2: `missedAvg < coeff * unitMin`! Capped tracking + missed is `≤ B` everywhere!
          have hmis_lt : missedAvg ≤ coeff * unitMin := (not_le.mp hmis_big).le
          -- Capped per-frame tracking sum (bounded by `c.tracking * (1 + 2/rate) * cap`).
          let capTrk : Fin R → TargetBaseSpace H R → ℝ≥0∞ := fun r tb =>
            (c.tracking : ℝ≥0∞) * ∑ m ∈ (Finset.range N).filter
                (fun m => w0.source.capture m < T n ∧ (w0.latency plays0 r m).isSome),
                min (ENNReal.ofReal targetBaseSqCap)
                  ((unifiedWorld dep (splitTargetEquiv.symm (tb, rem))).trackingAt plays0 r m)
                  * ENNReal.ofReal (Real.exp (-maxClockLogRate) / dep.rate)
          have hcap_le_B : ∀ tb : TargetBaseSpace H R,
              ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, capTrk r tb) / ENNReal.ofReal (T n)
                + missedAvg ≤ B := by
            intro tb
            refine add_le_add ?_ hmis_lt
            have hN_le : (N : ℝ) * (Real.exp (-maxClockLogRate) / dep.rate)
                ≤ (1 + 2 / dep.rate) * T n := by
              have hcl : (Nat.ceil (Real.exp maxClockLogRate * dep.rate * T n) : ℝ)
                  < Real.exp maxClockLogRate * dep.rate * T n + 1 :=
                Nat.ceil_lt_add_one (by have := dep.rate_pos; positivity)
              have hNr : (N : ℝ) ≤ Real.exp maxClockLogRate * dep.rate * T n + 2 := by
                dsimp only [N]; push_cast; linarith
              have hmul : (Real.exp maxClockLogRate * dep.rate * T n + 2)
                    * (Real.exp (-maxClockLogRate) / dep.rate)
                  = T n + 2 * Real.exp (-maxClockLogRate) / dep.rate := by
                have hne : dep.rate ≠ 0 := dep.rate_pos.ne'
                have hex : Real.exp maxClockLogRate * Real.exp (-maxClockLogRate) = 1 := by
                  rw [← Real.exp_add]; simp
                field_simp [hne]
                linear_combination (dep.rate * T n) * hex
              have he1 : Real.exp (-maxClockLogRate) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by linarith [maxClockLogRate_pos])
              have h1 := mul_le_mul_of_nonneg_right hNr
                (div_nonneg (Real.exp_pos (-maxClockLogRate)).le dep.rate_pos.le)
              have h2 : 2 * Real.exp (-maxClockLogRate) / dep.rate ≤ (2 / dep.rate) * T n := by
                have hpos : 0 < 2 / dep.rate := div_pos two_pos dep.rate_pos
                have h3 : 2 * Real.exp (-maxClockLogRate) / dep.rate ≤ 2 / dep.rate := by
                  rw [mul_div_right_comm]
                  exact mul_le_of_le_one_right (div_nonneg two_pos.le dep.rate_pos.le) he1
                nlinarith
              have hdist : (1 + 2 / dep.rate) * T n = T n + (2 / dep.rate) * T n := by ring
              linarith
            have hcap_each : ∀ r : Fin R, capTrk r tb
                ≤ (c.tracking : ℝ≥0∞) * ENNReal.ofReal ((1 + 2 / dep.rate) * targetBaseSqCap)
                  * ENNReal.ofReal (T n) := fun r => by
              dsimp only [capTrk]
              have hsum_le : ∑ m ∈ (Finset.range N).filter
                    (fun m => w0.source.capture m < T n ∧ (w0.latency plays0 r m).isSome),
                    min (ENNReal.ofReal targetBaseSqCap)
                      ((unifiedWorld dep (splitTargetEquiv.symm (tb, rem))).trackingAt plays0 r m)
                      * ENNReal.ofReal (Real.exp (-maxClockLogRate) / dep.rate)
                  ≤ (N : ℝ≥0∞) * (ENNReal.ofReal targetBaseSqCap
                      * ENNReal.ofReal (Real.exp (-maxClockLogRate) / dep.rate)) := by
                calc _ ≤ ∑ _m ∈ (Finset.range N).filter
                          (fun m => w0.source.capture m < T n ∧ (w0.latency plays0 r m).isSome),
                          (ENNReal.ofReal targetBaseSqCap
                            * ENNReal.ofReal (Real.exp (-maxClockLogRate) / dep.rate)) :=
                        Finset.sum_le_sum fun _ _ => mul_le_mul_left (min_le_left _ _) _
                  _ = (((Finset.range N).filter _).card : ℝ≥0∞)
                        * (ENNReal.ofReal targetBaseSqCap
                            * ENNReal.ofReal (Real.exp (-maxClockLogRate) / dep.rate)) := by
                        rw [Finset.sum_const, nsmul_eq_mul]
                  _ ≤ (N : ℝ≥0∞) * _ := by
                        refine mul_le_mul_left ?_ _
                        exact_mod_cast (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
              refine (mul_le_mul_right hsum_le _).trans ?_
              rw [mul_assoc]
              refine mul_le_mul_right ?_ _
              have hr1 : (N : ℝ≥0∞) * (ENNReal.ofReal targetBaseSqCap
                    * ENNReal.ofReal (Real.exp (-maxClockLogRate) / dep.rate))
                  = ENNReal.ofReal ((N : ℝ) * (Real.exp (-maxClockLogRate) / dep.rate)
                      * targetBaseSqCap) := by
                rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul targetBaseSqCap_pos.le,
                  ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
                congr 1; ring
              have hr2 :
                  ENNReal.ofReal ((1 + 2 / dep.rate) * targetBaseSqCap) * ENNReal.ofReal (T n)
                  = ENNReal.ofReal (((1 + 2 / dep.rate) * T n) * targetBaseSqCap) := by
                rw [← ENNReal.ofReal_mul (by
                  have := dep.rate_pos; have := targetBaseSqCap_pos; positivity)]
                congr 1; ring
              rw [hr1, hr2]
              exact ENNReal.ofReal_le_ofReal
                (mul_le_mul_of_nonneg_right hN_le targetBaseSqCap_pos.le)
            rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hT_pos).ne')
              (Or.inl ENNReal.ofReal_ne_top)]
            calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, capTrk r tb
                ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R,
                    ((c.tracking : ℝ≥0∞) * ENNReal.ofReal ((1 + 2 / dep.rate) * targetBaseSqCap)
                      * ENNReal.ofReal (T n)) :=
                    mul_le_mul_right (Finset.sum_le_sum fun r _ => hcap_each r) _
              _ = (c.tracking : ℝ≥0∞) * ENNReal.ofReal ((1 + 2 / dep.rate) * targetBaseSqCap)
                    * ENNReal.ofReal (T n) := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                      ← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hR.ne')
                        (ENNReal.natCast_ne_top R), one_mul]
          have hcap_le_cost : ∀ tb : TargetBaseSpace H R,
              ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, capTrk r tb) / ENNReal.ofReal (T n) + missedAvg
                ≤ (unifiedWorld dep (splitTargetEquiv.symm (tb, rem))).accruedCost
                    (τ.plays (unifiedWorld dep (splitTargetEquiv.symm (tb, rem))) lookahead) c (T n)
                  / ENNReal.ofReal (T n) := fun tb => by
            rw [hpl_all tb, ← ENNReal.add_div]
            refine ENNReal.div_le_div_right ?_ _
            set w := unifiedWorld dep (splitTargetEquiv.symm (tb, rem))
            have hsrc_eq : w.source = w0.source := (hsim_all tb).source
            have hspk_eq : w.speaker = w0.speaker := (hsim_all tb).speaker
            have htrk_le : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, capTrk r tb
                ≤ (c.tracking : ℝ≥0∞) * w.accruedFrames (w.trackingCost plays0) (T n) := by
              unfold World.accruedFrames World.trackingCost
              have htsum_sum : ∀ (s : Finset (Fin R)) (f : Fin R → ℕ → ℝ≥0∞),
                  ∑' m, ∑ r ∈ s, f r m = ∑ r ∈ s, ∑' m, f r m := by
                intro s f
                induction s using Finset.induction_on with
                | empty => simp
                | insert a s ha ih =>
                    simp_rw [Finset.sum_insert ha]
                    rw [tsum_add, ih]
              have hrw : (c.tracking : ℝ≥0∞) * ∑' m, (if w.source.capture m < T n then
                    ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, w.trackingAt plays0 r m)
                      * ENNReal.ofReal (w.source.capture (m + 1) - w.source.capture m) else 0)
                  = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (c.tracking : ℝ≥0∞) * ∑' m,
                      (if w.source.capture m < T n then
                        w.trackingAt plays0 r m
                          * ENNReal.ofReal (w.source.capture (m + 1) - w.source.capture m)
                        else 0) := by
                rw [← ENNReal.tsum_mul_left]
                have hinner : ∀ m, (c.tracking : ℝ≥0∞) * (if w.source.capture m < T n then
                      ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, w.trackingAt plays0 r m)
                        * ENNReal.ofReal (w.source.capture (m + 1) - w.source.capture m) else 0)
                    = (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (c.tracking : ℝ≥0∞)
                        * (if w.source.capture m < T n then
                          w.trackingAt plays0 r m
                            * ENNReal.ofReal (w.source.capture (m + 1) - w.source.capture m)
                          else 0) := by
                  intro m; split_ifs
                  · rw [mul_assoc ((R : ℝ≥0∞)⁻¹), mul_left_comm (c.tracking : ℝ≥0∞),
                      Finset.sum_mul, Finset.mul_sum]
                  · simp
                simp_rw [hinner, ENNReal.tsum_mul_left]
                congr 1
                rw [htsum_sum]
                refine Finset.sum_congr rfl fun r _ => ENNReal.tsum_mul_left
              rw [hrw]
              refine mul_le_mul_right (Finset.sum_le_sum fun r _ => mul_le_mul_right ?_ _) _
              refine (Finset.sum_le_sum fun m hm => ?_).trans (sum_le_tsum _)
              have hcap_lt : w.source.capture m < T n := by
                rw [hsrc_eq]; exact (Finset.mem_filter.mp hm).2.1
              rw [ite_eq_left hcap_lt]
              exact mul_le_mul' (min_le_right _ _) (ENNReal.ofReal_le_ofReal
                (captureAt_succ_sub_bounds (extractHyper (splitTargetEquiv.symm (tb, rem)).1)
                  (extractDyn (splitTargetEquiv.symm (tb, rem)).2) (extractRegular _ _) dep m).1)
            have hmis_le : (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (c.missed : ℝ≥0∞) * (M r : ℝ≥0∞)
                ≤ (c.missed : ℝ≥0∞) * w.accruedOutputs
                    (fun r k => (missedAt (plays0 r) k : ℝ≥0∞)) (T n) := by
              unfold World.accruedOutputs
              conv_rhs => rw [mul_left_comm, Finset.mul_sum]
              refine mul_le_mul_right (Finset.sum_le_sum fun r _ => mul_le_mul_right ?_ _) _
              dsimp only [M]; rw [Nat.cast_sum]
              refine (Finset.sum_le_sum fun k hk => ?_).trans (sum_le_tsum _)
              have hout_lt : (w.speaker r).out k < T n := by
                rw [hspk_eq]
                exact not_le.mp
                  (Nat.find_min (exists_out_ge dep p0 r (T n)) (Finset.mem_range.mp hk))
              rw [ite_eq_left hout_lt]
            have hacc_ge : (c.tracking : ℝ≥0∞) * w.accruedFrames (w.trackingCost plays0) (T n)
                  + (c.missed : ℝ≥0∞) * w.accruedOutputs
                      (fun r k => (missedAt (plays0 r) k : ℝ≥0∞)) (T n)
                ≤ w.accruedCost plays0 c (T n) := by
              unfold World.accruedCost
              have h1 : (c.tracking : ℝ≥0∞) * w.accruedFrames (w.trackingCost plays0) (T n)
                  ≤ (c.sync : ℝ≥0∞) * w.accruedFrames (w.syncCost plays0) (T n)
                    + (c.latency : ℝ≥0∞) * w.accruedFrames (w.latencyCost plays0) (T n)
                    + (c.tracking : ℝ≥0∞) * w.accruedFrames (w.trackingCost plays0) (T n) :=
                le_add_self
              have h2 : (c.missed : ℝ≥0∞) * w.accruedOutputs
                      (fun r k => (missedAt (plays0 r) k : ℝ≥0∞)) (T n)
                  ≤ (c.roughness : ℝ≥0∞) * w.accruedOutputs (w.roughnessCost plays0) (T n)
                    + (c.missed : ℝ≥0∞) * w.accruedOutputs
                        (fun r k => (missedAt (plays0 r) k : ℝ≥0∞)) (T n)
                    + (c.discontinuities : ℝ≥0∞) * w.accruedOutputs
                        (fun r k => (discontinuityAt (plays0 r) k : ℝ≥0∞)) (T n) :=
                le_trans le_add_self (le_add_right le_rfl)
              simpa [add_assoc] using add_le_add h1 h2
            exact (add_le_add htrk_le hmis_le).trans hacc_ge
          have hcap_meas : ∀ (r : Fin R) (m : ℕ), Measurable fun tb : TargetBaseSpace H R =>
              min (ENNReal.ofReal targetBaseSqCap)
                ((unifiedWorld dep (splitTargetEquiv.symm (tb, rem))).trackingAt plays0 r m)
                * ENNReal.ofReal (Real.exp (-maxClockLogRate) / dep.rate) := fun r m => by
            unfold World.trackingAt
            have hlat_eq : ∀ tb,
                (unifiedWorld dep (splitTargetEquiv.symm (tb, rem))).latency plays0 r m
                = w0.latency plays0 r m := fun tb => by
              unfold World.latency World.playTime
              rw [(hsim_all tb).source, (hsim_all tb).speaker]
            simp_rw [hlat_eq]
            cases hln : w0.latency plays0 r m with
            | none => exact measurable_const
            | some l =>
                have htgt_eq : ∀ tb : TargetBaseSpace H R,
                    (unifiedWorld dep (splitTargetEquiv.symm (tb, rem))).target m
                    = PathSample.targetLatencyAt
                        (extractHyper (splitTargetEquiv.symm (tb, rem)).1) (w0.source.capture m) :=
                  fun tb => by
                    change PathSample.targetLatencyAt _
                      ((unifiedWorld dep (splitTargetEquiv.symm (tb, rem))).source.capture m) = _
                    rw [(hsim_all tb).source]
                simp_rw [htgt_eq, targetLatencyAt_splitTarget rem (w0.source.capture m)]
                let mr := PathSample.targetRegime (extractHyper p0.1) (w0.source.capture m)
                let cm : {c : HyperCoord H R // isTargetBaseCoord c} :=
                  ⟨.targetRegimeParam 0 mr, trivial⟩
                exact (measurable_const.min (ENNReal.measurable_ofReal.comp
                  ((measurable_const.sub (((Real.continuous_exp.comp
                    (continuous_const.add (continuous_const.mul continuous_id))).measurable.comp
                    (measurable_pi_apply cm)).mul_const _)).pow_const 2))).mul_const _
          have hper_spk : ∀ r : Fin R,
              ENNReal.ofReal (T n) * (coeff * unitMin)
                ≤ (∫⁻ tb, capTrk r tb ∂targetBaseMeasure)
                  + (c.missed : ℝ≥0∞) * (M r : ℝ≥0∞) := by
            intro r
            set Cov := (Finset.range N).filter fun m =>
              w0.source.capture m < T n ∧ (w0.latency plays0 r m).isSome
            dsimp only [capTrk]
            rw [lintegral_const_mul _ (Finset.measurable_sum _ fun m _ => hcap_meas r m),
              lintegral_finsetSum _ fun m _ => hcap_meas r m]
            have htrk_each : ∀ m ∈ Cov,
                targetBaseSqFloor * ENNReal.ofReal (Real.exp (-maxClockLogRate) / dep.rate)
                  ≤ ∫⁻ tb, min (ENNReal.ofReal targetBaseSqCap)
                        ((unifiedWorld dep (splitTargetEquiv.symm (tb, rem))).trackingAt plays0 r m)
                      * ENNReal.ofReal (Real.exp (-maxClockLogRate) / dep.rate)
                    ∂targetBaseMeasure := by
              intro m hm
              obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hm).2.2
              have hlat_eq : ∀ tb,
                  min (ENNReal.ofReal targetBaseSqCap)
                    ((unifiedWorld dep (splitTargetEquiv.symm (tb, rem))).trackingAt plays0 r m)
                  = min (ENNReal.ofReal targetBaseSqCap)
                      (ENNReal.ofReal ((l - PathSample.targetLatencyAt
                        (extractHyper (splitTargetEquiv.symm (tb, rem)).1)
                        (w0.source.capture m)) ^ 2)) := fun tb => by
                congr 1
                unfold World.trackingAt
                have hlat :
                    (unifiedWorld dep (splitTargetEquiv.symm (tb, rem))).latency plays0 r m
                      = some l := by
                  unfold World.latency World.playTime at hl ⊢
                  rw [(hsim_all tb).source, (hsim_all tb).speaker]; exact hl
                rw [hlat]
                change ENNReal.ofReal ((l - PathSample.targetLatencyAt _
                  ((unifiedWorld dep (splitTargetEquiv.symm (tb, rem))).source.capture m)) ^ 2) = _
                rw [(hsim_all tb).source]
              simp_rw [hlat_eq]
              have hm_min : Measurable fun tb : TargetBaseSpace H R =>
                  min (ENNReal.ofReal targetBaseSqCap)
                    (ENNReal.ofReal ((l - PathSample.targetLatencyAt
                      (extractHyper (splitTargetEquiv.symm (tb, rem)).1)
                      (w0.source.capture m)) ^ 2)) := by
                simp_rw [targetLatencyAt_splitTarget rem (w0.source.capture m)]
                let mr := PathSample.targetRegime (extractHyper p0.1) (w0.source.capture m)
                let cm : {c : HyperCoord H R // isTargetBaseCoord c} :=
                  ⟨.targetRegimeParam 0 mr, trivial⟩
                exact measurable_const.min (ENNReal.measurable_ofReal.comp
                  ((measurable_const.sub (((Real.continuous_exp.comp
                    (continuous_const.add (continuous_const.mul continuous_id))).measurable.comp
                    (measurable_pi_apply cm)).mul_const _)).pow_const 2))
              rw [lintegral_mul_const _ hm_min]
              exact mul_le_mul_left (lintegral_targetBase_sq_cap_ge rem (w0.source.capture m) l) _
            have hcov_bd := unifiedWorld_covered_add_missed_ge dep lookahead τ hu0 hu1 p0 hstep_r r
              (Nat.cast_nonneg M₀) hrem_sg hT_pos hT_big
            have hcov_enn :
                ENNReal.ofReal (T n) * coeff ≤ (Cov.card : ℝ≥0∞) + 7 * (M r : ℝ≥0∞) := by
              have hmul : ENNReal.ofReal (T n) * coeff
                  = ENNReal.ofReal
                      ((1 / 4 : ℝ) * (1 - u) * Real.exp (-maxClockLogRate) * dep.rate * T n) := by
                dsimp only [coeff]
                rw [← ENNReal.ofReal_mul hT_pos.le]; congr 1; ring
              rw [hmul]
              have hrhs : ENNReal.ofReal ((Cov.card : ℝ) + 7 * (M r : ℝ))
                  = (Cov.card : ℝ≥0∞) + 7 * (M r : ℝ≥0∞) := by
                rw [ENNReal.ofReal_add (Nat.cast_nonneg _) (by positivity), ENNReal.ofReal_natCast,
                  ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
              rw [← hrhs]
              exact ENNReal.ofReal_le_ofReal hcov_bd
            calc ENNReal.ofReal (T n) * (coeff * unitMin)
                = (ENNReal.ofReal (T n) * coeff) * unitMin := by ring
              _ ≤ ((Cov.card : ℝ≥0∞) + 7 * (M r : ℝ≥0∞)) * unitMin := mul_le_mul_left hcov_enn _
              _ = (Cov.card : ℝ≥0∞) * unitMin + (7 * (M r : ℝ≥0∞)) * unitMin := add_mul _ _ _
              _ ≤ (Cov.card : ℝ≥0∞) * ((c.tracking : ℝ≥0∞) * targetBaseSqFloor
                      * ENNReal.ofReal (Real.exp (-maxClockLogRate) / dep.rate))
                    + (7 * (M r : ℝ≥0∞)) * ((c.missed : ℝ≥0∞) / 7) :=
                    add_le_add (mul_le_mul_right (min_le_left _ _) _)
                      (mul_le_mul_right (min_le_right _ _) _)
              _ = (c.tracking : ℝ≥0∞) * ∑ _m ∈ Cov,
                      (targetBaseSqFloor * ENNReal.ofReal (Real.exp (-maxClockLogRate) / dep.rate))
                    + (c.missed : ℝ≥0∞) * (M r : ℝ≥0∞) := by
                    congr 1
                    · rw [Finset.sum_const, nsmul_eq_mul]; ring
                    · rw [mul_comm (7 : ℝ≥0∞) (M r : ℝ≥0∞), mul_assoc,
                        ENNReal.mul_div_cancel (by norm_num) (by norm_num), mul_comm]
              _ ≤ _ := add_le_add (mul_le_mul_right (Finset.sum_le_sum htrk_each) _) le_rfl
          have havg_const : (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R, (ENNReal.ofReal (T n) * (coeff * unitMin))
              = ENNReal.ofReal (T n) * (coeff * unitMin) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
              ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hR.ne') (ENNReal.natCast_ne_top R),
              one_mul]
          have htot_ge : ENNReal.ofReal (T n) * (coeff * unitMin)
              ≤ (∫⁻ tb, (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, capTrk r tb ∂targetBaseMeasure)
                + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (c.missed : ℝ≥0∞) * (M r : ℝ≥0∞) := by
            calc ENNReal.ofReal (T n) * (coeff * unitMin)
                = (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R, (ENNReal.ofReal (T n) * (coeff * unitMin)) :=
                    havg_const.symm
              _ ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
                    ((∫⁻ tb, capTrk r tb ∂targetBaseMeasure) + (c.missed : ℝ≥0∞) * (M r : ℝ≥0∞)) :=
                    mul_le_mul_right (Finset.sum_le_sum fun r _ => hper_spk r) _
              _ = ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ∫⁻ tb, capTrk r tb ∂targetBaseMeasure)
                    + (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, (c.missed : ℝ≥0∞) * (M r : ℝ≥0∞) := by
                    rw [Finset.sum_add_distrib, mul_add]
              _ = _ := by
                    congr 1
                    rw [lintegral_const_mul' _ _
                        (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hR.ne')),
                      lintegral_finsetSum _ fun r _ => (Finset.measurable_sum _ fun m _ =>
                        hcap_meas r m).const_mul _]
          have hdiv_ge : coeff * unitMin
              ≤ ∫⁻ tb, (((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, capTrk r tb)
                  / ENNReal.ofReal (T n) + missedAvg)
                ∂targetBaseMeasure := by
            have hmeas_sum : Measurable fun tb => (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, capTrk r tb :=
              (Finset.measurable_sum _ fun r _ =>
                (Finset.measurable_sum _ fun m _ => hcap_meas r m).const_mul _).const_mul _
            rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
            dsimp only [missedAvg]
            simp_rw [div_eq_mul_inv]
            rw [lintegral_mul_const _ hmeas_sum, ← add_mul]
            simp_rw [← div_eq_mul_inv]
            rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hT_pos).ne')
              (Or.inl ENNReal.ofReal_ne_top), mul_comm]
            exact htot_ge
          refine hdiv_ge.trans (lintegral_mono fun tb => ?_)
          exact le_min (hcap_le_B tb) (hcap_le_cost tb)
      -- Integrate `hfiber` over `rem ∈ startGoodNT`!
      rw [hfub, ← hsg_meas]
      calc nonTargetMeasure startGoodNT * (coeff * unitMin)
          = ∫⁻ _rem in startGoodNT, (coeff * unitMin) ∂nonTargetMeasure := by
              rw [setLIntegral_const, mul_comm]
        _ ≤ ∫⁻ rem in startGoodNT,
              ∫⁻ tb, obs n (splitTargetEquiv.symm (tb, rem))
                ∂targetBaseMeasure ∂nonTargetMeasure := by
              refine setLIntegral_mono_ae' hsg_m ?_
              filter_upwards [hfiber] with rem hr hmem using hr hmem
        _ ≤ _ := setLIntegral_le_lintegral _ _
    exact (le_liminf_of_le (by isBoundedDefault) hevent).trans
      ((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans hrf)
  have hstart_lim :
      Tendsto (fun M₀ : ℕ => unifiedMeasure (startGoodSet dep (M₀ : ℝ))) atTop (𝓝 1) := by
    have hmono : Monotone fun M₀ : ℕ => startGoodSet dep (M₀ : ℝ) := fun a b hab p hp r =>
      (hp r).trans (by exact_mod_cast hab)
    have hunion : (⋃ M₀ : ℕ, startGoodSet dep (M₀ : ℝ)) = Set.univ := by
      ext p
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, startGoodSet, Set.mem_ofPred_eq]
      set M := Finset.univ.sup' ⟨⟨0, hR⟩, Finset.mem_univ _⟩
        fun r => PathSample.devStartTime (extractDyn p.2) (dep.device r)
      obtain ⟨N, hN⟩ := exists_nat_ge M
      exact ⟨N, fun r => (Finset.le_sup'
        (f := fun r => PathSample.devStartTime (extractDyn p.2) (dep.device r))
        (Finset.mem_univ r)).trans hN⟩
    have hlim := MeasureTheory.tendsto_measure_iUnion_atTop (μ := unifiedMeasure) hmono
    rwa [hunion, measure_univ] at hlim
  have hlim := ENNReal.Tendsto.mul_const hstart_lim (b := coeff * unitMin) (Or.inr hunit_ne_top)
  rw [one_mul] at hlim
  exact le_of_tendsto hlim (Eventually.of_forall hM₀_bound)

/-- Direct specialization for `FixedDelay.solution`: EVERY `FixedDelay` parameterization
(`∀ L copies period slew`) with measurable accrued cost and a.s. `WithinStep u` (`0 ≤ u < 1`)
incurs `≥ unifiedTargetBlindFloor dep c u > 0` on `UnifiedWorld`! -/
theorem unified_fixedDelay_leastExpectedCost_ge [DecidableEq H] (dep : Deployment H R)
    (p : FixedDelay.Params H) (lookahead : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hmeas : ∀ T : Time, Measurable fun x : UnifiedSpace H R =>
      (unifiedWorld dep x).accruedCost
        ((FixedDelay.solution p).toCoded.plays (unifiedWorld dep x) lookahead) c T)
    (hstep : ∀ᵐ x ∂unifiedMeasure,
      (FixedDelay.solution p).toCoded.WithinStep (unifiedWorld dep x) lookahead u) :
    unifiedTargetBlindFloor dep c u
      ≤ (FixedDelay.solution p).toCoded.leastExpectedCost unifiedMeasure (unifiedWorld dep)
          lookahead c :=
  unified_targetBlind_leastExpectedCost_ge dep (FixedDelay.solution p).toCoded lookahead c hu0 hu1
    (fixedDelay_targetBlind p) hmeas hstep

end TargetBlindLower

end Unisono.Solutions.Adaptive.Unified
