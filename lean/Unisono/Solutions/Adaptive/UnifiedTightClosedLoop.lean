/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module

public import Unisono.Solutions.Adaptive.UnifiedTightSyncProb
public import Unisono.Solutions.Adaptive.UnifiedTightMeasurable

/-!
# Closed-Loop Telescoping Missed-Sample Bound & Deterministic RTT-Floor Invariant (`UnifiedTightClosedLoop`)

Bridges the deterministic execution of `unifiedTightSolution` on `UnifiedWorld` to sharp
probabilistic cost bounds without any `L_hard * discRate` resume-skip blowup (100% symbolic
parametric in `dep`, `lookahead`, all 6 weights `c : Weights`, and all `knobs : TightKnobs ℝ`;
zero hardcoded magic constants):

1. **Section 1 (`TelescopingMissedBound`):**
   - `sum_missedAt_telescoping_le`: exact deterministic pathwise telescoping bound on
     `∑ k < K, missedAt plays k` using only strict monotonicity (`x < y`), `WithinStep u`,
     and the hard playout deadline `L_hard`:
     `∑ k < K, missedAt ≤ 2 * M + D + (exp (2κ) - 1 + u) * K + exp κ * rate * L_hard + 2`,
     where `M` is the muted-sample count and `D` is the discontinuity count. Notice `L_hard`
     appears **once** (not multiplied by `D`), so it vanishes completely as `T → ∞`!
   - `unifiedTightSolution_longRun_missed_le`: lifts `sum_missedAt_telescoping_le` unconditionally
     over `unifiedMeasure` to
     `longRun missed ≤ 2 * muteRate + discRate + (exp (2κ) - 1 + u) * rate * exp κ`.
2. **Section 2 (`DeterministicRttFloorInvariant`):**
   - `TightRttFloorInv` & `tightRttFloorInv_run`: lightweight inductive run invariant proving
     `exp (-maxClockLogRate) * baseRtt θ dep.sender peer ≤ e.minRtt` deterministically for every
     stored sender edge `e` at every step `n`.
   - `unifiedTightSolution_plays_none_of_baseRtt_gt`: whenever
     `2 * tp.syncErrGate < tightRttFloor dep p knobs (dep.host r)`, `unifiedTightSolution`
     deterministically outputs `plays r k = none` for every sample `k` (giving zero sync,
     latency, tracking, roughness, and discontinuity cost on that high-RTT tail!).
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive (step_eq_cases states_succ_cases codedSendOf)
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.Unified (longRun_add_le longRun_const_mul_le
  longRun_le_of_nat_bound unifiedWorld_outCount_le lintegral_neg_devStartTime_le
  unifiedWorld_out_sub_bounds unifiedWorld_capture_sub_bounds
  codedSolution_plays_capture_lt_out)

variable {H : Type} {R : ℕ}

/-! ## Section 1: Exact Pathwise Telescoping Missed-Sample Bound -/

section TelescopingMissedBound

/-- Core list telescoping helper: given a strictly increasing list `ks` of played indices `< K`
with `plays k = some (x k)`, the sum of positive resume discrepancies `max 0 ((x k' - x k) - (k' - k))`
over adjacent pairs `(k, k')` in `ks` is bounded by the endpoint discrepancy
`(x kLast - x kFirst) - (kLast - kFirst)` plus `u * K` plus `M + D`! -/
private theorem list_sum_pos_disc_le {plays : ℕ → Option ℝ} {u : ℝ} (hu0 : 0 ≤ u)
    (hstep : ∀ k x y, plays k = some x → plays (k + 1) = some y → |y - x - 1| ≤ u)
    (hmono : ∀ i k x y, i < k → plays i = some x → plays k = some y → x < y)
    {val : ℕ → ℝ} (hval : ∀ k x, plays k = some x → val k = x) :
    ∀ (ks : List ℕ), ks.Pairwise (· < ·) → (∀ k ∈ ks, (plays k).isSome) →
      (∀ k, ks.head? = some k → True) →
      match ks with
      | [] => True
      | k₀ :: rest =>
          let kLast := (k₀ :: rest).getLast (List.cons_ne_nil _ _)
          let pairs := (k₀ :: rest).zip rest
          (pairs.map fun pq =>
              if pq.2 = pq.1 + 1 then (0 : ℝ)
              else max 0 ((val pq.2 - val pq.1) - ((pq.2 - pq.1 : ℕ) : ℝ))).sum
            ≤ (val kLast - val k₀) - ((kLast - k₀ : ℕ) : ℝ)
              + u * (rest.length : ℝ)
              + (pairs.map fun pq =>
                  if pq.2 = pq.1 + 1 then (0 : ℝ) else ((pq.2 - pq.1 : ℕ) : ℝ)).sum := by
  intro ks hpw hsome _
  induction ks with
  | nil => trivial
  | cons k₀ rest ih =>
      cases rest with
      | nil =>
          simp
      | cons k₁ tl =>
          have hpw' : (k₁ :: tl).Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
          have hsome' : ∀ k ∈ k₁ :: tl, (plays k).isSome := fun k hk =>
            hsome k (List.mem_cons_of_mem k₀ hk)
          have hih := ih hpw' hsome' (fun _ _ => trivial)
          have hk01 : k₀ < k₁ := (List.pairwise_cons.mp hpw).1 k₁ List.mem_cons_self
          have hk0_some : (plays k₀).isSome := hsome k₀ List.mem_cons_self
          have hk1_some : (plays k₁).isSome := hsome k₁ (List.mem_cons_of_mem k₀ List.mem_cons_self)
          cases hp0 : plays k₀ with
          | none => rw [hp0] at hk0_some; cases hk0_some
          | some x₀ =>
              cases hp1 : plays k₁ with
              | none => rw [hp1] at hk1_some; cases hk1_some
              | some x₁ =>
                  have hv0 : val k₀ = x₀ := hval k₀ x₀ hp0
                  have hv1 : val k₁ = x₁ := hval k₁ x₁ hp1
                  set kLast := (k₁ :: tl).getLast (List.cons_ne_nil _ _)
                  have hlast_eq : (k₀ :: k₁ :: tl).getLast (List.cons_ne_nil _ _) = kLast := rfl
                  have hk1_le_last : k₁ ≤ kLast := by
                    have hmem : kLast ∈ k₁ :: tl := List.getLast_mem (List.cons_ne_nil _ _)
                    rcases List.mem_cons.mp hmem with heq | htl
                    · exact heq.symm.le
                    · exact ((List.pairwise_cons.mp hpw').1 kLast htl).le
                  have hgap_add : ((kLast - k₀ : ℕ) : ℝ)
                      = ((kLast - k₁ : ℕ) : ℝ) + ((k₁ - k₀ : ℕ) : ℝ) := by
                    have : kLast - k₀ = (kLast - k₁) + (k₁ - k₀) := by omega
                    rw [this, Nat.cast_add]
                  have hstep_head :
                      (if k₁ = k₀ + 1 then (0 : ℝ)
                        else max 0 ((val k₁ - val k₀) - ((k₁ - k₀ : ℕ) : ℝ)))
                      ≤ (val k₁ - val k₀) - ((k₁ - k₀ : ℕ) : ℝ) + u
                        + (if k₁ = k₀ + 1 then (0 : ℝ) else ((k₁ - k₀ : ℕ) : ℝ)) := by
                    by_cases hadj : k₁ = k₀ + 1
                    · subst hadj
                      simp only [↓reduceIte, Nat.add_sub_cancel_left, Nat.cast_one, add_zero]
                      have habs := abs_le.mp (hstep k₀ x₀ x₁ hp0 hp1)
                      rw [hv0, hv1]; linarith
                    · simp only [hadj, ↓reduceIte]
                      have hlt : x₀ < x₁ := hmono k₀ k₁ x₀ x₁ hk01 hp0 hp1
                      rw [hv0, hv1]
                      refine max_le (by linarith) ?_
                      have hpos : (0 : ℝ) ≤ ((k₁ - k₀ : ℕ) : ℝ) := Nat.cast_nonneg _
                      linarith
                  dsimp only at hih ⊢
                  rw [hlast_eq, List.zip_cons_cons, List.map_cons, List.sum_cons,
                    List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
                  dsimp only
                  linarith

/-- **Exact deterministic pathwise telescoping missed-sample bound on `UnifiedWorld`:**
for any playback `plays : ℕ → Option ℝ` of speaker `r` satisfying `WithinStep u` (`0 ≤ u < 1`),
strict monotonicity (`i < k → x < y`), causality (`0 ≤ x ∧ capture ⌊x⌋ < out k`), and a hard
playout lag bound `out k - capture (⌊x⌋ + 1) ≤ L_hard`:
```
∑ k < K, missedAt plays k
  ≤ 2 * #{k < K : plays k = none}
    + ∑ k < K, discontinuityAt plays k
    + (exp (2κ) - 1 + u) * K
    + exp κ * dep.rate * L_hard + 2
```
Notice `L_hard` appears **once** (NOT multiplied by `discontinuities`), so it vanishes as `T → ∞`! -/
theorem sum_missedAt_telescoping_le [DecidableEq H] (dep : Deployment H R) (p : UnifiedSpace H R)
    (r : Fin R) {plays : ℕ → Option ℝ} {u L_hard : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hL0 : 0 ≤ L_hard)
    (hstep : ∀ k x y, plays k = some x → plays (k + 1) = some y → |y - x - 1| ≤ u)
    (hmono : ∀ i k x y, i < k → plays i = some x → plays k = some y → x < y)
    (hcausal : ∀ k x, plays k = some x →
      0 ≤ x ∧ (unifiedWorld dep p).source.capture ⌊x⌋.toNat < ((unifiedWorld dep p).speaker r).out k)
    (hlag : ∀ k x, plays k = some x →
      ((unifiedWorld dep p).speaker r).out k - (unifiedWorld dep p).source.capture (⌊x⌋.toNat + 1)
        ≤ L_hard)
    (K : ℕ) :
    (∑ k ∈ Finset.range K, (missedAt plays k : ℝ))
      ≤ 2 * (((Finset.range K).filter fun k => plays k = none).card : ℝ)
        + (∑ k ∈ Finset.range K, (discontinuityAt plays k : ℝ))
        + (Real.exp (2 * maxClockLogRate) - 1 + u) * (K : ℝ)
        + Real.exp maxClockLogRate * dep.rate * L_hard + 2 := by
  classical
  set w := unifiedWorld dep p
  set ks : List ℕ := (List.range K).filter fun k => (plays k).isSome
  have hks_pw : ks.Pairwise (· < ·) :=
    (List.pairwise_lt_range).filter _
  have hks_mem : ∀ k, k ∈ ks ↔ k < K ∧ (plays k).isSome := fun k => by
    simp [ks]
  have hks_some : ∀ k ∈ ks, (plays k).isSome := fun k hk => (hks_mem k).mp hk |>.2
  -- Partition `Finset.range K` into muted (`plays k = none`) and played (`(plays k).isSome`)
  have hsplit_sum : (∑ k ∈ Finset.range K, (missedAt plays k : ℝ))
      = (((Finset.range K).filter fun k => plays k = none).card : ℝ)
        + ∑ k ∈ (Finset.range K).filter (fun k => (plays k).isSome), (missedAt plays k : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range K) (fun k => plays k = none)]
    congr 1
    · rw [Finset.sum_congr rfl fun k hk => by
        rw [missedAt_of_none (Finset.mem_filter.mp hk).2, Nat.cast_one]]
      simp
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext k; simp only [Finset.mem_filter, Option.isSome_iff_ne_none]
  rw [hsplit_sum]
  set val : ℕ → ℝ := fun k => (plays k).getD 0
  have hval : ∀ k x, plays k = some x → val k = x := fun k x hx => by simp [val, hx]
  have hexp_ge1 : 1 ≤ Real.exp (2 * maxClockLogRate) :=
    Real.one_le_exp (by unfold maxClockLogRate; norm_num)
  have hrem_nn : 0 ≤ (Real.exp (2 * maxClockLogRate) - 1 + u) * (K : ℝ)
      + Real.exp maxClockLogRate * dep.rate * L_hard + 2 := by
    have hrp := dep.rate_pos
    have h1 : 0 ≤ Real.exp (2 * maxClockLogRate) - 1 + u := by linarith
    positivity
  cases hks_eq : ks with
  | nil =>
      have hplay_empty : (Finset.range K).filter (fun k => (plays k).isSome) = ∅ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
        intro ⟨hlt, hs⟩
        have hm : k ∈ ks := (hks_mem k).mpr ⟨hlt, hs⟩
        rw [hks_eq] at hm; cases hm
      rw [hplay_empty, Finset.sum_empty, add_zero]
      have hmn : (0 : ℝ) ≤ (((Finset.range K).filter fun k => plays k = none).card : ℝ) :=
        Nat.cast_nonneg _
      have hd_nn : 0 ≤ ∑ k ∈ Finset.range K, (discontinuityAt plays k : ℝ) :=
        Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      linarith
  | cons k₀ rest =>
      have hpw' : (k₀ :: rest).Pairwise (· < ·) := hks_eq ▸ hks_pw
      have hsome' : ∀ k ∈ k₀ :: rest, (plays k).isSome := fun k hk =>
        hks_some k (hks_eq ▸ hk)
      have htele := list_sum_pos_disc_le hu0 hstep hmono hval (k₀ :: rest) hpw' hsome'
        (fun _ _ => trivial)
      dsimp only at htele
      set kLast := (k₀ :: rest).getLast (List.cons_ne_nil _ _)
      set pairs := (k₀ :: rest).zip rest
      -- 1. Every played index `k` in `k₀ :: rest` satisfies:
      --    - `k₀`: `missedAt plays k₀ = 0` (no earlier played index `< k₀`)
      --    - each `(a, b) ∈ pairs`: `b` has `findGreatest (isSome) (b - 1) = a`!
      have hno_before : ∀ j < k₀, ¬ (plays j).isSome := by
        intro j hjk hs
        have hlt : j < K := lt_trans hjk ((hks_mem k₀).mp (hks_eq ▸ List.mem_cons_self)).1
        have hmem : j ∈ k₀ :: rest := hks_eq ▸ (hks_mem j).mpr ⟨hlt, hs⟩
        rcases List.mem_cons.mp hmem with rfl | hrest
        · exact lt_irrefl _ hjk
        · exact lt_asymm hjk ((List.pairwise_cons.mp hpw').1 j hrest)
      have hmiss_k0 : missedAt plays k₀ = 0 := by
        cases k₀ with
        | zero =>
            rw [missedAt_zero plays, hsome' 0 List.mem_cons_self]
            rfl
        | succ m =>
            have hs0 := hsome' (m + 1) List.mem_cons_self
            cases hp0 : plays (m + 1) with
            | none => rw [hp0] at hs0; cases hs0
            | some x =>
                unfold missedAt; rw [hp0]; dsimp only
                have hnex : ¬ ∃ j < m + 1, (plays j).isSome := fun ⟨j, hj, hsj⟩ =>
                  hno_before j hj hsj
                rw [ite_eq_right hnex]
      -- Helper: for any adjacent pair `(a, b)` in a sorted filtered list `ks`, `a` is the exact
      -- `findGreatest` played index before `b`
      have hpair_no_mid : ∀ a b, (a, b) ∈ pairs → a < b ∧ ∀ j, a < j → j < b → ¬ (plays j).isSome := by
        intro a b hab
        -- Extract consecutive indices in `k₀ :: rest`
        have hmem_zip : ∀ (l : List ℕ) (hpl : l.Pairwise (· < ·)) (hsub : ∀ x ∈ l, x ∈ ks)
            (hfull : ∀ x y z, x ∈ l → z ∈ l → x < y → y < z → y ∈ ks → y ∈ l)
            (p : ℕ × ℕ), p ∈ l.zip l.tail →
            p.1 < p.2 ∧ ∀ j, p.1 < j → j < p.2 → j ∉ ks := by
          intro l
          induction l with
          | nil => intro _ _ _ _ hp; simp at hp
          | cons u tl ihl =>
              intro hpl hsub hfull pq hpq
              cases tl with
              | nil => simp at hpq
              | cons v tl' =>
                  rw [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hpq
                  rcases hpq with rfl | hpq'
                  · refine ⟨(List.pairwise_cons.mp hpl).1 v List.mem_cons_self, fun j huj hjv hjks => ?_⟩
                    have hjl := hfull u j v List.mem_cons_self
                      (List.mem_cons_of_mem u List.mem_cons_self) huj hjv hjks
                    rcases List.mem_cons.mp hjl with rfl | hjl'
                    · exact lt_irrefl _ huj
                    · rcases List.mem_cons.mp hjl' with rfl | htl'
                      · exact lt_irrefl _ hjv
                      · exact lt_asymm hjv ((List.pairwise_cons.mp (List.pairwise_cons.mp hpl).2).1 j htl')
                  · exact ihl (List.pairwise_cons.mp hpl).2
                      (fun x hx => hsub x (List.mem_cons_of_mem u hx))
                      (fun x y z hx hz hxy hyz hyks => by
                        have hmem := hfull x y z (List.mem_cons_of_mem u hx)
                          (List.mem_cons_of_mem u hz) hxy hyz hyks
                        rcases List.mem_cons.mp hmem with rfl | hmem'
                        · have hux := (List.pairwise_cons.mp hpl).1 x hx
                          exact absurd (lt_trans hux hxy) (lt_irrefl _)
                        · exact hmem')
                      pq hpq'
        have hres := hmem_zip (k₀ :: rest) hpw' (fun x hx => hks_eq ▸ hx)
          (fun _ _ _ _ _ _ _ hy => hks_eq ▸ hy) (a, b) hab
        refine ⟨hres.1, fun j haj hjb hsj => hres.2 j haj hjb ?_⟩
        have hb_lt : b < K := by
          have hb_mem : b ∈ k₀ :: rest := by
            have := List.of_mem_zip hab; exact List.mem_cons_of_mem k₀ this.2
          exact ((hks_mem b).mp (hks_eq ▸ hb_mem)).1
        exact (hks_mem j).mpr ⟨lt_trans hjb hb_lt, hsj⟩
      -- Map played `Finset` sum to list sum over `k₀ :: rest`
      have hks_nodup : (k₀ :: rest).Nodup := hpw'.imp fun h => ne_of_lt h
      have hplay_sum_eq :
          (∑ k ∈ (Finset.range K).filter (fun k => (plays k).isSome), (missedAt plays k : ℝ))
          = ((k₀ :: rest).map fun k => (missedAt plays k : ℝ)).sum := by
        have hto : (k₀ :: rest).toFinset = (Finset.range K).filter (fun k => (plays k).isSome) := by
          ext k; simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_range]
          exact hks_eq ▸ hks_mem k
        rw [← hto, List.sum_toFinset _ hks_nodup]
      rw [hplay_sum_eq, List.map_cons, List.sum_cons, hmiss_k0, Nat.cast_zero, zero_add]
      -- Bound `rest.map missedAt` term-by-term by `pairs.map (if b = a + 1 then 0 else max 0 ...)`
      have hmap_le : (rest.map fun k => (missedAt plays k : ℝ)).sum
          ≤ (pairs.map fun pq =>
              if pq.2 = pq.1 + 1 then (0 : ℝ)
              else max 0 ((val pq.2 - val pq.1) - ((pq.2 - pq.1 : ℕ) : ℝ))).sum := by
        have hrest_eq : rest = pairs.map Prod.snd := by
          dsimp only [pairs]
          have hlen : rest.length ≤ (k₀ :: rest).length := by simp
          exact (List.map_snd_zip (l₁ := k₀ :: rest) (l₂ := rest) hlen).symm
        rw [hrest_eq, List.map_map]
        refine List.sum_le_sum fun pq hpq => ?_
        dsimp only [Function.comp_apply]
        obtain ⟨h12, hmid⟩ := hpair_no_mid pq.1 pq.2 hpq
        have ha_mem : pq.1 ∈ k₀ :: rest := (List.of_mem_zip hpq).1
        have hb_mem : pq.2 ∈ k₀ :: rest := List.mem_cons_of_mem k₀ (List.of_mem_zip hpq).2
        have ha_some := hsome' pq.1 ha_mem
        have hb_some := hsome' pq.2 hb_mem
        cases hpa : plays pq.1 with
        | none => rw [hpa] at ha_some; cases ha_some
        | some x =>
            cases hpb : plays pq.2 with
            | none => rw [hpb] at hb_some; cases hb_some
            | some y =>
                by_cases hadj : pq.2 = pq.1 + 1
                · simp only [hadj, ↓reduceIte]
                  rw [hadj] at hpb
                  have hz := missedAt_succ_eq_zero_of_playsContinuously
                    (plays := plays) (k := pq.1)
                    ⟨x, y, hpa, hpb, by
                      have habs := abs_le.mp (hstep pq.1 x y hpa hpb)
                      exact ⟨by linarith, by linarith⟩⟩
                  rw [hz]; norm_num
                · simp only [hadj, ↓reduceIte]
                  rcases Nat.exists_eq_succ_of_ne_zero (by omega : pq.2 ≠ 0) with ⟨m, hm⟩
                  have hm' : pq.2 = m + 1 := hm
                  have hpb' : plays (m + 1) = some y := hm' ▸ hpb
                  have hlt_all : ∀ i < m + 1, ∀ z, plays i = some z → z < y := fun i hi z hz =>
                    hmono i (m + 1) z y hi hz hpb'
                  rw [hm', missedAt_succ_of_prev_lt hpb' hlt_all]
                  have hex : ∃ j < m + 1, (plays j).isSome := ⟨pq.1, by omega, by simp [hpa]⟩
                  simp only [hex, ↓reduceIte]
                  have hfg : Nat.findGreatest (fun j => (plays j).isSome) m = pq.1 := by
                    refine le_antisymm ?_ (Nat.le_findGreatest (by omega) (by simp [hpa]))
                    by_contra hgt; push Not at hgt
                    have hfg_le := Nat.findGreatest_le (P := fun j => (plays j).isSome) m
                    have hfg_s := Nat.findGreatest_spec (P := fun j => (plays j).isSome)
                      (m := pq.1) (n := m) (by omega) ha_some
                    exact hmid _ hgt (by omega) hfg_s
                  rw [hfg, hpa]
                  dsimp only
                  rw [hval pq.1 x hpa, hval (m + 1) y hpb']
                  have harg_le : ((⌊y - x - 1⌋ - ((m - pq.1 : ℕ) : ℤ) : ℤ) : ℝ)
                      ≤ (y - x) - ((m + 1 - pq.1 : ℕ) : ℝ) := by
                    have hsub_cast : ((m + 1 - pq.1 : ℕ) : ℝ) = ((m - pq.1 : ℕ) : ℝ) + 1 := by
                      exact_mod_cast (show m + 1 - pq.1 = (m - pq.1) + 1 by omega)
                    push_cast
                    have hfl : (⌊y - x - 1⌋ : ℝ) ≤ y - x - 1 := Int.floor_le _
                    linarith
                  by_cases hpos : 0 ≤ ⌊y - x - 1⌋ - ((m - pq.1 : ℕ) : ℤ)
                  · have hc : (((⌊y - x - 1⌋ - ((m - pq.1 : ℕ) : ℤ)).toNat : ℕ) : ℝ)
                        = ((⌊y - x - 1⌋ - ((m - pq.1 : ℕ) : ℤ) : ℤ) : ℝ) := by
                      exact_mod_cast Int.toNat_of_nonneg hpos
                    rw [hc]
                    exact harg_le.trans (le_max_right _ _)
                  · push Not at hpos
                    have h0 : (⌊y - x - 1⌋ - ((m - pq.1 : ℕ) : ℤ)).toNat = 0 :=
                      Int.toNat_eq_zero.mpr hpos.le
                    rw [h0, Nat.cast_zero]; exact le_max_left _ _
      -- Bound endpoint discrepancy `(val kLast - val k₀) - (kLast - k₀)` via `hlag` + `hcausal`
      have hend_le : (val kLast - val k₀) - ((kLast - k₀ : ℕ) : ℝ)
          ≤ (Real.exp (2 * maxClockLogRate) - 1) * (K : ℝ)
            + Real.exp maxClockLogRate * dep.rate * L_hard + 2 := by
        have hk0_s := hsome' k₀ List.mem_cons_self
        have hkL_s := hsome' kLast (List.getLast_mem (List.cons_ne_nil _ _))
        cases hp0 : plays k₀ with
        | none => rw [hp0] at hk0_s; cases hk0_s
        | some x₀ =>
            cases hpL : plays kLast with
            | none => rw [hpL] at hkL_s; cases hkL_s
            | some xL =>
                rw [hval k₀ x₀ hp0, hval kLast xL hpL]
                have hk0_le_L : k₀ ≤ kLast := by
                  have hm := List.getLast_mem (List.cons_ne_nil k₀ rest)
                  rcases List.mem_cons.mp hm with heq | htl
                  · exact heq.symm.le
                  · exact ((List.pairwise_cons.mp hpw').1 kLast htl).le
                have hkL_lt_K : kLast < K :=
                  ((hks_mem kLast).mp (hks_eq ▸ List.getLast_mem (List.cons_ne_nil _ _))).1
                obtain ⟨hx0_nn, _⟩ := hcausal k₀ x₀ hp0
                obtain ⟨hxL_nn, hcapL_lt⟩ := hcausal kLast xL hpL
                have hlag0 := hlag k₀ x₀ hp0
                have hout_sub := (unifiedWorld_out_sub_bounds dep p r hk0_le_L).2
                have hx0_ge : ((⌊x₀⌋.toNat + 1 : ℕ) : ℝ) - 1 ≤ x₀ := by
                  have h1 : (⌊x₀⌋ : ℝ) ≤ x₀ := Int.floor_le x₀
                  have h0 : 0 ≤ ⌊x₀⌋ := Int.floor_nonneg.mpr hx0_nn
                  have hc : ((⌊x₀⌋.toNat + 1 : ℕ) : ℝ) = (⌊x₀⌋ : ℝ) + 1 := by
                    push_cast; exact_mod_cast (show (⌊x₀⌋.toNat : ℤ) + 1 = ⌊x₀⌋ + 1 by omega)
                  linarith
                have hxL_lt : xL < ((⌊xL⌋.toNat : ℕ) : ℝ) + 1 := by
                  have h1 : xL < (⌊xL⌋ : ℝ) + 1 := Int.lt_floor_add_one xL
                  have h0 : 0 ≤ ⌊xL⌋ := Int.floor_nonneg.mpr hxL_nn
                  have hc : ((⌊xL⌋.toNat : ℕ) : ℝ) = (⌊xL⌋ : ℝ) := by
                    exact_mod_cast Int.toNat_of_nonneg h0
                  linarith
                by_cases hfl_ord : ⌊x₀⌋.toNat + 1 ≤ ⌊xL⌋.toNat
                · have hcap_lo := (unifiedWorld_capture_sub_bounds dep p hfl_ord).1
                  have hcap_diff : w.source.capture ⌊xL⌋.toNat - w.source.capture (⌊x₀⌋.toNat + 1)
                      ≤ Real.exp maxClockLogRate * (((kLast - k₀ : ℕ) : ℝ) / dep.rate) + L_hard := by
                    have hsub_cast : ((kLast : ℝ) - (k₀ : ℝ)) = ((kLast - k₀ : ℕ) : ℝ) := by
                      rw [Nat.cast_sub hk0_le_L]
                    rw [hsub_cast] at hout_sub
                    linarith
                  have hfl_diff : (((⌊xL⌋.toNat : ℕ) : ℝ) - ((⌊x₀⌋.toNat + 1 : ℕ) : ℝ))
                      ≤ Real.exp (2 * maxClockLogRate) * ((kLast - k₀ : ℕ) : ℝ)
                        + Real.exp maxClockLogRate * dep.rate * L_hard := by
                    have hpos : 0 < dep.rate * Real.exp maxClockLogRate :=
                      mul_pos dep.rate_pos (Real.exp_pos _)
                    have hmul := mul_le_mul_of_nonneg_left (hcap_lo.trans hcap_diff) hpos.le
                    have hlhs : dep.rate * Real.exp maxClockLogRate
                        * (Real.exp (-maxClockLogRate)
                          * ((((⌊xL⌋.toNat : ℕ) : ℝ) - ((⌊x₀⌋.toNat + 1 : ℕ) : ℝ)) / dep.rate))
                        = ((⌊xL⌋.toNat : ℕ) : ℝ) - ((⌊x₀⌋.toNat + 1 : ℕ) : ℝ) := by
                      have hexp : Real.exp maxClockLogRate * Real.exp (-maxClockLogRate) = 1 := by
                        rw [← Real.exp_add]; simp
                      field_simp [dep.rate_pos.ne']
                      calc Real.exp maxClockLogRate * Real.exp (-maxClockLogRate)
                            * (((⌊xL⌋.toNat : ℕ) : ℝ) - ((⌊x₀⌋.toNat + 1 : ℕ) : ℝ))
                          = 1 * (((⌊xL⌋.toNat : ℕ) : ℝ) - ((⌊x₀⌋.toNat + 1 : ℕ) : ℝ)) := by rw [hexp]
                        _ = ((⌊xL⌋.toNat : ℕ) : ℝ) - ((⌊x₀⌋.toNat + 1 : ℕ) : ℝ) := one_mul _
                    have hrhs : dep.rate * Real.exp maxClockLogRate
                        * (Real.exp maxClockLogRate * (((kLast - k₀ : ℕ) : ℝ) / dep.rate) + L_hard)
                        = Real.exp (2 * maxClockLogRate) * ((kLast - k₀ : ℕ) : ℝ)
                          + Real.exp maxClockLogRate * dep.rate * L_hard := by
                      have hexp2 : Real.exp maxClockLogRate * Real.exp maxClockLogRate
                          = Real.exp (2 * maxClockLogRate) := by
                        rw [← Real.exp_add]; congr 1; ring
                      field_simp [dep.rate_pos.ne']
                      calc Real.exp maxClockLogRate
                            * (Real.exp maxClockLogRate * ((kLast - k₀ : ℕ) : ℝ) + dep.rate * L_hard)
                          = (Real.exp maxClockLogRate * Real.exp maxClockLogRate) * ((kLast - k₀ : ℕ) : ℝ)
                            + Real.exp maxClockLogRate * dep.rate * L_hard := by ring
                        _ = Real.exp (2 * maxClockLogRate) * ((kLast - k₀ : ℕ) : ℝ)
                            + Real.exp maxClockLogRate * dep.rate * L_hard := by rw [hexp2]
                        _ = _ := by ring
                    linarith
                  have hkd_le_K : ((kLast - k₀ : ℕ) : ℝ) ≤ (K : ℝ) := by
                    exact_mod_cast (show kLast - k₀ ≤ K by omega)
                  have hcoef_nn : 0 ≤ Real.exp (2 * maxClockLogRate) - 1 := by linarith
                  have hscale := mul_le_mul_of_nonneg_left hkd_le_K hcoef_nn
                  have hexp_dist : (Real.exp (2 * maxClockLogRate) - 1) * ((kLast - k₀ : ℕ) : ℝ)
                      = Real.exp (2 * maxClockLogRate) * ((kLast - k₀ : ℕ) : ℝ)
                        - ((kLast - k₀ : ℕ) : ℝ) := by ring
                  linarith
                · have hsmall : xL - x₀ ≤ 2 := by
                    have hle : ⌊xL⌋.toNat ≤ ⌊x₀⌋.toNat := by omega
                    have hc : ((⌊xL⌋.toNat : ℕ) : ℝ) ≤ ((⌊x₀⌋.toNat : ℕ) : ℝ) := by exact_mod_cast hle
                    have hx0_fl : ((⌊x₀⌋.toNat : ℕ) : ℝ) ≤ x₀ := by
                      have h0 : 0 ≤ ⌊x₀⌋ := Int.floor_nonneg.mpr hx0_nn
                      exact_mod_cast (show (⌊x₀⌋.toNat : ℤ) = ⌊x₀⌋ by omega) ▸ Int.floor_le x₀
                    linarith
                  have h1 : 0 ≤ (Real.exp (2 * maxClockLogRate) - 1) * (K : ℝ) :=
                    mul_nonneg (by linarith) (Nat.cast_nonneg _)
                  have h2 : 0 ≤ Real.exp maxClockLogRate * dep.rate * L_hard :=
                    mul_nonneg (mul_nonneg (Real.exp_pos _).le dep.rate_pos.le) hL0
                  have h3 : (0 : ℝ) ≤ ((kLast - k₀ : ℕ) : ℝ) := Nat.cast_nonneg _
                  linarith
      -- Bound `rest.length ≤ K`
      have hlen_le : (rest.length : ℝ) ≤ (K : ℝ) := by
        have h1 : (k₀ :: rest).length ≤ K := by
          rw [← hks_eq]; exact (List.length_filter_le _ _).trans_eq List.length_range
        exact_mod_cast (show rest.length ≤ K by simp at h1; omega)
      -- Bound `∑_{(a,b) ∈ pairs, b ≠ a + 1} (b - a) ≤ M + D`:
      -- split `b - a = (b - a - 1) + 1`, where `(b - a - 1)` counts disjoint muted intervals `(a, b)`
      -- and `1` counts resume steps (`≤ ∑ discontinuityAt`)!
      have hgap_sum_le :
          (pairs.map fun pq =>
              if pq.2 = pq.1 + 1 then (0 : ℝ) else ((pq.2 - pq.1 : ℕ) : ℝ)).sum
          ≤ (((Finset.range K).filter fun k => plays k = none).card : ℝ)
            + (∑ k ∈ Finset.range K, (discontinuityAt plays k : ℝ)) := by
        -- Split into `(b - a - 1)` muted count + `1` resume count
        have hsplit_pair :
            (pairs.map fun pq =>
                if pq.2 = pq.1 + 1 then (0 : ℝ) else ((pq.2 - pq.1 : ℕ) : ℝ)).sum
            = (pairs.map fun pq =>
                if pq.2 = pq.1 + 1 then (0 : ℝ) else ((pq.2 - pq.1 - 1 : ℕ) : ℝ)).sum
              + (pairs.map fun pq => if pq.2 = pq.1 + 1 then (0 : ℝ) else 1).sum := by
          have hadd : ∀ (l : List (ℕ × ℕ)), (∀ pq ∈ l, pq.1 < pq.2) →
              (l.map fun pq => if pq.2 = pq.1 + 1 then (0 : ℝ) else ((pq.2 - pq.1 : ℕ) : ℝ)).sum
              = (l.map fun pq => if pq.2 = pq.1 + 1 then (0 : ℝ) else ((pq.2 - pq.1 - 1 : ℕ) : ℝ)).sum
                + (l.map fun pq => if pq.2 = pq.1 + 1 then (0 : ℝ) else 1).sum := by
            intro l hl
            induction l with
            | nil => simp
            | cons pq tl iht =>
                rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
                  List.map_cons, List.sum_cons, iht (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
                have hlt := hl pq List.mem_cons_self
                by_cases h1 : pq.2 = pq.1 + 1
                · simp [h1]
                · simp only [h1, ↓reduceIte]
                  have hsub_cast : ((pq.2 - pq.1 : ℕ) : ℝ) = ((pq.2 - pq.1 - 1 : ℕ) : ℝ) + 1 := by
                    exact_mod_cast (show pq.2 - pq.1 = (pq.2 - pq.1 - 1) + 1 by omega)
                  linarith
          exact hadd pairs fun pq hpq => (hpair_no_mid pq.1 pq.2 hpq).1
        rw [hsplit_pair]
        refine add_le_add ?_ ?_
        · -- Disjoint open intervals `(a, b)` lie inside `{k < K : plays k = none}`!
          have hmuted_sum :
              (pairs.map fun pq =>
                  if pq.2 = pq.1 + 1 then (0 : ℝ) else ((pq.2 - pq.1 - 1 : ℕ) : ℝ)).sum
              ≤ (((Finset.range K).filter fun k => plays k = none).card : ℝ) := by
            have hnat : (pairs.map fun pq => pq.2 - pq.1 - 1).sum
                ≤ ((Finset.range K).filter fun k => plays k = none).card := by
              -- Sum of `Finset.Ioo a b` cardinalities over pairwise-disjoint intervals in `ks`
              have hrec : ∀ (l : List ℕ), l.Pairwise (· < ·) →
                  (∀ x ∈ l, x < K) →
                  (∀ pq ∈ l.zip l.tail, ∀ j, pq.1 < j → j < pq.2 → plays j = none) →
                  match l with
                  | [] => True
                  | h :: t =>
                      ((h :: t).zip t |>.map fun pq => pq.2 - pq.1 - 1).sum
                        ≤ ((Finset.Ioo h ((h :: t).getLast (List.cons_ne_nil _ _))).filter
                            fun k => plays k = none).card := by
                intro l
                induction l with
                | nil => intro _ _ _; trivial
                | cons a tl ihl =>
                    intro hpl hltK hnone
                    cases tl with
                    | nil => simp
                    | cons b tl' =>
                        have hpw_tl := (List.pairwise_cons.mp hpl).2
                        have hih_tl := ihl hpw_tl
                          (fun x hx => hltK x (List.mem_cons_of_mem a hx))
                          (fun pq hpq => hnone pq (by
                            rw [List.tail_cons, List.zip_cons_cons]
                            exact List.mem_cons_of_mem _ hpq))
                        dsimp only at hih_tl ⊢
                        rw [List.zip_cons_cons, List.map_cons, List.sum_cons]
                        have hab : a < b := (List.pairwise_cons.mp hpl).1 b List.mem_cons_self
                        have hb_le_L : b ≤ (b :: tl').getLast (List.cons_ne_nil _ _) := by
                          have hm := List.getLast_mem (List.cons_ne_nil b tl')
                          rcases List.mem_cons.mp hm with heq | ht
                          · exact heq.symm.le
                          · exact ((List.pairwise_cons.mp hpw_tl).1 _ ht).le
                        have hcard_ab : b - a - 1
                            = ((Finset.Ioo a b).filter fun k => plays k = none).card := by
                          have hfilt : (Finset.Ioo a b).filter (fun k => plays k = none)
                              = Finset.Ioo a b := Finset.filter_true_of_mem fun j hj => by
                            rw [Finset.mem_Ioo] at hj
                            exact hnone (a, b) (by rw [List.tail_cons, List.zip_cons_cons]; exact List.mem_cons_self)
                              j hj.1 hj.2
                          rw [hfilt, Nat.card_Ioo]
                        have hdisj : Disjoint ((Finset.Ioo a b).filter fun k => plays k = none)
                            ((Finset.Ioo b ((b :: tl').getLast (List.cons_ne_nil _ _))).filter
                              fun k => plays k = none) :=
                          Finset.disjoint_left.mpr fun j hj1 hj2 => by
                            have h1 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hj1).1).2
                            have h2 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hj2).1).1
                            omega
                        have hsub_u : ((Finset.Ioo a b).filter fun k => plays k = none)
                            ∪ ((Finset.Ioo b ((b :: tl').getLast (List.cons_ne_nil _ _))).filter
                              fun k => plays k = none)
                            ⊆ (Finset.Ioo a ((a :: b :: tl').getLast (List.cons_ne_nil _ _))).filter
                              fun k => plays k = none := fun j hj => by
                          rcases Finset.mem_union.mp hj with h1 | h2
                          · obtain ⟨hI, hn⟩ := Finset.mem_filter.mp h1
                            rw [Finset.mem_Ioo] at hI
                            exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hI.1, lt_of_lt_of_le hI.2 hb_le_L⟩, hn⟩
                          · obtain ⟨hI, hn⟩ := Finset.mem_filter.mp h2
                            rw [Finset.mem_Ioo] at hI
                            exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨lt_trans hab hI.1, hI.2⟩, hn⟩
                        calc (b - a - 1) + ((b :: tl').zip tl' |>.map fun pq => pq.2 - pq.1 - 1).sum
                            ≤ ((Finset.Ioo a b).filter fun k => plays k = none).card
                              + ((Finset.Ioo b ((b :: tl').getLast (List.cons_ne_nil _ _))).filter
                                  fun k => plays k = none).card := by
                                rw [← hcard_ab]; omega
                          _ = (((Finset.Ioo a b).filter fun k => plays k = none)
                                ∪ ((Finset.Ioo b ((b :: tl').getLast (List.cons_ne_nil _ _))).filter
                                  fun k => plays k = none)).card := (Finset.card_union_of_disjoint hdisj).symm
                          _ ≤ ((Finset.Ioo a ((a :: b :: tl').getLast (List.cons_ne_nil _ _))).filter
                                fun k => plays k = none).card := Finset.card_le_card hsub_u
              have hres := hrec (k₀ :: rest) hpw'
                (fun x hx => ((hks_mem x).mp (hks_eq ▸ hx)).1)
                (fun pq hpq j h1 h2 => by
                  have hns := (hpair_no_mid pq.1 pq.2 hpq).2 j h1 h2
                  cases hpj : plays j with
                  | none => rfl
                  | some _ => exact absurd (by simp [hpj]) hns)
              dsimp only at hres
              have hkL_lt : kLast < K :=
                ((hks_mem kLast).mp (hks_eq ▸ List.getLast_mem (List.cons_ne_nil _ _))).1
              have hsub : (Finset.Ioo k₀ kLast).filter (fun k => plays k = none)
                  ⊆ (Finset.range K).filter (fun k => plays k = none) := fun j hj => by
                obtain ⟨hI, hn⟩ := Finset.mem_filter.mp hj
                exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_trans (Finset.mem_Ioo.mp hI).2 hkL_lt), hn⟩
              exact hres.trans (Finset.card_le_card hsub)
            have hcast_le : (pairs.map fun pq =>
                if pq.2 = pq.1 + 1 then (0 : ℝ) else ((pq.2 - pq.1 - 1 : ℕ) : ℝ)).sum
                ≤ (((pairs.map fun pq : ℕ × ℕ => pq.2 - pq.1 - 1).sum : ℕ) : ℝ) := by
              rw [Nat.cast_list_sum, List.map_map]
              refine List.sum_le_sum fun pq _ => ?_
              dsimp only [Function.comp_apply]
              split_ifs
              · positivity
              · exact le_rfl
            exact hcast_le.trans (by exact_mod_cast hnat)
          exact hmuted_sum
        · -- Every `(a, b) ∈ pairs` with `b ≠ a + 1` has `IsResumeStep plays b`!
          have hres_cnt :
              (pairs.map fun pq => if pq.2 = pq.1 + 1 then (0 : ℝ) else 1).sum
              ≤ (((Finset.range K).filter fun k => IsResumeStep plays k).card : ℝ) := by
            have hrest_nodup : rest.Nodup := (List.nodup_cons.mp hks_nodup).2
            have hzip_nd : (pairs.map Prod.snd).Nodup := by
              have hlen : rest.length ≤ (k₀ :: rest).length := by simp
              rwa [List.map_snd_zip hlen]
            have hnat : (pairs.map fun pq => if pq.2 = pq.1 + 1 then 0 else 1).sum
                ≤ ((Finset.range K).filter fun k => IsResumeStep plays k).card := by
              have hfilt_eq : (pairs.map fun pq => if pq.2 = pq.1 + 1 then 0 else 1).sum
                  = (pairs.filter fun pq => decide (pq.2 ≠ pq.1 + 1)).length := by
                induction pairs with
                | nil => simp
                | cons pq tl ihp =>
                    rw [List.map_cons, List.sum_cons, List.filter_cons, ihp]
                    by_cases h : pq.2 = pq.1 + 1
                    · simp [h]
                    · simp [h]; omega
              rw [hfilt_eq]
              set S := ((pairs.filter fun pq => decide (pq.2 ≠ pq.1 + 1)).map Prod.snd)
              have hS_nd : S.Nodup := by
                have hsub : S.Sublist (pairs.map Prod.snd) := (List.filter_sublist).map Prod.snd
                exact hzip_nd.sublist hsub
              have hS_len : S.length = (pairs.filter fun pq => decide (pq.2 ≠ pq.1 + 1)).length :=
                List.length_map ..
              rw [← hS_len, ← List.toFinset_card_of_nodup hS_nd]
              refine Finset.card_le_card fun b hb => ?_
              rw [List.mem_toFinset, List.mem_map] at hb
              obtain ⟨⟨a, b'⟩, hmem_f, rfl⟩ := hb
              rw [List.mem_filter, decide_eq_true_eq] at hmem_f
              obtain ⟨hpq, hne⟩ := hmem_f
              obtain ⟨hab, hmid⟩ := hpair_no_mid a b' hpq
              have hb_mem : b' ∈ k₀ :: rest := List.mem_cons_of_mem k₀ (List.of_mem_zip hpq).2
              have ha_mem : a ∈ k₀ :: rest := (List.of_mem_zip hpq).1
              have hb_lt : b' < K := ((hks_mem b').mp (hks_eq ▸ hb_mem)).1
              refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb_lt,
                hsome' b' hb_mem, by omega, ⟨a, hab, hsome' a ha_mem⟩, ?_⟩
              intro hpc
              rcases hpc with ⟨x, y, hx, hy, _, _⟩
              have hprev_ns := hmid (b' - 1) (by omega) (by omega)
              rw [show b' - 1 + 1 = b' by omega] at hy
              exact hprev_ns (by simp [hx])
            have hcast_eq : (pairs.map fun pq => if pq.2 = pq.1 + 1 then (0 : ℝ) else 1).sum
                = (((pairs.map fun pq : ℕ × ℕ => if pq.2 = pq.1 + 1 then (0 : ℕ) else 1).sum : ℕ) : ℝ) := by
              rw [Nat.cast_list_sum, List.map_map]
              congr 1; refine List.map_congr_left fun pq _ => ?_
              dsimp only [Function.comp_apply]; split_ifs <;> simp
            rw [hcast_eq]
            exact_mod_cast hnat
          have hdisc_ge : (((Finset.range K).filter fun k => IsResumeStep plays k).card : ℝ)
              ≤ ∑ k ∈ Finset.range K, (discontinuityAt plays k : ℝ) := by
            exact_mod_cast card_resumeSteps_le_sum_discontinuityAt plays K
          exact hres_cnt.trans hdisc_ge
      have hu_mul := mul_le_mul_of_nonneg_left hlen_le hu0
      linarith

theorem unifiedTightSolution_accruedOutputs_muted_measurable [DecidableEq H] [Countable H]
    (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (knobs : TightKnobs ℝ) (T : Time) :
    Measurable fun p : UnifiedSpace H R =>
      (unifiedWorld dep p).accruedOutputs
        (fun r k => if (unifiedTightSolution dep lookahead c knobs).plays
          (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0) T := by
  classical
  let _ : MeasurableSpace H := ⊤
  have _ : DiscreteMeasurableSpace H := ⟨fun _ => trivial⟩
  have hw := Unisono.Solutions.Adaptive.Unified.unifiedWorld_measurableWorld dep
  have hσ := unifiedTightSolution_codedMeasurable dep lookahead c knobs
  obtain ⟨S, G, hSm, _, hSG⟩ :=
    Unisono.Solutions.Adaptive.Unified.measurable_codedPlays_of_world hw hσ lookahead
  have heq : (fun p : UnifiedSpace H R => (unifiedWorld dep p).accruedOutputs
        (fun r k => if (unifiedTightSolution dep lookahead c knobs).plays
          (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0) T)
      = fun p => (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ∑' k : ℕ,
          if ((unifiedWorld dep p).speaker r).out k < T then
            if p ∈ S r k then (0 : ℝ≥0∞) else 1
          else 0 := by
    funext p
    unfold World.accruedOutputs
    congr 1; refine Finset.sum_congr rfl fun r _ => tsum_congr fun k => ?_
    dsimp only
    rw [hSG p r k]
    unfold Unisono.Spec.StreamingWorld.playsSG
    by_cases hlt : ((unifiedWorld dep p).speaker r).out k < T
    · simp only [hlt, ↓reduceIte]
      by_cases hS : p ∈ S r k <;> simp [hS]
    · simp only [hlt, ↓reduceIte]
  rw [heq]
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ => ?_)
  have hts : (fun p : UnifiedSpace H R => ∑' k : ℕ,
        if ((unifiedWorld dep p).speaker r).out k < T then
          if p ∈ S r k then (0 : ℝ≥0∞) else 1
        else 0)
      = fun p => ⨆ s : Finset ℕ, ∑ k ∈ s,
        if ((unifiedWorld dep p).speaker r).out k < T then
          if p ∈ S r k then (0 : ℝ≥0∞) else 1
        else 0 := funext fun _ => tsum_eq_iSup_sum
  rw [hts]
  exact Measurable.iSup fun s => Finset.measurable_sum s fun k _ =>
    Measurable.ite (measurableSet_lt (hw.out r k) measurable_const)
      (Measurable.ite (hSm r k) measurable_const measurable_const) measurable_const

/-- **Unconditional full-prior `longRun` missed-sample bound for `unifiedTightSolution`:**
for arbitrary finite `dep : Deployment H R`, `lookahead`, ALL 6 weights `c : Weights`, and ALL
valid `knobs : TightKnobs ℝ`, given any `muteRate` and `discRate`:
`longRun missed ≤ 2 * muteRate + discRate + (exp (2κ) - 1 + u) * dep.rate * exp κ`
(ZERO `L_hard * discRate` resume-skip bloat!). -/
theorem unifiedTightSolution_longRun_missed_le [DecidableEq H] [Countable H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs)
    {muteRate discRate : ℝ≥0∞}
    (hmute : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (fun r k => if (unifiedTightSolution dep lookahead c knobs).plays
            (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0) T ∂unifiedMeasure)
      ≤ muteRate)
    (hdisc : longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (fun r k => (discontinuityAt ((unifiedTightSolution dep lookahead c knobs).plays
            (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T ∂unifiedMeasure)
      ≤ discRate) :
    longRun (fun T => ∫⁻ p : UnifiedSpace H R,
        (unifiedWorld dep p).accruedOutputs
          (fun r k => (missedAt ((unifiedTightSolution dep lookahead c knobs).plays
            (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T ∂unifiedMeasure)
      ≤ 2 * muteRate + discRate
        + ENNReal.ofReal ((Real.exp (2 * maxClockLogRate) - 1 + knobs.speedBound)
            * dep.rate * Real.exp maxClockLogRate) := by
  set σ := unifiedTightSolution dep lookahead c knobs
  set u := knobs.speedBound
  set rOut : ℝ := dep.rate * Real.exp maxClockLogRate
  set drift : ℝ := Real.exp (2 * maxClockLogRate) - 1 + u
  have hu0 : 0 ≤ u := hk.speedBound_nonneg
  have hu1 : u < 1 := hk.speedBound_lt_one
  have hrOut_nn : 0 ≤ rOut := mul_nonneg dep.rate_pos.le (Real.exp_pos _).le
  have hdrift_nn : 0 ≤ drift := by
    dsimp only [drift]
    have h1 : 1 ≤ Real.exp (2 * maxClockLogRate) :=
      Real.one_le_exp (by unfold maxClockLogRate; norm_num)
    linarith
  by_cases hR : R = 0
  · subst hR
    have h0 : (fun T : Time => ∫⁻ p : UnifiedSpace H 0,
        (unifiedWorld dep p).accruedOutputs
          (fun r k => (missedAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T
          ∂unifiedMeasure) = fun _ => 0 :=
      funext fun T => by simp [World.accruedOutputs]
    rw [h0]; simp [longRun]
  have hR_ne0 : (R : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hR
  have hR_top : (R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top R
  -- Uniform deterministic lag cap across all speakers `r : Fin R`
  set Lmax : ℝ := Finset.univ.sup'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hR⟩⟩)
    fun r : Fin R => tightSpeakerHardLatencyCap dep r knobs
  have hLmax_ge : ∀ r : Fin R, tightSpeakerHardLatencyCap dep r knobs ≤ Lmax := fun r =>
    Finset.le_sup' (fun r => tightSpeakerHardLatencyCap dep r knobs) (Finset.mem_univ r)
  have hLmax_nn : 0 ≤ Lmax :=
    (tightSpeakerHardLatencyCap_pos dep ⟨0, Nat.pos_of_ne_zero hR⟩ hk).le.trans (hLmax_ge _)
  set C_lat : ℝ := Real.exp maxClockLogRate * dep.rate * Lmax + 2
  have hClat_nn : 0 ≤ C_lat := by dsimp only [C_lat]; have hrp := dep.rate_pos; positivity
  set gOut : Time → DynSpace H R → ℝ≥0∞ := fun T ω =>
    (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal (rOut * (max 0 T
      + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1)
  have hgOut_m : ∀ T, Measurable (gOut T) := fun T => by
    dsimp only [gOut]
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ => ?_)
    change Measurable fun ω : DynSpace H R => ENNReal.ofReal (rOut * (max 0 T
      + max 0 (-((1 / 4 : ℝ) * ω (.devStartG (dep.device r))))) + 1)
    fun_prop
  -- Pointwise pathwise inequality at every `T ≥ 0` and every `p : UnifiedSpace H R`
  have hpt : ∀ (T : Time), 0 ≤ T → ∀ p : UnifiedSpace H R,
      (unifiedWorld dep p).accruedOutputs
        (fun r k => (missedAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T
      ≤ 2 * (unifiedWorld dep p).accruedOutputs
          (fun r k => if σ.plays (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0) T
        + (unifiedWorld dep p).accruedOutputs
          (fun r k => (discontinuityAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T
        + ENNReal.ofReal drift * gOut T p.2 + ENNReal.ofReal C_lat := fun T hT p => by
    set w := unifiedWorld dep p
    have hper : ∀ r : Fin R,
        (∑' k : ℕ, if (w.speaker r).out k < T then (missedAt (σ.plays w lookahead r) k : ℝ≥0∞) else 0)
        ≤ 2 * (∑' k : ℕ, if (w.speaker r).out k < T then
              if σ.plays w lookahead r k = none then (1 : ℝ≥0∞) else 0 else 0)
          + (∑' k : ℕ, if (w.speaker r).out k < T then
              (discontinuityAt (σ.plays w lookahead r) k : ℝ≥0∞) else 0)
          + ENNReal.ofReal drift * ENNReal.ofReal (rOut * (max 0 T
              + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r))) + 1)
          + ENNReal.ofReal C_lat := fun r => by
      -- Since `out` is strictly increasing, `{k : out k < T}` is an initial segment `Finset.range K`!
      set B : ℝ := rOut * (T + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r)))
      have hB0 : 0 ≤ B := mul_nonneg hrOut_nn (add_nonneg hT (le_max_left _ _))
      set K_hi : ℕ := ⌈B⌉₊ + 1
      have hout_ge : ∀ k, K_hi ≤ k → ¬ (w.speaker r).out k < T := fun k hk hlt => by
        have hbd := Unisono.Solutions.Adaptive.Unified.unifiedWorld_out_lt_bound dep p r hlt
        have h1 : T - PathSample.devStartTime (extractDyn p.2) (dep.device r)
            ≤ T + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r)) := by
          linarith [le_max_right (0 : ℝ) (-PathSample.devStartTime (extractDyn p.2) (dep.device r))]
        have h2 : rOut * (T - PathSample.devStartTime (extractDyn p.2) (dep.device r)) ≤ B :=
          mul_le_mul_of_nonneg_left h1 hrOut_nn
        have h3 : B ≤ (K_hi : ℝ) := by
          have hc := Nat.le_ceil B
          have hs : (⌈B⌉₊ : ℝ) ≤ (K_hi : ℝ) := by dsimp only [K_hi]; exact_mod_cast Nat.le_succ ⌈B⌉₊
          exact hc.trans hs
        have hk' : (K_hi : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        linarith
      -- Let `K := ((Finset.range K_hi).filter (fun k => (w.speaker r).out k < T)).card`
      set S_lt := (Finset.range K_hi).filter fun k => (w.speaker r).out k < T
      set K : ℕ := S_lt.card
      have hS_eq_range : S_lt = Finset.range K := by
        have hdown : ∀ a b, b ∈ S_lt → a < b → a ∈ S_lt := fun a b hb hab => by
          obtain ⟨hbR, hbT⟩ := Finset.mem_filter.mp hb
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_trans hab (Finset.mem_range.mp hbR)),
            lt_trans ((w.speaker r).out_strictMono hab) hbT⟩
        have hsub : ∀ n, n ∈ S_lt ↔ n < K := by
          -- Every downward-closed finite subset of `ℕ` equals `Finset.range S.card`
          have hcard_lt : ∀ m, (∀ j < m, j ∈ S_lt) → m ∉ S_lt → S_lt = Finset.range m := by
            intro m hall hnm
            ext j; simp only [Finset.mem_range]
            refine ⟨fun hj => ?_, hall j⟩
            by_contra hge; push Not at hge
            rcases eq_or_lt_of_le hge with rfl | hlt
            · exact hnm hj
            · exact hnm (hdown m j hj hlt)
          have hex : ∃ m, m ∉ S_lt := ⟨K_hi, fun h => by
            have := Finset.mem_range.mp (Finset.mem_filter.mp h).1; omega⟩
          classical
          let m := Nat.find hex
          have hm_not : m ∉ S_lt := Nat.find_spec hex
          have hm_all : ∀ j < m, j ∈ S_lt := fun j hj => not_not.mp (Nat.find_min hex hj)
          have hEq : S_lt = Finset.range m := hcard_lt m hm_all hm_not
          have hmK : m = K := by dsimp only [K]; rw [hEq, Finset.card_range]
          rw [← hmK, hEq]; intro n; exact Finset.mem_range
        ext n; simp only [Finset.mem_range]; exact hsub n
      have hlt_iff : ∀ k : ℕ, (w.speaker r).out k < T ↔ k < K := fun k => by
        constructor
        · intro hlt
          have hk_lt : k < K_hi := by by_contra hge; exact hout_ge k (not_lt.mp hge) hlt
          have hmem : k ∈ S_lt := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, hlt⟩
          rw [hS_eq_range] at hmem; exact Finset.mem_range.mp hmem
        · intro hk
          have hmem : k ∈ S_lt := hS_eq_range ▸ Finset.mem_range.mpr hk
          exact (Finset.mem_filter.mp hmem).2
      have hK_le : (K : ℝ) ≤ rOut * (max 0 T
          + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r))) + 1 := by
        rw [max_eq_right hT]
        by_cases hK0 : K = 0
        · rw [hK0, Nat.cast_zero]; linarith
        · have hprev : (w.speaker r).out (K - 1) < T := (hlt_iff (K - 1)).mpr (by omega)
          have hbd := Unisono.Solutions.Adaptive.Unified.unifiedWorld_out_lt_bound dep p r hprev
          have h1 : T - PathSample.devStartTime (extractDyn p.2) (dep.device r)
              ≤ T + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r)) := by
            linarith [le_max_right (0 : ℝ) (-PathSample.devStartTime (extractDyn p.2) (dep.device r))]
          have h2 : rOut * (T - PathSample.devStartTime (extractDyn p.2) (dep.device r)) ≤ B :=
            mul_le_mul_of_nonneg_left h1 hrOut_nn
          have hcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
          linarith
      have htsum_eq : ∀ g : ℕ → ℝ≥0∞,
          (∑' k : ℕ, if (w.speaker r).out k < T then g k else 0)
          = ∑ k ∈ Finset.range K, g k := fun g => by
        rw [tsum_eq_sum (s := Finset.range K) fun k hk => by
          rw [Finset.mem_range] at hk
          have : ¬ (w.speaker r).out k < T := fun h => hk ((hlt_iff k).mp h)
          simp [this]]
        refine Finset.sum_congr rfl fun k hk => by
          rw [ite_eq_left ((hlt_iff k).mpr (Finset.mem_range.mp hk))]
      rw [htsum_eq, htsum_eq, htsum_eq]
      have htel := sum_missedAt_telescoping_le dep p r (plays := σ.plays w lookahead r)
        hu0 hu1 hLmax_nn
        (fun k x y hx hy => unifiedTightSolution_adj_step dep lookahead c knobs hu0 w lookahead r hx hy)
        (fun i k x y hik hx hy => unifiedTightSolution_plays_strictMono dep lookahead c knobs hu0 hu1
          w lookahead r hik hx hy)
        (fun k x hx => codedSolution_plays_capture_lt_out σ w lookahead r k hx)
        (fun k x hx => ((unifiedTightSolution_played_sample_lag_le dep lookahead c hk p r hx
            (n := ⌊x⌋.toNat + 1) (by
              have h1 : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
              have h0 : 0 ≤ ⌊x⌋ := Int.floor_nonneg.mpr
                (codedSolution_plays_capture_lt_out σ w lookahead r k hx).1
              have hc : ((⌊x⌋.toNat + 1 : ℕ) : ℝ) = (⌊x⌋ : ℝ) + 1 := by
                push_cast; exact_mod_cast (show (⌊x⌋.toNat : ℤ) + 1 = ⌊x⌋ + 1 by omega)
              linarith)).trans (sub_le_self _ (div_nonneg (Real.exp_pos _).le dep.rate_pos.le))).trans
            (hLmax_ge r))
        K
      have hof := ENNReal.ofReal_le_ofReal htel
      have hlhs_eq : ENNReal.ofReal (∑ k ∈ Finset.range K, (missedAt (σ.plays w lookahead r) k : ℝ))
          = ∑ k ∈ Finset.range K, (missedAt (σ.plays w lookahead r) k : ℝ≥0∞) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Nat.cast_nonneg _]
        refine Finset.sum_congr rfl fun _ _ => ENNReal.ofReal_natCast _
      have hmute_eq : ENNReal.ofReal (((Finset.range K).filter
            fun k => σ.plays w lookahead r k = none).card : ℝ)
          = ∑ k ∈ Finset.range K,
              if σ.plays w lookahead r k = none then (1 : ℝ≥0∞) else 0 := by
        rw [ENNReal.ofReal_natCast, Finset.sum_boole]
      have hdisc_eq : ENNReal.ofReal (∑ k ∈ Finset.range K,
            (discontinuityAt (σ.plays w lookahead r) k : ℝ))
          = ∑ k ∈ Finset.range K, (discontinuityAt (σ.plays w lookahead r) k : ℝ≥0∞) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Nat.cast_nonneg _]
        refine Finset.sum_congr rfl fun _ _ => ENNReal.ofReal_natCast _
      rw [hlhs_eq] at hof
      have hsum_nn : 0 ≤ 2 * (((Finset.range K).filter
            fun k => σ.plays w lookahead r k = none).card : ℝ)
          + ∑ k ∈ Finset.range K, (discontinuityAt (σ.plays w lookahead r) k : ℝ) :=
        add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
      have hrhs_eq :
          ENNReal.ofReal (2 * (((Finset.range K).filter
                fun k => σ.plays w lookahead r k = none).card : ℝ)
              + (∑ k ∈ Finset.range K, (discontinuityAt (σ.plays w lookahead r) k : ℝ))
              + drift * (K : ℝ) + C_lat)
          = 2 * (∑ k ∈ Finset.range K, if σ.plays w lookahead r k = none then (1 : ℝ≥0∞) else 0)
            + (∑ k ∈ Finset.range K, (discontinuityAt (σ.plays w lookahead r) k : ℝ≥0∞))
            + ENNReal.ofReal drift * ENNReal.ofReal (K : ℝ) + ENNReal.ofReal C_lat := by
        rw [ENNReal.ofReal_add (add_nonneg hsum_nn (mul_nonneg hdrift_nn (Nat.cast_nonneg _))) hClat_nn,
          ENNReal.ofReal_add hsum_nn (mul_nonneg hdrift_nn (Nat.cast_nonneg _)),
          ENNReal.ofReal_add (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
            (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
          ENNReal.ofReal_mul hdrift_nn, hmute_eq, hdisc_eq]
      have htel_eq : Real.exp maxClockLogRate * dep.rate * Lmax + 2 = C_lat := rfl
      rw [show Real.exp (2 * maxClockLogRate) - 1 + u = drift from rfl, add_assoc _ _ 2,
        htel_eq, hrhs_eq] at hof
      calc _ ≤ 2 * (∑ k ∈ Finset.range K, if σ.plays w lookahead r k = none then (1 : ℝ≥0∞) else 0)
              + (∑ k ∈ Finset.range K, (discontinuityAt (σ.plays w lookahead r) k : ℝ≥0∞))
              + ENNReal.ofReal drift * ENNReal.ofReal (K : ℝ) + ENNReal.ofReal C_lat := hof
        _ ≤ _ := by gcongr
    unfold World.accruedOutputs
    dsimp only [gOut]
    calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ∑' k : ℕ,
            (if ((unifiedWorld dep p).speaker r).out k < T
              then (missedAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞) else 0)
        ≤ (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R,
            (2 * (∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < T then
                if σ.plays (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0 else 0)
              + (∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < T then
                (discontinuityAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞) else 0)
              + ENNReal.ofReal drift * ENNReal.ofReal (rOut * (max 0 T
                  + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r))) + 1)
              + ENNReal.ofReal C_lat) := by gcongr with r _; exact hper r
      _ = 2 * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < T
              then if σ.plays (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0 else 0)
          + ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ∑' k : ℕ, if ((unifiedWorld dep p).speaker r).out k < T
              then (discontinuityAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞) else 0)
          + ENNReal.ofReal drift * ((R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ENNReal.ofReal (rOut * (max 0 T
              + max 0 (-PathSample.devStartTime (extractDyn p.2) (dep.device r))) + 1))
          + ENNReal.ofReal C_lat := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
              ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, mul_add, mul_add, mul_add,
              ← mul_assoc (R : ℝ≥0∞)⁻¹ (R : ℝ≥0∞), ENNReal.inv_mul_cancel hR_ne0 hR_top, one_mul]
            ring
  -- Integrate and apply `longRun_add_le` + `longRun_const_mul_le` + `longRun_le_of_nat_bound`
  set fMute : Time → ℝ≥0∞ := fun T => ∫⁻ p, (unifiedWorld dep p).accruedOutputs
    (fun r k => if σ.plays (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0) T
    ∂unifiedMeasure
  set fDisc : Time → ℝ≥0∞ := fun T => ∫⁻ p, (unifiedWorld dep p).accruedOutputs
    (fun r k => (discontinuityAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T
    ∂unifiedMeasure
  set fOut : Time → ℝ≥0∞ := fun T => ∫⁻ p : UnifiedSpace H R, gOut T p.2 ∂unifiedMeasure
  have hfOut_lr : longRun fOut ≤ ENNReal.ofReal rOut := by
    have hfOut_mono : Monotone fOut := fun T₁ T₂ h12 => lintegral_mono fun p => by
      dsimp only [gOut]; gcongr
    refine longRun_le_of_nat_bound hfOut_mono (C := ENNReal.ofReal (11 * rOut + 1))
      ENNReal.ofReal_ne_top fun N => ?_
    show ∫⁻ p : UnifiedSpace H R, gOut ((N : ℝ) + 1) p.2 ∂(hyperMeasure.prod dynMeasure) ≤ _
    rw [lintegral_prod (fun p : UnifiedSpace H R => gOut ((N : ℝ) + 1) p.2)
      ((hgOut_m _).comp measurable_snd).aemeasurable]
    have hdyn : ∫⁻ ω : DynSpace H R, gOut ((N : ℝ) + 1) ω ∂dynMeasure
        ≤ ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1) := by
      have hT_nn : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
      dsimp only [gOut]
      rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hR_ne0),
        lintegral_finsetSum _ fun r _ => by
          change Measurable fun ω : DynSpace H R => ENNReal.ofReal (rOut * (max 0 ((N : ℝ) + 1)
            + max 0 (-((1 / 4 : ℝ) * ω (.devStartG (dep.device r))))) + 1)
          fun_prop]
      have hper_w : ∀ r : Fin R,
          ∫⁻ ω : DynSpace H R, ENNReal.ofReal (rOut * (max 0 ((N : ℝ) + 1)
            + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1) ∂dynMeasure
          ≤ ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1) := fun r => by
        rw [max_eq_right hT_nn]
        have hrew : ∀ ω : DynSpace H R,
            ENNReal.ofReal (rOut * (((N : ℝ) + 1)
              + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1)
            = ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (rOut + 1)
              + ENNReal.ofReal rOut * ENNReal.ofReal
                (max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) := fun ω => by
          have h1 : rOut * (((N : ℝ) + 1)
                + max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) + 1
              = rOut * (N : ℝ) + (rOut + 1)
                + rOut * max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r)) := by ring
          rw [h1, ENNReal.ofReal_add (by positivity) (mul_nonneg hrOut_nn (le_max_left _ _)),
            ENNReal.ofReal_add (by positivity) (by linarith),
            ENNReal.ofReal_mul hrOut_nn, ENNReal.ofReal_mul hrOut_nn, ENNReal.ofReal_natCast]
        simp_rw [hrew]
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        calc ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (rOut + 1)
              + ENNReal.ofReal rOut * ∫⁻ ω, ENNReal.ofReal
                (max 0 (-PathSample.devStartTime (extractDyn ω) (dep.device r))) ∂dynMeasure
            ≤ ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (rOut + 1)
              + ENNReal.ofReal rOut * ENNReal.ofReal 10 := by
                gcongr; exact lintegral_neg_devStartTime_le (dep.device r)
          _ = ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1) := by
                rw [add_assoc, ← ENNReal.ofReal_mul hrOut_nn,
                  ← ENNReal.ofReal_add (by linarith) (by linarith)]
                congr 2; ring
      calc (R : ℝ≥0∞)⁻¹ * ∑ r : Fin R, ∫⁻ ω, _ ∂dynMeasure
          ≤ (R : ℝ≥0∞)⁻¹ * ∑ _r : Fin R,
              (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1)) := by
              gcongr with r _; exact hper_w r
        _ = ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← mul_assoc, ENNReal.inv_mul_cancel hR_ne0 hR_top, one_mul]
    calc ∫⁻ _θ, (∫⁻ ω, gOut ((N : ℝ) + 1) ω ∂dynMeasure) ∂hyperMeasure
        ≤ ∫⁻ _θ, (ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1)) ∂hyperMeasure :=
            lintegral_mono fun _ => hdyn
      _ = ENNReal.ofReal rOut * (N : ℝ≥0∞) + ENNReal.ofReal (11 * rOut + 1) := by
            rw [lintegral_const, measure_univ, mul_one]
  have hT_int : ∀ T : Time, 0 ≤ T →
      ∫⁻ p, (unifiedWorld dep p).accruedOutputs
          (fun r k => (missedAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T
          ∂unifiedMeasure
        ≤ 2 * fMute T + fDisc T + ENNReal.ofReal drift * fOut T + ENNReal.ofReal C_lat := by
    intro T hT
    have hm1 : Measurable fun p : UnifiedSpace H R =>
        (unifiedWorld dep p).accruedOutputs
          (fun r k => if σ.plays (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0) T :=
      unifiedTightSolution_accruedOutputs_muted_measurable dep lookahead c knobs T
    have hm1_2 : Measurable fun p : UnifiedSpace H R =>
        2 * (unifiedWorld dep p).accruedOutputs
          (fun r k => if σ.plays (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0) T :=
      measurable_const.mul hm1
    have hm3 : Measurable fun p : UnifiedSpace H R => ENNReal.ofReal drift * gOut T p.2 :=
      measurable_const.mul ((hgOut_m T).comp measurable_snd)
    calc ∫⁻ p, (unifiedWorld dep p).accruedOutputs
            (fun r k => (missedAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T
            ∂unifiedMeasure
        ≤ ∫⁻ p, (2 * (unifiedWorld dep p).accruedOutputs
              (fun r k => if σ.plays (unifiedWorld dep p) lookahead r k = none then (1 : ℝ≥0∞) else 0) T
            + (unifiedWorld dep p).accruedOutputs
              (fun r k => (discontinuityAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T
            + ENNReal.ofReal drift * gOut T p.2 + ENNReal.ofReal C_lat) ∂unifiedMeasure :=
            lintegral_mono (hpt T hT)
      _ = 2 * fMute T + fDisc T + ENNReal.ofReal drift * fOut T + ENNReal.ofReal C_lat := by
            rw [lintegral_add_right _ measurable_const, lintegral_add_right _ hm3,
              lintegral_add_left hm1_2,
              lintegral_const_mul' _ _ (by norm_num),
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_const, measure_univ, mul_one]
  have hconst_lr : longRun (fun _ : Time => ENNReal.ofReal C_lat) ≤ 0 :=
    longRun_le_of_nat_bound monotone_const (C := ENNReal.ofReal C_lat)
      ENNReal.ofReal_ne_top fun _ => by simp
  have hmul_eq : ENNReal.ofReal drift * ENNReal.ofReal rOut
      = ENNReal.ofReal ((Real.exp (2 * maxClockLogRate) - 1 + knobs.speedBound)
          * dep.rate * Real.exp maxClockLogRate) := by
    rw [← ENNReal.ofReal_mul hdrift_nn]; dsimp only [drift, rOut]; congr 1; ring
  calc longRun (fun T => ∫⁻ p, (unifiedWorld dep p).accruedOutputs
          (fun r k => (missedAt (σ.plays (unifiedWorld dep p) lookahead r) k : ℝ≥0∞)) T
          ∂unifiedMeasure)
      ≤ longRun (fun T => 2 * fMute T + fDisc T + ENNReal.ofReal drift * fOut T
          + ENNReal.ofReal C_lat) := by
          unfold longRun
          refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
          filter_upwards [Filter.eventually_ge_atTop (0 : Time)] with T hT
          exact ENNReal.div_le_div_right (hT_int T hT) _
    _ ≤ longRun (fun T => 2 * fMute T + fDisc T + ENNReal.ofReal drift * fOut T)
          + longRun (fun _ => ENNReal.ofReal C_lat) := longRun_add_le _ _
    _ ≤ (longRun (fun T => 2 * fMute T + fDisc T)
          + longRun (fun T => ENNReal.ofReal drift * fOut T)) + 0 :=
          add_le_add (longRun_add_le _ _) hconst_lr
    _ = longRun (fun T => 2 * fMute T + fDisc T)
          + longRun (fun T => ENNReal.ofReal drift * fOut T) := add_zero _
    _ ≤ (longRun (fun T => 2 * fMute T) + longRun fDisc)
          + ENNReal.ofReal drift * longRun fOut :=
          add_le_add (longRun_add_le _ _) (longRun_const_mul_le ENNReal.ofReal_ne_top fOut)
    _ ≤ (2 * longRun fMute + longRun fDisc) + ENNReal.ofReal drift * ENNReal.ofReal rOut := by
          gcongr
          exact longRun_const_mul_le (by norm_num) fMute
    _ ≤ 2 * muteRate + discRate
          + ENNReal.ofReal ((Real.exp (2 * maxClockLogRate) - 1 + knobs.speedBound)
              * dep.rate * Real.exp maxClockLogRate) := by
          rw [hmul_eq]; gcongr

end TelescopingMissedBound

/-! ## Section 2: Deterministic Physical RTT-Floor Invariant & High-RTT Auto-Mute -/

section DeterministicRttFloorInvariant

variable [DecidableEq H]

/-- Exact physical RTT lower bound (accounting for bounded clock skew over `knobs.maxReplyLag`):
every valid 4-timestamp pong exchange between `dep.sender` and `peer` has measured RTT at least
`tightRttFloor dep p knobs peer`. -/
def tightRttFloor (dep : Deployment H R) (p : UnifiedSpace H R) (knobs : TightKnobs ℝ)
    (peer : H) : ℝ :=
  Real.exp (-maxClockLogRate) * PathSample.baseRtt (extractHyper p.1) dep.sender peer
    - (Real.exp (2 * maxClockLogRate) - 1) * knobs.maxReplyLag

/-- Exact physical lower bound on the 4-timestamp RTT `(t2 - t1) + (t4 - t3)` whenever the ping
and pong obey `s_add_baseFwd_le_reaches` and reply lag `t3 - t2 ≤ maxReplyLag`. -/
theorem ping_pong_rtt_sub_reply_ge_baseRtt (dep : Deployment H R) (p : UnifiedSpace H R)
    (knobs : TightKnobs ℝ) (peer : H) {s₁ a₂ s₃ a₄ : Time} (h23 : a₂ ≤ s₃)
    (hfwd : s₁ + PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) dep.sender peer
        * PathSample.baseRtt (extractHyper p.1) dep.sender peer ≤ a₂)
    (hbwd : s₃ + PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) peer dep.sender
        * PathSample.baseRtt (extractHyper p.1) peer dep.sender ≤ a₄)
    (hrep : ((unifiedWorld dep p).clock peer).read s₃
        - ((unifiedWorld dep p).clock peer).read a₂ ≤ knobs.maxReplyLag) :
    tightRttFloor dep p knobs peer
      ≤ (((unifiedWorld dep p).clock peer).read a₂
            - ((unifiedWorld dep p).clock dep.sender).read s₁)
          + (((unifiedWorld dep p).clock dep.sender).read a₄
            - ((unifiedWorld dep p).clock peer).read s₃) := by
  have hsymm := baseRtt_symm (extractHyper p.1) dep.sender peer
  have hsplit := PathSample.baseSplit_symm_add (extractHyper p.1) (extractDyn p.2) dep.sender peer
  have hdt : PathSample.baseRtt (extractHyper p.1) dep.sender peer + (s₃ - a₂) ≤ a₄ - s₁ := by
    rw [← hsymm] at hbwd
    have hsum : (PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) dep.sender peer
        + PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) peer dep.sender)
        * PathSample.baseRtt (extractHyper p.1) dep.sender peer
        = PathSample.baseRtt (extractHyper p.1) dep.sender peer := by
      rw [hsplit, one_mul]
    linarith
  have h14 : s₁ ≤ a₄ := by
    linarith [PathSample.baseRtt_pos (extractHyper p.1) dep.sender peer]
  have hclk_s := (unifiedWorld_clock_sub_bounds dep p dep.sender h14).1
  have hclk_p := unifiedWorld_clock_sub_bounds dep p peer h23
  have hs3a2_le : s₃ - a₂ ≤ Real.exp maxClockLogRate * knobs.maxReplyLag := by
    have hmul := mul_le_mul_of_nonneg_left (hclk_p.1.trans hrep) (Real.exp_pos maxClockLogRate).le
    have hexp : Real.exp maxClockLogRate * Real.exp (-maxClockLogRate) = 1 := by
      rw [← Real.exp_add]; simp
    have hlhs : Real.exp maxClockLogRate * (Real.exp (-maxClockLogRate) * (s₃ - a₂)) = s₃ - a₂ := by
      rw [← mul_assoc, hexp, one_mul]
    linarith
  have hexp_diff_nn : 0 ≤ Real.exp maxClockLogRate - Real.exp (-maxClockLogRate) := by
    have h1 : Real.exp (-maxClockLogRate) ≤ 1 := Real.exp_le_one_iff.mpr (by unfold maxClockLogRate; norm_num)
    have h2 : 1 ≤ Real.exp maxClockLogRate := Real.one_le_exp (by unfold maxClockLogRate; norm_num)
    linarith
  have hexp_prod : (Real.exp maxClockLogRate - Real.exp (-maxClockLogRate))
      * (Real.exp maxClockLogRate * knobs.maxReplyLag)
      = (Real.exp (2 * maxClockLogRate) - 1) * knobs.maxReplyLag := by
    have h2k : Real.exp maxClockLogRate * Real.exp maxClockLogRate = Real.exp (2 * maxClockLogRate) := by
      rw [← Real.exp_add]; congr 1; ring
    have h0k : Real.exp (-maxClockLogRate) * Real.exp maxClockLogRate = 1 := by
      rw [← Real.exp_add]; simp
    calc (Real.exp maxClockLogRate - Real.exp (-maxClockLogRate))
          * (Real.exp maxClockLogRate * knobs.maxReplyLag)
        = (Real.exp maxClockLogRate * Real.exp maxClockLogRate
            - Real.exp (-maxClockLogRate) * Real.exp maxClockLogRate) * knobs.maxReplyLag := by ring
      _ = (Real.exp (2 * maxClockLogRate) - 1) * knobs.maxReplyLag := by rw [h2k, h0k]
  have hlag_pen := mul_le_mul_of_nonneg_left hs3a2_le hexp_diff_nn
  rw [hexp_prod] at hlag_pen
  have hlow := mul_le_mul_of_nonneg_left hdt (Real.exp_pos (-maxClockLogRate)).le
  unfold tightRttFloor
  linarith

private theorem mem_sendAll_inFlight_reach_eq {Msg : Type} (w : World H R) (h : H) (t : Time)
    (held : Finset ℕ) (sends : List (H × Msg × CodedSend)) (st : CodedState H R Msg)
    {m : InFlight H (Msg × CodedSend)} (hm : m ∈ (st.sendAll w h t held sends).inFlight) :
    m ∈ st.inFlight ∨
      ∃ dst msg cs q,
        (dst, msg, cs) ∈ sends ∧ m.origin = h ∧ m.destination = dst
        ∧ m.contents = (msg, cs.authorize held)
        ∧ m.reached = w.network.reach h dst t q ∧ m.reached ≤ m.arrival := by
  induction sends generalizing st with
  | nil => exact Or.inl hm
  | cons hd tl ih =>
      simp only [CodedState.sendAll, List.foldl_cons] at hm
      rcases ih (st.send w h t hd.1 hd.2.1 (hd.2.2.authorize held)) hm with h1 | h2
      · unfold CodedState.send at h1
        dsimp only at h1
        cases hdel : w.network.deliver h hd.1 t (st.sentCount h hd.1) with
        | none => rw [hdel] at h1; exact Or.inl h1
        | some a =>
            rw [hdel] at h1
            simp only [List.mem_append, List.mem_singleton] at h1
            rcases h1 with hold | rfl
            · exact Or.inl hold
            · exact Or.inr ⟨hd.1, hd.2.1, hd.2.2, st.sentCount h hd.1, List.mem_cons_self,
                rfl, rfl, rfl, rfl, (w.network.reach_mem h hd.1 t (st.sentCount h hd.1) a hdel).2⟩
      · obtain ⟨dst, msg, cs, q, hmem, ho, hd', hc, hr, ha⟩ := h2
        exact Or.inr ⟨dst, msg, cs, q, List.mem_cons_of_mem _ hmem, ho, hd', hc, hr, ha⟩

private theorem tightHostStateAt_step_sends_reach_eq (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (knobs : TightKnobs ℝ) (w : World H R) (la : ℕ+) (n : ℕ) (h : H)
    (t : Time) (obs : Observation H R (AlgMsg H R ℝ × CodedSend))
    (st0 : CodedState H R (AlgMsg H R ℝ))
    (hv : st0.views = ((unifiedTightSolution dep lookahead c knobs).states w la n).views)
    {m : InFlight H (AlgMsg H R ℝ × CodedSend)}
    (hm : m ∈ (st0.handle (unifiedTightSolution dep lookahead c knobs) w la h t obs).inFlight) :
    m ∈ st0.inFlight ∨
      ∃ dst msg sym? q,
        (dst, msg, sym?) ∈
          (stepHost (AlgConfig.ofDeployment dep) (tightParamsOfDeployment dep lookahead c knobs) h
            (tightHostStateAt dep lookahead c knobs w la h n)
            ⟨(w.clock h).read t, toAlgObs obs⟩).2.sends
        ∧ m.origin = h ∧ m.destination = dst ∧ m.contents.1 = msg
        ∧ m.reached = w.network.reach h dst t q ∧ m.reached ≤ m.arrival := by
  dsimp only [CodedState.handle] at hm
  rcases mem_sendAll_inFlight_reach_eq w h t _ _ _ hm with hold | hnew
  · exact Or.inl hold
  · obtain ⟨dst, msg, cs, q, hcs, ho, hd, hc, hr, ha⟩ := hnew
    rw [hv, unifiedTightSolution_append] at hcs
    simp only [AlgAction.toCodedAction, List.mem_map] at hcs
    obtain ⟨⟨dst', msg', sym?⟩, hmem', heq⟩ := hcs
    injection heq with hd' hrest; injection hrest with hm' _
    subst hd'; subst hm'
    exact Or.inr ⟨dst', msg', sym?, q, hmem', ho, hd, congrArg Prod.fst hc, hr, ha⟩

private theorem s_add_baseSplit_le_reach (dep : Deployment H R) (p : UnifiedSpace H R)
    (i j : H) (s : Time) (q : ℕ) :
    s + PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) i j
        * PathSample.baseRtt (extractHyper p.1) i j
      ≤ (unifiedWorld dep p).network.reach i j s q := by
  have h1 := s_add_baseFwd_le_reaches (extractHyper p.1) (extractDyn p.2) dep i j s q
  have htx := (PathSample.txNicBase_pos (extractHyper p.1) (extractDyn p.2) i).le
  have hrx := (PathSample.rxNicBase_pos (extractHyper p.1) (extractDyn p.2) j).le
  change s + PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) i j
      * PathSample.baseRtt (extractHyper p.1) i j
    ≤ PathSample.reaches (extractHyper p.1) (extractDyn p.2) dep i j s q
  linarith

/-- Lightweight inductive run invariant proving that every stored sender RTT estimate `e.minRtt`
for `peer ≠ dep.sender` is deterministically at least `tightRttFloor dep p knobs peer`. -/
structure TightRttFloorInv (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) (n : ℕ) : Prop where
  pend_rtt :
    ∀ h t1 t2, h ≠ dep.sender →
      assocGet (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la h n).pend
        dep.sender none = some (t1, t2) →
      ∃ s₁ a₂ : Time,
        s₁ + PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) dep.sender h
            * PathSample.baseRtt (extractHyper p.1) dep.sender h ≤ a₂
        ∧ ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la
            n).toState.DueFrom (unifiedWorld dep p) a₂
        ∧ ((unifiedWorld dep p).clock dep.sender).read s₁ = t1
        ∧ ((unifiedWorld dep p).clock h).read a₂ = t2
  inFlight_ping_rtt :
    ∀ m ∈ ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).inFlight,
      m.origin = dep.sender → m.destination ≠ dep.sender →
      ∀ t1, m.contents.1 = .ping t1 →
        ∃ s₁ : Time,
          s₁ + PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) dep.sender m.destination
              * PathSample.baseRtt (extractHyper p.1) dep.sender m.destination ≤ m.reached
          ∧ m.reached ≤ m.arrival
          ∧ ((unifiedWorld dep p).clock dep.sender).read s₁ = t1
  inFlight_pong_rtt :
    ∀ m ∈ ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).inFlight,
      m.destination = dep.sender → m.origin ≠ dep.sender →
      ∀ t1 t2 t3, m.contents.1 = .pong t1 t2 t3 →
        ∃ s₁ a₂ s₃ : Time,
          s₁ + PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) dep.sender m.origin
              * PathSample.baseRtt (extractHyper p.1) dep.sender m.origin ≤ a₂
          ∧ a₂ ≤ s₃
          ∧ s₃ + PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) m.origin dep.sender
              * PathSample.baseRtt (extractHyper p.1) m.origin dep.sender ≤ m.reached
          ∧ m.reached ≤ m.arrival
          ∧ ((unifiedWorld dep p).clock dep.sender).read s₁ = t1
          ∧ ((unifiedWorld dep p).clock m.origin).read a₂ = t2
          ∧ ((unifiedWorld dep p).clock m.origin).read s₃ = t3
  peerSync_rtt :
    ∀ peer, peer ≠ dep.sender →
      let ps := assocGet
        (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la dep.sender n).peerSync
        peer PeerSyncState.empty
      (ps.prev2.hasObs = true → tightRttFloor dep p knobs peer ≤ ps.prev2.minRtt)
        ∧ (ps.prev1.hasObs = true → tightRttFloor dep p knobs peer ≤ ps.prev1.minRtt)
        ∧ (ps.cur.hasObs = true → tightRttFloor dep p knobs peer ≤ ps.cur.minRtt)
  edges_rtt :
    ∀ peer e, peer ≠ dep.sender →
      lookupEdge
        (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la dep.sender n).edges peer
        = some e →
      tightRttFloor dep p knobs peer ≤ e.minRtt
  inFlight_sync_rtt :
    ∀ m ∈ ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).inFlight,
      m.destination ≠ dep.sender →
      (∀ info, m.contents.1 = .sync info → info.ready = true →
        tightRttFloor dep p knobs m.destination
          ≤ 2 * (tightParamsOfDeployment dep lookahead c knobs).syncErrGate)
      ∧ (∀ seq first capR tgt fr info, m.contents.1 = .audio seq first capR tgt fr info →
        info.ready = true →
        tightRttFloor dep p knobs m.destination
          ≤ 2 * (tightParamsOfDeployment dep lookahead c knobs).syncErrGate)
  remote_sync_rtt :
    ∀ h info, h ≠ dep.sender →
      (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la h n).sync = some info →
      info.ready = true →
      tightRttFloor dep p knobs h
        ≤ 2 * (tightParamsOfDeployment dep lookahead c knobs).syncErrGate

private theorem syncInfoFor_ready_rtt (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) {st : AlgState H R ℝ} {dst : H} {now : ℝ}
    (hready : (syncInfoFor (tightParamsOfDeployment dep lookahead c knobs) st dst now).ready = true)
    (hedges : ∀ e, lookupEdge st.edges dst = some e → tightRttFloor dep p knobs dst ≤ e.minRtt) :
    tightRttFloor dep p knobs dst
      ≤ 2 * (tightParamsOfDeployment dep lookahead c knobs).syncErrGate := by
  unfold syncInfoFor at hready; dsimp only at hready
  cases hlk : lookupEdge st.edges dst with
  | none => rw [hlk] at hready; cases hready
  | some e =>
      rw [hlk] at hready; dsimp only at hready
      simp only [Bool.and_eq_true] at hready
      have hgate : e.minRtt ≤ ((2 : ℤ) : ℝ) / ((1 : ℕ) : ℝ)
          * (tightParamsOfDeployment dep lookahead c knobs).syncErrGate :=
        of_decide_eq_true hready.2
      norm_num at hgate
      exact (hedges e hlk).trans hgate

private theorem applySync_ready_rtt (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (h : H) (now : ℝ)
    (st : AlgState H R ℝ) (info : AlgSyncInfo R ℝ)
    (hcur : ∀ s, st.sync = some s → s.ready = true →
      tightRttFloor dep p knobs h ≤ 2 * (tightParamsOfDeployment dep lookahead c knobs).syncErrGate)
    (hnew : info.ready = true →
      tightRttFloor dep p knobs h ≤ 2 * (tightParamsOfDeployment dep lookahead c knobs).syncErrGate)
    (s : AlgSyncInfo R ℝ) (hs : (applySync knobs now st info).sync = some s) (hr : s.ready = true) :
    tightRttFloor dep p knobs h ≤ 2 * (tightParamsOfDeployment dep lookahead c knobs).syncErrGate := by
  unfold applySync at hs; dsimp only at hs
  split_ifs at hs
  · injection hs with heq; subst heq; exact hnew hr
  · exact hcur s hs hr

private theorem updatePeerSync_rtt_floor (dep : Deployment H R) (p : UnifiedSpace H R)
    (knobs : TightKnobs ℝ) (slopeCap : ℝ) (peer : H) {now t1 t2 t3 t4 : ℝ} {ps ps1 : PeerSyncState ℝ}
    {est? : Option (AlgEdgeEst ℝ)}
    (hupd : updatePeerSync knobs slopeCap now t1 t2 t3 t4 ps = (ps1, est?))
    (hps : (ps.prev2.hasObs = true → tightRttFloor dep p knobs peer ≤ ps.prev2.minRtt)
      ∧ (ps.prev1.hasObs = true → tightRttFloor dep p knobs peer ≤ ps.prev1.minRtt)
      ∧ (ps.cur.hasObs = true → tightRttFloor dep p knobs peer ≤ ps.cur.minRtt))
    (hrtt_ge : t3 - t2 ≤ knobs.maxReplyLag →
      tightRttFloor dep p knobs peer ≤ (t2 - t1) + (t4 - t3)) :
    ((ps1.prev2.hasObs = true → tightRttFloor dep p knobs peer ≤ ps1.prev2.minRtt)
      ∧ (ps1.prev1.hasObs = true → tightRttFloor dep p knobs peer ≤ ps1.prev1.minRtt)
      ∧ (ps1.cur.hasObs = true → tightRttFloor dep p knobs peer ≤ ps1.cur.minRtt))
    ∧ (∀ e, est? = some e → tightRttFloor dep p knobs peer ≤ e.minRtt) := by
  unfold updatePeerSync at hupd; dsimp only at hupd
  set replyLag := sSub t3 t2
  set fwd := sSub t2 t1
  set bwd := sSub t4 t3
  set rtt := sAdd fwd bwd
  set maxRtt := sMul (sQ 2 1) knobs.maxLat
  set bad : Bool := AlgScalar.lt replyLag s0 || AlgScalar.lt knobs.maxReplyLag replyLag
    || AlgScalar.lt t4 t1 || AlgScalar.lt now t4
    || AlgScalar.lt (sMul (sQ 1 4) knobs.syncWin) (sSub now t1)
    || AlgScalar.lt rtt s0 || AlgScalar.lt maxRtt rtt
  change (if bad = true then (ps, none) else _) = (ps1, est?) at hupd
  by_cases hbad : bad = true
  · rw [ite_eq_left hbad] at hupd
    injection hupd with h1 h2; subst h1; subst h2
    exact ⟨hps, fun _ h => (by cases h)⟩
  · rw [ite_eq_right hbad] at hupd
    have hrep : t3 - t2 ≤ knobs.maxReplyLag := by
      dsimp only [bad] at hbad
      simp only [Bool.or_eq_true, not_or] at hbad
      have hnb : ¬ decide (knobs.maxReplyLag < t3 - t2) = true := hbad.1.1.1.1.1.2
      exact not_lt.mp (fun hlt => hnb (decide_eq_true hlt))
    have hfresh_ok : tightRttFloor dep p knobs peer ≤ rtt := hrtt_ge hrep
    set freshW : HalfSyncWin ℝ :=
      { hasObs := true, winStart := now, minF := fwd, tMinF := t1, minB := bwd, tMinB := t4, minRtt := rtt }
    set rot : Bool := !ps.cur.hasObs || AlgScalar.le (sAdd ps.cur.winStart (sMul (sQ 1 2) knobs.syncWin)) now
    have hstep_triple :
        let tr := if rot = true then (ps.prev1, ps.cur, freshW)
          else (ps.prev2, ps.prev1,
            { ps.cur with
              minF := (if AlgScalar.lt fwd ps.cur.minF then (fwd, t1) else (ps.cur.minF, ps.cur.tMinF)).1
              tMinF := (if AlgScalar.lt fwd ps.cur.minF then (fwd, t1) else (ps.cur.minF, ps.cur.tMinF)).2
              minB := (if AlgScalar.lt bwd ps.cur.minB then (bwd, t4) else (ps.cur.minB, ps.cur.tMinB)).1
              tMinB := (if AlgScalar.lt bwd ps.cur.minB then (bwd, t4) else (ps.cur.minB, ps.cur.tMinB)).2
              minRtt := sMin ps.cur.minRtt rtt })
        (tr.1.hasObs = true → tightRttFloor dep p knobs peer ≤ tr.1.minRtt)
          ∧ (tr.2.1.hasObs = true → tightRttFloor dep p knobs peer ≤ tr.2.1.minRtt)
          ∧ (tr.2.2.hasObs = true → tightRttFloor dep p knobs peer ≤ tr.2.2.minRtt) := by
      dsimp only
      by_cases hrot : rot = true
      · rw [ite_eq_left hrot]
        exact ⟨hps.2.1, hps.2.2, fun _ => hfresh_ok⟩
      · rw [ite_eq_right hrot]
        have hcur_obs : ps.cur.hasObs = true := by
          cases hc : ps.cur.hasObs
          · exfalso; apply hrot; dsimp only [rot]; simp [hc]
          · rfl
        exact ⟨hps.1, hps.2.1, fun _ => le_min (hps.2.2 hcur_obs) hfresh_ok⟩
    set tr := if rot = true then (ps.prev1, ps.cur, freshW)
      else (ps.prev2, ps.prev1,
        { ps.cur with
          minF := (if AlgScalar.lt fwd ps.cur.minF then (fwd, t1) else (ps.cur.minF, ps.cur.tMinF)).1
          tMinF := (if AlgScalar.lt fwd ps.cur.minF then (fwd, t1) else (ps.cur.minF, ps.cur.tMinF)).2
          minB := (if AlgScalar.lt bwd ps.cur.minB then (bwd, t4) else (ps.cur.minB, ps.cur.tMinB)).1
          tMinB := (if AlgScalar.lt bwd ps.cur.minB then (bwd, t4) else (ps.cur.minB, ps.cur.tMinB)).2
          minRtt := sMin ps.cur.minRtt rtt })
    have hps1_eq : ps1 = ⟨tr.1, tr.2.1, tr.2.2⟩ := by
      have := congrArg Prod.fst hupd; dsimp only at this; exact this.symm
    rw [hps1_eq]
    refine ⟨hstep_triple, fun e he => ?_⟩
    have h2 := congrArg Prod.snd hupd
    rw [he] at h2; dsimp only at h2
    injection h2 with heq; rw [← heq]; dsimp only
    refine le_trans ?_ (le_max_right knobs.rttFloor _)
    split_ifs with h1 h2'
    · simp only [Bool.and_eq_true] at h1
      exact hstep_triple.2.1 h1.1.1.1.1.1
    · simp only [Bool.and_eq_true] at h2'
      exact hstep_triple.2.2 h2'.1.1.1.1
    · exact hfresh_ok

private theorem tightRttFloorInv_of_states_eq (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) {n m : ℕ}
    (heq : (unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la m
      = (unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n)
    (ih : TightRttFloorInv dep lookahead c knobs p la n) :
    TightRttFloorInv dep lookahead c knobs p la m := by
  have hst : ∀ h, tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la h m
      = tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la h n := fun h => by
    unfold tightHostStateAt; rw [heq]
  exact
    { pend_rtt := fun h t1 t2 hne hp => by
        rw [hst h] at hp
        obtain ⟨s₁, a₂, h1, h2, h3, h4⟩ := ih.pend_rtt h t1 t2 hne hp
        exact ⟨s₁, a₂, h1, heq.symm ▸ h2, h3, h4⟩
      inFlight_ping_rtt := fun msg hm => by rw [heq] at hm; exact ih.inFlight_ping_rtt msg hm
      inFlight_pong_rtt := fun msg hm => by rw [heq] at hm; exact ih.inFlight_pong_rtt msg hm
      peerSync_rtt := fun peer hne => by
        dsimp only; rw [hst dep.sender]; exact ih.peerSync_rtt peer hne
      edges_rtt := fun peer e hne hlk => by
        rw [hst dep.sender] at hlk; exact ih.edges_rtt peer e hne hlk
      inFlight_sync_rtt := fun msg hm => by rw [heq] at hm; exact ih.inFlight_sync_rtt msg hm
      remote_sync_rtt := fun h info hne hs => by
        rw [hst h] at hs; exact ih.remote_sync_rtt h info hne hs }

private theorem tightRttFloorInv_step_handed (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) (n b : ℕ)
    (ih : TightRttFloorInv dep lookahead c knobs p la n)
    (he : earliest
      (((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.key
        (unifiedWorld dep p))
      ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.due
      = some (.handed b)) :
    TightRttFloorInv dep lookahead c knobs p la (n + 1) := by
  set σ := unifiedTightSolution dep lookahead c knobs
  set w := unifiedWorld dep p
  set cfg := AlgConfig.ofDeployment dep
  set tp := tightParamsOfDeployment dep lookahead c knobs
  set st := σ.states w la n
  set t_ev := w.source.handed b
  set obs : Observation H R (AlgMsg H R ℝ × CodedSend) :=
    .handed ((w.source.brings b).map fun k => (k, w.target k)) (w.source.reported b)
  have hnext : σ.states w la (n + 1)
      = { st.handle σ w la dep.sender t_ev obs with handedNext := b + 1 } := by
    change st.step σ w la = _; unfold CodedState.step; rw [he]; rfl
  have hdue_cur : st.toState.DueFrom w (σ.eventTime w la n) := σ.eventTime_dueFrom w la n
  have hkey_eq : (st.toState.key w (.handed b)).1 = t_ev := rfl
  have htime_eq : σ.eventTime w la n = t_ev := by unfold CodedSolution.eventTime; rw [he]; rfl
  have hdue_step : (σ.states w la (n + 1)).toState.DueFrom w t_ev := by
    have h1 := st.step_dueFrom σ w la he (by rwa [hkey_eq, ← htime_eq])
    rwa [hkey_eq] at h1
  have hviews_eq : ∀ h', tightHostStateAt dep lookahead c knobs w la h' (n + 1)
      = if h' = dep.sender then
          (stepHost cfg tp dep.sender (tightHostStateAt dep lookahead c knobs w la dep.sender n)
            ⟨(w.clock dep.sender).read t_ev, toAlgObs obs⟩).1
        else tightHostStateAt dep lookahead c knobs w la h' n := fun h' => by
    unfold tightHostStateAt; rw [hnext]
    exact tightHostStateAt_handle_eq dep lookahead c knobs w la n dep.sender h' t_ev obs st rfl
  have hsame_f : ∀ h',
      (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).pend
        = (tightHostStateAt dep lookahead c knobs w la h' n).pend
      ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).peerSync
          = (tightHostStateAt dep lookahead c knobs w la h' n).peerSync
      ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).edges
          = (tightHostStateAt dep lookahead c knobs w la h' n).edges
      ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).sync
          = (tightHostStateAt dep lookahead c knobs w la h' n).sync := fun h' => by
    rw [hviews_eq h']; by_cases hEq : h' = dep.sender
    · subst hEq; rw [ite_eq_left rfl]; exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [ite_eq_right hEq]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hsends_audio : ∀ dst msg sym?,
      (dst, msg, sym?) ∈ (stepHost cfg tp dep.sender
        (tightHostStateAt dep lookahead c knobs w la dep.sender n)
        ⟨(w.clock dep.sender).read t_ev, toAlgObs obs⟩).2.sends →
      ∃ seq first capR tgt fr info, msg = .audio seq first capR tgt fr info
        ∧ (dst ≠ dep.sender → info.ready = true →
            tightRttFloor dep p knobs dst ≤ 2 * tp.syncErrGate) := by
    intro dst msg sym? hsm
    have hcand := gateOutbound_mem' hsm
    dsimp only [stepHost, obs, toAlgObs] at hcand
    have hc_nil : (stepHanded cfg tp dep.sender
        (tightHostStateAt dep lookahead c knobs w la dep.sender n)
        ((w.clock dep.sender).read t_ev)
        ((w.source.brings b).map fun k => (k, w.target k)) (w.source.reported b)).ctrl = [] := rfl
    rw [hc_nil, List.map_nil, List.append_nil,
      show dep.sender = cfg.sender from rfl, ite_eq_left rfl, List.mem_map] at hcand
    obtain ⟨⟨d', m', s1', s2'⟩, hm', heq⟩ := hcand
    injection heq with hd' hrest; injection hrest with hm_eq _
    subst hd'; subst hm_eq
    unfold stepHanded at hm'; dsimp only at hm'
    rw [List.mem_flatMap] at hm'
    obtain ⟨d0, _, hm0⟩ := hm'
    by_cases hlost : (List.map (fun k => (k, w.target k)) (w.source.brings b)).isEmpty = true
    · rw [ite_eq_left hlost] at hm0; cases hm0
    · rw [ite_eq_right hlost] at hm0; simp only [List.mem_cons] at hm0
      rcases hm0 with hsys | hpar
      · injection hsys with hd0 hrest; injection hrest with hm0' _
        subst hd0; subst hm0'
        exact ⟨_, _, _, _, _, _, rfl, fun hne hr =>
          syncInfoFor_ready_rtt dep lookahead c knobs p hr fun e hlk =>
            ih.edges_rtt d' e hne hlk⟩
      · cases hps : pacedParitySlot tp.fecK _ _ with
        | none => rw [hps] at hpar; cases hpar
        | some j =>
            rw [hps] at hpar; dsimp only at hpar
            by_cases hok : ((List.range tp.fecK).all fun m =>
                (tightHostStateAt dep lookahead c knobs w la cfg.sender n).cache.any fun e =>
                  e.1 == ((tightHostStateAt dep lookahead c knobs w la cfg.sender n).capCount / tp.fecK - 1) * tp.fecK + m) = true
            · rw [ite_eq_left hok, List.mem_singleton] at hpar
              injection hpar with hd0 hrest; injection hrest with hm0' _
              subst hd0; subst hm0'
              exact ⟨_, _, _, _, _, _, rfl, fun hne hr =>
                syncInfoFor_ready_rtt dep lookahead c knobs p hr fun e hlk =>
                  ih.edges_rtt d' e hne hlk⟩
            · rw [ite_eq_right hok] at hpar; cases hpar
  have hinf_step : ∀ m ∈ (σ.states w la (n + 1)).inFlight, m ∈ st.inFlight ∨
      ∃ dst msg sym?,
        (dst, msg, sym?) ∈ (stepHost cfg tp dep.sender
          (tightHostStateAt dep lookahead c knobs w la dep.sender n)
          ⟨(w.clock dep.sender).read t_ev, toAlgObs obs⟩).2.sends
        ∧ m.destination = dst ∧ m.contents.1 = msg := fun m hm => by
    rw [hnext] at hm
    rcases tightHostStateAt_step_sends_reach_eq dep lookahead c knobs w la n dep.sender
      t_ev obs st rfl hm with hold | ⟨dst, msg, sym?, _, hsm, _, hd, hmc, _, _⟩
    · exact Or.inl hold
    · exact Or.inr ⟨dst, msg, sym?, hsm, hd, hmc⟩
  refine
    { pend_rtt := fun h' t1 t2 hne hp => by
        rw [(hsame_f h').1] at hp
        obtain ⟨s₁, a₂, h1, hda, hr1, hr2⟩ := ih.pend_rtt h' t1 t2 hne hp
        have ha_le : a₂ ≤ t_ev := hkey_eq ▸ dueFrom_le_of_mem_due' hda (earliest_spec _ _ _ he).1
        exact ⟨s₁, a₂, h1, dueFrom_mono_time' ha_le hdue_step, hr1, hr2⟩
      inFlight_ping_rtt := fun m hm ho hd t1 hmc => by
        rcases hinf_step m hm with hold | ⟨dst, msg, sym?, hsm, _, hm1⟩
        · exact ih.inFlight_ping_rtt m hold ho hd t1 hmc
        · obtain ⟨_, _, _, _, _, _, rfl, _⟩ := hsends_audio dst msg sym? hsm
          rw [hm1] at hmc; cases hmc
      inFlight_pong_rtt := fun m hm hd ho t1 t2 t3 hmc => by
        rcases hinf_step m hm with hold | ⟨dst, msg, sym?, hsm, _, hm1⟩
        · exact ih.inFlight_pong_rtt m hold hd ho t1 t2 t3 hmc
        · obtain ⟨_, _, _, _, _, _, rfl, _⟩ := hsends_audio dst msg sym? hsm
          rw [hm1] at hmc; cases hmc
      peerSync_rtt := fun peer hne => by
        dsimp only; rw [(hsame_f dep.sender).2.1]; exact ih.peerSync_rtt peer hne
      edges_rtt := fun peer e hne hlk => by
        rw [(hsame_f dep.sender).2.2.1] at hlk; exact ih.edges_rtt peer e hne hlk
      inFlight_sync_rtt := fun m hm hd => by
        rcases hinf_step m hm with hold | ⟨dst, msg, sym?, hsm, hdst, hm1⟩
        · exact ih.inFlight_sync_rtt m hold hd
        · obtain ⟨seq, first, capR, tgt, fr, info, rfl, hok⟩ := hsends_audio dst msg sym? hsm
          refine ⟨fun _ hs => (by rw [hm1] at hs; cases hs), fun _ _ _ _ _ info' ha hr => ?_⟩
          rw [hm1] at ha; injection ha with _ _ _ _ _ hinf; subst hinf
          rw [hdst] at hd ⊢; exact hok hd hr
      remote_sync_rtt := fun h' info hne hs => by
        rw [(hsame_f h').2.2.2] at hs; exact ih.remote_sync_rtt h' info hne hs }

private theorem tightRttFloorInv_step_asked (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) (n : ℕ) (r : Fin R) (b : ℕ)
    (ih : TightRttFloorInv dep lookahead c knobs p la n)
    (he : earliest
      (((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.key
        (unifiedWorld dep p))
      ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.due
      = some (.asked r b)) :
    TightRttFloorInv dep lookahead c knobs p la (n + 1) := by
  set σ := unifiedTightSolution dep lookahead c knobs
  set w := unifiedWorld dep p
  set cfg := AlgConfig.ofDeployment dep
  set tp := tightParamsOfDeployment dep lookahead c knobs
  set st := σ.states w la n
  set h := dep.host r
  set t_ev := (w.speaker r).asked b
  set obs : Observation H R (AlgMsg H R ℝ × CodedSend) :=
    .asked r ((w.speaker r).block b) ((w.speaker r).reported b)
  have hnext : σ.states w la (n + 1)
      = { st.handle σ w la h t_ev obs with askedNext := Function.update st.askedNext r (b + 1) } := by
    change st.step σ w la = _; unfold CodedState.step; rw [he]; rfl
  have hdue_cur : st.toState.DueFrom w (σ.eventTime w la n) := σ.eventTime_dueFrom w la n
  have hkey_eq : (st.toState.key w (.asked r b)).1 = t_ev := rfl
  have htime_eq : σ.eventTime w la n = t_ev := by unfold CodedSolution.eventTime; rw [he]; rfl
  have hdue_step : (σ.states w la (n + 1)).toState.DueFrom w t_ev := by
    have h1 := st.step_dueFrom σ w la he (by rwa [hkey_eq, ← htime_eq])
    rwa [hkey_eq] at h1
  have hviews_eq : ∀ h', tightHostStateAt dep lookahead c knobs w la h' (n + 1)
      = if h' = h then
          (stepHost cfg tp h (tightHostStateAt dep lookahead c knobs w la h n)
            ⟨(w.clock h).read t_ev, toAlgObs obs⟩).1
        else tightHostStateAt dep lookahead c knobs w la h' n := fun h' => by
    unfold tightHostStateAt; rw [hnext]
    exact tightHostStateAt_handle_eq dep lookahead c knobs w la n h h' t_ev obs st rfl
  have hsame_f : ∀ h',
      (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).pend
        = (tightHostStateAt dep lookahead c knobs w la h' n).pend
      ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).peerSync
          = (tightHostStateAt dep lookahead c knobs w la h' n).peerSync
      ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).edges
          = (tightHostStateAt dep lookahead c knobs w la h' n).edges
      ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).sync
          = (tightHostStateAt dep lookahead c knobs w la h' n).sync := fun h' => by
    rw [hviews_eq h']; by_cases hEq : h' = h
    · subst hEq; rw [ite_eq_left rfl]; exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [ite_eq_right hEq]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hsends_nil : (stepHost cfg tp h (tightHostStateAt dep lookahead c knobs w la h n)
      ⟨(w.clock h).read t_ev, toAlgObs obs⟩).2.sends = [] := by
    unfold stepHost; dsimp only [obs, toAlgObs]
    have ha0 : (stepAsked cfg tp h (tightHostStateAt dep lookahead c knobs w la h n)
        ((w.clock h).read t_ev) r ((w.speaker r).block b) ((w.speaker r).reported b)).audio = [] := rfl
    have hc0 : (stepAsked cfg tp h (tightHostStateAt dep lookahead c knobs w la h n)
        ((w.clock h).read t_ev) r ((w.speaker r).block b) ((w.speaker r).reported b)).ctrl = [] := rfl
    rw [ha0, hc0]
    have h1 : (if h = cfg.sender then ([] : List (H × AlgMsg H R ℝ × ℕ × ℕ)) else []).map
        (fun a => (a.1, a.2.1, some a.2.2)) = [] := by split_ifs <;> rfl
    rw [h1]; rfl
  have hinf : ∀ m ∈ (σ.states w la (n + 1)).inFlight, m ∈ st.inFlight := fun m hm => by
    rw [hnext] at hm
    rcases tightHostStateAt_step_sends_reach_eq dep lookahead c knobs w la n h t_ev obs st
      rfl hm with hold | ⟨_, _, _, _, hsm, _⟩
    · exact hold
    · rw [hsends_nil] at hsm; cases hsm
  exact
    { pend_rtt := fun h' t1 t2 hne hp => by
        rw [(hsame_f h').1] at hp
        obtain ⟨s₁, a₂, h1, hda, hr1, hr2⟩ := ih.pend_rtt h' t1 t2 hne hp
        have ha_le : a₂ ≤ t_ev := hkey_eq ▸ dueFrom_le_of_mem_due' hda (earliest_spec _ _ _ he).1
        exact ⟨s₁, a₂, h1, dueFrom_mono_time' ha_le hdue_step, hr1, hr2⟩
      inFlight_ping_rtt := fun m hm => ih.inFlight_ping_rtt m (hinf m hm)
      inFlight_pong_rtt := fun m hm => ih.inFlight_pong_rtt m (hinf m hm)
      peerSync_rtt := fun peer hne => by
        dsimp only; rw [(hsame_f dep.sender).2.1]; exact ih.peerSync_rtt peer hne
      edges_rtt := fun peer e hne hlk => by
        rw [(hsame_f dep.sender).2.2.1] at hlk; exact ih.edges_rtt peer e hne hlk
      inFlight_sync_rtt := fun m hm => ih.inFlight_sync_rtt m (hinf m hm)
      remote_sync_rtt := fun h' info hne hs => by
        rw [(hsame_f h').2.2.2] at hs; exact ih.remote_sync_rtt h' info hne hs }

private theorem tightRttFloorInv_step_timer (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) (n idx : ℕ)
    (ih : TightRttFloorInv dep lookahead c knobs p la n)
    (he : earliest
      (((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.key
        (unifiedWorld dep p))
      ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.due
      = some (.timer idx)) :
    TightRttFloorInv dep lookahead c knobs p la (n + 1) := by
  set σ := unifiedTightSolution dep lookahead c knobs
  set w := unifiedWorld dep p
  set cfg := AlgConfig.ofDeployment dep
  set tp := tightParamsOfDeployment dep lookahead c knobs
  set st := σ.states w la n
  cases hget : st.timers[idx]? with
  | none =>
      refine tightRttFloorInv_of_states_eq dep lookahead c knobs p la ?_ ih
      change st.step σ w la = st; unfold CodedState.step; rw [he]; simp [hget]
  | some tm =>
      set t_ev := tm.time
      set h := tm.host
      set obs : Observation H R (AlgMsg H R ℝ × CodedSend) := .timer
      set st0 : CodedState H R (AlgMsg H R ℝ) := { st with timers := st.timers.eraseIdx idx }
      have hnext : σ.states w la (n + 1) = st0.handle σ w la h t_ev obs := by
        change st.step σ w la = _; unfold CodedState.step; rw [he]; simp [hget]; rfl
      have hdue_cur : st.toState.DueFrom w (σ.eventTime w la n) := σ.eventTime_dueFrom w la n
      have hkey_eq : (st.toState.key w (.timer idx)).1 = t_ev := by
        simp [State.key, hget, t_ev]
      have htime_eq : σ.eventTime w la n = t_ev := by
        unfold CodedSolution.eventTime; rw [he]; exact hkey_eq
      have hdue_step : (σ.states w la (n + 1)).toState.DueFrom w t_ev := by
        have h1 := st.step_dueFrom σ w la he (by rwa [hkey_eq, ← htime_eq])
        rwa [hkey_eq] at h1
      have hviews_eq : ∀ h', tightHostStateAt dep lookahead c knobs w la h' (n + 1)
          = if h' = h then
              (stepHost cfg tp h (tightHostStateAt dep lookahead c knobs w la h n)
                ⟨(w.clock h).read t_ev, toAlgObs obs⟩).1
            else tightHostStateAt dep lookahead c knobs w la h' n := fun h' => by
        unfold tightHostStateAt; rw [hnext]
        exact tightHostStateAt_handle_eq dep lookahead c knobs w la n h h' t_ev obs st0 rfl
      have hsame_f : ∀ h',
          (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).pend
            = (tightHostStateAt dep lookahead c knobs w la h' n).pend
          ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).peerSync
              = (tightHostStateAt dep lookahead c knobs w la h' n).peerSync
          ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).edges
              = (tightHostStateAt dep lookahead c knobs w la h' n).edges
          ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).sync
              = (tightHostStateAt dep lookahead c knobs w la h' n).sync := fun h' => by
        rw [hviews_eq h']; by_cases hEq : h' = h
        · subst hEq; rw [ite_eq_left rfl]
          unfold stepHost; dsimp only [obs, toAlgObs]; unfold stepTimer; dsimp only
          split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
        · rw [ite_eq_right hEq]; exact ⟨rfl, rfl, rfl, rfl⟩
      have hinf_step : ∀ m ∈ (σ.states w la (n + 1)).inFlight, m ∈ st.inFlight ∨
          ∃ dst msg sym? q,
            (dst, msg, sym?) ∈ (stepHost cfg tp h
              (tightHostStateAt dep lookahead c knobs w la h n)
              ⟨(w.clock h).read t_ev, toAlgObs obs⟩).2.sends
            ∧ m.origin = h ∧ m.destination = dst ∧ m.contents.1 = msg
            ∧ m.reached = w.network.reach h dst t_ev q ∧ m.reached ≤ m.arrival := fun m hm => by
        rw [hnext] at hm
        exact tightHostStateAt_step_sends_reach_eq dep lookahead c knobs w la n h t_ev obs st0
          rfl hm
      have hsends_cases : ∀ dst msg sym?,
          (dst, msg, sym?) ∈ (stepHost cfg tp h
            (tightHostStateAt dep lookahead c knobs w la h n)
            ⟨(w.clock h).read t_ev, toAlgObs obs⟩).2.sends →
          msg = .ping ((w.clock h).read t_ev)
          ∨ (∃ t1 t2, assocGet (tightHostStateAt dep lookahead c knobs w la h n).pend dst none
                = some (t1, t2) ∧ msg = .pong t1 t2 ((w.clock h).read t_ev))
          ∨ (∃ info, msg = .sync info ∧ h = dep.sender ∧
              (dst ≠ dep.sender → info.ready = true →
                tightRttFloor dep p knobs dst ≤ 2 * tp.syncErrGate))
          ∨ (∃ ep ms stats, msg = .feedback ep ms stats) := by
        intro dst msg sym? hsm
        have hcand := gateOutbound_mem' hsm
        dsimp only [stepHost, obs, toAlgObs] at hcand
        have ha0 : (stepTimer cfg tp h (tightHostStateAt dep lookahead c knobs w la h n)
            ((w.clock h).read t_ev)).audio = [] := by
          unfold stepTimer; dsimp only; split_ifs <;> rfl
        rw [ha0] at hcand
        have h1 : (if h = cfg.sender then ([] : List (H × AlgMsg H R ℝ × ℕ × ℕ)) else []).map
            (fun a => (a.1, a.2.1, some a.2.2)) = [] := by split_ifs <;> rfl
        rw [h1, List.nil_append, List.mem_map] at hcand
        obtain ⟨⟨d', m'⟩, hdm, heq⟩ := hcand
        injection heq with hd' hrest; injection hrest with hm' _
        subst hd'; subst hm'
        unfold stepTimer at hdm; dsimp only at hdm
        by_cases hs : h = cfg.sender
        · rw [ite_eq_left hs] at hdm; dsimp only at hdm
          simp only [List.mem_append] at hdm
          rcases hdm with (hping | hsync) | hpong
          · rw [List.mem_map] at hping; obtain ⟨_, _, h2⟩ := hping
            injection h2 with _ hm; exact Or.inl hm.symm
          · rw [List.mem_map] at hsync; obtain ⟨d0, _, h2⟩ := hsync
            injection h2 with hd0 hm; subst hd0; subst hm
            have hs' : h = dep.sender := hs
            refine Or.inr (Or.inr (Or.inl ⟨_, rfl, hs', fun hne hr => ?_⟩))
            exact syncInfoFor_ready_rtt dep lookahead c knobs p hr fun e hlk =>
              ih.edges_rtt d0 e hne (hs' ▸ hlk)
          · rw [List.mem_filterMap] at hpong; obtain ⟨d0, _, h2⟩ := hpong
            cases hp : assocGet (tightHostStateAt dep lookahead c knobs w la h n).pend d0 none with
            | none => simp [hp] at h2
            | some xy =>
                simp only [hp, Option.map_some, Option.some.injEq] at h2
                injection h2 with hd0 hm; subst hd0; subst hm
                exact Or.inr (Or.inl ⟨xy.1, xy.2, hp, rfl⟩)
        · rw [ite_eq_right hs] at hdm; dsimp only at hdm
          simp only [List.mem_append] at hdm
          rcases hdm with (hping | hfb) | hpong
          · rw [List.mem_map] at hping; obtain ⟨_, _, h2⟩ := hping
            injection h2 with _ hm; exact Or.inl hm.symm
          · split_ifs at hfb
            · cases hfb
            · rw [List.mem_singleton] at hfb
              injection hfb with _ hm; exact Or.inr (Or.inr (Or.inr ⟨_, _, _, hm⟩))
          · rw [List.mem_filterMap] at hpong; obtain ⟨d0, _, h2⟩ := hpong
            cases hp : assocGet (tightHostStateAt dep lookahead c knobs w la h n).pend d0 none with
            | none => simp [hp] at h2
            | some xy =>
                simp only [hp, Option.map_some, Option.some.injEq] at h2
                injection h2 with hd0 hm; subst hd0; subst hm
                exact Or.inr (Or.inl ⟨xy.1, xy.2, hp, rfl⟩)
      refine
        { pend_rtt := fun h' t1 t2 hne hp => by
            rw [(hsame_f h').1] at hp
            obtain ⟨s₁, a₂, h1, hda, hr1, hr2⟩ := ih.pend_rtt h' t1 t2 hne hp
            have ha_le : a₂ ≤ t_ev := hkey_eq ▸ dueFrom_le_of_mem_due' hda (earliest_spec _ _ _ he).1
            exact ⟨s₁, a₂, h1, dueFrom_mono_time' ha_le hdue_step, hr1, hr2⟩
          inFlight_ping_rtt := fun m hm ho hd t1 hmc => by
            rcases hinf_step m hm with hold | ⟨dst, msg, sym?, q, hsm, ho', hd', hm1, hr, ha⟩
            · exact ih.inFlight_ping_rtt m hold ho hd t1 hmc
            · rcases hsends_cases dst msg sym? hsm with rfl | ⟨_, _, _, rfl⟩ | ⟨_, rfl, _⟩ | ⟨_, _, _, rfl⟩
              · rw [hm1] at hmc; injection hmc with ht1; subst ht1
                have hs_eq : h = dep.sender := ho'.symm.trans ho
                have hr' : m.reached = w.network.reach dep.sender m.destination t_ev q := by
                  rw [hr, hs_eq, hd']
                exact ⟨t_ev, hr' ▸ s_add_baseSplit_le_reach dep p dep.sender m.destination t_ev q,
                  ha, hs_eq ▸ rfl⟩
              · rw [hm1] at hmc; cases hmc
              · rw [hm1] at hmc; cases hmc
              · rw [hm1] at hmc; cases hmc
          inFlight_pong_rtt := fun m hm hd ho t1 t2 t3 hmc => by
            rcases hinf_step m hm with hold | ⟨dst, msg, sym?, q, hsm, ho', hd', hm1, hr, ha⟩
            · exact ih.inFlight_pong_rtt m hold hd ho t1 t2 t3 hmc
            · rcases hsends_cases dst msg sym? hsm with rfl | ⟨x1, x2, hpend, rfl⟩ | ⟨_, rfl, _⟩ | ⟨_, _, _, rfl⟩
              · rw [hm1] at hmc; cases hmc
              · rw [hm1] at hmc; injection hmc with h1 h2 h3; subst h1; subst h2; subst h3
                have hdst_s : dst = dep.sender := hd'.symm.trans hd
                have hh_ne : h ≠ dep.sender := ho' ▸ ho
                rw [hdst_s] at hpend hr
                obtain ⟨s₁, a₂, hfwd, hda, hr1', hr2'⟩ := ih.pend_rtt h x1 x2 hh_ne hpend
                have ha_le : a₂ ≤ t_ev :=
                  hkey_eq ▸ dueFrom_le_of_mem_due' hda (earliest_spec _ _ _ he).1
                have hr' : m.reached = w.network.reach m.origin dep.sender t_ev q := by
                  rw [hr, ho']
                exact ⟨s₁, a₂, t_ev, ho' ▸ hfwd, ha_le,
                  hr' ▸ s_add_baseSplit_le_reach dep p m.origin dep.sender t_ev q,
                  ha, hr1', ho' ▸ hr2', ho' ▸ rfl⟩
              · rw [hm1] at hmc; cases hmc
              · rw [hm1] at hmc; cases hmc
          peerSync_rtt := fun peer hne => by
            dsimp only; rw [(hsame_f dep.sender).2.1]; exact ih.peerSync_rtt peer hne
          edges_rtt := fun peer e hne hlk => by
            rw [(hsame_f dep.sender).2.2.1] at hlk; exact ih.edges_rtt peer e hne hlk
          inFlight_sync_rtt := fun m hm hd => by
            rcases hinf_step m hm with hold | ⟨dst, msg, sym?, _, hsm, _, hd', hm1, _, _⟩
            · exact ih.inFlight_sync_rtt m hold hd
            · rcases hsends_cases dst msg sym? hsm with rfl | ⟨_, _, _, rfl⟩ | ⟨info, rfl, _, hok⟩ | ⟨_, _, _, rfl⟩
              · exact ⟨fun _ hs => (by rw [hm1] at hs; cases hs),
                  fun _ _ _ _ _ _ ha => (by rw [hm1] at ha; cases ha)⟩
              · exact ⟨fun _ hs => (by rw [hm1] at hs; cases hs),
                  fun _ _ _ _ _ _ ha => (by rw [hm1] at ha; cases ha)⟩
              · refine ⟨fun info' hs hr => ?_, fun _ _ _ _ _ _ ha => (by rw [hm1] at ha; cases ha)⟩
                rw [hm1] at hs; injection hs with heq; subst heq
                rw [hd'] at hd ⊢; exact hok hd hr
              · exact ⟨fun _ hs => (by rw [hm1] at hs; cases hs),
                  fun _ _ _ _ _ _ ha => (by rw [hm1] at ha; cases ha)⟩
          remote_sync_rtt := fun h' info hne hs => by
            rw [(hsame_f h').2.2.2] at hs; exact ih.remote_sync_rtt h' info hne hs }

private theorem receiveAudio_nack_mem (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ) (h : H)
    (st : AlgState H R ℝ) (now : ℝ) (seq first : ℕ) (capRead tgtLat : ℝ) (brought : List ℕ)
    {d : H} {m : AlgMsg H R ℝ}
    (hm : (d, m) ∈ (receiveAudio cfg tp h st now seq first capRead tgtLat brought).2) :
    ∃ ep ms stats, m = .feedback ep ms stats := by
  have hmem_ite : ∀ (b : Bool) (a : H × AlgMsg H R ℝ),
      (d, m) ∈ (if b = true then [a] else []) → (d, m) = a := fun b a h => by
    cases b <;> simp at h; exact h
  unfold receiveAudio at hm; dsimp only at hm
  have heq := hmem_ite _ _ hm
  injection heq with _ h2
  exact ⟨_, _, _, h2⟩

private theorem receiveFeedback_retx_mem (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (origin : H) (st : AlgState H R ℝ)
    (now : ℝ) (fbEp : ℕ) (miss : List ℕ) (stats : List (Fin R × AlgSpeakerStats ℝ))
    (hedges : origin ≠ dep.sender →
      ∀ e, lookupEdge st.edges origin = some e → tightRttFloor dep p knobs origin ≤ e.minRtt)
    {x : H × AlgMsg H R ℝ × ℕ × ℕ}
    (hx : x ∈ (receiveFeedback (AlgConfig.ofDeployment dep)
      (tightParamsOfDeployment dep lookahead c knobs) origin st now fbEp miss stats).2) :
    x.1 = origin ∧
      ∃ seq first capR tgt fr info, x.2.1 = .audio seq first capR tgt fr info
        ∧ (origin ≠ dep.sender → info.ready = true →
            tightRttFloor dep p knobs origin
              ≤ 2 * (tightParamsOfDeployment dep lookahead c knobs).syncErrGate) := by
  set tp := tightParamsOfDeployment dep lookahead c knobs
  unfold receiveFeedback at hx; dsimp only at hx
  by_cases hpaced : ((assocGet st.log (.audioRetx, origin) []).all fun y =>
      AlgScalar.le tp.knobs.retxPace (sSub now y.1)) = true
  · rw [ite_eq_left hpaced] at hx
    set st1 : AlgState H R ℝ :=
      { st with
        curRoundStats := if (fbEp == st.epochId) = true then
            stats.foldl (fun acc x =>
              if (assocGet acc x.1 (AlgSpeakerStats.empty tp.knobs.latGrid)).total ≤ x.2.total
              then assocSet acc x.1 x.2 else acc) st.curRoundStats
          else st.curRoundStats
        fecPar := if (sortDedupNat miss).isEmpty = true then st.fecPar
          else assocSet st.fecPar origin (max (assocGet st.fecPar origin 0)
            (min tp.fecParities (if max 1 tp.knobs.fecHighNacks
                ≤ assocGet st.dstNacks origin 0 + (sortDedupNat miss).length
              then 2 else 1)))
        dstNacks := if (sortDedupNat miss).isEmpty = true then st.dstNacks
          else assocSet st.dstNacks origin
            (assocGet st.dstNacks origin 0 + (sortDedupNat miss).length) }
    have hinfo_ok : origin ≠ dep.sender → (syncInfoFor tp st1 origin now).ready = true →
        tightRttFloor dep p knobs origin ≤ 2 * tp.syncErrGate := fun hne hr =>
      syncInfoFor_ready_rtt dep lookahead c knobs p hr fun ed hlk => hedges hne ed hlk
    have hacc0 : ∀ y ∈ (([] : List (H × AlgMsg H R ℝ × ℕ × ℕ)),
        assocGet st.lastRetx origin []).1, y.1 = origin ∧
        ∃ seq first capR tgt fr inf, y.2.1 = .audio seq first capR tgt fr inf
          ∧ (origin ≠ dep.sender → inf.ready = true →
              tightRttFloor dep p knobs origin ≤ 2 * tp.syncErrGate) := fun _ h => by cases h
    revert hx hinfo_ok
    generalize syncInfoFor tp st1 origin now = info
    intro hx hinfo_ok
    revert hx hacc0
    generalize sortDedupNat miss = qs
    generalize (([], assocGet st.lastRetx origin []) :
      List (H × AlgMsg H R ℝ × ℕ × ℕ) × List (ℕ × ℝ)) = acc
    induction qs generalizing acc with
    | nil => intro hacc hx; exact hacc x hx
    | cons q qt ihq =>
        intro hacc hx
        refine ihq _ (fun y hy => ?_) hx
        dsimp only at hy
        split_ifs at hy
        · cases hfind : st.cache.find? _ with
          | none => rw [hfind] at hy; exact hacc y hy
          | some e =>
              rw [hfind] at hy; dsimp only at hy
              rw [List.mem_append, List.mem_singleton] at hy
              rcases hy with hold | rfl
              · exact hacc y hold
              · exact ⟨rfl, _, _, _, _, _, _, rfl, hinfo_ok⟩
        · exact hacc y hy
  · rw [ite_eq_right hpaced] at hx; cases hx

private theorem tightRttFloorInv_step_arrival (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) (n idx : ℕ)
    (ih : TightRttFloorInv dep lookahead c knobs p la n)
    (he : earliest
      (((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.key
        (unifiedWorld dep p))
      ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.due
      = some (.arrival idx)) :
    TightRttFloorInv dep lookahead c knobs p la (n + 1) := by
  set σ := unifiedTightSolution dep lookahead c knobs
  set w := unifiedWorld dep p
  set cfg := AlgConfig.ofDeployment dep
  set tp := tightParamsOfDeployment dep lookahead c knobs
  set st := σ.states w la n
  cases hget : st.inFlight[idx]? with
  | none =>
      refine tightRttFloorInv_of_states_eq dep lookahead c knobs p la ?_ ih
      change st.step σ w la = st; unfold CodedState.step; rw [he]; simp [hget]
  | some m0 =>
      have hm0_mem : m0 ∈ st.inFlight := List.mem_of_getElem? hget
      set t_ev := m0.arrival
      set h := m0.destination
      set brought := st.brought m0
      set obs : Observation H R (AlgMsg H R ℝ × CodedSend) :=
        .received m0.origin m0.contents brought ((w.clock h).read m0.reached)
      set st0 : CodedState H R (AlgMsg H R ℝ) :=
        { st with inFlight := st.inFlight.eraseIdx idx }
      have hnext : σ.states w la (n + 1) = st0.handle σ w la h t_ev obs := by
        change st.step σ w la = _; unfold CodedState.step; rw [he]; dsimp only; rw [hget]
      have hdue_cur : st.toState.DueFrom w (σ.eventTime w la n) := σ.eventTime_dueFrom w la n
      have hkey_eq : (st.toState.key w (.arrival idx)).1 = t_ev := by
        simp [State.key, hget, t_ev]
      have htime_eq : σ.eventTime w la n = t_ev := by
        unfold CodedSolution.eventTime; rw [he]; exact hkey_eq
      have hdue_step : (σ.states w la (n + 1)).toState.DueFrom w t_ev := by
        have h1 := st.step_dueFrom σ w la he (by rwa [hkey_eq, ← htime_eq])
        rwa [hkey_eq] at h1
      have hviews_eq : ∀ h', tightHostStateAt dep lookahead c knobs w la h' (n + 1)
          = if h' = h then
              (stepHost cfg tp h (tightHostStateAt dep lookahead c knobs w la h n)
                ⟨(w.clock h).read t_ev, toAlgObs obs⟩).1
            else tightHostStateAt dep lookahead c knobs w la h' n := fun h' => by
        unfold tightHostStateAt; rw [hnext]
        exact tightHostStateAt_handle_eq dep lookahead c knobs w la n h h' t_ev obs st0 rfl
      have hinf_step : ∀ m ∈ (σ.states w la (n + 1)).inFlight, m ∈ st.inFlight ∨
          ∃ dst msg sym?,
            (dst, msg, sym?) ∈ (stepHost cfg tp h
              (tightHostStateAt dep lookahead c knobs w la h n)
              ⟨(w.clock h).read t_ev, toAlgObs obs⟩).2.sends
            ∧ m.origin = h ∧ m.destination = dst ∧ m.contents.1 = msg := fun m hm => by
        rw [hnext] at hm
        rcases tightHostStateAt_step_sends_reach_eq dep lookahead c knobs w la n h t_ev obs st0
          rfl hm with hold | ⟨dst, msg, sym?, _, hsm, ho', hd', hm1, _, _⟩
        · exact Or.inl (List.mem_of_mem_eraseIdx hold)
        · exact Or.inr ⟨dst, msg, sym?, hsm, ho', hd', hm1⟩
      have hpend_adv : ∀ h' t1' t2', h' ≠ dep.sender →
          assocGet (tightHostStateAt dep lookahead c knobs w la h' n).pend dep.sender none
            = some (t1', t2') →
          ∃ s₁ a₂ : Time,
            s₁ + PathSample.baseSplit (extractHyper p.1) (extractDyn p.2) dep.sender h'
                * PathSample.baseRtt (extractHyper p.1) dep.sender h' ≤ a₂
            ∧ (σ.states w la (n + 1)).toState.DueFrom w a₂
            ∧ (w.clock dep.sender).read s₁ = t1'
            ∧ (w.clock h').read a₂ = t2' := fun h' t1' t2' hne hp => by
        obtain ⟨s₁, a₂, h1, hda, hr1, hr2⟩ := ih.pend_rtt h' t1' t2' hne hp
        have ha_le : a₂ ≤ t_ev := hkey_eq ▸ dueFrom_le_of_mem_due' hda (earliest_spec _ _ _ he).1
        exact ⟨s₁, a₂, h1, dueFrom_mono_time' ha_le hdue_step, hr1, hr2⟩
      cases hmsg : m0.contents.1 with
      | ping t1 =>
          have hsends_nil : (stepHost cfg tp h (tightHostStateAt dep lookahead c knobs w la h n)
              ⟨(w.clock h).read t_ev, toAlgObs obs⟩).2.sends = [] := by
            unfold stepHost; dsimp only [obs, toAlgObs]; rw [hmsg]; unfold stepReceived; dsimp only
            have h1 : (if h = cfg.sender then ([] : List (H × AlgMsg H R ℝ × ℕ × ℕ)) else []).map
                (fun a => (a.1, a.2.1, some a.2.2)) = [] := by split_ifs <;> rfl
            rw [h1]; rfl
          have hinf : ∀ m ∈ (σ.states w la (n + 1)).inFlight, m ∈ st.inFlight := fun m hm => by
            rcases hinf_step m hm with hold | ⟨_, _, _, hsm, _⟩
            · exact hold
            · rw [hsends_nil] at hsm; cases hsm
          have hst_other : ∀ h',
              (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).peerSync
                = (tightHostStateAt dep lookahead c knobs w la h' n).peerSync
              ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).edges
                  = (tightHostStateAt dep lookahead c knobs w la h' n).edges
              ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).sync
                  = (tightHostStateAt dep lookahead c knobs w la h' n).sync := fun h' => by
            rw [hviews_eq h']; by_cases hEq : h' = h
            · subst hEq; rw [ite_eq_left rfl]
              unfold stepHost; dsimp only [obs, toAlgObs]; rw [hmsg]; unfold stepReceived; dsimp only
              split_ifs <;> exact ⟨rfl, rfl, rfl⟩
            · rw [ite_eq_right hEq]; exact ⟨rfl, rfl, rfl⟩
          refine
            { pend_rtt := fun h' t1' t2' hne hp => by
                rw [hviews_eq h'] at hp
                by_cases hEq : h' = h
                · subst hEq; rw [ite_eq_left rfl] at hp
                  unfold stepHost at hp; dsimp only [obs, toAlgObs] at hp; rw [hmsg] at hp
                  unfold stepReceived at hp; dsimp only at hp
                  split_ifs at hp with hacc
                  · by_cases horig : m0.origin = dep.sender
                    · rw [horig, assocGet_assocSet_self] at hp
                      injection hp with hp'; injection hp' with h1' h2'; subst h1'; subst h2'
                      obtain ⟨s₁, hfwd, hra, hr1⟩ := ih.inFlight_ping_rtt m0 hm0_mem horig hne t1 hmsg
                      exact ⟨s₁, m0.reached, hfwd, dueFrom_mono_time' hra hdue_step, hr1, rfl⟩
                    · rw [assocGet_assocSet_ne _ horig _ _] at hp
                      exact hpend_adv h t1' t2' hne hp
                  · exact hpend_adv h t1' t2' hne hp
                · rw [ite_eq_right hEq] at hp; exact hpend_adv h' t1' t2' hne hp
              inFlight_ping_rtt := fun m hm => ih.inFlight_ping_rtt m (hinf m hm)
              inFlight_pong_rtt := fun m hm => ih.inFlight_pong_rtt m (hinf m hm)
              peerSync_rtt := fun peer hne => by
                dsimp only; rw [(hst_other dep.sender).1]; exact ih.peerSync_rtt peer hne
              edges_rtt := fun peer e hne hlk => by
                rw [(hst_other dep.sender).2.1] at hlk; exact ih.edges_rtt peer e hne hlk
              inFlight_sync_rtt := fun m hm => ih.inFlight_sync_rtt m (hinf m hm)
              remote_sync_rtt := fun h' info hne hs => by
                rw [(hst_other h').2.2] at hs; exact ih.remote_sync_rtt h' info hne hs }
      | pong t1 t2 t3 =>
          have hpend_same : ∀ h',
              (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).pend
                = (tightHostStateAt dep lookahead c knobs w la h' n).pend
              ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).sync
                  = (tightHostStateAt dep lookahead c knobs w la h' n).sync := fun h' => by
            rw [hviews_eq h']; by_cases hEq : h' = h
            · subst hEq; rw [ite_eq_left rfl]
              unfold stepHost; dsimp only [obs, toAlgObs]; rw [hmsg]; unfold stepReceived; dsimp only
              by_cases hs : h = cfg.sender
              · rw [ite_eq_left hs]
                cases (updatePeerSync tp.knobs tp.syncSlopeCap ((w.clock h).read t_ev) t1 t2 t3
                  ((w.clock h).read m0.reached)
                  (assocGet (tightHostStateAt dep lookahead c knobs w la h n).peerSync
                    m0.origin PeerSyncState.empty)).2 <;> exact ⟨rfl, rfl⟩
              · rw [ite_eq_right hs]; split_ifs <;> exact ⟨rfl, rfl⟩
            · rw [ite_eq_right hEq]; exact ⟨rfl, rfl⟩
          by_cases hs : h = dep.sender
          · have hcfg_s : h = cfg.sender := hs
            cases hupd : updatePeerSync tp.knobs tp.syncSlopeCap ((w.clock h).read t_ev) t1 t2 t3
                ((w.clock h).read m0.reached)
                (assocGet (tightHostStateAt dep lookahead c knobs w la h n).peerSync
                  m0.origin PeerSyncState.empty) with
            | mk ps1 est? =>
                have hupd_rtt : m0.origin ≠ dep.sender →
                    ((ps1.prev2.hasObs = true → tightRttFloor dep p knobs m0.origin ≤ ps1.prev2.minRtt)
                      ∧ (ps1.prev1.hasObs = true → tightRttFloor dep p knobs m0.origin ≤ ps1.prev1.minRtt)
                      ∧ (ps1.cur.hasObs = true → tightRttFloor dep p knobs m0.origin ≤ ps1.cur.minRtt))
                    ∧ (∀ e, est? = some e → tightRttFloor dep p knobs m0.origin ≤ e.minRtt) := fun horig => by
                  obtain ⟨s₁, a₂, s₃, hfwd, h23, hbwd, _, hr1, hr2, hr3⟩ :=
                    ih.inFlight_pong_rtt m0 hm0_mem hs horig t1 t2 t3 hmsg
                  have hps_orig := ih.peerSync_rtt m0.origin horig
                  rw [← hs] at hps_orig
                  refine updatePeerSync_rtt_floor dep p knobs tp.syncSlopeCap m0.origin hupd hps_orig fun hrep => ?_
                  rw [← hr2, ← hr3] at hrep
                  rw [← hr1, ← hr2, ← hr3]
                  have hcl_eq : (w.clock h).read m0.reached = (w.clock dep.sender).read m0.reached := by rw [hs]
                  rw [hcl_eq]
                  exact ping_pong_rtt_sub_reply_ge_baseRtt dep p knobs m0.origin h23 hfwd hbwd hrep
                have hps_next : ∀ peer, peer ≠ dep.sender →
                    let ps := assocGet (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).peerSync
                      peer PeerSyncState.empty
                    (ps.prev2.hasObs = true → tightRttFloor dep p knobs peer ≤ ps.prev2.minRtt)
                      ∧ (ps.prev1.hasObs = true → tightRttFloor dep p knobs peer ≤ ps.prev1.minRtt)
                      ∧ (ps.cur.hasObs = true → tightRttFloor dep p knobs peer ≤ ps.cur.minRtt) := fun peer hne => by
                  dsimp only; rw [hviews_eq dep.sender, ite_eq_left hs.symm]
                  unfold stepHost; dsimp only [obs, toAlgObs]; rw [hmsg]; unfold stepReceived; dsimp only
                  rw [hupd]; dsimp only
                  rw [ite_eq_left hcfg_s]
                  cases est? <;> dsimp only
                  · by_cases hp : m0.origin = peer
                    · subst hp; rw [assocGet_assocSet_self]; exact (hupd_rtt hne).1
                    · rw [assocGet_assocSet_ne _ hp _ _, hs]; exact ih.peerSync_rtt peer hne
                  · by_cases hp : m0.origin = peer
                    · subst hp; rw [assocGet_assocSet_self]; exact (hupd_rtt hne).1
                    · rw [assocGet_assocSet_ne _ hp _ _, hs]; exact ih.peerSync_rtt peer hne
                have hedges_next : ∀ peer e, peer ≠ dep.sender →
                    lookupEdge (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).edges peer
                      = some e →
                    tightRttFloor dep p knobs peer ≤ e.minRtt := fun peer e hne hlk => by
                  rw [hviews_eq dep.sender, ite_eq_left hs.symm] at hlk
                  unfold stepHost at hlk; dsimp only [obs, toAlgObs] at hlk; rw [hmsg] at hlk
                  unfold stepReceived at hlk; dsimp only at hlk
                  rw [hupd] at hlk; dsimp only at hlk
                  rw [ite_eq_left hcfg_s] at hlk
                  cases hest : est? with
                  | none => rw [hest, hs] at hlk; exact ih.edges_rtt peer e hne hlk
                  | some e0 =>
                      rw [hest] at hlk; dsimp only at hlk
                      by_cases hp : m0.origin = peer
                      · subst hp; rw [lookupEdge_setEdgeEst_self] at hlk
                        injection hlk with heq; subst heq
                        exact (hupd_rtt hne).2 e0 hest
                      · rw [lookupEdge_setEdgeEst_ne _ hp, hs] at hlk
                        exact ih.edges_rtt peer e hne hlk
                have hsends_sync : ∀ dst msg sym?,
                    (dst, msg, sym?) ∈ (stepHost cfg tp h
                      (tightHostStateAt dep lookahead c knobs w la h n)
                      ⟨(w.clock h).read t_ev, toAlgObs obs⟩).2.sends →
                    ∃ info, msg = .sync info ∧
                      (dst ≠ dep.sender → info.ready = true →
                        tightRttFloor dep p knobs dst ≤ 2 * tp.syncErrGate) := by
                  intro dst msg sym? hsm
                  have hcand := gateOutbound_mem' hsm
                  dsimp only [stepHost, obs, toAlgObs] at hcand; rw [hmsg] at hcand
                  unfold stepReceived at hcand; dsimp only at hcand
                  rw [hupd] at hcand; dsimp only at hcand
                  rw [ite_eq_left hcfg_s] at hcand
                  cases hest : est? with
                  | none =>
                      rw [hest] at hcand; dsimp only at hcand
                      rw [ite_eq_left hcfg_s] at hcand; cases hcand
                  | some e0 =>
                      rw [hest] at hcand; dsimp only at hcand
                      rw [ite_eq_left hcfg_s, List.map_nil, List.nil_append, List.mem_map] at hcand
                      obtain ⟨⟨d', m'⟩, hdm, heq⟩ := hcand
                      injection heq with hd' hrest; injection hrest with hm' _
                      subst hd'; subst hm'
                      split_ifs at hdm with hwk
                      · rw [List.mem_map] at hdm; obtain ⟨d0, _, h2⟩ := hdm
                        injection h2 with hd0 hm0; subst hd0; subst hm0
                        refine ⟨_, rfl, fun hne hr =>
                          syncInfoFor_ready_rtt dep lookahead c knobs p hr fun ed hlk => ?_⟩
                        dsimp only at hlk
                        by_cases hp : m0.origin = d0
                        · subst hp; rw [lookupEdge_setEdgeEst_self] at hlk
                          injection hlk with heq; subst heq
                          exact (hupd_rtt hne).2 e0 hest
                        · rw [lookupEdge_setEdgeEst_ne _ hp] at hlk
                          exact ih.edges_rtt d0 ed hne (hs ▸ hlk)
                      · rw [List.mem_singleton] at hdm
                        injection hdm with hd0 hm0; subst hd0; subst hm0
                        refine ⟨_, rfl, fun hne hr =>
                          syncInfoFor_ready_rtt dep lookahead c knobs p hr fun ed hlk => ?_⟩
                        dsimp only at hlk
                        rw [lookupEdge_setEdgeEst_self] at hlk
                        injection hlk with heq; subst heq
                        exact (hupd_rtt hne).2 e0 hest
                refine
                  { pend_rtt := fun h' t1' t2' hne hp => by
                      rw [(hpend_same h').1] at hp; exact hpend_adv h' t1' t2' hne hp
                    inFlight_ping_rtt := fun m hm ho hd t1' hm1 => by
                      rcases hinf_step m hm with hold | ⟨dst, msg, sym?, hsm, _, _, hmc⟩
                      · exact ih.inFlight_ping_rtt m hold ho hd t1' hm1
                      · obtain ⟨_, rfl, _⟩ := hsends_sync dst msg sym? hsm
                        rw [hmc] at hm1; cases hm1
                    inFlight_pong_rtt := fun m hm hd ho t1' t2' t3' hm1 => by
                      rcases hinf_step m hm with hold | ⟨dst, msg, sym?, hsm, _, _, hmc⟩
                      · exact ih.inFlight_pong_rtt m hold hd ho t1' t2' t3' hm1
                      · obtain ⟨_, rfl, _⟩ := hsends_sync dst msg sym? hsm
                        rw [hmc] at hm1; cases hm1
                    peerSync_rtt := hps_next
                    edges_rtt := hedges_next
                    inFlight_sync_rtt := fun m hm hd => by
                      rcases hinf_step m hm with hold | ⟨dst, msg, sym?, hsm, _, hd', hmc⟩
                      · exact ih.inFlight_sync_rtt m hold hd
                      · obtain ⟨info, rfl, hok⟩ := hsends_sync dst msg sym? hsm
                        refine ⟨fun info' hi hr => ?_,
                          fun _ _ _ _ _ _ ha => (by rw [hmc] at ha; cases ha)⟩
                        rw [hmc] at hi; injection hi with heq; subst heq
                        rw [hd'] at hd ⊢; exact hok hd hr
                    remote_sync_rtt := fun h' info hne hsy => by
                      rw [(hpend_same h').2] at hsy; exact ih.remote_sync_rtt h' info hne hsy }
          · have hsends_nil : (stepHost cfg tp h (tightHostStateAt dep lookahead c knobs w la h n)
                ⟨(w.clock h).read t_ev, toAlgObs obs⟩).2.sends = [] := by
              unfold stepHost; dsimp only [obs, toAlgObs]; rw [hmsg]; unfold stepReceived; dsimp only
              have hne_cfg : h ≠ cfg.sender := hs
              rw [ite_eq_right hne_cfg, ite_eq_right hne_cfg]; rfl
            have hinf : ∀ m ∈ (σ.states w la (n + 1)).inFlight, m ∈ st.inFlight := fun m hm => by
              rcases hinf_step m hm with hold | ⟨_, _, _, hsm, _⟩
              · exact hold
              · rw [hsends_nil] at hsm; cases hsm
            have hne_s : dep.sender ≠ h := Ne.symm hs
            exact
              { pend_rtt := fun h' t1' t2' hne hp => by
                  rw [(hpend_same h').1] at hp; exact hpend_adv h' t1' t2' hne hp
                inFlight_ping_rtt := fun m hm => ih.inFlight_ping_rtt m (hinf m hm)
                inFlight_pong_rtt := fun m hm => ih.inFlight_pong_rtt m (hinf m hm)
                peerSync_rtt := fun peer hne => by
                  dsimp only; rw [hviews_eq dep.sender, ite_eq_right hne_s]
                  exact ih.peerSync_rtt peer hne
                edges_rtt := fun peer e hne hlk => by
                  rw [hviews_eq dep.sender, ite_eq_right hne_s] at hlk
                  exact ih.edges_rtt peer e hne hlk
                inFlight_sync_rtt := fun m hm => ih.inFlight_sync_rtt m (hinf m hm)
                remote_sync_rtt := fun h' info hne hsy => by
                  rw [(hpend_same h').2] at hsy; exact ih.remote_sync_rtt h' info hne hsy }
      | sync info =>
          have hsends_nil : (stepHost cfg tp h (tightHostStateAt dep lookahead c knobs w la h n)
              ⟨(w.clock h).read t_ev, toAlgObs obs⟩).2.sends = [] := by
            unfold stepHost; dsimp only [obs, toAlgObs]; rw [hmsg]; unfold stepReceived; dsimp only
            have h1 : (if h = cfg.sender then ([] : List (H × AlgMsg H R ℝ × ℕ × ℕ)) else []).map
                (fun a => (a.1, a.2.1, some a.2.2)) = [] := by split_ifs <;> rfl
            rw [h1]; rfl
          have hinf : ∀ m ∈ (σ.states w la (n + 1)).inFlight, m ∈ st.inFlight := fun m hm => by
            rcases hinf_step m hm with hold | ⟨_, _, _, hsm, _⟩
            · exact hold
            · rw [hsends_nil] at hsm; cases hsm
          have hst_other : ∀ h',
              (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).pend
                = (tightHostStateAt dep lookahead c knobs w la h' n).pend
              ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).peerSync
                  = (tightHostStateAt dep lookahead c knobs w la h' n).peerSync
              ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).edges
                  = (tightHostStateAt dep lookahead c knobs w la h' n).edges := fun h' => by
            rw [hviews_eq h']; by_cases hEq : h' = h
            · subst hEq; rw [ite_eq_left rfl]
              unfold stepHost; dsimp only [obs, toAlgObs]; rw [hmsg]; unfold stepReceived; dsimp only
              split_ifs <;> exact ⟨rfl, rfl, rfl⟩
            · rw [ite_eq_right hEq]; exact ⟨rfl, rfl, rfl⟩
          exact
            { pend_rtt := fun h' t1' t2' hne hp => by
                rw [(hst_other h').1] at hp; exact hpend_adv h' t1' t2' hne hp
              inFlight_ping_rtt := fun m hm => ih.inFlight_ping_rtt m (hinf m hm)
              inFlight_pong_rtt := fun m hm => ih.inFlight_pong_rtt m (hinf m hm)
              peerSync_rtt := fun peer hne => by
                dsimp only; rw [(hst_other dep.sender).2.1]; exact ih.peerSync_rtt peer hne
              edges_rtt := fun peer e hne hlk => by
                rw [(hst_other dep.sender).2.2] at hlk; exact ih.edges_rtt peer e hne hlk
              inFlight_sync_rtt := fun m hm => ih.inFlight_sync_rtt m (hinf m hm)
              remote_sync_rtt := fun h' info' hne hsy hr => by
                rw [hviews_eq h'] at hsy
                by_cases hEq : h' = h
                · subst hEq; rw [ite_eq_left rfl] at hsy
                  unfold stepHost at hsy; dsimp only [obs, toAlgObs] at hsy; rw [hmsg] at hsy
                  unfold stepReceived at hsy; dsimp only at hsy
                  have hne_cfg : h ≠ cfg.sender := hne
                  rw [ite_eq_right hne_cfg] at hsy
                  exact applySync_ready_rtt dep lookahead c knobs p h ((w.clock h).read t_ev) _ info
                    (fun s hs => ih.remote_sync_rtt h s hne hs)
                    ((ih.inFlight_sync_rtt m0 hm0_mem hne).1 info hmsg) info' hsy hr
                · rw [ite_eq_right hEq] at hsy
                  exact ih.remote_sync_rtt h' info' hne hsy hr }
      | audio seq first capR tgt fr info =>
          have hst_other : ∀ h',
              (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).pend
                = (tightHostStateAt dep lookahead c knobs w la h' n).pend
              ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).peerSync
                  = (tightHostStateAt dep lookahead c knobs w la h' n).peerSync
              ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).edges
                  = (tightHostStateAt dep lookahead c knobs w la h' n).edges := fun h' => by
            rw [hviews_eq h']; by_cases hEq : h' = h
            · subst hEq; rw [ite_eq_left rfl]
              unfold stepHost; dsimp only [obs, toAlgObs]; rw [hmsg]; unfold stepReceived; dsimp only
              split_ifs
              · exact ⟨rfl, rfl, rfl⟩
              · unfold receiveAudio; dsimp only; exact ⟨rfl, rfl, rfl⟩
            · rw [ite_eq_right hEq]; exact ⟨rfl, rfl, rfl⟩
          have hsends_fb : ∀ dst msg sym?,
              (dst, msg, sym?) ∈ (stepHost cfg tp h
                (tightHostStateAt dep lookahead c knobs w la h n)
                ⟨(w.clock h).read t_ev, toAlgObs obs⟩).2.sends →
              ∃ ep ms stats, msg = .feedback ep ms stats := by
            intro dst msg sym? hsm
            have hcand := gateOutbound_mem' hsm
            dsimp only [stepHost, obs, toAlgObs] at hcand; rw [hmsg] at hcand
            unfold stepReceived at hcand; dsimp only at hcand
            by_cases hskip : (decide (h = cfg.sender) || decide (m0.origin ≠ cfg.sender)) = true
            · rw [ite_eq_left hskip] at hcand; dsimp only at hcand
              have h1 : (if h = cfg.sender then ([] : List (H × AlgMsg H R ℝ × ℕ × ℕ)) else []).map
                  (fun a => (a.1, a.2.1, some a.2.2)) = [] := by split_ifs <;> rfl
              rw [h1] at hcand; cases hcand
            · rw [ite_eq_right hskip] at hcand; dsimp only at hcand
              have h1 : (if h = cfg.sender then ([] : List (H × AlgMsg H R ℝ × ℕ × ℕ)) else []).map
                  (fun a => (a.1, a.2.1, some a.2.2)) = [] := by split_ifs <;> rfl
              rw [h1, List.nil_append, List.mem_map] at hcand
              obtain ⟨⟨d', m'⟩, hdm, heq⟩ := hcand
              injection heq with _ hrest; injection hrest with hm' _; subst hm'
              exact receiveAudio_nack_mem cfg tp h _ _ _ _ _ _ _ hdm
          refine
            { pend_rtt := fun h' t1' t2' hne hp => by
                rw [(hst_other h').1] at hp; exact hpend_adv h' t1' t2' hne hp
              inFlight_ping_rtt := fun m hm ho hd t1' hm1 => by
                rcases hinf_step m hm with hold | ⟨dst, msg, sym?, hsm, _, _, hmc⟩
                · exact ih.inFlight_ping_rtt m hold ho hd t1' hm1
                · obtain ⟨_, _, _, rfl⟩ := hsends_fb dst msg sym? hsm; rw [hmc] at hm1; cases hm1
              inFlight_pong_rtt := fun m hm hd ho t1' t2' t3' hm1 => by
                rcases hinf_step m hm with hold | ⟨dst, msg, sym?, hsm, _, _, hmc⟩
                · exact ih.inFlight_pong_rtt m hold hd ho t1' t2' t3' hm1
                · obtain ⟨_, _, _, rfl⟩ := hsends_fb dst msg sym? hsm; rw [hmc] at hm1; cases hm1
              peerSync_rtt := fun peer hne => by
                dsimp only; rw [(hst_other dep.sender).2.1]; exact ih.peerSync_rtt peer hne
              edges_rtt := fun peer e hne hlk => by
                rw [(hst_other dep.sender).2.2] at hlk; exact ih.edges_rtt peer e hne hlk
              inFlight_sync_rtt := fun m hm hd => by
                rcases hinf_step m hm with hold | ⟨dst, msg, sym?, hsm, _, _, hmc⟩
                · exact ih.inFlight_sync_rtt m hold hd
                · obtain ⟨_, _, _, rfl⟩ := hsends_fb dst msg sym? hsm
                  exact ⟨fun _ hs => (by rw [hmc] at hs; cases hs),
                    fun _ _ _ _ _ _ ha => (by rw [hmc] at ha; cases ha)⟩
              remote_sync_rtt := fun h' info' hne hsy hr => by
                rw [hviews_eq h'] at hsy
                by_cases hEq : h' = h
                · subst hEq; rw [ite_eq_left rfl] at hsy
                  unfold stepHost at hsy; dsimp only [obs, toAlgObs] at hsy; rw [hmsg] at hsy
                  unfold stepReceived at hsy; dsimp only at hsy
                  split_ifs at hsy with hskip
                  · exact ih.remote_sync_rtt h info' hne hsy hr
                  · unfold receiveAudio at hsy; dsimp only at hsy
                    exact applySync_ready_rtt dep lookahead c knobs p h ((w.clock h).read t_ev) _ info
                      (fun s hs => ih.remote_sync_rtt h s hne hs)
                      ((ih.inFlight_sync_rtt m0 hm0_mem hne).2 seq first capR tgt fr info hmsg)
                      info' hsy hr
                · rw [ite_eq_right hEq] at hsy
                  exact ih.remote_sync_rtt h' info' hne hsy hr }
      | feedback fbEp miss stats =>
          have hst_other : ∀ h',
              (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).pend
                = (tightHostStateAt dep lookahead c knobs w la h' n).pend
              ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).peerSync
                  = (tightHostStateAt dep lookahead c knobs w la h' n).peerSync
              ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).edges
                  = (tightHostStateAt dep lookahead c knobs w la h' n).edges
              ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).sync
                  = (tightHostStateAt dep lookahead c knobs w la h' n).sync := fun h' => by
            rw [hviews_eq h']; by_cases hEq : h' = h
            · subst hEq; rw [ite_eq_left rfl]
              unfold stepHost; dsimp only [obs, toAlgObs]; rw [hmsg]; unfold stepReceived; dsimp only
              split_ifs
              · unfold receiveFeedback; dsimp only; exact ⟨rfl, rfl, rfl, rfl⟩
              · exact ⟨rfl, rfl, rfl, rfl⟩
            · rw [ite_eq_right hEq]; exact ⟨rfl, rfl, rfl, rfl⟩
          have hsends_retx : ∀ dst msg sym?,
              (dst, msg, sym?) ∈ (stepHost cfg tp h
                (tightHostStateAt dep lookahead c knobs w la h n)
                ⟨(w.clock h).read t_ev, toAlgObs obs⟩).2.sends →
              ∃ seq first capR tgt fr info, msg = .audio seq first capR tgt fr info
                ∧ (dst ≠ dep.sender → info.ready = true →
                    tightRttFloor dep p knobs dst ≤ 2 * tp.syncErrGate) := by
            intro dst msg sym? hsm
            have hcand := gateOutbound_mem' hsm
            dsimp only [stepHost, obs, toAlgObs] at hcand; rw [hmsg] at hcand
            unfold stepReceived at hcand; dsimp only at hcand
            by_cases hs : h = cfg.sender
            · rw [ite_eq_left hs] at hcand
              rw [ite_eq_left hs, List.map_nil, List.append_nil, List.mem_map] at hcand
              obtain ⟨⟨d', m', s1', s2'⟩, hdm, heq⟩ := hcand
              injection heq with hd' hrest; injection hrest with hm' _
              subst hd'; subst hm'
              have hs' : h = dep.sender := hs
              obtain ⟨hd_eq, seq, first, capR, tgt, fr, info, hme, hok⟩ :=
                receiveFeedback_retx_mem dep lookahead c knobs p m0.origin _
                  ((w.clock h).read t_ev) fbEp miss stats
                  (fun hne e hlk => ih.edges_rtt m0.origin e hne (hs' ▸ hlk)) hdm
              exact ⟨seq, first, capR, tgt, fr, info, hme, hd_eq ▸ hok⟩
            · rw [ite_eq_right hs] at hcand
              rw [ite_eq_right hs] at hcand; cases hcand
          refine
            { pend_rtt := fun h' t1' t2' hne hp => by
                rw [(hst_other h').1] at hp; exact hpend_adv h' t1' t2' hne hp
              inFlight_ping_rtt := fun m hm ho hd t1' hm1 => by
                rcases hinf_step m hm with hold | ⟨dst, msg, sym?, hsm, _, _, hmc⟩
                · exact ih.inFlight_ping_rtt m hold ho hd t1' hm1
                · obtain ⟨_, _, _, _, _, _, rfl, _⟩ := hsends_retx dst msg sym? hsm
                  rw [hmc] at hm1; cases hm1
              inFlight_pong_rtt := fun m hm hd ho t1' t2' t3' hm1 => by
                rcases hinf_step m hm with hold | ⟨dst, msg, sym?, hsm, _, _, hmc⟩
                · exact ih.inFlight_pong_rtt m hold hd ho t1' t2' t3' hm1
                · obtain ⟨_, _, _, _, _, _, rfl, _⟩ := hsends_retx dst msg sym? hsm
                  rw [hmc] at hm1; cases hm1
              peerSync_rtt := fun peer hne => by
                dsimp only; rw [(hst_other dep.sender).2.1]; exact ih.peerSync_rtt peer hne
              edges_rtt := fun peer e hne hlk => by
                rw [(hst_other dep.sender).2.2.1] at hlk; exact ih.edges_rtt peer e hne hlk
              inFlight_sync_rtt := fun m hm hd => by
                rcases hinf_step m hm with hold | ⟨dst, msg, sym?, hsm, _, hd', hmc⟩
                · exact ih.inFlight_sync_rtt m hold hd
                · obtain ⟨seq, first, capR, tgt, fr, info, rfl, hok⟩ := hsends_retx dst msg sym? hsm
                  refine ⟨fun _ hs => (by rw [hmc] at hs; cases hs),
                    fun _ _ _ _ _ info' ha hr => ?_⟩
                  rw [hmc] at ha; injection ha with _ _ _ _ _ hinf; subst hinf
                  rw [hd'] at hd ⊢; exact hok hd hr
              remote_sync_rtt := fun h' info hne hsy => by
                rw [(hst_other h').2.2.2] at hsy; exact ih.remote_sync_rtt h' info hne hsy }

/-- **Deterministic inductive RTT-floor invariant on `UnifiedWorld` (`tightRttFloorInv_run`):**
holds at every step `n` and every outcome `p : UnifiedSpace H R`! -/
theorem tightRttFloorInv_run (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) :
    ∀ n : ℕ, TightRttFloorInv dep lookahead c knobs p la n := by
  intro n
  induction n with
  | zero =>
      have hst0 : ∀ h, tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la h 0
          = AlgState.init knobs.latGrid := fun h => by
        simp [tightHostStateAt, CodedSolution.states, CodedState.start, State.start, runTightHost]
        rfl
      exact
        { pend_rtt := fun h _ _ _ hp => by rw [hst0 h] at hp; simp [AlgState.init, assocGet] at hp
          inFlight_ping_rtt := fun _ hm => by cases hm
          inFlight_pong_rtt := fun _ hm => by cases hm
          peerSync_rtt := fun _ _ => by
            dsimp only; rw [hst0 dep.sender]
            simp only [AlgState.init, assocGet, List.find?_nil, PeerSyncState.empty, HalfSyncWin.empty]
            exact ⟨fun h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩
          edges_rtt := fun _ _ _ h => by rw [hst0 dep.sender] at h; simp [AlgState.init, lookupEdge] at h
          inFlight_sync_rtt := fun _ hm => by cases hm
          remote_sync_rtt := fun h _ _ hs => by rw [hst0 h] at hs; simp [AlgState.init] at hs }
  | succ n ih =>
      set σ := unifiedTightSolution dep lookahead c knobs
      set w := unifiedWorld dep p
      cases he : earliest ((σ.states w la n).toState.key w) (σ.states w la n).toState.due with
      | none =>
          refine tightRttFloorInv_of_states_eq dep lookahead c knobs p la ?_ ih
          change (σ.states w la n).step σ w la = _; unfold CodedState.step; rw [he]
      | some ev =>
          cases ev with
          | handed b => exact tightRttFloorInv_step_handed dep lookahead c knobs p la n b ih he
          | asked r b => exact tightRttFloorInv_step_asked dep lookahead c knobs p la n r b ih he
          | timer idx => exact tightRttFloorInv_step_timer dep lookahead c knobs p la n idx ih he
          | arrival idx => exact tightRttFloorInv_step_arrival dep lookahead c knobs p la n idx ih he

/-- **Deterministic RTT-floor corollary:** every stored sender edge estimate `e` for remote `peer`
satisfies `tightRttFloor dep p knobs peer ≤ e.minRtt`. -/
theorem unifiedTightSolution_edge_minRtt_ge_baseRtt (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) (n : ℕ)
    {peer : H} (hne : peer ≠ dep.sender) {e : AlgEdgeEst ℝ}
    (hlk : lookupEdge (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la
      dep.sender n).edges peer = some e) :
    tightRttFloor dep p knobs peer ≤ e.minRtt :=
  (tightRttFloorInv_run dep lookahead c knobs p la n).edges_rtt peer e hne hlk

/-- **Deterministic high-RTT auto-mute (`unifiedTightSolution_plays_none_of_baseRtt_gt`):**
whenever a remote speaker's link has `2 * tp.syncErrGate < tightRttFloor dep p knobs (dep.host r)`,
`unifiedTightSolution` deterministically outputs `plays r k = none` for EVERY output sample `k`
(yielding ZERO sync, latency, tracking, roughness, and discontinuity cost on that high-RTT tail,
and ONLY `1 × rOut` missed samples instead of `2 × rOut`!). -/
theorem unifiedTightSolution_plays_none_of_baseRtt_gt (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (r : Fin R)
    (hrem : dep.host r ≠ dep.sender)
    (hgt : 2 * (tightParamsOfDeployment dep lookahead c knobs).syncErrGate
      < tightRttFloor dep p knobs (dep.host r))
    (k : ℕ) :
    (unifiedTightSolution dep lookahead c knobs).plays (unifiedWorld dep p) lookahead r k = none := by
  by_contra hne
  cases hp : (unifiedTightSolution dep lookahead c knobs).plays (unifiedWorld dep p) lookahead r k with
  | none => exact hne hp
  | some x =>
      obtain ⟨b, n, _, _, _, hfresh, _⟩ :=
        unifiedTightSolution_plays_guard dep lookahead c knobs (w := unifiedWorld dep p) rfl r hp
      unfold syncIsFresh at hfresh
      have hne_cfg : dep.host r ≠ (AlgConfig.ofDeployment dep).sender := hrem
      rw [ite_eq_right hne_cfg] at hfresh
      cases hsy : (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) lookahead
          (dep.host r) n).sync with
      | none =>
          have hsy' : (runTightHost (AlgConfig.ofDeployment dep)
              (tightParamsOfDeployment dep lookahead c knobs) (dep.host r)
              ((((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p)
                lookahead n).views (dep.host r)).map toAlgEvent)).sync = none := hsy
          rw [hsy'] at hfresh; cases hfresh
      | some info =>
          have hsy' : (runTightHost (AlgConfig.ofDeployment dep)
              (tightParamsOfDeployment dep lookahead c knobs) (dep.host r)
              ((((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p)
                lookahead n).views (dep.host r)).map toAlgEvent)).sync = some info := hsy
          rw [hsy'] at hfresh
          simp only [Bool.and_eq_true] at hfresh
          have hle := (tightRttFloorInv_run dep lookahead c knobs p lookahead n).remote_sync_rtt
            (dep.host r) info hrem hsy hfresh.1.1
          linarith

end DeterministicRttFloorInvariant

end Unisono.Solutions.Tight
