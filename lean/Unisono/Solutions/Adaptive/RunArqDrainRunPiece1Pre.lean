/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.RunArqDrainRunPiece0Prob

/-!
# Piece-1 Pre-`0` `QAlive` Decoupling & `QLoss`/`QDelay` Split

Provides the pre-`0` queue analysis for Piece 1 of the unconditional Wi-Fi / hybrid /
clustered-Wi-Fi block-delivery theorem:

* **Section 1 — Real Lindley Queue, Multi-Way `∑ c_r ≤ B` Decoupling & `QAlive` Hard Cap:**
  - `realLindley`, `realLindley_nonneg`, `realLindley_step_le_add`, `realLindley_multi_split`,
    and `realLindley_unroll`: decouples a multi-channel Lindley recursion with total service `B`
    into `m` independent 1D queues with service shares `c r ≥ 0`, `∑ r, c r ≤ B`.
  - `hostAt_cache_length_le`, `QAlive_card_le_hardCap`: proves the deterministic, `b`-independent
    cap `(QAlive pl w la b d z).card ≤ p.cacheCap + m.captureBuffer` for every `z : ℤ`.
  - `QAlive_sdiff_subset_sTrig`, `sTrig_step_card_le_five`: bounds single-tick entry counts.
* **Section 2 — Pre-`0` `QLoss`/`QDelay` Split & Exact Zero-Remainder `qLoss_lindley_step`:**
  - `IsPreLossBlock`, `QLoss`, `QDelay`: shows `QDelay(k) = ∅` at every clean pre-`0` tick `k`,
    derives the exact zero-remainder step recursion `qLoss_lindley_step` via
    `retx_batch_ge_min_offCooldown (b := min b (pl.sTrig b k d))`, and classifies `QDelay(0)`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology Unisono.Spec.StreamingWorld.RunMeasurable
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Spec.GenerativeWorld (sumLaw pauseLaw)
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost

/-! ## Section 1 — Real Lindley Queue, Multi-Way Decoupling & `QAlive` Hard Cap -/

section RealLindleyAndHardCap

open Classical in
/-- Real-valued 1D Lindley queue with initial load `A₀`, service share `c`, dirty penalty `B - c`,
clean-tick predicate `clean : ℕ → Prop`, and arrival stream `X : ℕ → ℝ`. -/
def realLindley (A₀ c B : ℝ) (clean : ℕ → Prop) (X : ℕ → ℝ) : ℕ → ℝ
  | 0 => max 0 A₀
  | n + 1 =>
    max 0 (realLindley A₀ c B clean X n - if clean n then c else 0)
      + (if clean n then 0 else B - c) + X n

open Classical in
theorem realLindley_nonneg (A₀ c B : ℝ) (hcB : c ≤ B) (clean : ℕ → Prop) {X : ℕ → ℝ}
    (hX : ∀ n, 0 ≤ X n) (n : ℕ) :
    0 ≤ realLindley A₀ c B clean X n := by
  induction n with
  | zero => exact le_max_left 0 A₀
  | succ k _ =>
    rw [realLindley]
    have h1 : 0 ≤ max 0 (realLindley A₀ c B clean X k - if clean k then c else 0) :=
      le_max_left _ _
    have h2 : 0 ≤ if clean k then (0 : ℝ) else B - c := by split_ifs <;> linarith
    linarith [hX k]

open Classical in
theorem realLindley_step_le_add {A₀ c B : ℝ} (hc0 : 0 ≤ c) (hcB : c ≤ B) (clean : ℕ → Prop)
    {X : ℕ → ℝ} (hX : ∀ n, 0 ≤ X n) (n : ℕ) :
    realLindley A₀ c B clean X (n + 1) ≤ realLindley A₀ c B clean X n + (B - c) + X n := by
  have hnn := realLindley_nonneg A₀ c B hcB clean hX n
  rw [realLindley]
  split_ifs
  · have hmax : max 0 (realLindley A₀ c B clean X n - c) ≤ realLindley A₀ c B clean X n :=
      max_le hnn (by linarith)
    linarith
  · rw [sub_zero, max_eq_right hnn]

theorem realLindley_add_le {A₀ c B xMax : ℝ} (hc0 : 0 ≤ c) (hcB : c ≤ B) (clean : ℕ → Prop)
    {X : ℕ → ℝ} (hX : ∀ n, 0 ≤ X n) (hXmax : ∀ n, X n ≤ xMax) (n k : ℕ) :
    realLindley A₀ c B clean X (n + k)
      ≤ realLindley A₀ c B clean X n + (k : ℝ) * (B - c + xMax) := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hstep := realLindley_step_le_add (A₀ := A₀) hc0 hcB clean hX (n + m)
    have hxm := hXmax (n + m)
    have hadd : n + (m + 1) = (n + m) + 1 := by omega
    rw [hadd]
    push_cast
    nlinarith

open Classical in
/-- **Multi-way `∑ c_r ≤ B` real-Lindley decoupling (`realLindley_multi_split`):**
any nonnegative sequence `A` obeying `A (n + 1) ≤ max 0 (A n - if ∀ r, clean r n then B else 0)
+ ∑ r, X r n` is bounded at every `N` by the sum of `m` completely decoupled 1D queues
`realLindley (A_init r) (c r) B (clean r) (X r) N`, for ANY `c : Fin m → ℝ` with `c r ≥ 0`
and `∑ r, c r ≤ B`. -/
theorem realLindley_multi_split {m : ℕ} {B : ℝ} {c A_init : Fin m → ℝ}
    (hc0 : ∀ r, 0 ≤ c r) (hc_sum : ∑ r : Fin m, c r ≤ B)
    {clean : Fin m → ℕ → Prop} {X : Fin m → ℕ → ℝ} (hX : ∀ r n, 0 ≤ X r n)
    {A : ℕ → ℝ} (hA0 : A 0 ≤ ∑ r : Fin m, max 0 (A_init r))
    {N : ℕ}
    (hstep : ∀ n < N, A (n + 1)
      ≤ max 0 (A n - if (∀ r : Fin m, clean r n) then B else 0) + ∑ r : Fin m, X r n) :
    A N ≤ ∑ r : Fin m, realLindley (A_init r) (c r) B (clean r) (X r) N := by
  have hcB : ∀ r : Fin m, c r ≤ B := fun r =>
    (Finset.single_le_sum (fun i _ => hc0 i) (Finset.mem_univ r)).trans hc_sum
  induction N with
  | zero => exact hA0
  | succ k ih =>
    have hIH := ih (fun n hn => hstep n (Nat.lt_succ_of_lt hn))
    have hk := hstep k (Nat.lt_succ_self k)
    let Q : Fin m → ℝ := fun r => realLindley (A_init r) (c r) B (clean r) (X r) k
    have hQnn : ∀ r, 0 ≤ Q r := fun r => realLindley_nonneg _ _ _ (hcB r) _ (hX r) k
    have hQnext : ∀ r, realLindley (A_init r) (c r) B (clean r) (X r) (k + 1)
        = max 0 (Q r - if clean r k then c r else 0)
          + (if clean r k then 0 else B - c r) + X r k := fun _ => rfl
    simp_rw [hQnext, Finset.sum_add_distrib]
    refine hk.trans (add_le_add ?_ le_rfl)
    by_cases hall : ∀ r : Fin m, clean r k
    · rw [ite_eq_left hall]
      have hterm : ∀ r : Fin m,
          max 0 (Q r - if clean r k then c r else 0) + (if clean r k then 0 else B - c r)
            = max 0 (Q r - c r) := fun r => by simp [hall r]
      rw [← Finset.sum_add_distrib]
      simp_rw [hterm]
      refine max_le (Finset.sum_nonneg fun r _ => le_max_left _ _) ?_
      have hsub : A k - B ≤ ∑ r : Fin m, (Q r - c r) := by
        rw [Finset.sum_sub_distrib]; linarith
      exact hsub.trans (Finset.sum_le_sum fun r _ => le_max_right _ _)
    · rw [ite_eq_right hall, sub_zero]
      push Not at hall
      obtain ⟨r₀, hr₀⟩ := hall
      have hge_r0 : Q r₀ + (B - c r₀)
          ≤ max 0 (Q r₀ - if clean r₀ k then c r₀ else 0)
            + (if clean r₀ k then 0 else B - c r₀) := by
        simp only [hr₀, ↓reduceIte, sub_zero, max_eq_right (hQnn r₀), le_rfl]
      have hge_other : ∀ r : Fin m,
          Q r - c r ≤ max 0 (Q r - if clean r k then c r else 0)
            + (if clean r k then 0 else B - c r) := fun r => by
        by_cases hcr : clean r k
        · simp only [hcr, ↓reduceIte, add_zero]; exact le_max_right _ _
        · simp only [hcr, ↓reduceIte, sub_zero, max_eq_right (hQnn r)]
          have : 0 ≤ B := (hc0 r).trans (hcB r); linarith
      have hsum_ge : ∑ r : Fin m, Q r
          ≤ ∑ r : Fin m, (max 0 (Q r - if clean r k then c r else 0)
              + (if clean r k then 0 else B - c r)) := by
        have h1 : (∑ r : Fin m, Q r) + (B - ∑ r : Fin m, c r)
            = (Q r₀ + (B - c r₀)) + ∑ r ∈ Finset.univ.erase r₀, (Q r - c r) := by
          have hsQ := Finset.add_sum_erase Finset.univ Q (Finset.mem_univ r₀)
          have hsc := Finset.add_sum_erase Finset.univ c (Finset.mem_univ r₀)
          rw [Finset.sum_sub_distrib, ← hsQ, ← hsc]; ring
        have h2 : (Q r₀ + (B - c r₀)) + ∑ r ∈ Finset.univ.erase r₀, (Q r - c r)
            ≤ ∑ r : Fin m, (max 0 (Q r - if clean r k then c r else 0)
                + (if clean r k then 0 else B - c r)) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)]
          exact add_le_add hge_r0 (Finset.sum_le_sum fun r _ => hge_other r)
        linarith
      rw [← Finset.sum_add_distrib]
      exact max_le (Finset.sum_nonneg fun r _ => add_nonneg (le_max_left _ _)
        (by split_ifs <;> linarith [hcB r])) (hIH.trans hsum_ge)

open Classical in
/-- **Exact finite-horizon unrolling of `realLindley` (`realLindley_unroll`):**
either `Q N = 0`, or the queue stayed positive from `0` (absorbing `A₀` and draining `N * c`),
or it hit `0` and grew over the last `k ∈ [1, N]` steps draining `(k - 1) * c`. -/
theorem realLindley_unroll {A₀ c B : ℝ} (hA0 : 0 ≤ A₀) (hc0 : 0 ≤ c) (hcB : c ≤ B)
    (clean : ℕ → Prop) {X : ℕ → ℝ} (hX : ∀ n, 0 ≤ X n) (N : ℕ) :
    let stepArr : ℕ → ℝ := fun i => (if clean i then 0 else B) + X i
    realLindley A₀ c B clean X N = 0
      ∨ realLindley A₀ c B clean X N + (N : ℝ) * c ≤ A₀ + ∑ i ∈ Finset.range N, stepArr i
      ∨ ∃ k, 1 ≤ k ∧ k ≤ N
          ∧ realLindley A₀ c B clean X N + ((k - 1 : ℕ) : ℝ) * c
              ≤ ∑ i ∈ Finset.Ico (N - k) N, stepArr i := by
  intro stepArr
  induction N with
  | zero =>
    right; left; rw [realLindley, max_eq_right hA0]; simp
  | succ m ih =>
    set Qm := realLindley A₀ c B clean X m
    set Qm1 := realLindley A₀ c B clean X (m + 1)
    have hQm_nn : 0 ≤ Qm := realLindley_nonneg A₀ c B hcB clean hX m
    have hstep_le : Qm1 ≤ max 0 (Qm - c) + stepArr m := by
      dsimp only [Qm1, stepArr]; rw [realLindley]
      change max 0 (Qm - if clean m then c else 0) + (if clean m then 0 else B - c) + X m ≤ _
      by_cases hcm : clean m
      · simp only [hcm, ↓reduceIte, add_zero, zero_add, le_rfl]
      · simp only [hcm, ↓reduceIte, sub_zero, max_eq_right hQm_nn]
        have : Qm - c ≤ max 0 (Qm - c) := le_max_right _ _
        linarith
    by_cases hzero : Qm ≤ c
    · have hmax0 : max 0 (Qm - c) = 0 := max_eq_left (by linarith)
      rw [hmax0, zero_add] at hstep_le
      right; right
      refine ⟨1, le_rfl, Nat.succ_pos m, ?_⟩
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_cancel,
        Nat.Ico_succ_singleton, Finset.sum_singleton]
      exact hstep_le
    · push Not at hzero
      have hmax_pos : max 0 (Qm - c) = Qm - c := max_eq_right (by linarith)
      rw [hmax_pos] at hstep_le
      rcases ih with hQm0 | hfull | ⟨k, hk1, hkm, hk_le⟩
      · linarith
      · right; left
        rw [Finset.sum_range_succ]; push_cast; linarith
      · right; right
        refine ⟨k + 1, by omega, by omega, ?_⟩
        have hsub_eq : m + 1 - (k + 1) = m - k := by omega
        rw [hsub_eq]
        have hI : ∑ i ∈ Finset.Ico (m - k) (m + 1), stepArr i
            = (∑ i ∈ Finset.Ico (m - k) m, stepArr i) + stepArr m := by
          have h1 := Finset.sum_Ico_consecutive stepArr (by omega : m - k ≤ m) (Nat.le_succ m)
          rw [Nat.Ico_succ_singleton, Finset.sum_singleton] at h1
          exact h1.symm
        rw [hI]
        have hcast : ((k + 1 - 1 : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
          have : k + 1 - 1 = (k - 1) + 1 := by omega
          rw [this]; push_cast; ring
        rw [hcast]; linarith

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- The sender's FIFO cache never exceeds `p.cacheCap` entries at any run step `n`. -/
theorem hostAt_cache_length_le (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (w : World H R) (la : ℕ+) (n : ℕ) :
    (hostAt cfg p w la n cfg.sender).cache.length ≤ p.cacheCap := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    obtain ⟨h, obs, st', hv, -, -, -, -, hv', -, -, -, -, hhand, hnext, -⟩ :=
      coded_step (adaptiveCodedSolution cfg p) w la m
    have hviews : ((adaptiveCodedSolution cfg p).states w la (m + 1)).views
        = Function.update ((adaptiveCodedSolution cfg p).states w la m).views h
          (((adaptiveCodedSolution cfg p).states w la m).views h
            ++ [⟨(w.clock h).read ((adaptiveCodedSolution cfg p).eventTime w la m), obs⟩]) := by
      rw [hv', handle_views_eq, hv]
    by_cases hh : h = cfg.sender
    · subst hh
      have hat : HandlesAt (adaptiveCodedSolution cfg p) w la m cfg.sender obs := by
        unfold HandlesAt; rw [hviews, Function.update_self]
      rw [hostAt_succ cfg p w la hat]
      rcases hnext with ⟨c, hc_eq, -, -⟩ | ⟨-, hno_hand⟩
      · obtain ⟨-, rfl, -⟩ := hhand c hc_eq
        set st := hostAt cfg p w la m cfg.sender
        set now := (w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la m)
        set fr := (w.source.brings c).map fun k => (k, w.target k)
        set rep := w.source.reported c
        set st0 := if st.ticking then st else { st with epochStart := now }
        have hst0_cache : st0.cache = st.cache := by dsimp only [st0]; split_ifs <;> rfl
        have hcache_eq : (stepHost Nat.floor Int.floor cfg p cfg.sender st
              ⟨now, toObs (Observation.handed fr rep)⟩).1.cache
            = if fr.isEmpty then st.cache
              else pushBounded p.cacheCap
                (st0.capCount, (fr.head?.map Prod.fst).getD (st0.capCount * cfg.capBlock),
                  ((deviceOrigin? p.devWin (gateTol cfg.rateBound p.devWin cfg.blockDur)
                    cfg.blockDur (pushBounded (2 * p.devWin)
                      (st0.capCount, now,
                        rep - (((fr.head?.map Prod.fst).getD (st0.capCount * cfg.capBlock) : ℝ)
                          - ((st0.capCount * cfg.capBlock : ℕ) : ℝ)) / cfg.rate)
                      st0.capRing)).or st0.lastCapOrigin).getD 0
                    + ((fr.head?.map Prod.fst).getD (st0.capCount * cfg.capBlock) : ℝ) / cfg.rate,
                  (fr.head?.map Prod.snd).getD cfg.targetLatency) st.cache := by
          change (stepHanded cfg p cfg.sender st0 now fr rep).state.cache = _
          unfold stepHanded; dsimp only; rw [hst0_cache]
        rw [hcache_eq]
        split_ifs
        · exact ih
        · unfold pushBounded
          rw [List.length_drop, List.length_append, List.length_singleton]
          omega
      · have hcache_eq : (stepHost Nat.floor Int.floor cfg p cfg.sender
              (hostAt cfg p w la m cfg.sender)
              ⟨(w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la m),
                toObs obs⟩).1.cache = (hostAt cfg p w la m cfg.sender).cache := by
          have hsf := stepHost_senderFields cfg p cfg.sender (hostAt cfg p w la m cfg.sender)
            ⟨(w.clock cfg.sender).read ((adaptiveCodedSolution cfg p).eventTime w la m), toObs obs⟩
            (fun fr rep hcon => by
              cases obs with
              | handed fr' rep' => exact hno_hand fr' rep' rfl
              | asked _ _ _ | received _ _ _ _ | timer => cases hcon)
          exact congrArg Prod.snd hsf
        rw [hcache_eq]; exact ih
    · have hnot : ¬ ∃ o, HandlesAt (adaptiveCodedSolution cfg p) w la m cfg.sender o := by
        rintro ⟨o, ho⟩
        have hlen := congrArg List.length ho
        rw [hviews, Function.update_of_ne (Ne.symm hh), List.length_append,
          List.length_singleton] at hlen
        omega
      rw [hostAt_succ_of_not cfg p w la m cfg.sender hnot]; exact ih

/-- **Deterministic, `b`-independent hard cap on `QAlive` (`QAlive_card_le_hardCap`):**
for EVERY `z : ℤ` and `b : ℕ`, `(QAlive pl w la b d z).card ≤ p.cacheCap + m.captureBuffer`.
Blocks handed over before the first step `n₀` with `u_z ≤ eventTime n₀` reside in `cache(n₀)`
(at most `p.cacheCap` blocks), while kept blocks handed over at or after `u_z` satisfy
`blockCountAtM u_z < s + m.captureBuffer` and `s < blockCountAtM u_z` (at most `m.captureBuffer`
blocks). -/
theorem QAlive_card_le_hardCap {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} (pl : WifiArqPlan m f p j L) {w : World H R} {la : ℕ+} {b : ℕ} {d : Draw H R}
    (hB : Builds m f d w) (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d) (z : ℤ) :
    (QAlive pl w la b d z).card ≤ p.cacheCap + m.captureBuffer := by
  classical
  let cfg := ToldConfig.ofTold m
  have hd := hR.regular
  set uz := d.timeOfM f j ((z : ℝ) * p.tick)
  have hex_n : ∃ n, uz ≤ (adaptiveCodedSolution cfg p).eventTime w la n :=
    let ⟨n, hn⟩ := hR.passes uz; ⟨n, hn.le⟩
  let n₀ : ℕ := Nat.find hex_n
  have hn0_ge : uz ≤ (adaptiveCodedSolution cfg p).eventTime w la n₀ := Nat.find_spec hex_n
  have hn0_le : ∀ n_f, uz ≤ (adaptiveCodedSolution cfg p).eventTime w la n_f → n₀ ≤ n_f :=
    fun n_f hnf => Nat.find_min' hex_n hnf
  let Q := QAlive pl w la b d z
  let S₁ := Q.filter fun s => w.source.handed s < (adaptiveCodedSolution cfg p).eventTime w la n₀
  let S₂ := Q.filter fun s => ¬ w.source.handed s < (adaptiveCodedSolution cfg p).eventTime w la n₀
  have hpart : Q.card = S₁.card + S₂.card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hS1_le : S₁.card ≤ p.cacheCap := by
    have hsub : S₁ ⊆ ((hostAt cfg p w la n₀ cfg.sender).cache.map Prod.fst).toFinset := by
      intro s hs
      obtain ⟨hsQ, hhand_lt⟩ := Finset.mem_filter.1 hs
      obtain ⟨n_f, hnf_ge, e, he_mem, he1, -⟩ := (Finset.mem_filter.1 hsQ).2.2.2.2
      have he0 : e ∈ (hostAt cfg p w la n₀ cfg.sender).cache :=
        mem_sender_cache_earlier_of_mem cfg p w la hR.sender (hn0_le n_f hnf_ge) hhand_lt
          he_mem he1
      exact List.mem_toFinset.2 (List.mem_map.2 ⟨e, he0, he1⟩)
    calc S₁.card
        ≤ ((hostAt cfg p w la n₀ cfg.sender).cache.map Prod.fst).toFinset.card :=
          Finset.card_le_card hsub
      _ ≤ ((hostAt cfg p w la n₀ cfg.sender).cache.map Prod.fst).length := List.toFinset_card_le _
      _ = (hostAt cfg p w la n₀ cfg.sender).cache.length := List.length_map _
      _ ≤ p.cacheCap := hostAt_cache_length_le cfg p w la n₀
  have hS2_le : S₂.card ≤ m.captureBuffer := by
    set Mz := blockCountAtM f d uz
    have hsub : S₂ ⊆ Finset.Ico (Mz - m.captureBuffer) Mz := by
      intro s hs
      obtain ⟨hsQ, hhand_ge⟩ := Finset.mem_filter.1 hs
      push Not at hhand_ge
      obtain ⟨-, hst, -, -, ⟨n_f, -, e, he_mem, he1, -⟩⟩ := Finset.mem_filter.1 hsQ
      have hkept : w.source.kept s = true :=
        he1 ▸ mem_sender_cache_imp_kept cfg p w la hR.sender n_f e he_mem
      have hhand_lt_cap : w.source.handed s
          < d.captureAt f ((s + m.captureBuffer) * m.devBlockSize none) := by
        rw [hB.toDevices.capture_kept s, hB.toDevices.capture_first,
          devices_capture_eq_captureAt hB.toDevices hd] at hkept
        exact hkept
      have huz_lt_cap : uz < d.captureAt f ((s + m.captureBuffer) * m.devBlockSize none) :=
        lt_of_le_of_lt (hn0_ge.trans hhand_ge) hhand_lt_cap
      have hMz_lt : Mz < s + m.captureBuffer := by
        have hsm_d : StrictMono (d.deviceReading f none) :=
          clockAdvance_strictMono (hd.device_continuous none)
        have hdr := hsm_d huz_lt_cap
        rw [deviceReading_captureAt hd] at hdr
        have hbs : (0 : ℝ) < (m.devBlockSize none : ℝ) := by
          exact_mod_cast m.devBlockSize_pos none
        have hratio : (d.deviceReading f none uz
              - d.deviceReading f none (d.timeOf f m.sender f.captureStart)) * m.rate
              / (m.devBlockSize none : ℝ) < ((s + m.captureBuffer : ℕ) : ℝ) := by
          rw [div_lt_iff₀ hbs]
          have hmul := (lt_div_iff₀ m.rate_pos).1 (show d.deviceReading f none uz
              - d.deviceReading f none (d.timeOf f m.sender f.captureStart)
              < (((s + m.captureBuffer) * m.devBlockSize none : ℕ) : ℝ) / m.rate by linarith)
          push_cast at hmul ⊢; linarith
        unfold Mz blockCountAtM
        rw [Draw.deviceReadingAtM_eq hd, Draw.timeOfM_eq hd, Draw.deviceReadingAtM_eq hd]
        exact (Nat.floor_lt' (by have := m.captureBuffer_pos; omega)).2 hratio
      have hs_lt_Mz : s < Mz := by
        have hguz : pl.gridTime b (z - pl.z0 b d) d = uz := by
          unfold WifiArqPlan.gridTime; congr 2; push_cast; ring
        have hbc_le : blockCountAtM f d (pl.gridTime b (z - pl.z0 b d) d - pl.D_trig) ≤ Mz := by
          rw [hguz]; unfold Mz blockCountAtM
          rw [Draw.deviceReadingAtM_eq hd, Draw.deviceReadingAtM_eq hd,
            Draw.timeOfM_eq hd, Draw.deviceReadingAtM_eq hd]
          refine Nat.floor_mono (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (sub_le_sub_right ?_ _) m.rate_pos.le)
            (Nat.cast_nonneg _))
          exact (clockAdvance_strictMono (hd.device_continuous none)).monotone
            (by linarith [pl.hD_trig])
        unfold WifiArqPlan.sTrig at hst; omega
      exact Finset.mem_Ico.2 ⟨by omega, hs_lt_Mz⟩
    exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
  dsimp only [Q] at hpart; omega

/-- Every block entering `QAlive` at tick `z + 1` lies in `[sTrig(z), sTrig(z + 1))`. -/
theorem QAlive_sdiff_subset_sTrig {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} (pl : WifiArqPlan m f p j L) (htick : 0 < p.tick) {w : World H R} {la : ℕ+}
    {b : ℕ} {d : Draw H R} (hd : d.Regular f) (z : ℤ) {s : ℕ}
    (hs : s ∈ QAlive pl w la b d (z + 1) \ QAlive pl w la b d z) :
    pl.sTrig b (z - pl.z0 b d) d ≤ s ∧ s < pl.sTrig b (z + 1 - pl.z0 b d) d := by
  classical
  obtain ⟨hs1, hns0⟩ := Finset.mem_sdiff.1 hs
  obtain ⟨hrng, hst1, hnh1, hrx1, ⟨n_f, hnf1, hcache⟩⟩ := Finset.mem_filter.1 hs1
  refine ⟨?_, hst1⟩
  by_contra hlt; push Not at hlt
  have huz_le : d.timeOfM f j ((z : ℝ) * p.tick) ≤ d.timeOfM f j (((z + 1 : ℤ) : ℝ) * p.tick) := by
    have hstep := (pl.gridTime_diff_bounds htick hd b
      (k₁ := z - pl.z0 b d) (k₂ := z + 1 - pl.z0 b d) (by omega)).1
    have hnn : 0 ≤ (((z + 1 - pl.z0 b d) - (z - pl.z0 b d) : ℤ) : ℝ) * pl.tickLo :=
      mul_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ (z + 1 - pl.z0 b d) - (z - pl.z0 b d)))
        (mul_pos (Real.exp_pos _) htick).le
    have h1 : pl.gridTime b (z - pl.z0 b d) d = d.timeOfM f j ((z : ℝ) * p.tick) := by
      unfold WifiArqPlan.gridTime; congr 2; push_cast; ring
    have h2 : pl.gridTime b (z + 1 - pl.z0 b d) d = d.timeOfM f j (((z + 1 : ℤ) : ℝ) * p.tick) := by
      unfold WifiArqPlan.gridTime; congr 2; push_cast; ring
    linarith
  refine hns0 (Finset.mem_filter.2 ⟨hrng, hlt, ?_, ?_, ⟨n_f, huz_le.trans hnf1, hcache⟩⟩)
  · intro hheld; refine hnh1 fun x hx => ?_
    obtain ⟨n', ht', hh'⟩ := hheld x hx
    exact ⟨n', lt_of_lt_of_le ht' huz_le, hh'⟩
  · exact fun n hn M hM => hrx1 n (lt_of_lt_of_le hn huz_le) M hM

omit [DecidableEq H] in
/-- At most 5 blocks satisfy `sTrig(k) ≤ s < sTrig(k + 1)` (by `pl.htick_lt_5blk`). -/
theorem sTrig_step_card_le_five {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H}
    {L : ℝ} (pl : WifiArqPlan m f p j L) (htick : 0 < p.tick) {b : ℕ} {d : Draw H R}
    (hd : d.Regular f) (k : ℤ) :
    pl.sTrig b (k + 1) d - pl.sTrig b k d ≤ 5 := by
  set t1 := pl.gridTime b k d - pl.D_trig
  set t2 := pl.gridTime b (k + 1) d - pl.D_trig
  have hdt := pl.gridTime_diff_bounds htick hd b (k₁ := k) (k₂ := k + 1) (by omega)
  have h1z : ((k + 1 - k : ℤ) : ℝ) = 1 := by push_cast; ring
  rw [h1z, one_mul] at hdt
  have hle_t : t1 ≤ t2 := by
    have : 0 ≤ pl.tickLo := mul_nonneg (Real.exp_pos _).le htick.le
    dsimp only [t1, t2]; linarith [hdt.1]
  have hdr := (deviceReading_diff_bounds hd none hle_t).2
  have hbs : (0 : ℝ) < (m.devBlockSize none : ℝ) := by exact_mod_cast m.devBlockSize_pos none
  have hr : 0 < m.rate := m.rate_pos
  have h5_lt : (d.deviceReading f none t2 - d.deviceReading f none t1) * m.rate
      / (m.devBlockSize none : ℝ) < 5 := by
    have hmul1 : Real.exp m.clockTolerance * (t2 - t1) ≤ Real.exp m.clockTolerance * pl.tickHi :=
      mul_le_mul_of_nonneg_left (by dsimp only [t1, t2]; linarith [hdt.2])
        (Real.exp_pos _).le
    have hmul2 : Real.exp m.clockTolerance * p.tick
        < 5 * (Real.exp (-m.clockTolerance) * ((m.devBlockSize none : ℝ) / m.rate)) :=
      pl.htick_lt_5blk
    have hexp : Real.exp m.clockTolerance * Real.exp (-m.clockTolerance) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hlt_dev : Real.exp m.clockTolerance * (Real.exp m.clockTolerance * p.tick)
        < 5 * ((m.devBlockSize none : ℝ) / m.rate) := by
      -- Wait: `dr ≤ exp(tol) * tickHi = exp(2*tol) * tick`, while `htick_lt_5blk` is
      -- `exp(tol) * tick < 5 * exp(-tol) * (bs / rate)`, so multiplying by `exp(tol)` gives
      -- `exp(2*tol) * tick < 5 * (bs / rate)`!
      have h := mul_lt_mul_of_pos_left hmul2 (Real.exp_pos m.clockTolerance)
      calc Real.exp m.clockTolerance * (Real.exp m.clockTolerance * p.tick)
          < Real.exp m.clockTolerance
              * (5 * (Real.exp (-m.clockTolerance) * ((m.devBlockSize none : ℝ) / m.rate))) := h
        _ = 5 * ((Real.exp m.clockTolerance * Real.exp (-m.clockTolerance))
              * ((m.devBlockSize none : ℝ) / m.rate)) := by ring
        _ = 5 * ((m.devBlockSize none : ℝ) / m.rate) := by rw [hexp, one_mul]
    have hdr_lt : d.deviceReading f none t2 - d.deviceReading f none t1
        < 5 * ((m.devBlockSize none : ℝ) / m.rate) :=
      lt_of_le_of_lt (hdr.trans hmul1) (by unfold WifiArqPlan.tickHi; exact hlt_dev)
    rw [div_lt_iff₀ hbs]
    have hmul3 := (lt_div_iff₀ hr).1 (show d.deviceReading f none t2 - d.deviceReading f none t1
      < 5 * (m.devBlockSize none : ℝ) / m.rate by rw [mul_div_assoc]; exact hdr_lt)
    linarith
  set t0 := d.timeOf f m.sender f.captureStart
  set φ1 := (d.deviceReading f none t1 - d.deviceReading f none t0) * m.rate
    / (m.devBlockSize none : ℝ)
  set φ2 := (d.deviceReading f none t2 - d.deviceReading f none t0) * m.rate
    / (m.devBlockSize none : ℝ)
  have hbc1 : blockCountAtM f d t1 = Nat.floor φ1 := by
    unfold blockCountAtM
    rw [Draw.deviceReadingAtM_eq hd, Draw.timeOfM_eq hd, Draw.deviceReadingAtM_eq hd]
  have hbc2 : blockCountAtM f d t2 = Nat.floor φ2 := by
    unfold blockCountAtM
    rw [Draw.deviceReadingAtM_eq hd, Draw.timeOfM_eq hd, Draw.deviceReadingAtM_eq hd]
  have hφ_diff : φ2 - φ1 < 5 := by
    have heq : φ2 - φ1 = (d.deviceReading f none t2 - d.deviceReading f none t1) * m.rate
        / (m.devBlockSize none : ℝ) := by dsimp only [φ1, φ2]; ring
    rw [heq]; exact h5_lt
  have hbc_diff : blockCountAtM f d t2 - blockCountAtM f d t1 ≤ 5 := by
    rw [hbc1, hbc2]
    by_cases hφ1_nn : 0 ≤ φ1
    · have hfl1 : φ1 < (Nat.floor φ1 : ℝ) + 1 := Nat.lt_floor_add_one φ1
      have hφ2_lt : φ2 < ((Nat.floor φ1 + 6 : ℕ) : ℝ) := by push_cast; linarith
      have hfl2_lt : Nat.floor φ2 < Nat.floor φ1 + 6 :=
        (Nat.floor_lt' (by omega)).2 hφ2_lt
      omega
    · have hfl1 : Nat.floor φ1 = 0 := Nat.floor_of_nonpos (not_le.1 hφ1_nn).le
      have hφ2_lt : φ2 < (5 : ℝ) := by linarith
      have hfl2_lt : Nat.floor φ2 < 5 := (Nat.floor_lt' (by omega)).2 hφ2_lt
      omega
  unfold WifiArqPlan.sTrig
  change (blockCountAtM f d t2 - 1) - (blockCountAtM f d t1 - 1) ≤ 5
  omega

end RealLindleyAndHardCap

/-! ## Section 2 — Pre-`0` `QLoss`/`QDelay` Split, `qLoss_lindley_step` & `GoodPiece1Calm` -/

section PreQLossAndCalm

variable {H : Type} {R : ℕ} [DecidableEq H]

/-- Pre-`0` non-pure-delay failure predicate for block `s < b` on horizon `K_start`:
excludes pure single-episode delay (`lpF`, `ms0`, `cs` alone with no loss/overlap). -/
def IsPreLossBlock {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (la : ℕ+) (W_cut W_rx W_own_lp : ℝ) (b K_start s : ℕ)
    (d : Draw H R) : Prop :=
  pl.nextGrid s d ≤ pl.z0 b d - (K_start : ℤ)
    ∨ let ks := pl.nextGrid s d - pl.z0 b d
      (∃ q : Fin 5, pl.slotOf s d = q.1 ∧
        (EvUSlotDev pl b ks q d ∨ EvUSlotJit pl la b ks q d
          ∨ EvUSlotStormJit pl la W_cut W_rx W_own_lp b ks q d))
      ∨ EvBlockFwdLoss pl s d
      ∨ EvHpjU pl b ks d

open Classical in
/-- Loss-only subset of `QAlive pl w la b d (pl.z0 b d + k)`. -/
def QLoss {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (w : World H R) (la : ℕ+) (W_cut W_rx W_own_lp : ℝ)
    (b K_start : ℕ) (d : Draw H R) (k : ℤ) : Finset ℕ :=
  (QAlive pl w la b d (pl.z0 b d + k)).filter fun s =>
    IsPreLossBlock pl la W_cut W_rx W_own_lp b K_start s d

open Classical in
/-- Pure-delay subset of `QAlive pl w la b d (pl.z0 b d + k)`. -/
def QDelay {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (w : World H R) (la : ℕ+) (W_cut W_rx W_own_lp : ℝ)
    (b K_start : ℕ) (d : Draw H R) (k : ℤ) : Finset ℕ :=
  (QAlive pl w la b d (pl.z0 b d + k)).filter fun s =>
    ¬ IsPreLossBlock pl la W_cut W_rx W_own_lp b K_start s d

open Classical in
theorem QAlive_card_eq_QLoss_add_QDelay {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L) (w : World H R) (la : ℕ+)
    (W_cut W_rx W_own_lp : ℝ) (b K_start : ℕ) (d : Draw H R) (k : ℤ) :
    (QAlive pl w la b d (pl.z0 b d + k)).card
      = (QLoss pl w la W_cut W_rx W_own_lp b K_start d k).card
        + (QDelay pl w la W_cut W_rx W_own_lp b K_start d k).card :=
  (Finset.card_filter_add_card_filter_not _).symm

/-- Helper: systematic arrival step for any `CanSend` block `u` with `¬ d.lost`. -/
private theorem sys_arrival_of_not_lost_p1 [Countable H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} (hj_rem : j ∈ (ToldConfig.ofTold m).remotes)
    {w : World H R} {la : ℕ+} {d : Draw H R}
    (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d) {u : ℕ}
    (hcan_u : CanSend (ToldConfig.ofTold m) p w la j u)
    (hnlost_u : ¬ d.lost f m.sender j (w.source.handed u) (handoverNumber f p la j u d)) :
    let cfg := ToldConfig.ofTold m
    ∃ n_a q_a msg_a,
      earliest (((adaptiveCodedSolution cfg p).states w la n_a).toState.key w)
        ((adaptiveCodedSolution cfg p).states w la n_a).toState.due = some (.arrival q_a)
      ∧ ((adaptiveCodedSolution cfg p).states w la n_a).inFlight[q_a]? = some msg_a
      ∧ msg_a.destination = j
      ∧ msg_a.contents.2
          = .fec (fecGroup p.fecK cfg.capBlock (u / (p.fecK : ℕ))) (u % (p.fecK : ℕ))
      ∧ (adaptiveCodedSolution cfg p).eventTime w la n_a
          = d.observed f m.sender j (w.source.handed u) (handoverNumber f p la j u d) := by
  let cfg := ToldConfig.ofTold m
  obtain ⟨n_u, l_u, first, cr, tgt, info, -, hget_u, ht_u, hnum_u⟩ :=
    handoverNumber_spec_cs hR hj_rem hcan_u
  have hdel_u : w.network.deliver m.sender j
      ((adaptiveCodedSolution cfg p).eventTime w la n_u)
      (((adaptiveCodedSolution cfg p).states w la n_u).sentCount m.sender j
        + countTo (sendsAt (adaptiveCodedSolution cfg p) w la n_u m.sender) l_u j)
      = some (d.observed f m.sender j (w.source.handed u) (handoverNumber f p la j u d)) := by
    rw [ht_u, hR.deliver]
    have : ((adaptiveCodedSolution cfg p).states w la n_u).sentCount m.sender j
        + countTo (sendsAt (adaptiveCodedSolution cfg p) w la n_u m.sender) l_u j
        = handoverNumber f p la j u d := hnum_u.symm
    rw [this]; unfold Draw.delivery; simp only [hnlost_u, ↓reduceIte]
  obtain ⟨msg_u, hmsg_in, hmsg_arr, -, hmsg_dest, hmsg_cont⟩ :=
    inFlight_of_sendsAt (adaptiveCodedSolution cfg p) w la hget_u hdel_u
  have hneeds : (fecGroup p.fecK cfg.capBlock (u / (p.fecK : ℕ))).needs (u % (p.fecK : ℕ))
      ⊆ ((adaptiveCodedSolution cfg p).states w la (n_u + 1)).held m.sender :=
    symbol_needs_held cfg p w la hR.sender hR.first n_u (List.mem_of_getElem? hget_u)
  have hauth : (CodedSend.fec (fecGroup p.fecK cfg.capBlock (u / (p.fecK : ℕ)))
      (u % (p.fecK : ℕ))).authorize
      (((adaptiveCodedSolution cfg p).states w la (n_u + 1)).held m.sender)
      = .fec (fecGroup p.fecK cfg.capBlock (u / (p.fecK : ℕ))) (u % (p.fecK : ℕ)) := by
    unfold CodedSend.authorize; simp only [hneeds, ↓reduceIte]
  rw [hauth] at hmsg_cont
  obtain ⟨n_a, q_a, -, he_a, hq_a, ht_a⟩ :=
    inFlight_handled (adaptiveCodedSolution cfg p) w la hR.passes hmsg_in
  exact ⟨n_a, q_a, msg_u, he_a, hq_a, hmsg_dest, congrArg Prod.snd hmsg_cont,
    ht_a.trans hmsg_arr⟩

/-- Helper: under `¬ IsPreLossBlock` (with `readyAtM ≤ cap + τ_can`, `¬ EvBlockFwdLoss`,
`¬ EvUSlotJit`, `¬ EvUSlotStormJit`, `¬ EvHpjU`), if `s < b` satisfies `rd ≤ a` where `lpF`,
`ms0`, `cs` all end by `a := u_k - W_cut` and `hp1 = 0` on `[u_k - Δ, u_k]`, then `s` is already
held strictly before `u_k` (hence `s ∉ QAlive(z_0 + k)`). -/
private theorem not_mem_QAlive_of_pureDelay_cut [Countable H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} (pl : WifiArqPlan m f p j L)
    (cp : WifiConsParams pl) (su : WifiRunSetup m f p j)
    {w : World H R} {la : ℕ+} {W_cut W_rx W_own_lp : ℝ} {b K_start : ℕ} {d : Draw H R}
    (hB : Builds m f d w) (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (hcms : f.stormCoupling m.sender j ≤ 1) (hcch : f.channelCoupling m.sender j ≤ 1)
    (hWrx_nn : 0 ≤ W_rx) (hWcut_nn : 0 ≤ W_cut)
    (hjit : GoodBusyJit pl W_rx W_own_lp b K_start d)
    {k : ℤ} (hk_hi : k ≤ 0)
    (hhpj_k : ∀ t, pl.gridTime b k d - pl.Δ ≤ t → t ≤ pl.gridTime b k d →
      backlogM (d.hostPaused j) t = 0)
    {s : ℕ} (hsQ : s ∈ QAlive pl w la b d (pl.z0 b d + k))
    (hndel : ¬ IsPreLossBlock pl la W_cut W_rx W_own_lp b K_start s d)
    (hlp_c : readyAtM f s d + backlogM (d.linkPaused m.sender j) (readyAtM f s d)
      ≤ pl.gridTime b k d - W_cut)
    (hms_c : readyAtM f s d + backlogM (d.mediumStorm m.sender) (readyAtM f s d)
      ≤ pl.gridTime b k d - W_cut)
    (hcs_c : readyAtM f s d + backlogM d.channelStorm
        (readyAtM f s d + d.split m.sender m.sender * f.roundTrip m.sender m.sender)
      ≤ pl.gridTime b k d - W_cut) :
    False := by
  classical
  let cfg := ToldConfig.ofTold m
  have hd := hR.regular
  have hsh := hR.shaped
  obtain ⟨hrng, hst_s, hnh_s, -, -⟩ := Finset.mem_filter.1 hsQ
  have hs_lt : s < b := Finset.mem_range.1 hrng
  have hk_sub : pl.z0 b d + k - pl.z0 b d = k := by ring
  rw [hk_sub] at hst_s
  obtain ⟨hslot_lt, -, -⟩ := pl.slotOf_props su.htick su.hj hd hsh
  let ks := pl.nextGrid s d - pl.z0 b d
  let qs : Fin 5 := ⟨pl.slotOf s d, hslot_lt s⟩
  have hng_gt : pl.z0 b d - (K_start : ℤ) < pl.nextGrid s d :=
    not_le.1 fun h => hndel (Or.inl h)
  have hndev : ¬ EvUSlotDev pl b ks qs d := fun h =>
    hndel (Or.inr (Or.inl ⟨qs, rfl, Or.inl h⟩))
  have hnjit : ¬ EvUSlotJit pl la b ks qs d := fun h =>
    hndel (Or.inr (Or.inl ⟨qs, rfl, Or.inr (Or.inl h)⟩))
  have hnsj : ¬ EvUSlotStormJit pl la W_cut W_rx W_own_lp b ks qs d := fun h =>
    hndel (Or.inr (Or.inl ⟨qs, rfl, Or.inr (Or.inr h)⟩))
  have hnloss : ¬ EvBlockFwdLoss pl s d := fun h => hndel (Or.inr (Or.inr (Or.inl h)))
  set cap := d.captureAt f ((s + 1) * m.devBlockSize none - 1)
  set rd := readyAtM f s d
  have hcap_le_rd : cap ≤ rd := by
    have h0 := captureAt_add_le_readyAtM hd hsh (b := s) le_rfl
    rw [sub_self, mul_zero, add_zero] at h0; exact h0
  have hrd_le : rd ≤ cap + pl.τ_can := by
    by_contra hgt; push Not at hgt
    exact hndev ⟨s, hs_lt, by dsimp only [ks]; ring, rfl, hgt⟩
  set uk := pl.gridTime b k d
  set a := uk - W_cut
  set q_s := handoverNumber f p la j s d
  obtain ⟨hhp0, -, hlost_iff, hcases_arr⟩ := lossOnly_delivery_props pl hd hsh hcms hcch
    hcap_le_rd hrd_le hnloss q_s hlp_c hms_c hcs_c
  have hhand_eq : w.source.handed s = rd := by
    rw [handed_eq_handedAtM hB su.hex hd hsh s]
    change rd + backlogM (d.hostPaused m.sender) rd = rd
    rw [hhp0, add_zero]
  have hkept_s : w.source.kept s = true := by
    rw [hB.toDevices.capture_kept s, hB.toDevices.capture_first,
      devices_capture_eq_captureAt hB.toDevices hd, hhand_eq]
    have hcb := m.captureBuffer_pos; have hbs := m.devBlockSize_pos none
    have h1 : (s + 1) * m.devBlockSize none - 1 < (s + m.captureBuffer) * m.devBlockSize none := by
      have : (s + 1) * m.devBlockSize none ≤ (s + m.captureBuffer) * m.devBlockSize none :=
        Nat.mul_le_mul_right _ (by omega)
      have hpos : 1 ≤ (s + 1) * m.devBlockSize none := Nat.mul_pos (Nat.succ_pos s) hbs
      omega
    have hdev_diff := (hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
      (div_le_div_of_nonneg_right (Nat.cast_le.2 h1.le) m.rate_pos.le)).1
    have hgap : (((m.captureBuffer - 1 : ℕ) : ℝ) * (m.devBlockSize none : ℝ)) / m.rate
        ≤ (((s + m.captureBuffer) * m.devBlockSize none : ℕ) : ℝ) / m.rate
          - (((s + 1) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate := by
      rw [← sub_div, ← Nat.cast_sub h1.le, ← Nat.cast_mul]
      refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) m.rate_pos.le
      have hmul : (m.captureBuffer - 1) * m.devBlockSize none
          = (s + m.captureBuffer) * m.devBlockSize none - (s + 1) * m.devBlockSize none := by
        rw [← Nat.sub_mul]; congr 1; omega
      omega
    have hsc := mul_le_mul_of_nonneg_left hgap (Real.exp_pos (-m.clockTolerance)).le
    have hmul_blk : ((m.captureBuffer - 1 : ℕ) : ℝ) * pl.blkLo
        = Real.exp (-m.clockTolerance)
          * ((((m.captureBuffer - 1 : ℕ) : ℝ) * (m.devBlockSize none : ℝ)) / m.rate) := by
      unfold WifiArqPlan.blkLo; ring
    dsimp only [cap, rd] at hrd_le; unfold Draw.captureAt at hrd_le ⊢
    linarith [cp.hτ_lt_capBuf]
  have hcan_s : CanSend cfg p w la j s :=
    canSend_of_kept hB su.hex hd hsh p su.hnodup la j hkept_s su.hmsg_fr su.hfr_fr su.hN_fr
  have hndrop : d.dropped m.sender j q_s ≠ true := fun hdr =>
    hnsj ⟨s, hs_lt, by dsimp only [ks]; ring, rfl, Or.inl hdr⟩
  have hnlost_s : ¬ d.lost f m.sender j rd q_s := by rw [hlost_iff]; exact hndrop
  -- If `observed(rd, q_s) < uk`, `s` is held strictly before `uk`, contradicting `hnh_s`!
  have huk_le_obs : uk ≤ d.observed f m.sender j rd q_s := by
    by_contra hlt; push Not at hlt
    obtain ⟨n_a, q_a, msg_a, he_a, hq_a, hdest_a, hsym_a, ht_a⟩ :=
      sys_arrival_of_not_lost_p1 su.hj_rem hR hcan_s (hhand_eq.symm ▸ hnlost_s)
    rw [hhand_eq] at ht_a
    have hsub := codedState_blockFrames_subset_held_of_arrival (adaptiveCodedSolution cfg p) w la
      p.fecK cfg.capBlock s n_a q_a msg_a (s % (p.fecK : ℕ)) he_a hq_a hsym_a (Or.inl rfl)
      (N := n_a + 1) le_rfl
    rw [hdest_a] at hsub
    exact hnh_s fun x hx => ⟨n_a, by
      have huk_eq : d.timeOfM f j (((pl.z0 b d + k : ℤ) : ℝ) * p.tick) = uk := rfl
      rw [huk_eq]; linarith, hsub hx⟩
  have huk_le_rch : uk ≤ d.reaches f m.sender j rd q_s := by
    by_contra hlt; push Not at hlt
    have hobs_eq : d.observed f m.sender j rd q_s
        = d.reaches f m.sender j rd q_s
          + backlogM (d.hostPaused j) (d.reaches f m.sender j rd q_s) := by
      unfold Draw.observed
      rw [backlog_eq_backlogM (hsh.hostPaused_monotone j) (hsh.hostPaused_right j)]
    have hpos : 0 < backlogM (d.hostPaused j) (d.reaches f m.sender j rd q_s) := by linarith
    obtain ⟨t, ht1, ht2, hpt⟩ := exists_backlogM_pos_in_Icc_of_add_gt
      (hsh.hostPaused_monotone j) (hsh.hostPaused_right j) (hd.hostPaused_tame j)
      (L_cut := uk - pl.Δ) (R_cut := uk) hpos
      (by linarith [pl.hΔ_pos]) hlt.le (by linarith [pl.hΔ_pos])
    linarith [hhpj_k t ht1 ht2]
  -- Derive `EvUSlotStormJit` from `uk ≤ reaches` and `GoodBusyJit`!
  set uks := pl.gridTime b ks d
  have hbr := pl.nextGrid_bracket su.htick su.hj hd hsh s
  dsimp only at hbr
  have huks_eq : uks = d.timeOf f j ((pl.nextGrid s d : ℝ) * p.tick) := by
    dsimp only [uks]; unfold WifiArqPlan.gridTime; rw [Draw.timeOfM_eq hd]
    have : pl.z0 b d + ks = pl.nextGrid s d := by dsimp only [ks]; ring
    rw [this]
  have hsp0 := mul_nonneg (hd.split_mem m.sender j).1.le (f.roundTrip_pos m.sender j).le
  have hcap_le_uks : cap ≤ uks := by
    have h1 : cap ≤ d.captureAt f ((s + 2) * m.devBlockSize none - 1) := by
      have hsm_d : StrictMono (d.deviceReading f none) :=
        clockAdvance_strictMono (hd.device_continuous none)
      refine hsm_d.le_iff_le.1 ?_; rw [deviceReading_captureAt hd, deviceReading_captureAt hd]
      have hidx : (s + 1) * m.devBlockSize none - 1 ≤ (s + 2) * m.devBlockSize none - 1 :=
        Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (by omega)) 1
      linarith [div_le_div_of_nonneg_right (Nat.cast_le.2 hidx) m.rate_pos.le]
    linarith [hbr.2, huks_eq]
  have hrd_lo_uks : uks - W_U pl ≤ rd := by
    have hcd := (captureAt_blockEnd_diff_bounds hd (s₁ := s) (s₂ := s + 1) (by omega)).2
    have hs1 : s + 1 - s = 1 := by omega
    rw [hs1, Nat.cast_one, one_mul] at hcd
    have hstep := (pl.gridTime_diff_bounds su.htick hd b
      (k₁ := ks - 1) (k₂ := ks) (by omega)).2
    have h1z : ((ks - (ks - 1) : ℤ) : ℝ) = 1 := by push_cast; ring
    rw [h1z, one_mul] at hstep
    have hpred_eq : pl.gridTime b (ks - 1) d
        = d.timeOf f j (((pl.nextGrid s d - 1 : ℤ) : ℝ) * p.tick) := by
      unfold WifiArqPlan.gridTime; rw [Draw.timeOfM_eq hd]
      have : pl.z0 b d + (ks - 1) = pl.nextGrid s d - 1 := by dsimp only [ks]; ring
      rw [this]
    have hsp_le : d.split m.sender j * f.roundTrip m.sender j ≤ f.roundTrip m.sender j := by
      nlinarith [(hd.split_mem m.sender j).2, (f.roundTrip_pos m.sender j).le]
    have h2 : s + 1 + 1 = s + 2 := by omega
    rw [h2] at hcd
    dsimp only [cap, uks] at hcap_le_rd hstep ⊢
    unfold W_U WifiArqPlan.tickHi blkHi at *; linarith [hbr.1, hpred_eq]
  have hdead_s : cap + pl.τ_can ≤ uks := by
    have hcd := (captureAt_blockEnd_diff_bounds hd (s₁ := s) (s₂ := s + 1) (by omega)).1
    have hs1 : s + 1 - s = 1 := by omega
    rw [hs1, Nat.cast_one, one_mul] at hcd
    have h2 : s + 1 + 1 = s + 2 := by omega
    rw [h2] at hcd
    have hτ := cp.hτ_le_blkLo
    dsimp only [cap] at ⊢
    unfold WifiArqPlan.blkLo at hτ; linarith [hbr.2, huks_eq]
  have hrd_le_uks : rd ≤ uks := hrd_le.trans hdead_s
  have hrd_ge_lo : pl.gridTime b (-(K_start : ℤ)) d - (pl.tickHi + pl.D_trig + blkHi1 m) ≤ rd := by
    have hng_ge : pl.z0 b d - (K_start : ℤ) ≤ pl.nextGrid s d - 1 := by omega
    have hstep := (pl.gridTime_diff_bounds su.htick hd b (k₁ := -(K_start : ℤ))
      (k₂ := pl.nextGrid s d - 1 - pl.z0 b d) (by omega)).1
    have hnn : 0 ≤ (((pl.nextGrid s d - 1 - pl.z0 b d) - -(K_start : ℤ) : ℤ) : ℝ) * pl.tickLo :=
      mul_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ _))
        (mul_pos (Real.exp_pos _) su.htick).le
    have hupred : pl.gridTime b (pl.nextGrid s d - 1 - pl.z0 b d) d
        = d.timeOf f j (((pl.nextGrid s d - 1 : ℤ) : ℝ) * p.tick) := by
      unfold WifiArqPlan.gridTime; rw [Draw.timeOfM_eq hd]
      have : pl.z0 b d + (pl.nextGrid s d - 1 - pl.z0 b d) = pl.nextGrid s d - 1 := by ring
      rw [this]
    have hcd := (captureAt_blockEnd_diff_bounds hd (s₁ := s) (s₂ := s + 1) (by omega)).2
    have hs1 : s + 1 - s = 1 := by omega
    rw [hs1, Nat.cast_one, one_mul] at hcd
    have h2 : s + 1 + 1 = s + 2 := by omega
    rw [h2] at hcd
    have hsp_le : d.split m.sender j * f.roundTrip m.sender j ≤ f.roundTrip m.sender j := by
      nlinarith [(hd.split_mem m.sender j).2, (f.roundTrip_pos m.sender j).le]
    have hblk_le : Real.exp m.clockTolerance * ((m.devBlockSize none : ℝ) / m.rate) ≤ blkHi1 m := by
      unfold blkHi1
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ m.rate_pos.le)
        (Real.exp_pos _).le
      exact_mod_cast Nat.le_succ (m.devBlockSize none)
    have hrtt_le : f.roundTrip m.sender j ≤ pl.tickHi := by
      have h1 : f.roundTrip m.sender j ≤ pl.D_rev := by
        have := cp.hD_rev_eq; have := cp.hB_rev_pos; rw [f.roundTrip_symm]; linarith
      have h2 := pl.hrev_lt_tick
      have h3 : Real.exp (-m.clockTolerance) ≤ Real.exp m.clockTolerance :=
        Real.exp_le_exp.2 (by linarith [m.clockTolerance_nonneg])
      unfold WifiArqPlan.tickHi; nlinarith [su.htick]
    linarith [hbr.1, hupred, pl.hD_trig]
  have huk_le_KL : uk ≤ pl.gridTime b (pl.K_L : ℤ) d := by
    have hstep := (pl.gridTime_diff_bounds su.htick hd b (k₁ := k) (k₂ := (pl.K_L : ℤ))
      (by have := pl.hKL_pos; omega)).1
    have hnn : 0 ≤ (((pl.K_L : ℤ) - k : ℤ) : ℝ) * pl.tickLo :=
      mul_nonneg (by exact_mod_cast (by have := pl.hKL_pos; omega : (0 : ℤ) ≤ _))
        (mul_pos (Real.exp_pos _) su.htick).le
    linarith
  set arr := d.arrivesAtRx f m.sender j rd q_s
  have hrd_le_arr : rd ≤ arr := by
    have h1 : rd ≤ d.released m.sender j rd := by
      unfold Draw.released; rw [lossOnly_delivery_props pl hd hsh hcms hcch hcap_le_rd hrd_le
        hnloss q_s hlp_c hms_c hcs_c |>.2.1]
      linarith [backlog_nonneg (d.linkPaused m.sender j) rd]
    have h2 : d.released m.sender j rd ≤ arr := by
      dsimp only [arr, Draw.arrivesAtRx]
      have hsb_nn := backlog_nonneg (d.mediumStorm m.sender) (d.leaves m.sender rd)
      have hch_nn := backlog_nonneg d.channelStorm (d.channelTime f m.sender rd)
      have htx_nn : 0 ≤ d.txJitter m.sender (d.leaves m.sender rd) := by
        unfold Draw.txJitter; exact hd.txJitter_nonneg m.sender _
      have hsp_nn := mul_nonneg (hd.split_mem m.sender j).1.le (f.roundTrip_pos m.sender j).le
      have hown_nn : 0 ≤ d.jitter m.sender j (d.released m.sender j rd) := by
        unfold Draw.jitter; exact hd.jitter_nonneg m.sender j _
      have hpkt_nn := hd.pktJitter_nonneg m.sender j q_s
      have hjsc_nn : 0 ≤ 1 + (if 0 < GenerativeWorld.backlog (d.mediumStorm m.sender)
          (d.leaves m.sender rd) then f.stormJitterFactor m.sender j else 0)
        + (if 0 < GenerativeWorld.backlog d.channelStorm (d.channelTime f m.sender rd)
          then f.channelJitterFactor m.sender j else 0) := by
        have := f.stormJitterFactor_nonneg m.sender j
        have := f.channelJitterFactor_nonneg m.sender j
        split_ifs <;> linarith
      nlinarith [f.stormCoupling_nonneg m.sender j, f.channelCoupling_nonneg m.sender j]
    linarith
  have hrx_bound : uk - W_rx ≤ arr := by
    by_cases harr_gt : uk < arr
    · linarith
    push Not at harr_gt
    have hrx_lt := (hjit arr (hrd_ge_lo.trans hrd_le_arr) (harr_gt.trans huk_le_KL)).1
    have hrch_eq : d.reaches f m.sender j rd q_s = arr + d.rxJitter j arr := rfl
    linarith
  refine hnsj ⟨s, hs_lt, by dsimp only [ks]; ring, rfl, ?_⟩
  rcases hcases_arr with ⟨-, harr_le⟩ | ⟨hrel_ge, hrel_le, harr_le⟩
  · exact Or.inr (Or.inl ⟨rd, rd, hrd_lo_uks, hrd_le_uks, hrd_lo_uks, hrd_le_uks, by linarith⟩)
  · have hown_lt := (hjit (d.released m.sender j rd) (hrd_ge_lo.trans hrel_ge)
      (hrel_le.trans (by linarith))).2
    exact Or.inr (Or.inr ⟨rd, hrd_lo_uks, hrd_le_uks, by linarith⟩)

/-- **Clean-tick pure-delay vanishing (`QDelay_eq_empty_of_cleanPre`):**
at every clean pre-`0` tick `k ∈ [-K_start, 0)`, `QDelay(k) = ∅`, so `QAlive(z_0 + k) = QLoss(k)`.
Requires `blkHi m + f.roundTrip m.sender j ≤ pl.D_trig` (so `s < sTrig(k)` implies
`nextGrid s ≤ z_0 + k`) and `pl.τ_can ≤ pl.D_trig`. -/
theorem QDelay_eq_empty_of_cleanPre [Countable H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L}
    (sp : WifiSlackParams pl) (cp : WifiConsParams pl) (su : WifiRunSetup m f p j)
    {w : World H R} {la : ℕ+} {b K_start : ℕ} {d : Draw H R}
    (hB : Builds m f d w) (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (htame_ms0 : GenerativeWorld.Tame (d.mediumStorm m.sender))
    (htame_cs : GenerativeWorld.Tame d.channelStorm)
    (hcms : f.stormCoupling m.sender j ≤ 1) (hcch : f.channelCoupling m.sender j ≤ 1)
    (hblk_trig : blkHi m + f.roundTrip m.sender j ≤ pl.D_trig)
    (hτ_trig : pl.τ_can ≤ pl.D_trig)
    (hjit : GoodBusyJit pl sp.W_rx sp.W_own_lp b K_start d)
    {k : ℤ} (hk_hi : k ≤ 0)
    (hclean : IsCleanTickPreSlack sp cp la b k d) :
    QDelay pl w la sp.W_cut sp.W_rx sp.W_own_lp b K_start d k = ∅ := by
  classical
  let cfg := ToldConfig.ofTold m
  have hd := hR.regular
  have hsh := hR.shaped
  refine Finset.eq_empty_iff_forall_notMem.2 fun s hs => ?_
  obtain ⟨hsQ, hndel⟩ := Finset.mem_filter.1 hs
  obtain ⟨hrng, hst_s, hnh_s, -, -⟩ := Finset.mem_filter.1 hsQ
  have hs_lt : s < b := Finset.mem_range.1 hrng
  have hk_sub : pl.z0 b d + k - pl.z0 b d = k := by ring
  rw [hk_sub] at hst_s
  obtain ⟨hslot_lt, -, hslot_slack⟩ := pl.slotOf_props su.htick su.hj hd hsh
  let ks := pl.nextGrid s d - pl.z0 b d
  let qs : Fin 5 := ⟨pl.slotOf s d, hslot_lt s⟩
  have hndev : ¬ EvUSlotDev pl b ks qs d := fun h =>
    hndel (Or.inr (Or.inl ⟨qs, rfl, Or.inl h⟩))
  have hnjit : ¬ EvUSlotJit pl la b ks qs d := fun h =>
    hndel (Or.inr (Or.inl ⟨qs, rfl, Or.inr (Or.inl h)⟩))
  have hnhpj_s : ¬ EvHpjU pl b ks d := fun h => hndel (Or.inr (Or.inr (Or.inr h)))
  set cap := d.captureAt f ((s + 1) * m.devBlockSize none - 1)
  set rd := readyAtM f s d
  set uk := pl.gridTime b k d
  have hcap_le_rd : cap ≤ rd := by
    have h0 := captureAt_add_le_readyAtM hd hsh (b := s) le_rfl
    rw [sub_self, mul_zero, add_zero] at h0; exact h0
  have hrd_le : rd ≤ cap + pl.τ_can := by
    by_contra hgt; push Not at hgt
    exact hndev ⟨s, hs_lt, by dsimp only [ks]; ring, rfl, hgt⟩
  have hhpj_k : ∀ t, uk - pl.Δ ≤ t → t ≤ uk → backlogM (d.hostPaused j) t = 0 := fun t ht1 ht2 =>
    hclean.2.2.2.1 t
      (by linarith [le_trans (le_max_left pl.Δ (W_pre_lo sp)) (le_max_left _ (t34 m p + cp.B_st))])
      (by linarith [pl.hD_rev, pl.hD_fwd])
  have hWcut_le : sp.W_cut ≤ W_pre_lo sp :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  by_cases hrd_old : rd ≤ uk - sp.W_cut
  · set a := uk - sp.W_cut
    have ha_clean := hclean.1 a (by linarith) (by linarith [sp.hW_cut_nn, pl.hD_rev])
    have hlp_c : rd + backlogM (d.linkPaused m.sender j) rd ≤ a := by
      have := backlogM_add_mono (hsh.linkPaused_monotone m.sender j)
        (hsh.linkPaused_right m.sender j) (hd.linkPaused_tame m.sender j) hrd_old
      rw [ha_clean.2.1, add_zero] at this; exact this
    have hms_c : rd + backlogM (d.mediumStorm m.sender) rd ≤ a := by
      have := backlogM_add_mono (hsh.mediumStorm_monotone m.sender)
        (hsh.mediumStorm_right m.sender) htame_ms0 hrd_old
      rw [ha_clean.2.2.1, add_zero] at this; exact this
    have hcs_c : rd + backlogM d.channelStorm
        (rd + d.split m.sender m.sender * f.roundTrip m.sender m.sender) ≤ a := by
      set c0 := d.split m.sender m.sender * f.roundTrip m.sender m.sender
      have := backlogM_add_mono hsh.channelStorm_monotone hsh.channelStorm_right htame_cs
        (show rd + c0 ≤ a + c0 by linarith)
      rw [ha_clean.2.2.2.2, add_zero] at this; linarith
    exact not_mem_QAlive_of_pureDelay_cut pl cp su hB hR hcms hcch sp.hW_rx_nn sp.hW_cut_nn
      hjit hk_hi hhpj_k hsQ hndel hlp_c hms_c hcs_c
  · push Not at hrd_old
    -- `uk - W_cut < rd ≤ uk - D_trig + τ_can ≤ uk`, so `FwdEpFree rd` and `nextGrid s ≤ z_0 + k`!
    have hbc_ge : 1 ≤ blockCountAtM f d (uk - pl.D_trig) := by
      unfold WifiArqPlan.sTrig at hst_s; dsimp only [uk] at *; omega
    have hcap_le_trig : cap ≤ uk - pl.D_trig := by
      have hpred := (blockCountAtM_pred_bounds hd hbc_ge).1
      have hsm_d : StrictMono (d.deviceReading f none) :=
        clockAdvance_strictMono (hd.device_continuous none)
      refine le_trans (hsm_d.le_iff_le.1 ?_) hpred
      rw [deviceReading_captureAt hd, deviceReading_captureAt hd]
      have hidx : (s + 1) * m.devBlockSize none - 1
          ≤ (blockCountAtM f d (uk - pl.D_trig) - 1 + 1) * m.devBlockSize none - 1 :=
        Nat.sub_le_sub_right (Nat.mul_le_mul_right _
          (by unfold WifiArqPlan.sTrig at hst_s; dsimp only [uk] at *; omega)) 1
      linarith [div_le_div_of_nonneg_right (Nat.cast_le.2 hidx) m.rate_pos.le]
    have hrd_le_uk : rd ≤ uk := by linarith
    have hfep : FwdEpFree f j d rd := hclean.1 rd (by linarith) (by linarith [pl.hD_rev])
    have hng_le_k : pl.nextGrid s d ≤ pl.z0 b d + k := by
      have hsm_j : StrictMono (d.reading f j) := fun a c hac => by
        have := (WifiArqPlan.hostClock_diff_bounds (f := f) hd j hac.le).1
        linarith [mul_pos (Real.exp_pos (-m.clockTolerance)) (sub_pos.2 hac)]
      have hcd := (captureAt_blockEnd_diff_bounds hd (s₁ := s) (s₂ := s + 1) (by omega)).2
      have hs1 : s + 1 - s = 1 := by omega
      rw [hs1, Nat.cast_one, one_mul] at hcd
      have h2 : s + 1 + 1 = s + 2 := by omega
      rw [h2] at hcd
      have hsp_le : splitPart d m.sender j * f.roundTrip m.sender j ≤ f.roundTrip m.sender j := by
        rw [splitPart_eq_split hsh su.hj.symm]
        nlinarith [(hd.split_mem m.sender j).2, (f.roundTrip_pos m.sender j).le]
      have hle_uk : d.captureAt f ((s + 2) * m.devBlockSize none - 1)
          + splitPart d m.sender j * f.roundTrip m.sender j ≤ uk := by
        unfold blkHi at hblk_trig; linarith
      unfold WifiArqPlan.nextGrid
      rw [Draw.captureAtM_eq hd, Draw.readingAtM_eq hd]
      refine Int.ceil_le.2 ((div_le_iff₀ su.htick).2 ?_)
      have hread_uk : d.reading f j uk = ((pl.z0 b d + k : ℤ) : ℝ) * p.tick := by
        dsimp only [uk]; unfold WifiArqPlan.gridTime
        rw [Draw.timeOfM_eq hd, hd.reading_timeOf]
      rw [← hread_uk]; exact hsm_j.monotone hle_uk
    set uks := pl.gridTime b ks d
    have huks_le_uk : uks ≤ uk := by
      have hstep := (pl.gridTime_diff_bounds su.htick hd b (k₁ := ks) (k₂ := k)
        (by dsimp only [ks]; omega)).1
      have hnn : 0 ≤ ((k - ks : ℤ) : ℝ) * pl.tickLo :=
        mul_nonneg (by exact_mod_cast (by dsimp only [ks]; omega : (0 : ℤ) ≤ _))
          (mul_pos (Real.exp_pos _) su.htick).le
      linarith
    have hhand_eq : w.source.handed s = rd := by
      rw [handed_eq_handedAtM hB su.hex hd hsh s]
      change rd + backlogM (d.hostPaused m.sender) rd = rd
      rw [hfep.1, add_zero]
    have hkept_s : w.source.kept s = true := by
      rw [hB.toDevices.capture_kept s, hB.toDevices.capture_first,
        devices_capture_eq_captureAt hB.toDevices hd, hhand_eq]
      have hcb := m.captureBuffer_pos; have hbs := m.devBlockSize_pos none
      have h1 : (s + 1) * m.devBlockSize none - 1
          < (s + m.captureBuffer) * m.devBlockSize none := by
        have : (s + 1) * m.devBlockSize none ≤ (s + m.captureBuffer) * m.devBlockSize none :=
          Nat.mul_le_mul_right _ (by omega)
        have hpos : 1 ≤ (s + 1) * m.devBlockSize none := Nat.mul_pos (Nat.succ_pos s) hbs
        omega
      have hdev_diff := (hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
        (div_le_div_of_nonneg_right (Nat.cast_le.2 h1.le) m.rate_pos.le)).1
      have hgap : (((m.captureBuffer - 1 : ℕ) : ℝ) * (m.devBlockSize none : ℝ)) / m.rate
          ≤ (((s + m.captureBuffer) * m.devBlockSize none : ℕ) : ℝ) / m.rate
            - (((s + 1) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate := by
        rw [← sub_div, ← Nat.cast_sub h1.le, ← Nat.cast_mul]
        refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) m.rate_pos.le
        have hmul : (m.captureBuffer - 1) * m.devBlockSize none
            = (s + m.captureBuffer) * m.devBlockSize none - (s + 1) * m.devBlockSize none := by
          rw [← Nat.sub_mul]; congr 1; omega
        omega
      have hsc := mul_le_mul_of_nonneg_left hgap (Real.exp_pos (-m.clockTolerance)).le
      have hmul_blk : ((m.captureBuffer - 1 : ℕ) : ℝ) * pl.blkLo
          = Real.exp (-m.clockTolerance)
            * ((((m.captureBuffer - 1 : ℕ) : ℝ) * (m.devBlockSize none : ℝ)) / m.rate) := by
        unfold WifiArqPlan.blkLo; ring
      dsimp only [cap, rd] at hrd_le; unfold Draw.captureAt at hrd_le ⊢
      linarith [cp.hτ_lt_capBuf]
    have hcan_s : CanSend cfg p w la j s :=
      canSend_of_kept hB su.hex hd hsh p su.hnodup la j hkept_s su.hmsg_fr su.hfr_fr su.hN_fr
    set q_s := handoverNumber f p la j s d
    obtain ⟨-, -, hlost_iff, harr_clean, hrch_clean⟩ := fwd_clean_delivery hsh hfep q_s
    have hndrop : d.dropped m.sender j q_s ≠ true := fun hdr =>
      hnjit ⟨s, hs_lt, by dsimp only [ks]; ring, rfl, Or.inl hdr⟩
    have hnlost_s : ¬ d.lost f m.sender j rd q_s := by rw [hlost_iff]; exact hndrop
    have huk_le_obs : uk ≤ d.observed f m.sender j rd q_s := by
      by_contra hlt; push Not at hlt
      obtain ⟨n_a, q_a, msg_a, he_a, hq_a, hdest_a, hsym_a, ht_a⟩ :=
        sys_arrival_of_not_lost_p1 su.hj_rem hR hcan_s (hhand_eq.symm ▸ hnlost_s)
      rw [hhand_eq] at ht_a
      have hsub := codedState_blockFrames_subset_held_of_arrival (adaptiveCodedSolution cfg p) w la
        p.fecK cfg.capBlock s n_a q_a msg_a (s % (p.fecK : ℕ)) he_a hq_a hsym_a (Or.inl rfl)
        (N := n_a + 1) le_rfl
      rw [hdest_a] at hsub
      exact hnh_s fun x hx => ⟨n_a, by
        have huk_eq : d.timeOfM f j (((pl.z0 b d + k : ℤ) : ℝ) * p.tick) = uk := rfl
        rw [huk_eq]; linarith, hsub hx⟩
    have huks_le_obs : uks ≤ d.observed f m.sender j rd q_s := huks_le_uk.trans huk_le_obs
    have huks_le_rch : uks ≤ d.reaches f m.sender j rd q_s := by
      by_contra hlt; push Not at hlt
      have hobs_eq : d.observed f m.sender j rd q_s
          = d.reaches f m.sender j rd q_s
            + backlogM (d.hostPaused j) (d.reaches f m.sender j rd q_s) := by
        unfold Draw.observed
        rw [backlog_eq_backlogM (hsh.hostPaused_monotone j) (hsh.hostPaused_right j)]
      have hpos : 0 < backlogM (d.hostPaused j) (d.reaches f m.sender j rd q_s) := by linarith
      exact hnhpj_s (exists_backlogM_pos_in_Icc_of_add_gt
        (hsh.hostPaused_monotone j) (hsh.hostPaused_right j) (hd.hostPaused_tame j)
        (L_cut := uks - pl.Δ) (R_cut := uks) hpos
        (by linarith [pl.hΔ_pos]) hlt.le (by linarith [pl.hΔ_pos]))
    have hbr := pl.nextGrid_bracket su.htick su.hj hd hsh s
    dsimp only at hbr
    have huks_eq : uks = d.timeOf f j ((pl.nextGrid s d : ℝ) * p.tick) := by
      dsimp only [uks]; unfold WifiArqPlan.gridTime; rw [Draw.timeOfM_eq hd]
      have : pl.z0 b d + ks = pl.nextGrid s d := by dsimp only [ks]; ring
      rw [this]
    have hrd_lo_uks : uks - W_U pl ≤ rd := by
      have hcd := (captureAt_blockEnd_diff_bounds hd (s₁ := s) (s₂ := s + 1) (by omega)).2
      have hs1 : s + 1 - s = 1 := by omega
      rw [hs1, Nat.cast_one, one_mul] at hcd
      have hstep := (pl.gridTime_diff_bounds su.htick hd b (k₁ := ks - 1) (k₂ := ks) (by omega)).2
      have h1z : ((ks - (ks - 1) : ℤ) : ℝ) = 1 := by push_cast; ring
      rw [h1z, one_mul] at hstep
      have hpred_eq : pl.gridTime b (ks - 1) d
          = d.timeOf f j (((pl.nextGrid s d - 1 : ℤ) : ℝ) * p.tick) := by
        unfold WifiArqPlan.gridTime; rw [Draw.timeOfM_eq hd]
        have : pl.z0 b d + (ks - 1) = pl.nextGrid s d - 1 := by dsimp only [ks]; ring
        rw [this]
      have hsp_le : d.split m.sender j * f.roundTrip m.sender j ≤ f.roundTrip m.sender j := by
        nlinarith [(hd.split_mem m.sender j).2, (f.roundTrip_pos m.sender j).le]
      have h2 : s + 1 + 1 = s + 2 := by omega
      rw [h2] at hcd
      dsimp only [cap, uks] at hcap_le_rd hstep ⊢
      unfold W_U WifiArqPlan.tickHi blkHi at *; linarith [hbr.1, hpred_eq]
    have hdead_s : cap + pl.τ_can ≤ uks := by
      have hcd := (captureAt_blockEnd_diff_bounds hd (s₁ := s) (s₂ := s + 1) (by omega)).1
      have hs1 : s + 1 - s = 1 := by omega
      rw [hs1, Nat.cast_one, one_mul] at hcd
      have h2 : s + 1 + 1 = s + 2 := by omega
      rw [h2] at hcd
      have hsp0 := mul_nonneg (hd.split_mem m.sender j).1.le (f.roundTrip_pos m.sender j).le
      have hτ := cp.hτ_le_blkLo
      dsimp only [cap] at ⊢
      unfold WifiArqPlan.blkLo at hτ; linarith [hbr.2, huks_eq]
    have hrd_le_uks : rd ≤ uks := hrd_le.trans hdead_s
    have htx0 : 0 ≤ d.txJitter m.sender rd := by
      unfold Draw.txJitter; exact hd.txJitter_nonneg m.sender _
    have hown0 : 0 ≤ d.jitter m.sender j rd := by
      unfold Draw.jitter; exact hd.jitter_nonneg m.sender j _
    have harr_ge : rd ≤ d.arrivesAtRx f m.sender j rd q_s := by
      rw [harr_clean]
      linarith [mul_nonneg (hd.split_mem m.sender j).1.le (f.roundTrip_pos m.sender j).le,
        hd.pktJitter_nonneg m.sender j q_s]
    have hsl := hslot_slack s; rw [← huks_eq] at hsl
    refine hnjit ⟨s, hs_lt, by dsimp only [ks]; ring, rfl, Or.inr ?_⟩
    by_cases harr_le : d.arrivesAtRx f m.sender j rd q_s ≤ uks
    · refine ⟨rd, rd, d.arrivesAtRx f m.sender j rd q_s, hrd_lo_uks, hrd_le_uks,
        hrd_lo_uks, hrd_le_uks, by linarith, harr_le, ?_⟩
      dsimp only [qs]; linarith [harr_clean, hrch_clean]
    · push Not at harr_le
      have hrx0 : 0 ≤ d.rxJitter j uks := by unfold Draw.rxJitter; exact hd.rxJitter_nonneg j _
      refine ⟨rd, rd, uks, hrd_lo_uks, hrd_le_uks, hrd_lo_uks, hrd_le_uks,
        by linarith, le_rfl, ?_⟩
      dsimp only [qs]; linarith [harr_clean]

theorem QAlive_eq_QLoss_of_cleanPre [Countable H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L}
    (sp : WifiSlackParams pl) (cp : WifiConsParams pl) (su : WifiRunSetup m f p j)
    {w : World H R} {la : ℕ+} {b K_start : ℕ} {d : Draw H R}
    (hB : Builds m f d w) (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (htame_ms0 : GenerativeWorld.Tame (d.mediumStorm m.sender))
    (htame_cs : GenerativeWorld.Tame d.channelStorm)
    (hcms : f.stormCoupling m.sender j ≤ 1) (hcch : f.channelCoupling m.sender j ≤ 1)
    (hblk_trig : blkHi m + f.roundTrip m.sender j ≤ pl.D_trig)
    (hτ_trig : pl.τ_can ≤ pl.D_trig)
    (hjit : GoodBusyJit pl sp.W_rx sp.W_own_lp b K_start d)
    {k : ℤ} (hk_hi : k ≤ 0)
    (hclean : IsCleanTickPreSlack sp cp la b k d) :
    QAlive pl w la b d (pl.z0 b d + k)
      = QLoss pl w la sp.W_cut sp.W_rx sp.W_own_lp b K_start d k := by
  classical
  have hemp := QDelay_eq_empty_of_cleanPre sp cp su hB hR htame_ms0 htame_cs hcms hcch
    hblk_trig hτ_trig hjit hk_hi hclean
  ext s
  simp only [QLoss, Finset.mem_filter]
  refine ⟨fun hsQ => ⟨hsQ, ?_⟩, And.left⟩
  by_contra hn
  exact Finset.notMem_empty s (hemp ▸ Finset.mem_filter.2 ⟨hsQ, hn⟩)

/-- **Dirty-tick `QLoss` step (`qLoss_dirty_step`):**
at ANY tick `k : ℤ`, `QLoss(k + 1).card ≤ QLoss(k).card + (QLoss(k + 1) \ QLoss(k)).card`,
and every block `s ∈ QLoss(k + 1) \ QLoss(k)` satisfies `s < b`,
`sTrig(k) ≤ s < sTrig(k + 1)`, and `IsPreLossBlock ... s d`. -/
theorem qLoss_dirty_step {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (htick : 0 < p.tick) {w : World H R} {la : ℕ+}
    {W_cut W_rx W_own_lp : ℝ} {b K_start : ℕ} {d : Draw H R} (hd : d.Regular f) (k : ℤ) :
    let Qk := QLoss pl w la W_cut W_rx W_own_lp b K_start d k
    let Qk1 := QLoss pl w la W_cut W_rx W_own_lp b K_start d (k + 1)
    Qk1.card ≤ Qk.card + (Qk1 \ Qk).card
      ∧ ∀ s ∈ Qk1 \ Qk, s < b ∧ pl.sTrig b k d ≤ s ∧ s < pl.sTrig b (k + 1) d
          ∧ IsPreLossBlock pl la W_cut W_rx W_own_lp b K_start s d := by
  classical
  intro Qk Qk1
  refine ⟨?_, ?_⟩
  · have h1 := Finset.card_sdiff_add_card_inter Qk1 Qk
    have h2 : (Qk1 ∩ Qk).card ≤ Qk.card := Finset.card_le_card Finset.inter_subset_right
    omega
  · intro s hs
    obtain ⟨hs1, hns0⟩ := Finset.mem_sdiff.1 hs
    obtain ⟨hsA1, hloss⟩ := Finset.mem_filter.1 hs1
    have hnsA0 : s ∉ QAlive pl w la b d (pl.z0 b d + k) := fun h =>
      hns0 (Finset.mem_filter.2 ⟨h, hloss⟩)
    have hadd : pl.z0 b d + (k + 1) = (pl.z0 b d + k) + 1 := by ring
    rw [hadd] at hsA1
    have hst := QAlive_sdiff_subset_sTrig pl htick hd (pl.z0 b d + k)
      (Finset.mem_sdiff.2 ⟨hsA1, hnsA0⟩)
    have h1 : pl.z0 b d + k - pl.z0 b d = k := by ring
    have h2 : pl.z0 b d + k + 1 - pl.z0 b d = k + 1 := by ring
    rw [h1, h2] at hst
    exact ⟨Finset.mem_range.1 (Finset.mem_filter.1 hsA1).1, hst.1, hst.2, hloss⟩

/-- Helper: `retx_clean_arrives_before` in `RunArqDrainRunPiece1Pre` (same proof as
`RunArqDrainWifiSlack`). -/
private theorem retx_clean_arrives_before_p1 [Countable H] {m : Told H R} {f : Member m}
    {p : ProtocolParams ℝ} {j : H} {w : World H R} {la : ℕ+} {d : Draw H R}
    (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d) {n l s : ℕ} {msg : Msg H R ℝ}
    (hget : (sendsAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la n m.sender)[l]?
      = some (j, msg, codedSendOf p.fecK (ToldConfig.ofTold m).capBlock
          (some (s / (p.fecK : ℕ), s % (p.fecK : ℕ)))))
    (hnlost : ¬ d.lost f m.sender j
      ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n)
      (numberAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la m.sender j n l))
    {t_dead : Time}
    (hobs_lt : d.observed f m.sender j
      ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n)
      (numberAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la m.sender j n l) < t_dead) :
    let cfg := ToldConfig.ofTold m
    ∃ n_a, (adaptiveCodedSolution cfg p).eventTime w la n_a < t_dead
      ∧ Finset.Ico (s * cfg.capBlock) ((s + 1) * cfg.capBlock)
          ⊆ ((adaptiveCodedSolution cfg p).states w la (n_a + 1)).held j := by
  let cfg := ToldConfig.ofTold m
  have hdel : w.network.deliver m.sender j ((adaptiveCodedSolution cfg p).eventTime w la n)
      (((adaptiveCodedSolution cfg p).states w la n).sentCount m.sender j
        + countTo (sendsAt (adaptiveCodedSolution cfg p) w la n m.sender) l j)
      = some (d.observed f m.sender j ((adaptiveCodedSolution cfg p).eventTime w la n)
          (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n l)) := by
    rw [hR.deliver]; unfold Draw.delivery
    have hnl' : ¬ d.lost f m.sender j ((adaptiveCodedSolution cfg p).eventTime w la n)
        (((adaptiveCodedSolution cfg p).states w la n).sentCount m.sender j
          + countTo (sendsAt (adaptiveCodedSolution cfg p) w la n m.sender) l j) := hnlost
    simp only [hnl', ↓reduceIte]; rfl
  obtain ⟨msg_in, hmsg_in, hmsg_arr, -, hmsg_dest, hmsg_cont⟩ :=
    inFlight_of_sendsAt (adaptiveCodedSolution cfg p) w la hget hdel
  have hneeds : (fecGroup p.fecK cfg.capBlock (s / (p.fecK : ℕ))).needs (s % (p.fecK : ℕ))
      ⊆ ((adaptiveCodedSolution cfg p).states w la (n + 1)).held m.sender :=
    symbol_needs_held cfg p w la hR.sender hR.first n (List.mem_of_getElem? hget)
  have hauth : (CodedSend.fec (fecGroup p.fecK cfg.capBlock (s / (p.fecK : ℕ)))
      (s % (p.fecK : ℕ))).authorize
      (((adaptiveCodedSolution cfg p).states w la (n + 1)).held m.sender)
      = .fec (fecGroup p.fecK cfg.capBlock (s / (p.fecK : ℕ))) (s % (p.fecK : ℕ)) := by
    unfold CodedSend.authorize; simp only [hneeds, ↓reduceIte]
  dsimp only at hmsg_cont; dsimp only [codedSendOf] at hmsg_cont; rw [hauth] at hmsg_cont
  obtain ⟨n_a, q_a, -, he_a, hq_a, ht_a⟩ :=
    inFlight_handled (adaptiveCodedSolution cfg p) w la hR.passes hmsg_in
  have hsub := codedState_blockFrames_subset_held_of_arrival (adaptiveCodedSolution cfg p) w la
    p.fecK cfg.capBlock s n_a q_a msg_in (s % (p.fecK : ℕ)) he_a hq_a
    (congrArg Prod.snd hmsg_cont) (Or.inl rfl) (N := n_a + 1) le_rfl
  rw [hmsg_dest] at hsub
  exact ⟨n_a, by linarith, hsub⟩

/-- Number of negative `3*tick/4` sender-clock windows covering `[u_{-m} - W_cd_pre, u_0)`. -/
def qPreSlackCount {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) (nTicks : ℕ) : ℕ :=
  Nat.ceil (Real.exp m.clockTolerance * ((nTicks : ℝ) * pl.tickHi + W_cd_pre m p)
    / (3 * p.tick / 4)) + 1

open Classical in
/-- **Zero-remainder clean-tick `QLoss` Lindley step (`qLoss_lindley_step`):**
at a clean paced pre-`0` tick `k ∈ [-K_start, 0)`, passes `b' := min b (pl.sTrig b k d)` into
`retx_batch_ge_min_offCooldown` so `S ⊆ QAlive(z_0 + k) = QLoss(k)` identically (eliminating
`S \ (Ak ∪ W_emit)` completely!), and maps every failed `W_emit ∪ C_hit` retx injectively into
negative windows `q ∈ Ico (-qPreSlackCount pl (-k).toNat) 0` with `EvWJitPre sp la b q l d`. -/
theorem qLoss_lindley_step [Countable H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} (sp : WifiSlackParams pl) (cp : WifiConsParams pl)
    (su : WifiRunSetup m f p j) {w : World H R} {la : ℕ+} {b K_start : ℕ} {d : Draw H R}
    (hB : Builds m f d w) (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (htame_ms0 : GenerativeWorld.Tame (d.mediumStorm m.sender))
    (htame_cs : GenerativeWorld.Tame d.channelStorm)
    (hcms : f.stormCoupling m.sender j ≤ 1) (hcch : f.channelCoupling m.sender j ≤ 1)
    (hblk_trig : blkHi m + f.roundTrip m.sender j ≤ pl.D_trig)
    (hτ_trig : pl.τ_can ≤ pl.D_trig)
    (hjit : GoodBusyJit pl sp.W_rx sp.W_own_lp b K_start d)
    {k : ℤ} (hk_lt0 : k < 0)
    (hclean : IsCleanTickPreSlack sp cp la b k d)
    {n_fb m_k ep : ℕ} {miss : List ℕ} {stats : List (Fin R × SpeakerStats)}
    {cs : CodedSend} {br : Finset ℕ} {stp : ℝ}
    (hfb_time : (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la n_fb
      = pl.gridTime b k d)
    (hmiss_eq : miss = (hostAt (ToldConfig.ofTold m) p w la n_fb j).missing)
    (hcan_tr : CanSend (ToldConfig.ofTold m) p w la j (pl.sTrig b k d))
    (hnlost_tr : ¬ d.lost f m.sender j (w.source.handed (pl.sTrig b k d))
      (handoverNumber f p la j (pl.sTrig b k d) d))
    (harr_tr : d.observed f m.sender j (w.source.handed (pl.sTrig b k d))
      (handoverNumber f p la j (pl.sTrig b k d) d) < pl.gridTime b k d)
    (hat : HandlesAt (adaptiveCodedSolution (ToldConfig.ofTold m) p) w la m_k m.sender
      (.received j (.feedback ep miss stats, cs) br stp))
    (hm_lo : pl.gridTime b k d ≤ (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la m_k)
    (hm_hi : (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la m_k
      ≤ pl.gridTime b k d + d.split j m.sender * f.roundTrip j m.sender + sp.D_rev_jit_pre)
    (hm_hi_rev : (adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la m_k
      ≤ pl.gridTime b k d + pl.D_rev)
    (hpaced : arqPaced p (hostAt (ToldConfig.ofTold m) p w la m_k m.sender) j
      ((w.clock m.sender).read ((adaptiveCodedSolution (ToldConfig.ofTold m) p).eventTime w la m_k))
        = true) :
    let Qk := QLoss pl w la sp.W_cut sp.W_rx sp.W_own_lp b K_start d k
    let Qk1 := QLoss pl w la sp.W_cut sp.W_rx sp.W_own_lp b K_start d (k + 1)
    let W_k := ∑ q ∈ (Finset.Ico (-(qPreSlackCount pl (-k).toNat : ℤ)) 0).filter (fun q =>
        pl.gridTime b k d - W_cd_pre m p - t34 m p ≤ tWHi pl b q d
        ∧ tWLo pl b q d ≤ pl.gridTime b k d + pl.D_rev),
      ((Finset.range p.arqBatchCap).filter fun l => EvWJitPre sp la b q l d).card
    Qk1.card ≤ (Qk.card - p.arqBatchCap) + (Qk1 \ Qk).card + W_k := by
  intro Qk Qk1 W_k
  let cfg := ToldConfig.ofTold m
  have hd := hR.regular
  have hsh := hR.shaped
  have hcb_pos : 0 < cfg.capBlock := (capBlock_ofTold m) ▸ m.devBlockSize_pos none
  have hAk_eq : QAlive pl w la b d (pl.z0 b d + k) = Qk :=
    QAlive_eq_QLoss_of_cleanPre sp cp su hB hR htame_ms0 htame_cs hcms hcch hblk_trig hτ_trig
      hjit hk_lt0.le hclean
  set Ak := QAlive pl w la b d (pl.z0 b d + k)
  set Ak1 := QAlive pl w la b d (pl.z0 b d + k + 1)
  have hQk1_sub : Qk1 ⊆ Ak1 := by
    intro s hs; have := (Finset.mem_filter.1 hs).1
    rwa [show pl.z0 b d + (k + 1) = pl.z0 b d + k + 1 by ring] at this
  set uk := pl.gridTime b k d
  set uk1 := pl.gridTime b (k + 1) d
  set tm := (adaptiveCodedSolution cfg p).eventTime w la m_k
  set st := hostAt cfg p w la m_k cfg.sender
  set now := (w.clock cfg.sender).read tm
  have huk_step : pl.tickLo ≤ uk1 - uk := by
    have h1 := (pl.gridTime_diff_bounds su.htick hd b (k₁ := k) (k₂ := k + 1) (by omega)).1
    have hsub : (((k + 1) - k : ℤ) : ℝ) = 1 := by push_cast; ring
    rw [hsub, one_mul] at h1; exact h1
  have huk1_eq : d.timeOfM f j (((pl.z0 b d + k + 1 : ℤ) : ℝ) * p.tick) = uk1 := by
    dsimp only [uk1]; unfold WifiArqPlan.gridTime; congr 2; push_cast; ring
  have htm_lt_uk1 : tm < uk1 := by linarith [sp.hD_rev_lt_tickLo]
  -- 1. Trigger `sTrig b k d` arrived before `n_fb`, giving `rxMax(n_fb) = some M_fb`.
  obtain ⟨n_s, l_s, _, _, _, _, -, hget_s, ht_s, hnum_s⟩ :=
    handoverNumber_spec_cs hR su.hj_rem hcan_tr
  have hdel_s : w.network.deliver m.sender j ((adaptiveCodedSolution cfg p).eventTime w la n_s)
      (((adaptiveCodedSolution cfg p).states w la n_s).sentCount m.sender j
        + countTo (sendsAt (adaptiveCodedSolution cfg p) w la n_s m.sender) l_s j)
      = some (d.observed f m.sender j (w.source.handed (pl.sTrig b k d))
          (handoverNumber f p la j (pl.sTrig b k d) d)) := by
    rw [ht_s, hR.deliver]
    have : ((adaptiveCodedSolution cfg p).states w la n_s).sentCount m.sender j
        + countTo (sendsAt (adaptiveCodedSolution cfg p) w la n_s m.sender) l_s j
        = handoverNumber f p la j (pl.sTrig b k d) d := hnum_s.symm
    rw [this]; unfold Draw.delivery; simp only [hnlost_tr, ↓reduceIte]
  obtain ⟨msg_s, hmsg_in, hmsg_arr, -, hmsg_dest, hmsg_cont⟩ :=
    inFlight_of_sendsAt (adaptiveCodedSolution cfg p) w la hget_s hdel_s
  have hauth_s : (CodedSend.fec (fecGroup p.fecK cfg.capBlock (pl.sTrig b k d / (p.fecK : ℕ)))
      (pl.sTrig b k d % (p.fecK : ℕ))).authorize
      (((adaptiveCodedSolution cfg p).states w la (n_s + 1)).held m.sender)
      = .fec (fecGroup p.fecK cfg.capBlock (pl.sTrig b k d / (p.fecK : ℕ)))
          (pl.sTrig b k d % (p.fecK : ℕ)) := by
    have hneeds : (fecGroup p.fecK cfg.capBlock (pl.sTrig b k d / (p.fecK : ℕ))).needs
        (pl.sTrig b k d % (p.fecK : ℕ))
        ⊆ ((adaptiveCodedSolution cfg p).states w la (n_s + 1)).held m.sender :=
      symbol_needs_held cfg p w la hR.sender hR.first n_s (List.mem_of_getElem? hget_s)
    unfold CodedSend.authorize; simp only [hneeds, ↓reduceIte]
  rw [hauth_s] at hmsg_cont
  obtain ⟨n_a, q_a, -, he_a, hq_a, ht_a⟩ :=
    inFlight_handled (adaptiveCodedSolution cfg p) w la hR.passes hmsg_in
  have hna_lt_fb : n_a < n_fb := by
    by_contra hge
    have := CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la (not_lt.1 hge)
    linarith
  obtain ⟨br_a, stp_a, hat_a, hbr_a⟩ :=
    handlesAt_of_arrival (adaptiveCodedSolution cfg p) w la he_a hq_a
  rw [hmsg_dest, hmsg_cont] at hat_a
  have hst_br : pl.sTrig b k d * cfg.capBlock ∈ br_a :=
    hbr_a p.fecK cfg.capBlock (pl.sTrig b k d) hcb_pos (by rw [hmsg_cont])
  obtain ⟨M_fb, hM_fb, hM_ge⟩ :=
    (receiver_not_missing_of_brought cfg p w la su.hj hcb_pos hat_a hst_br n_fb hna_lt_fb).1
  -- 2. Pass `b' := min b (pl.sTrig b k d)` into `retx_batch_ge_min_offCooldown` so `S ⊆ Ak`!
  set b' : ℕ := min b (pl.sTrig b k d)
  let elig : Finset ℕ := miss.toFinset.filter fun s => s < b' ∧
    ∃ e ∈ st.cache, e.1 = s ∧ now - e.2.2.1 ≤ p.maxLat
  let offElig : Finset ℕ := elig.filter fun s =>
    onRetxCooldown p.retxCooldown (st.lastRetx j) now s = false
  have hAk_sub_elig : Ak1 ∩ Ak ⊆ elig := by
    intro s hs
    obtain ⟨hs1, hs0⟩ := Finset.mem_inter.1 hs
    obtain ⟨hrng, hst_s, -, -, -⟩ := Finset.mem_filter.1 hs0
    obtain ⟨-, -, hnh1, hrx1, ⟨n_f, hnf_ge, e, he_mem, he1, hlat_f⟩⟩ := Finset.mem_filter.1 hs1
    have hs_lt : s < b := Finset.mem_range.1 hrng
    have hk_sub : pl.z0 b d + k - pl.z0 b d = k := by ring
    rw [hk_sub] at hst_s
    have hfb_lt_uk1 : (adaptiveCodedSolution cfg p).eventTime w la n_fb < uk1 := by
      rw [hfb_time]; linarith [mul_pos (Real.exp_pos (-m.clockTolerance)) su.htick]
    have hM_lt : M_fb < s + (p.cacheCap - 1) :=
      hrx1 n_fb (by rw [huk1_eq]; exact hfb_lt_uk1) M_fb hM_fb
    have hnh_fb : ¬ Finset.Ico (s * cfg.capBlock) ((s + 1) * cfg.capBlock)
        ⊆ ((adaptiveCodedSolution cfg p).states w la n_fb).held j := fun hsub => by
      refine hnh1 fun x hx => ⟨n_fb, by rw [huk1_eq]; exact hfb_lt_uk1, ?_⟩
      exact codedSolution_held_mono (adaptiveCodedSolution cfg p) w la j
        (Nat.le_succ n_fb) (hsub hx)
    have hs_miss_fb : s ∈ (hostAt cfg p w la n_fb j).missing :=
      mem_missing_of_not_held cfg p w la n_fb su.hj (Nat.sub_le _ _)
        (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => le_rfl) hM_fb (by omega) hM_lt hnh_fb
    have hm_le_nf : m_k ≤ n_f := by
      by_contra hgt; push Not at hgt
      have h1 := CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la hgt.le
      rw [huk1_eq] at hnf_ge; linarith
    have hhand_lt_tm : w.source.handed s < tm := by
      have h1 : w.source.handed s ≤ w.source.handed (pl.sTrig b k d) := by
        rw [hR.handed s, hR.handed (pl.sTrig b k d)]
        exact backlogM_add_mono (hsh.hostPaused_monotone m.sender)
          (hsh.hostPaused_right m.sender) (hd.hostPaused_tame m.sender) (fifoMax_mono _ hst_s.le)
      have h2 := observed_ge_split hd m.sender j (w.source.handed (pl.sTrig b k d))
        (handoverNumber f p la j (pl.sTrig b k d) d)
      have hsp := mul_nonneg (hd.split_mem m.sender j).1.le (f.roundTrip_pos m.sender j).le
      linarith
    have he_mk : e ∈ st.cache :=
      mem_sender_cache_earlier_of_mem cfg p w la hR.sender hm_le_nf hhand_lt_tm he_mem he1
    have hread_le : now ≤ (w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n_f)
        := (w.clock m.sender).strictMono.monotone
          (CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la hm_le_nf)
    exact Finset.mem_filter.2 ⟨List.mem_toFinset.2 (hmiss_eq.symm ▸ hs_miss_fb),
      lt_min hs_lt hst_s, ⟨e, he_mk, he1, by linarith⟩⟩
  obtain ⟨S, hS_ge, hS_le, hS_spec⟩ := retx_batch_ge_min_offCooldown cfg p su.htick su.hpace_win
    w la su.hmsg_retx su.hfr_retx su.hcap_big (b := b') hat hpaced
  have hS_sub_Ak : S ⊆ Ak := by
    intro s hs
    obtain ⟨hs_lt_b', hs_miss, hs_cache, -, -, -⟩ := hS_spec s hs
    have hs_lt_b : s < b := lt_of_lt_of_le hs_lt_b' (min_le_left _ _)
    have hs_lt_st : s < pl.sTrig b k d := lt_of_lt_of_le hs_lt_b' (min_le_right _ _)
    have hs_miss_fb : s ∈ (hostAt cfg p w la n_fb j).missing := hmiss_eq ▸ hs_miss
    have hnot_held_fb := mem_missing_imp_not_held_step cfg p w la hR.sender hcb_pos su.hj n_fb
      hs_miss_fb
    obtain ⟨M', hM', -, hM'_lt⟩ := missing_within_nonSender cfg p w la su.hj n_fb s hs_miss_fb
    have huk_eq : d.timeOfM f j (((pl.z0 b d + k : ℤ) : ℝ) * p.tick) = uk := rfl
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 hs_lt_b,
      by rwa [show pl.z0 b d + k - pl.z0 b d = k by ring], ?_, ?_,
      ⟨m_k, by rw [huk_eq]; exact hm_lo, hs_cache⟩⟩
    · intro hheld
      refine hnot_held_fb fun x hx => ?_
      obtain ⟨n', ht', hh'⟩ := hheld x hx
      have hlt_fb : n' < n_fb := by
        by_contra hge
        have := CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la (not_lt.1 hge)
        rw [hfb_time] at this; rw [huk_eq] at ht'; linarith
      exact codedSolution_held_mono (adaptiveCodedSolution cfg p) w la j
        (Nat.succ_le_of_lt hlt_fb) hh'
    · intro n' hn' M₀ hM₀
      have hlt_fb : n' < n_fb := by
        by_contra hge
        have := CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la (not_lt.1 hge)
        rw [hfb_time] at this; rw [huk_eq] at hn'; linarith
      obtain ⟨M₂, hM₂, hle_M⟩ := rxMax_mono_nonSender cfg p w la su.hj hlt_fb.le hM₀
      rw [hM'] at hM₂; cases hM₂; omega
  let W_emit : Finset ℕ := S.filter fun s =>
    ∃ l msg, (sendsAt (adaptiveCodedSolution cfg p) w la m_k m.sender)[l]?
      = some (j, msg, codedSendOf p.fecK cfg.capBlock
          (some (s / (p.fecK : ℕ), s % (p.fecK : ℕ))))
      ∧ msg.lane = .audioRetx
      ∧ (d.lost f m.sender j tm (numberAt (adaptiveCodedSolution cfg p) w la m.sender j m_k l)
          ∨ uk1 ≤ d.observed f m.sender j tm
              (numberAt (adaptiveCodedSolution cfg p) w la m.sender j m_k l))
  let C_hit : Finset ℕ := (Ak1 ∩ Ak).filter fun s =>
    onRetxCooldown p.retxCooldown (st.lastRetx j) now s = true
  have hS_clean_not_Q : ∀ s ∈ S \ W_emit, s ∉ Ak1 := by
    intro s hs hsQ
    obtain ⟨hsS, hs_notW⟩ := Finset.mem_sdiff.1 hs
    obtain ⟨-, -, -, -, -, msg, hsend⟩ := hS_spec s hsS
    obtain ⟨l, hget⟩ := List.mem_iff_getElem?.1 hsend
    have hlane := feedback_send_imp_audioRetx cfg p w la hat hsend
    have hnot_fail : ¬ (d.lost f m.sender j tm
        (numberAt (adaptiveCodedSolution cfg p) w la m.sender j m_k l)
        ∨ uk1 ≤ d.observed f m.sender j tm
            (numberAt (adaptiveCodedSolution cfg p) w la m.sender j m_k l)) := fun hf =>
      hs_notW (Finset.mem_filter.2 ⟨hsS, l, msg, hget, hlane, hf⟩)
    push Not at hnot_fail
    obtain ⟨n_a', hna'_lt, hsub_a'⟩ := retx_clean_arrives_before_p1 hR hget hnot_fail.1 hnot_fail.2
    exact (Finset.mem_filter.1 hsQ).2.2.1 fun x hx =>
      ⟨n_a', by rw [huk1_eq]; exact hna'_lt, hsub_a' hx⟩
  -- 3. Pure `Finset.card` zero-remainder step: `(Ak1 ∩ Ak).card ≤ (Ak.card - B) + W_emit + C_hit`!
  have hcard_inter : (Ak1 ∩ Ak).card ≤ (Ak.card - p.arqBatchCap) + W_emit.card + C_hit.card := by
    let E_off : Finset ℕ := (Ak1 ∩ Ak).filter fun s =>
      onRetxCooldown p.retxCooldown (st.lastRetx j) now s = false
    have hpart : (Ak1 ∩ Ak).card = E_off.card + C_hit.card := by
      have h1 := Finset.card_filter_add_card_filter_not (s := Ak1 ∩ Ak)
        (p := fun s => onRetxCooldown p.retxCooldown (st.lastRetx j) now s = true)
      have h2 : ((Ak1 ∩ Ak).filter fun s =>
          ¬ onRetxCooldown p.retxCooldown (st.lastRetx j) now s = true) = E_off := by
        ext s; simp only [Finset.mem_filter, E_off, Bool.not_eq_true]
      rw [h2] at h1; dsimp only [C_hit]; omega
    have hE_sub_off : E_off ⊆ offElig := fun s hs =>
      Finset.mem_filter.2 ⟨hAk_sub_elig (Finset.mem_filter.1 hs).1, (Finset.mem_filter.1 hs).2⟩
    have hS_sub_off : S ⊆ offElig := fun s hs => by
      obtain ⟨hlt, hsm, hsc, -, hcool, -⟩ := hS_spec s hs
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨List.mem_toFinset.2 hsm, hlt, hsc⟩, hcool⟩
    by_cases hoff_lt : offElig.card < p.arqBatchCap
    · have hS_eq : S = offElig :=
        Finset.eq_of_subset_of_card_le hS_sub_off
          (by rw [min_eq_right hoff_lt.le] at hS_ge; exact hS_ge)
      have hE_sub_W : E_off ⊆ W_emit := fun s hs => by
        by_contra hnW
        exact hS_clean_not_Q s (Finset.mem_sdiff.2 ⟨hS_eq ▸ hE_sub_off hs, hnW⟩)
          (Finset.mem_inter.1 (Finset.mem_filter.1 hs).1).1
      have := Finset.card_le_card hE_sub_W; omega
    · push Not at hoff_lt
      have hS_eq_B : S.card = p.arqBatchCap := by rw [min_eq_left hoff_lt] at hS_ge; omega
      have hdisj : Disjoint (Ak1 ∩ Ak) (S \ W_emit) := Finset.disjoint_left.2 fun s hs1 hs2 =>
        hS_clean_not_Q s hs2 (Finset.mem_inter.1 hs1).1
      have hunion_sub : (Ak1 ∩ Ak) ∪ (S \ W_emit) ⊆ Ak := by
        intro s hs; rcases Finset.mem_union.1 hs with h1 | h1
        · exact (Finset.mem_inter.1 h1).2
        · exact hS_sub_Ak (Finset.mem_sdiff.1 h1).1
      have hcu := Finset.card_union_of_disjoint hdisj
      have hcle := Finset.card_le_card hunion_sub
      have hSW : S.card ≤ (S \ W_emit).card + W_emit.card := by
        have hsub : S ⊆ (S \ W_emit) ∪ W_emit := fun s hs => by
          by_cases h : s ∈ W_emit
          · exact Finset.mem_union_right _ h
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hs, h⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega
  -- 4. Map `W_emit ∪ C_hit` injectively into `(q, l)` windows satisfying `EvWJitPre`!
  -- First obtain the exact drop/jitter witness `(n_s, l_s)` for every `s ∈ W_emit ∪ C_hit`.
  have hdisj_WC : Disjoint W_emit C_hit := Finset.disjoint_left.2 fun s hW hC => by
    have hcool_f := (hS_spec s (Finset.mem_filter.1 hW).1).2.2.2.2.1
    have hcool_t := (Finset.mem_filter.1 hC).2
    rw [hcool_f] at hcool_t; cases hcool_t
  have hfail_spec : ∀ s ∈ W_emit ∪ C_hit, ∃ n_s ≤ m_k, ∃ l msg,
      uk - W_cd_pre m p ≤ (adaptiveCodedSolution cfg p).eventTime w la n_s
      ∧ (adaptiveCodedSolution cfg p).eventTime w la n_s ≤ uk + pl.D_rev
      ∧ (sendsAt (adaptiveCodedSolution cfg p) w la n_s m.sender)[l]?
          = some (j, msg, codedSendOf p.fecK cfg.capBlock
              (some (s / (p.fecK : ℕ), s % (p.fecK : ℕ))))
      ∧ msg.lane = .audioRetx
      ∧ (d.dropped m.sender j
            (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n_s l) = true
          ∨ ∃ t_rx, (adaptiveCodedSolution cfg p).eventTime w la n_s ≤ t_rx
              ∧ t_rx ≤ (adaptiveCodedSolution cfg p).eventTime w la n_s
                  + f.roundTrip m.sender j + sp.D_fwd_jit_pre
              ∧ sp.D_fwd_jit_pre
                  < d.txJitter m.sender ((adaptiveCodedSolution cfg p).eventTime w la n_s)
                    + d.jitter m.sender j ((adaptiveCodedSolution cfg p).eventTime w la n_s)
                    + d.rxJitter j t_rx
                    + d.pktJitter m.sender j
                        (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n_s l)) := by
    intro s hs
    have hW_pre_nn : 0 ≤ W_pre_lo sp :=
      le_trans sp.hW_cut_nn (le_trans (le_max_right _ _) (le_max_left _ _))
    have hcd_nn : 0 ≤ W_cd_pre m p := mul_nonneg (Real.exp_pos _).le su.hcd_pos.le
    have hswap := hsh.split_swap m.sender j
    have hrtt_sym := f.roundTrip_symm m.sender j
    have hmul_sum : d.split j m.sender * f.roundTrip j m.sender
        + d.split m.sender j * f.roundTrip m.sender j = f.roundTrip m.sender j := by
      rw [← hrtt_sym]
      calc d.split j m.sender * f.roundTrip m.sender j
            + d.split m.sender j * f.roundTrip m.sender j
          = (d.split m.sender j + d.split j m.sender) * f.roundTrip m.sender j := by ring
        _ = f.roundTrip m.sender j := by rw [hswap, one_mul]
    have hsp_le : d.split m.sender j * f.roundTrip m.sender j ≤ f.roundTrip m.sender j := by
      nlinarith [(hd.split_mem m.sender j).2, (f.roundTrip_pos m.sender j).le]
    have hsp0 := mul_nonneg (hd.split_mem m.sender j).1.le (f.roundTrip_pos m.sender j).le
    have ht34_lt : Real.exp (-m.clockTolerance) * (3 * p.tick / 4) ≤ pl.tickLo := by
      unfold WifiArqPlan.tickLo; nlinarith [Real.exp_pos (-m.clockTolerance), su.htick]
    rcases Finset.mem_union.1 hs with hW | hC
    · obtain ⟨-, l, msg, hget, hlane, hfail⟩ := Finset.mem_filter.1 hW
      have hfep_m : FwdEpFree f j d tm := hclean.1 tm (by linarith) hm_hi_rev
      set t_dead := min uk1 (uk + pl.D_rev + pl.D_fwd)
      have htdead_gt : tm + d.split m.sender j * f.roundTrip m.sender j + sp.D_fwd_jit_pre < t_dead
          := lt_min (by linarith [sp.hpre_rtt_fit]) (by linarith [sp.hD_fwd_pre_le])
      have hhpj_m : ∀ x, t_dead - pl.Δ ≤ x → x ≤ t_dead → backlogM (d.hostPaused j) x = 0 :=
        fun x hx1 hx2 => by
          refine hclean.2.2.2.1 x ?_ (hx2.trans (min_le_right _ _))
          have h1 : pl.Δ ≤ max (max pl.Δ (W_pre_lo sp)) (t34 m p + cp.B_st) :=
            le_trans (le_max_left _ _) (le_max_left _ _)
          have htd_ge : uk ≤ t_dead := le_min
            (by linarith [mul_pos (Real.exp_pos (-m.clockTolerance)) su.htick])
            (by linarith [pl.hD_rev, pl.hD_fwd])
          linarith
      obtain ⟨-, -, hlost_iff, harr_eq, hrch_eq⟩ := fwd_clean_delivery hsh hfep_m
        (numberAt (adaptiveCodedSolution cfg p) w la m.sender j m_k l)
      refine ⟨m_k, le_rfl, l, msg, by linarith, hm_hi_rev, hget, hlane, ?_⟩
      by_cases hdrop : d.dropped m.sender j
          (numberAt (adaptiveCodedSolution cfg p) w la m.sender j m_k l) = true
      · exact Or.inl hdrop
      · right
        have hnlost : ¬ d.lost f m.sender j tm
            (numberAt (adaptiveCodedSolution cfg p) w la m.sender j m_k l) := by
          rw [hlost_iff]; exact hdrop
        have hobs_ge : t_dead ≤ d.observed f m.sender j tm
            (numberAt (adaptiveCodedSolution cfg p) w la m.sender j m_k l) :=
          (min_le_left _ _).trans (hfail.resolve_left hnlost)
        have hrch_ge : t_dead ≤ d.reaches f m.sender j tm
            (numberAt (adaptiveCodedSolution cfg p) w la m.sender j m_k l) := by
          by_contra hlt; push Not at hlt
          have hobs_eq : d.observed f m.sender j tm
                (numberAt (adaptiveCodedSolution cfg p) w la m.sender j m_k l)
              = d.reaches f m.sender j tm
                  (numberAt (adaptiveCodedSolution cfg p) w la m.sender j m_k l)
                + backlogM (d.hostPaused j) (d.reaches f m.sender j tm
                  (numberAt (adaptiveCodedSolution cfg p) w la m.sender j m_k l)) := by
            unfold Draw.observed
            rw [backlog_eq_backlogM (hsh.hostPaused_monotone j) (hsh.hostPaused_right j)]
          obtain ⟨x, hx1, hx2, hpx⟩ := exists_backlogM_pos_in_Icc_of_add_gt
            (hsh.hostPaused_monotone j) (hsh.hostPaused_right j) (hd.hostPaused_tame j)
            (L_cut := t_dead - pl.Δ) (R_cut := t_dead) (by linarith)
            (by linarith [pl.hΔ_pos]) hlt.le (by linarith [pl.hΔ_pos])
          linarith [hhpj_m x hx1 hx2]
        set arr := d.arrivesAtRx f m.sender j tm
          (numberAt (adaptiveCodedSolution cfg p) w la m.sender j m_k l)
        have htx0 : 0 ≤ d.txJitter m.sender tm := by
          unfold Draw.txJitter; exact hd.txJitter_nonneg m.sender _
        have hown0 : 0 ≤ d.jitter m.sender j tm := by
          unfold Draw.jitter; exact hd.jitter_nonneg m.sender j _
        have hpkt0 := hd.pktJitter_nonneg m.sender j
          (numberAt (adaptiveCodedSolution cfg p) w la m.sender j m_k l)
        by_cases harr_le : arr ≤ tm + f.roundTrip m.sender j + sp.D_fwd_jit_pre
        · exact ⟨arr, by linarith [harr_eq], harr_le,
            by dsimp only [arr] at *; linarith [harr_eq, hrch_eq]⟩
        · push Not at harr_le
          have hrx0 : 0 ≤ d.rxJitter j tm := by unfold Draw.rxJitter; exact hd.rxJitter_nonneg j _
          exact ⟨tm, le_rfl, by linarith [(f.roundTrip_pos m.sender j).le, sp.hD_fwd_jit_nn],
            by dsimp only [arr] at *; linarith [harr_eq]⟩
    · -- `s ∈ C_hit`: trace on-cooldown paced retx `n' < m_k` with `3*tick/4 ≤ now - read(n') ≤ cd`!
      obtain ⟨hsI, hcd_s⟩ := Finset.mem_filter.1 hC
      obtain ⟨e, he_mem, he_dec⟩ := List.any_eq_true.1 hcd_s
      obtain ⟨he1, hcd_dt⟩ := of_decide_eq_true he_dec
      rcases e with ⟨es, et⟩; dsimp only at he1 hcd_dt; subst es
      have hwin : 0 ≤ cfg.rateBound := by linarith [su.htick, su.hpace_win]
      have hinv := hostAt_lastRetx_inv cfg p su.htick su.hpace_win w la j su.hmsg_retx
        su.hfr_retx m_k
      obtain ⟨ts, -, hts_mem, hts_log, -⟩ := hinv.exists_ts
      have het_pace : et + 3 * p.tick / 4 ≤ (w.clock m.sender).read tm := by
        rcases hts_log et (hts_mem (s, et) he_mem) with ⟨y, hy, rfl⟩ | hold
        · have h1 := of_decide_eq_true (List.all_eq_true.1 (by exact hpaced) y hy)
          linarith
        · change et + cfg.rateBound < (w.clock m.sender).read tm at hold
          linarith [su.hpace_win]
      obtain ⟨n', hn'_lt, ep', miss', stats', cs', br', stp', hat', ht', -, A, _, L', haud,
        hlen, hlane_a⟩ :=
        mem_lastRetx_imp (cfg := cfg) (p := p) (w := w) (la := la) j s et m_k he_mem
      have hpaced' : arqPaced p (hostAt cfg p w la n' cfg.sender) j et = true := by
        by_contra hnp
        have hpf := Bool.eq_false_iff.2 hnp
        have hnil : (handlerOutcome cfg p cfg.sender (hostAt cfg p w la n' cfg.sender)
            ⟨et, .received j (.feedback ep' miss' stats') (br'.sort (· ≤ ·)) stp'⟩).audio = [] := by
          unfold handlerOutcome stepReceived; dsimp only; rw [ite_eq_left rfl]
          set st0 := if (hostAt cfg p w la n' cfg.sender).ticking then
            hostAt cfg p w la n' cfg.sender
            else { hostAt cfg p w la n' cfg.sender with epochStart := et }
          set st1 : HostState H R ℝ :=
            { st0 with held := addHeld p.cacheCap st0.held (br'.sort (· ≤ ·)) }
          have hp1 : arqPaced p st1 j et = false := by
            have : st1.log .audioRetx j = (hostAt cfg p w la n' cfg.sender).log .audioRetx j := by
              dsimp only [st1, st0]; split_ifs <;> rfl
            unfold arqPaced; rw [this]; exact hpf
          rw [receiveFeedback_audio, hp1]; rfl
        rw [hnil] at haud; exact absurd (congrArg List.length haud) (by simp)
      have hlen_lt : A.length + 1 ≤ p.arqBatchCap := by
        have hspec := foldl_retransmissionStep_spec cfg p (hostAt cfg p w la n' cfg.sender) j et
          (retransmissionQueue (hostAt cfg p w la n' cfg.sender) j miss')
          ([], (hostAt cfg p w la n' cfg.sender).lastRetx j) (Nat.zero_le _)
          (fun _ h => absurd h List.not_mem_nil)
        have haud_len : (handlerOutcome cfg p cfg.sender (hostAt cfg p w la n' cfg.sender)
            ⟨et, .received j (.feedback ep' miss' stats') (br'.sort (· ≤ ·)) stp'⟩).audio.length
            ≤ p.arqBatchCap := by
          set st0 := if (hostAt cfg p w la n' cfg.sender).ticking then
            hostAt cfg p w la n' cfg.sender
            else { hostAt cfg p w la n' cfg.sender with epochStart := et }
          set st1 : HostState H R ℝ :=
            { st0 with held := addHeld p.cacheCap st0.held (br'.sort (· ≤ ·)) }
          have hp1 : arqPaced p st1 j et = true := by
            dsimp only [st1, st0]; split_ifs <;> exact hpaced'
          have hlr1 : st1.lastRetx j = (hostAt cfg p w la n' cfg.sender).lastRetx j := by
            dsimp only [st1, st0]; split_ifs <;> rfl
          have hstep1 : retransmissionStep cfg p st1 j et
              = retransmissionStep cfg p (hostAt cfg p w la n' cfg.sender) j et := by
            dsimp only [st1, st0]; split_ifs <;> rfl
          have hq1 : retransmissionQueue st1 j miss'
              = retransmissionQueue (hostAt cfg p w la n' cfg.sender) j miss' := by
            dsimp only [st1, st0]; split_ifs <;> rfl
          have heq_a : (handlerOutcome cfg p cfg.sender (hostAt cfg p w la n' cfg.sender)
              ⟨et, .received j (.feedback ep' miss' stats') (br'.sort (· ≤ ·)) stp'⟩).audio
              = ((retransmissionQueue (hostAt cfg p w la n' cfg.sender) j miss').foldl
                  (retransmissionStep cfg p (hostAt cfg p w la n' cfg.sender) j et)
                  ([], (hostAt cfg p w la n' cfg.sender).lastRetx j)).1 := by
            unfold handlerOutcome stepReceived; dsimp only; rw [ite_eq_left rfl]
            rw [receiveFeedback_audio, hp1, ite_eq_left rfl, hq1, hstep1, hlr1]
          rw [heq_a]; exact hspec.1
        rw [haud] at haud_len
        simp only [List.length_append, List.length_singleton] at haud_len; omega
      have hroom_sub : HasRoom cfg p (hostAt cfg p w la n' cfg.sender).log et .audioRetx j
          (answersBefore cfg p (hostAt cfg p w la n' cfg.sender) j et miss' s + 1)
          ((answersBefore cfg p (hostAt cfg p w la n' cfg.sender) j et miss' s + 1)
            * cfg.capBlock) := by
        rw [← hlen]
        exact always_hasRoom_audioRetx cfg p su.htick hwin w la j n' et hpaced' hlen_lt
          su.hmsg_retx su.hfr_retx
      obtain ⟨msg', hsend_step⟩ := retransmission_sent_of_answer_audio haud hlen hlane_a hroom_sub
      have hsend' : (j, msg', codedSendOf p.fecK cfg.capBlock
          (some (s / (p.fecK : ℕ), s % (p.fecK : ℕ))))
          ∈ sendsAt (adaptiveCodedSolution cfg p) w la n' cfg.sender := by
        rw [sendsAt_adaptive cfg p w la hat']
        refine List.mem_map.2 ⟨(j, msg', some (s / (p.fecK : ℕ), s % (p.fecK : ℕ))), ?_, rfl⟩
        have hto : toObs (.received (R := R) j (.feedback ep' miss' stats', cs') br' stp')
            = .received j (.feedback ep' miss' stats') (br'.sort (· ≤ ·)) stp' := rfl
        rwa [ht', hto]
      have hlane' := feedback_send_imp_audioRetx cfg p w la hat' hsend'
      obtain ⟨l, hget'⟩ := List.mem_iff_getElem?.1 hsend'
      set tn' := (adaptiveCodedSolution cfg p).eventTime w la n'
      have htn'_le_tm := CodedSolution.eventTime_mono (adaptiveCodedSolution cfg p) w la hn'_lt.le
      have hclk_lo := (WifiArqPlan.hostClock_diff_bounds (f := f) hd m.sender htn'_le_tm).1
      rw [← hR.clock, ← hR.clock] at hclk_lo
      have ht'_eq : (w.clock m.sender).read tn' = et := ht'
      have hdt_real_cd : tm - tn' ≤ W_cd_pre m p := by
        have hcd_le : (w.clock m.sender).read tm - (w.clock m.sender).read tn'
            ≤ p.retxCooldown := by
          rw [ht'_eq]; exact hcd_dt
        have hmul := mul_le_mul_of_nonneg_left (hclk_lo.trans hcd_le)
          (Real.exp_pos m.clockTolerance).le
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
        exact hmul
      have hclk_hi := (WifiArqPlan.hostClock_diff_bounds (f := f) hd m.sender htn'_le_tm).2
      rw [← hR.clock, ← hR.clock] at hclk_hi
      have hdt_real_lo : Real.exp (-m.clockTolerance) * (3 * p.tick / 4) ≤ tm - tn' := by
        have hpace_le : 3 * p.tick / 4
            ≤ (w.clock m.sender).read tm - (w.clock m.sender).read tn' := by
          rw [ht'_eq]; linarith [het_pace]
        have hmul := mul_le_mul_of_nonneg_left (hpace_le.trans hclk_hi)
          (Real.exp_pos (-m.clockTolerance)).le
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
        exact hmul
      have hfep_n' : FwdEpFree f j d tn' :=
        hclean.1 tn' (by have : W_cd_pre m p ≤ W_pre_lo sp := le_max_right _ _; linarith)
          (by linarith)
      have hhpj_uk : ∀ x, uk - pl.Δ ≤ x → x ≤ uk → backlogM (d.hostPaused j) x = 0 :=
        fun x hx1 hx2 => by
          refine hclean.2.2.2.1 x ?_ (by linarith [pl.hD_rev, pl.hD_fwd])
          have h1 : pl.Δ ≤ max (max pl.Δ (W_pre_lo sp)) (t34 m p + cp.B_st) :=
            le_trans (le_max_left _ _) (le_max_left _ _)
          linarith
      have hfail_n' : d.lost f m.sender j tn'
          (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n' l)
          ∨ uk ≤ d.observed f m.sender j tn'
              (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n' l) := by
        by_contra hok; push Not at hok
        obtain ⟨n_a', hna'_lt, hsub_a'⟩ := retx_clean_arrives_before_p1 hR hget' hok.1 hok.2
        have huk_eq : d.timeOfM f j (((pl.z0 b d + k : ℤ) : ℝ) * p.tick) = uk := rfl
        exact (Finset.mem_filter.1 (Finset.mem_inter.1 hsI).2).2.2.1 fun x hx =>
          ⟨n_a', by rw [huk_eq]; exact hna'_lt, hsub_a' hx⟩
      have hslack_n' : tn' + d.split m.sender j * f.roundTrip m.sender j + sp.D_fwd_jit_pre
          < uk := by
        linarith [sp.hpre_rtt_fit]
      obtain ⟨-, -, hlost_iff, harr_eq, hrch_eq⟩ := fwd_clean_delivery hsh hfep_n'
        (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n' l)
      refine ⟨n', hn'_lt.le, l, msg', by linarith, by linarith, hget', hlane', ?_⟩
      by_cases hdrop : d.dropped m.sender j
          (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n' l) = true
      · exact Or.inl hdrop
      · right
        have hnlost : ¬ d.lost f m.sender j tn'
            (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n' l) := by
          rw [hlost_iff]; exact hdrop
        have hobs_ge := hfail_n'.resolve_left hnlost
        have hrch_ge : uk ≤ d.reaches f m.sender j tn'
            (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n' l) := by
          by_contra hlt; push Not at hlt
          have hobs_eq : d.observed f m.sender j tn'
                (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n' l)
              = d.reaches f m.sender j tn'
                  (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n' l)
                + backlogM (d.hostPaused j) (d.reaches f m.sender j tn'
                  (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n' l)) := by
            unfold Draw.observed
            rw [backlog_eq_backlogM (hsh.hostPaused_monotone j) (hsh.hostPaused_right j)]
          obtain ⟨x, hx1, hx2, hpx⟩ := exists_backlogM_pos_in_Icc_of_add_gt
            (hsh.hostPaused_monotone j) (hsh.hostPaused_right j) (hd.hostPaused_tame j)
            (L_cut := uk - pl.Δ) (R_cut := uk) (by linarith)
            (by linarith [pl.hΔ_pos]) hlt.le (by linarith [pl.hΔ_pos])
          linarith [hhpj_uk x hx1 hx2]
        set arr := d.arrivesAtRx f m.sender j tn'
          (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n' l)
        have htx0 : 0 ≤ d.txJitter m.sender tn' := by
          unfold Draw.txJitter; exact hd.txJitter_nonneg m.sender _
        have hown0 : 0 ≤ d.jitter m.sender j tn' := by
          unfold Draw.jitter; exact hd.jitter_nonneg m.sender j _
        have hpkt0 := hd.pktJitter_nonneg m.sender j
          (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n' l)
        by_cases harr_le : arr ≤ tn' + f.roundTrip m.sender j + sp.D_fwd_jit_pre
        · exact ⟨arr, by linarith [harr_eq], harr_le,
            by dsimp only [arr] at *; linarith [harr_eq, hrch_eq]⟩
        · push Not at harr_le
          have hrx0 : 0 ≤ d.rxJitter j tn' := by unfold Draw.rxJitter; exact hd.rxJitter_nonneg j _
          exact ⟨tn', le_rfl, by linarith [(f.roundTrip_pos m.sender j).le, sp.hD_fwd_jit_nn],
            by dsimp only [arr] at *; linarith [harr_eq]⟩
  -- Inject `W_emit ∪ C_hit` into `(q, l)` via `qOf(n_s)` and `l_s`!
  set δ : ℝ := 3 * p.tick / 4
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith [su.htick]
  let nOf : ℕ → ℕ := fun s => if h : s ∈ W_emit ∪ C_hit then (hfail_spec s h).choose else 0
  let lOf : ℕ → ℕ := fun s =>
    if h : s ∈ W_emit ∪ C_hit then (hfail_spec s h).choose_spec.2.choose else 0
  let qOf : ℕ → ℤ := fun n =>
    ⌊((w.clock m.sender).read ((adaptiveCodedSolution cfg p).eventTime w la n)
        - d.readingAtM f m.sender (pl.gridTime b 0 d)) / δ⌋
  let φ : ℕ → ℤ × ℕ := fun s => (qOf (nOf s), lOf s)
  let Qset := (Finset.Ico (-(qPreSlackCount pl (-k).toNat : ℤ)) 0).filter fun q =>
    uk - W_cd_pre m p - t34 m p ≤ tWHi pl b q d ∧ tWLo pl b q d ≤ uk + pl.D_rev
  have hslot_spec : ∀ s (hs : s ∈ W_emit ∪ C_hit),
      let n := nOf s; let l := lOf s; let q := qOf n
      q ∈ Qset ∧ l < p.arqBatchCap
      ∧ d ∈ (retxOlderRule p cfg.capBlock m.sender j b (wStart pl b q)
          (wStop pl b q)).slotFirstAt l (adaptiveCodedSolution cfg p) m f la (toLex (n, l))
      ∧ EvWJitPre sp la b q l d := by
    intro s hs n l q
    have hn_eq : n = (hfail_spec s hs).choose := dite_eq_left hs
    have hl_eq : l = (hfail_spec s hs).choose_spec.2.choose := dite_eq_left hs
    obtain ⟨msg, hlo_n, hhi_n, hget, hlane, hbad⟩ := (hfail_spec s hs).choose_spec.2.choose_spec
    have hlo_n' : uk - W_cd_pre m p ≤ (adaptiveCodedSolution cfg p).eventTime w la n := by
      rw [hn_eq]; exact hlo_n
    have hhi_n' : (adaptiveCodedSolution cfg p).eventTime w la n ≤ uk + pl.D_rev := by
      rw [hn_eq]; exact hhi_n
    have hget' : (sendsAt (adaptiveCodedSolution cfg p) w la n m.sender)[l]? =
        some (j, msg, codedSendOf p.fecK cfg.capBlock
          (some (s / (p.fecK : ℕ), s % (p.fecK : ℕ)))) := by
      rw [hn_eq, hl_eq]; exact hget
    have hbad' : d.dropped m.sender j
          (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n l) = true
        ∨ ∃ t_rx, (adaptiveCodedSolution cfg p).eventTime w la n ≤ t_rx
            ∧ t_rx ≤ (adaptiveCodedSolution cfg p).eventTime w la n
                + f.roundTrip m.sender j + sp.D_fwd_jit_pre
            ∧ sp.D_fwd_jit_pre
                < d.txJitter m.sender ((adaptiveCodedSolution cfg p).eventTime w la n)
                + d.jitter m.sender j ((adaptiveCodedSolution cfg p).eventTime w la n)
                + d.rxJitter j t_rx
                + d.pktJitter m.sender j
                    (numberAt (adaptiveCodedSolution cfg p) w la m.sender j n l) := by
      rw [hn_eq, hl_eq]; exact hbad
    clear hlo_n hhi_n hget hbad
    rename' hlo_n' => hlo_n, hhi_n' => hhi_n, hget' => hget, hbad' => hbad
    have hs_lt : s < b := by
      rcases Finset.mem_union.1 hs with hW | hC
      · exact Finset.mem_range.1 (Finset.mem_filter.1 (hS_sub_Ak (Finset.mem_filter.1 hW).1)).1
      · exact Finset.mem_range.1
          (Finset.mem_filter.1 (Finset.mem_inter.1 (Finset.mem_filter.1 hC).1).2).1
    set tn := (adaptiveCodedSolution cfg p).eventTime w la n
    set r_ref := d.readingAtM f m.sender (pl.gridTime b 0 d)
    set r_n := (w.clock m.sender).read tn
    have hr_ref_eq : r_ref = (w.clock m.sender).read (pl.gridTime b 0 d) := by
      dsimp only [r_ref]; rw [hR.clock, Draw.readingAtM_eq hd]
    have hq_lo : wStart pl b q d ≤ r_n := by
      unfold wStart
      have := (le_div_iff₀ hδ_pos).1 (Int.floor_le ((r_n - r_ref) / δ))
      dsimp only [r_ref, r_n, q, qOf, δ] at *; linarith
    have hq_hi : r_n < wStop pl b q d := by
      unfold wStop
      have := (div_lt_iff₀ hδ_pos).1 (Int.lt_floor_add_one ((r_n - r_ref) / δ))
      dsimp only [r_ref, r_n, q, qOf, δ] at *; push_cast; linarith
    have htn_lt_u0 : tn < pl.gridTime b 0 d := by
      have hstep := (pl.gridTime_diff_bounds su.htick hd b (k₁ := k) (k₂ := 0) hk_lt0.le).1
      have h1 : (1 : ℝ) ≤ ((0 - k : ℤ) : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ 0 - k)
      have htk := mul_pos (Real.exp_pos (-m.clockTolerance)) su.htick
      nlinarith [sp.hD_rev_lt_tickLo]
    have hq_lt0 : q < 0 := by
      have hlt_r : r_n - r_ref < 0 := by
        rw [hr_ref_eq]; exact sub_neg.2 ((w.clock m.sender).strictMono htn_lt_u0)
      exact Int.floor_lt.2 (by simpa using div_neg_of_neg_of_pos hlt_r hδ_pos)
    have hq_ge : -(qPreSlackCount pl (-k).toNat : ℤ) ≤ q := by
      have hclk := (WifiArqPlan.hostClock_diff_bounds (f := f) hd m.sender htn_lt_u0.le).2
      rw [← hR.clock, ← hR.clock] at hclk
      have hstep_hi := (pl.gridTime_diff_bounds su.htick hd b (k₁ := k) (k₂ := 0) hk_lt0.le).2
      have hsub_eq : ((0 - k : ℤ) : ℝ) = ((-k).toNat : ℝ) := by
        have : 0 - k = ((-k).toNat : ℤ) := by omega
        exact_mod_cast this
      rw [hsub_eq] at hstep_hi
      have hdt_le : pl.gridTime b 0 d - tn ≤ ((-k).toNat : ℝ) * pl.tickHi + W_cd_pre m p := by
        linarith
      have hdr_le : r_ref - r_n
          ≤ Real.exp m.clockTolerance * (((-k).toNat : ℝ) * pl.tickHi + W_cd_pre m p) := by
        rw [hr_ref_eq]
        exact hclk.trans (mul_le_mul_of_nonneg_left hdt_le (Real.exp_pos _).le)
      have hdiv := div_le_div_of_nonneg_right hdr_le hδ_pos.le
      have hceil := Nat.le_ceil
        (Real.exp m.clockTolerance * (((-k).toNat : ℝ) * pl.tickHi + W_cd_pre m p) / δ)
      have hfl := Int.lt_floor_add_one ((r_n - r_ref) / δ)
      have hneg_div : (r_ref - r_n) / δ = -((r_n - r_ref) / δ) := by ring
      have hge_r : -((qPreSlackCount pl (-k).toNat : ℤ) : ℝ) < (q : ℝ) + 1 := by
        unfold qPreSlackCount; dsimp only [q, qOf, δ] at *; push_cast; linarith [hneg_div]
      have : -(qPreSlackCount pl (-k).toNat : ℤ) < q + 1 := by exact_mod_cast hge_r
      omega
    have hwidth : wStop pl b q d - wStart pl b q d ≤ 3 * p.tick / 4 := by
      unfold wStop wStart; push_cast; linarith
    obtain ⟨hl_lt, hfat, hnum⟩ := retxOlderWindow_firstAt hR su.htick su.hpace_win
      (measurable_wStart pl b q) (measurable_wStop pl b q)
      (wStart_maskDraw pl b q) (wStop_maskDraw pl b q) hwidth hs_lt hget hlane hq_lo hq_hi
    have hsm_0 : StrictMono (d.reading f m.sender) := fun a c hac => by
      have := (WifiArqPlan.hostClock_diff_bounds (f := f) hd m.sender hac.le).1
      linarith [mul_pos (Real.exp_pos (-m.clockTolerance)) (sub_pos.2 hac)]
    have htn_ge_lo : tWLo pl b q d ≤ tn := by
      unfold tWLo; rw [Draw.timeOfM_eq hd]; refine hsm_0.le_iff_le.1 ?_
      rw [hd.reading_timeOf, ← hR.clock]; exact hq_lo
    have htn_le_hi : tn ≤ tWHi pl b q d := by
      unfold tWHi; rw [Draw.timeOfM_eq hd]; refine hsm_0.le_iff_le.1 ?_
      rw [hd.reading_timeOf, ← hR.clock]; exact hq_hi.le
    have ht34_nn : 0 ≤ t34 m p :=
      mul_nonneg (Real.exp_pos _).le (by linarith [su.htick])
    refine ⟨Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hq_ge, hq_lt0⟩, by linarith, by linarith⟩,
      hl_lt, hfat, ?_⟩
    rw [← hnum] at hbad
    rcases hbad with hdrop | ⟨t_rx, hrx1, hrx2, hsum⟩
    · exact Or.inl hdrop
    · exact Or.inr ⟨tn, tn, t_rx, htn_ge_lo, htn_le_hi, htn_ge_lo, htn_le_hi,
        htn_ge_lo.trans hrx1, by linarith, hsum⟩
  have hφ_inj : Set.InjOn φ ((W_emit ∪ C_hit : Finset ℕ) : Set ℕ) := fun s₁ hs₁ s₂ hs₂ heq => by
    have hs₁' : s₁ ∈ W_emit ∪ C_hit := Finset.mem_coe.1 hs₁
    have hs₂' : s₂ ∈ W_emit ∪ C_hit := Finset.mem_coe.1 hs₂
    have hq_eq : qOf (nOf s₁) = qOf (nOf s₂) := congrArg Prod.fst heq
    have hl_eq : lOf s₁ = lOf s₂ := congrArg Prod.snd heq
    obtain ⟨-, -, hfat1, -⟩ := hslot_spec s₁ hs₁'
    obtain ⟨-, -, hfat2, -⟩ := hslot_spec s₂ hs₂'
    rw [hq_eq, hl_eq] at hfat1
    have hlex : toLex (nOf s₁, lOf s₂) = toLex (nOf s₂, lOf s₂) := by
      rcases lt_trichotomy (toLex (nOf s₁, lOf s₂)) (toLex (nOf s₂, lOf s₂)) with hlt | h | hgt
      · exact absurd hfat1.1 (Set.mem_iInter.1 hfat2.2 ⟨_, hlt⟩)
      · exact h
      · exact absurd hfat2.1 (Set.mem_iInter.1 hfat1.2 ⟨_, hgt⟩)
    have hn_eq : nOf s₁ = nOf s₂ := congrArg (fun z => (ofLex z).1) hlex
    have h1 : (sendsAt (adaptiveCodedSolution cfg p) w la (nOf s₁) m.sender)[lOf s₁]? =
        some (j, (hfail_spec s₁ hs₁').choose_spec.2.choose_spec.choose,
          codedSendOf p.fecK cfg.capBlock (some (s₁ / (p.fecK : ℕ), s₁ % (p.fecK : ℕ)))) := by
      rw [show nOf s₁ = (hfail_spec s₁ hs₁').choose from dite_eq_left hs₁',
          show lOf s₁ = (hfail_spec s₁ hs₁').choose_spec.2.choose from dite_eq_left hs₁']
      exact (hfail_spec s₁ hs₁').choose_spec.2.choose_spec.choose_spec.2.2.1
    have h2 : (sendsAt (adaptiveCodedSolution cfg p) w la (nOf s₂) m.sender)[lOf s₂]? =
        some (j, (hfail_spec s₂ hs₂').choose_spec.2.choose_spec.choose,
          codedSendOf p.fecK cfg.capBlock (some (s₂ / (p.fecK : ℕ), s₂ % (p.fecK : ℕ)))) := by
      rw [show nOf s₂ = (hfail_spec s₂ hs₂').choose from dite_eq_left hs₂',
          show lOf s₂ = (hfail_spec s₂ hs₂').choose_spec.2.choose from dite_eq_left hs₂']
      exact (hfail_spec s₂ hs₂').choose_spec.2.choose_spec.choose_spec.2.2.1
    rw [hn_eq, hl_eq, h2] at h1
    have hcs := congrArg (fun z => z.2.2) (Option.some.inj h1)
    unfold codedSendOf at hcs
    have hpair := CodedSend.fec.inj hcs
    have hd1 := congrArg (fun g : FecGroup => g.groupId) hpair.1
    have hdiv := Nat.div_add_mod s₁ (p.fecK : ℕ)
    have hdiv2 := Nat.div_add_mod s₂ (p.fecK : ℕ)
    dsimp only [fecGroup] at hd1
    rw [← hdiv, ← hdiv2, ← hd1, ← hpair.2]
  have hWC_le : W_emit.card + C_hit.card ≤ W_k := by
    let target := Qset.biUnion fun q =>
      ((Finset.range p.arqBatchCap).filter fun l => EvWJitPre sp la b q l d).image fun l => (q, l)
    have hsub : (W_emit ∪ C_hit).image φ ⊆ target := by
      intro y hy; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨hqm, hlt, -, hev⟩ := hslot_spec s hs
      exact Finset.mem_biUnion.2 ⟨qOf (nOf s), hqm,
        Finset.mem_image.2 ⟨lOf s, Finset.mem_filter.2 ⟨Finset.mem_range.2 hlt, hev⟩, rfl⟩⟩
    rw [← Finset.card_union_of_disjoint hdisj_WC, ← Finset.card_image_of_injOn hφ_inj]
    exact (Finset.card_le_card hsub).trans
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le))
  have hQk1_split : Qk1.card = (Qk1 ∩ Qk).card + (Qk1 \ Qk).card := by
    have := Finset.card_sdiff_add_card_inter Qk1 Qk; omega
  have hinter_le : (Qk1 ∩ Qk).card ≤ (Ak1 ∩ Ak).card := by
    refine Finset.card_le_card fun s hs => ?_
    obtain ⟨hs1, hs0⟩ := Finset.mem_inter.1 hs
    exact Finset.mem_inter.2 ⟨hQk1_sub hs1, hAk_eq ▸ hs0⟩
  have hAk_card : Ak.card = Qk.card := congrArg Finset.card hAk_eq
  omega

/-- **Pure-delay `QDelay(0)` classification at `k = 0` (`qDelay_z0_mem_cases`):**
assuming `sp.W_cut ≤ 2 * pl.blkLo + pl.D_trig + pl.tickLo - pl.τ_can`, EVERY block `s ∈ QDelay(0)`
satisfies `rd := readyAtM f s d ≤ u_0 - sp.W_cut`, AND either `hp1` is active in `[u_0 - Δ, u_0]`
or at least one of `lpF`, `ms0`, `cs` delays `rd` strictly past `t_cut := u_0 - sp.W_cut`
(forcing that episode to remain strictly positive throughout `[rd, t_cut]`). -/
theorem qDelay_z0_mem_cases [Countable H] {m : Told H R} {f : Member m} {p : ProtocolParams ℝ}
    {j : H} {L : ℝ} {pl : WifiArqPlan m f p j L} (sp : WifiSlackParams pl) (cp : WifiConsParams pl)
    (su : WifiRunSetup m f p j) {w : World H R} {la : ℕ+} {b K_start : ℕ} {d : Draw H R}
    (hB : Builds m f d w) (hR : RunOfDraw f (ToldConfig.ofTold m) p w la d)
    (hcms : f.stormCoupling m.sender j ≤ 1) (hcch : f.channelCoupling m.sender j ≤ 1)
    (hWcut_z0 : sp.W_cut ≤ 2 * pl.blkLo + pl.D_trig + pl.tickLo - pl.τ_can)
    (hjit : GoodBusyJit pl sp.W_rx sp.W_own_lp b K_start d)
    {s : ℕ} (hs : s ∈ QDelay pl w la sp.W_cut sp.W_rx sp.W_own_lp b K_start d 0) :
    let rd := readyAtM f s d
    let u0 := pl.gridTime b 0 d
    let t_cut := u0 - sp.W_cut
    let c0 := d.split m.sender m.sender * f.roundTrip m.sender m.sender
    s < b ∧ d.captureAt f ((s + 1) * m.devBlockSize none - 1) ≤ rd
      ∧ rd ≤ d.captureAt f ((s + 1) * m.devBlockSize none - 1) + pl.τ_can
      ∧ rd ≤ t_cut
      ∧ ((∃ t, u0 - pl.Δ ≤ t ∧ t ≤ u0 ∧ 0 < backlogM (d.hostPaused j) t)
          ∨ t_cut < rd + backlogM (d.linkPaused m.sender j) rd
          ∨ t_cut < rd + backlogM (d.mediumStorm m.sender) rd
          ∨ t_cut < rd + backlogM d.channelStorm (rd + c0)) := by
  classical
  intro rd u0 t_cut c0
  have hd := hR.regular
  have hsh := hR.shaped
  obtain ⟨hsQ, hndel⟩ := Finset.mem_filter.1 hs
  have hs_lt : s < b := Finset.mem_range.1 (Finset.mem_filter.1 hsQ).1
  obtain ⟨hslot_lt, -, -⟩ := pl.slotOf_props su.htick su.hj hd hsh
  let ks := pl.nextGrid s d - pl.z0 b d
  let qs : Fin 5 := ⟨pl.slotOf s d, hslot_lt s⟩
  have hndev : ¬ EvUSlotDev pl b ks qs d := fun h =>
    hndel (Or.inr (Or.inl ⟨qs, rfl, Or.inl h⟩))
  have hcap_le_rd : d.captureAt f ((s + 1) * m.devBlockSize none - 1) ≤ rd := by
    have h0 := captureAt_add_le_readyAtM hd hsh (b := s) le_rfl
    rw [sub_self, mul_zero, add_zero] at h0; exact h0
  have hrd_le : rd ≤ d.captureAt f ((s + 1) * m.devBlockSize none - 1) + pl.τ_can := by
    by_contra hgt; push Not at hgt
    exact hndev ⟨s, hs_lt, by dsimp only [ks]; ring, rfl, hgt⟩
  -- Show `rd ≤ u0 - W_cut` via `u0 > cap((b+2)*bs) + D_trig + tickLo`.
  have hrd_le_tcut : rd ≤ t_cut := by
    have hsm_j : StrictMono (d.reading f j) := fun a c hac => by
      have := (WifiArqPlan.hostClock_diff_bounds (f := f) hd j hac.le).1
      linarith [mul_pos (Real.exp_pos (-m.clockTolerance)) (sub_pos.2 hac)]
    have hu_m1_gt : d.captureAt f ((b + 2) * m.devBlockSize none) + pl.D_trig
        < pl.gridTime b (-1) d := by
      unfold WifiArqPlan.gridTime; rw [Draw.timeOfM_eq hd]
      refine hsm_j.lt_iff_lt.1 ?_; rw [hd.reading_timeOf]; unfold WifiArqPlan.z0
      rw [Draw.captureAtM_eq hd, Draw.readingAtM_eq hd]
      set q0 := d.reading f j (d.captureAt f ((b + 2) * m.devBlockSize none) + pl.D_trig) / p.tick
      have h1 : q0 < (⌊q0⌋ : ℝ) + 1 := Int.lt_floor_add_one q0
      have h2 : (⌊q0⌋ : ℝ) + 1 = (((⌊q0⌋ + 2 + (-1 : ℤ) : ℤ) : ℝ)) := by push_cast; ring
      rw [← h2]; exact (div_lt_iff₀ su.htick).1 h1
    have hstep := (pl.gridTime_diff_bounds su.htick hd b (k₁ := -1) (k₂ := 0) (by omega)).1
    have h1z : ((0 - (-1 : ℤ) : ℤ) : ℝ) = 1 := by push_cast; ring
    rw [h1z, one_mul] at hstep
    have hcap_gap : d.captureAt f ((s + 1) * m.devBlockSize none - 1) + 2 * pl.blkLo
        ≤ d.captureAt f ((b + 2) * m.devBlockSize none) := by
      have hbs := m.devBlockSize_pos none
      have hle_n : (s + 1) * m.devBlockSize none - 1 ≤ (b + 2) * m.devBlockSize none := by
        have : (s + 1) * m.devBlockSize none ≤ (b + 2) * m.devBlockSize none :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      have hdev := (hd.deviceTime_sub_bounds none (d.timeOf f m.sender f.captureStart)
        (div_le_div_of_nonneg_right (Nat.cast_le.2 hle_n) m.rate_pos.le)).1
      have hgap : 2 * ((m.devBlockSize none : ℝ) / m.rate)
          ≤ (((b + 2) * m.devBlockSize none : ℕ) : ℝ) / m.rate
            - (((s + 1) * m.devBlockSize none - 1 : ℕ) : ℝ) / m.rate := by
        rw [← sub_div, ← Nat.cast_sub hle_n]
        have h1 : 2 * m.devBlockSize none
            ≤ (b + 2) * m.devBlockSize none - ((s + 1) * m.devBlockSize none - 1) := by
          have : (s + 1) * m.devBlockSize none + 2 * m.devBlockSize none
              ≤ (b + 2) * m.devBlockSize none := by
            rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
          omega
        have h1r : (2 : ℝ) * (m.devBlockSize none : ℝ)
            ≤ (((b + 2) * m.devBlockSize none - ((s + 1) * m.devBlockSize none - 1) : ℕ) : ℝ) := by
          exact_mod_cast h1
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h1r m.rate_pos.le
      have hsc := mul_le_mul_of_nonneg_left hgap (Real.exp_pos (-m.clockTolerance)).le
      unfold Draw.captureAt at hdev ⊢; unfold WifiArqPlan.blkLo; linarith
    dsimp only [t_cut, u0]; linarith
  refine ⟨hs_lt, hcap_le_rd, hrd_le, hrd_le_tcut, ?_⟩
  by_contra hnone; push Not at hnone
  obtain ⟨nhpj, hlp_c, hms_c, hcs_c⟩ := hnone
  have hhpj_0 : ∀ t, u0 - pl.Δ ≤ t → t ≤ u0 → backlogM (d.hostPaused j) t = 0 := fun t ht1 ht2 =>
    le_antisymm (nhpj t ht1 ht2) (backlogM_nonneg (hsh.hostPaused_right j) t)
  exact not_mem_QAlive_of_pureDelay_cut pl cp su hB hR hcms hcch sp.hW_rx_nn sp.hW_cut_nn
    hjit le_rfl hhpj_0 hsQ hndel hlp_c hms_c hcs_c

omit [DecidableEq H] in
/-- Counting blocks `s < b` whose capture time lies in `[t_cut - a - τ_can, t_cut]`:
at most `Nat.floor ((a + τ_can) / pl.blkLo) + 1` blocks. -/
theorem card_blocks_in_age_le {m : Told H R} {f : Member m} {p : ProtocolParams ℝ} {j : H} {L : ℝ}
    (pl : WifiArqPlan m f p j L) {d : Draw H R} (hd : d.Regular f) {t_cut a : ℝ} (_ha : 0 ≤ a)
    {S : Finset ℕ}
    (hS : ∀ s ∈ S, t_cut - a - pl.τ_can ≤ d.captureAt f ((s + 1) * m.devBlockSize none - 1)
      ∧ d.captureAt f ((s + 1) * m.devBlockSize none - 1) ≤ t_cut) :
    S.card ≤ Nat.floor ((a + pl.τ_can) / pl.blkLo) + 1 := by
  by_cases hemp : S = ∅
  · simp [hemp]
  obtain ⟨s_min, hs_min⟩ := Finset.ne_empty_iff_nonempty.1 hemp
  have hne : S.Nonempty := ⟨s_min, hs_min⟩
  let lo := S.min' hne
  let hi := S.max' hne
  have hlo_m : lo ∈ S := Finset.min'_mem S hne
  have hhi_m : hi ∈ S := Finset.max'_mem S hne
  have hlo_le_hi : lo ≤ hi := Finset.min'_le S hi hhi_m
  have hdiff := (captureAt_blockEnd_diff_bounds hd hlo_le_hi).1
  have hblk_pos : 0 < pl.blkLo :=
    mul_pos (Real.exp_pos _) (div_pos (by exact_mod_cast m.devBlockSize_pos none) m.rate_pos)
  have hcap_le : ((hi - lo : ℕ) : ℝ) * pl.blkLo ≤ a + pl.τ_can := by
    have h1 := (hS lo hlo_m).1
    have h2 := (hS hi hhi_m).2
    have hmul : ((hi - lo : ℕ) : ℝ) * pl.blkLo
        = Real.exp (-m.clockTolerance) * (((hi - lo : ℕ) : ℝ) * (m.devBlockSize none : ℝ) / m.rate)
        := by unfold WifiArqPlan.blkLo; ring
    rw [hmul]; linarith
  have hnat_le : hi - lo ≤ Nat.floor ((a + pl.τ_can) / pl.blkLo) :=
    Nat.le_floor ((le_div_iff₀ hblk_pos).2 hcap_le)
  have hsub : S ⊆ Finset.Icc lo hi := fun s hs =>
    Finset.mem_Icc.2 ⟨Finset.min'_le S s hs, Finset.le_max' S s hs⟩
  calc S.card ≤ (Finset.Icc lo hi).card := Finset.card_le_card hsub
    _ = hi + 1 - lo := Nat.card_Icc lo hi
    _ ≤ Nat.floor ((a + pl.τ_can) / pl.blkLo) + 1 := by omega

end PreQLossAndCalm

end Unisono.Solutions.Adaptive
