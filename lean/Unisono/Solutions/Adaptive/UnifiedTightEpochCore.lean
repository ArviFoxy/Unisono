/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module

public import Unisono.Solutions.Adaptive.UnifiedTightDecomp

/-!
# Coordinated Frame-Boundary Level Epoch Invariant & `playTime` Decomposition (`UnifiedTightEpoch`)

Establishes the deterministic coordinated-epoch invariant for `unifiedTightSolution` on
`UnifiedWorld`, 100% symbolic parametric in `dep`, `lookahead`, all 6 weights `c : Weights`, and
all `knobs : TightKnobs ℝ`:

1. **Section 1 (`EpochHelpers`):**
   - `TightEpoch`, `levelListFn`, `epochListLookupOpt`, `ValidLevelTriple`,
   - Pure list lemmas proving `ValidLevelTriple` preservation under history appends and `applySync`,
     exact equality between per-host `lvlX` and `epochListLookupOpt hist ⌊x⌋₊`, and zero-exception
     endpoint covering (`epochListLookupOpt_cover_eq` whenever `3 ≤ swCool`),
   - Exact `CodedState.handle` in-flight payload/authorization extraction and `Clock.timeAt`
     timer-advancement bound on `UnifiedWorld`.
2. **Section 2 (`TightEpochInv`):**
   - Recursive prefix-monotone sender epoch history `tightEpochHist`,
   - `GoodEpoch` witnessing every epoch vector `e.lv` as a `chooseLevelsHyst` output on valid
     sender edges satisfying `tightRttFloor ≤ est.minRtt`,
   - `TightEpochInv` & `tightEpochInv_run`: tracks `ValidLevelTriple` on every host and in-flight
     message, `FecGroup.exists_needs_of_mem_recovered` propagation from sender `held` through
     `inFlight` and `symbols` to receiver `held`, exact `cache`/`capRef` → `capReadExact`, and
     the sender startup readiness timer invariant (`sender_ready_or_timer`).
3. **Section 3 (`CanonicalLevelAndPlayTimeDecomp`):**
   - Step-independent `canonicalEpochAt dep lookahead c knobs w la n`,
   - `unifiedTightSolution_remote_levels_nonempty_of_plays` and
     `unifiedTightSolution_local_levels_nonempty_of_plays`,
   - `unifiedTightSolution_played_lvlX_eq_canonical` and
     `unifiedTightSolution_playTime_sub_canonical_le`: every played frame `n` across ALL speakers
     aligns to the exact same `canonicalEpochAt ... n` with zero cross-speaker epoch desync.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Tight

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.UnifiedWorld
open Unisono.Spec.UnifiedWorldKernel
open Unisono.Solutions.Adaptive (fecGroup codedSendOf playAt playAt_mem
  exists_asked_step_of_plays asked_step_eq asked_step_lt askedNext_monotone
  askedNext_succ_of_asked states_succ_cases step_eq_cases)
open Unisono.Solutions.Adaptive.UnifiedBoundKernel
open Unisono.Solutions.Adaptive.UnifiedAlgKernel
open Unisono.Solutions.Adaptive.Unified (unifiedWorld_out_sub_bounds
  unifiedWorld_capture_sub_bounds)

variable {H : Type} {R : ℕ}

/-! ## Section 1: Pure Epoch-List, `ValidLevelTriple`, and `CodedState` Helpers -/

section EpochHelpers

/-- Clamped level function read from an association list `lv : List (Fin R × ℝ)`. -/
def levelListFn (maxLat : ℝ) (lv : List (Fin R × ℝ)) (r : Fin R) : ℝ :=
  max 0 (min (assocGet lv r 0) maxLat)

/-- One coordinated sender playout-level epoch `(sw, lv, tgtLat)`. -/
structure TightEpoch (R : ℕ) where
  sw : ℕ
  lv : Fin R → ℝ
  tgtLat : ℝ

/-- Last epoch `e ∈ hist` with `e.sw ≤ n`, if any. -/
def epochListLookupOpt (hist : List (TightEpoch R)) (n : ℕ) : Option (TightEpoch R) :=
  hist.foldl (fun acc e => if e.sw ≤ n then some e else acc) none

theorem assocGet_map_finRange {α : Type} (f : Fin R → α) (r : Fin R) (d : α) :
    assocGet ((List.finRange R).map fun q => (q, f q)) r d = f r := by
  have hgen : ∀ (l : List (Fin R)), r ∈ l →
      assocGet (l.map fun q => (q, f q)) r d = f r := by
    intro l
    induction l with
    | nil => intro h; cases h
    | cons a tl ih =>
        intro hmem
        simp only [List.map_cons, assocGet, List.find?_cons]
        by_cases hEq : a = r
        · subst hEq; simp
        · have hf : decide (a = r) = false := decide_eq_false hEq
          rw [hf]
          rcases List.mem_cons.mp hmem with rfl | htl
          · exact absurd rfl hEq
          · exact ih htl
  exact hgen (List.finRange R) (List.mem_finRange r)

theorem computeLevelList_isEmpty [DecidableEq H] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgtLat : ℝ)
    (rounds : List (List (Fin R × AlgSpeakerStats ℝ))) (prev : List (Fin R × ℝ)) :
    (computeLevelList cfg p edges tgtLat rounds prev).isEmpty = (R == 0) := by
  unfold computeLevelList
  simp only [List.isEmpty_map]
  cases R with
  | zero => rfl
  | succ k => simp [List.isEmpty_eq_false_iff]

theorem assocGet_computeLevelList [DecidableEq H] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgtLat : ℝ)
    (rounds : List (List (Fin R × AlgSpeakerStats ℝ))) (prev : List (Fin R × ℝ)) (r : Fin R) :
    assocGet (computeLevelList cfg p edges tgtLat rounds prev) r 0
      = chooseLevelsHyst cfg p edges tgtLat
          (fun r' => sumWindowStats p.knobs.latGrid
            (rounds.map fun rnd => assocGet rnd r' (AlgSpeakerStats.empty p.knobs.latGrid)))
          prev r := by
  rw [computeLevelList_eq_chooseLevelsHyst]
  exact assocGet_map_finRange _ r 0

theorem levelListFn_computeLevelList [DecidableEq H] (cfg : AlgConfig H R ℝ) (p : DerivedParams ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgtLat : ℝ)
    (rounds : List (List (Fin R × AlgSpeakerStats ℝ))) (prev : List (Fin R × ℝ))
    (hmax : 0 ≤ p.knobs.maxLat) (hws : 0 ≤ p.weights.sync) :
    levelListFn p.knobs.maxLat (computeLevelList cfg p edges tgtLat rounds prev)
      = chooseLevelsHyst cfg p edges tgtLat
          (fun r' => sumWindowStats p.knobs.latGrid
            (rounds.map fun rnd => assocGet rnd r' (AlgSpeakerStats.empty p.knobs.latGrid)))
          prev := by
  funext r
  unfold levelListFn
  rw [assocGet_computeLevelList]
  obtain ⟨jCh, hjCh⟩ := chooseLevelsHyst_grid_mem cfg p edges tgtLat
    (fun r' => sumWindowStats p.knobs.latGrid
      (rounds.map fun rnd => assocGet rnd r' (AlgSpeakerStats.empty p.knobs.latGrid)))
    prev hws
  obtain ⟨hval, hjle⟩ := hjCh r
  rw [hval]
  set gN := max 1 p.knobs.latGrid
  have hgN_pos : (0 : ℝ) < ((max 1 gN : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 gN))
  have hfrac_nn : 0 ≤ (jCh r : ℝ) / ((max 1 gN : ℕ) : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hgN_pos.le
  have hfrac_le1 : (jCh r : ℝ) / ((max 1 gN : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hgN_pos]
    exact Nat.cast_le.mpr (hjle.trans (le_max_right 1 gN))
  have hgp_nn : 0 ≤ gridPoint gN p.knobs.maxLat (jCh r) := by
    unfold gridPoint
    change 0 ≤ p.knobs.maxLat * (((jCh r : ℝ) / ((max 1 gN : ℕ) : ℝ))
      * ((jCh r : ℝ) / ((max 1 gN : ℕ) : ℝ)))
    exact mul_nonneg hmax (mul_nonneg hfrac_nn hfrac_nn)
  have hgp_le : gridPoint gN p.knobs.maxLat (jCh r) ≤ p.knobs.maxLat := by
    unfold gridPoint
    change p.knobs.maxLat * (((jCh r : ℝ) / ((max 1 gN : ℕ) : ℝ))
      * ((jCh r : ℝ) / ((max 1 gN : ℕ) : ℝ))) ≤ p.knobs.maxLat
    have hsq : ((jCh r : ℝ) / ((max 1 gN : ℕ) : ℝ))
        * ((jCh r : ℝ) / ((max 1 gN : ℕ) : ℝ)) ≤ 1 := by nlinarith
    nlinarith
  rw [min_eq_left hgp_le, max_eq_right hgp_nn]

theorem syncInfoFor_levels_isEmpty [DecidableEq H] (p : DerivedParams ℝ) (st : AlgState H R ℝ)
    (dst : H) (now : ℝ) (hR : 0 < R) :
    (syncInfoFor p st dst now).levels.isEmpty = st.levels.isEmpty := by
  unfold syncInfoFor
  cases lookupEdge st.edges dst <;> dsimp only <;>
    (by_cases h : st.levels.isEmpty = true <;> simp [h, Nat.ne_of_gt hR])

theorem syncInfoFor_switchFrame [DecidableEq H] (p : DerivedParams ℝ) (st : AlgState H R ℝ)
    (dst : H) (now : ℝ) :
    (syncInfoFor p st dst now).switchFrame = st.switchFrame := by
  unfold syncInfoFor; cases lookupEdge st.edges dst <;> rfl

theorem levelListFn_syncInfoFor_levels [DecidableEq H] (p : DerivedParams ℝ) (st : AlgState H R ℝ)
    (dst : H) (now : ℝ) (hne : st.levels.isEmpty = false) :
    levelListFn p.knobs.maxLat (syncInfoFor p st dst now).levels
      = levelListFn p.knobs.maxLat st.levels := by
  funext r
  unfold syncInfoFor levelListFn
  cases lookupEdge st.edges dst <;> dsimp only <;>
    (simp only [hne, Bool.false_eq_true, ↓reduceIte, assocGet_map_finRange]; rfl)

theorem levelListFn_syncInfoFor_prevLevels [DecidableEq H] (p : DerivedParams ℝ)
    (st : AlgState H R ℝ) (dst : H) (now : ℝ) (hne : st.prevLevels.isEmpty = false) :
    levelListFn p.knobs.maxLat (syncInfoFor p st dst now).prevLevels
      = levelListFn p.knobs.maxLat st.prevLevels := by
  funext r
  unfold syncInfoFor levelListFn
  cases lookupEdge st.edges dst <;> dsimp only <;>
    (simp only [hne, Bool.false_eq_true, ↓reduceIte, assocGet_map_finRange]; rfl)

theorem levelListFn_syncInfoFor_prevLevels_of_empty [DecidableEq H] (p : DerivedParams ℝ)
    (st : AlgState H R ℝ) (dst : H) (now : ℝ) (he : st.prevLevels.isEmpty = true) :
    levelListFn p.knobs.maxLat (syncInfoFor p st dst now).prevLevels
      = levelListFn p.knobs.maxLat st.prevLevels := by
  have hnil : st.prevLevels = [] := List.isEmpty_iff.mp he
  funext r
  unfold syncInfoFor levelListFn
  cases lookupEdge st.edges dst <;> simp [hnil]

theorem levelListFn_syncInfoFor_prevLevels_eq [DecidableEq H] (p : DerivedParams ℝ)
    (st : AlgState H R ℝ) (dst : H) (now : ℝ) :
    levelListFn p.knobs.maxLat (syncInfoFor p st dst now).prevLevels
      = levelListFn p.knobs.maxLat st.prevLevels := by
  cases h : st.prevLevels.isEmpty with
  | true => exact levelListFn_syncInfoFor_prevLevels_of_empty p st dst now h
  | false => exact levelListFn_syncInfoFor_prevLevels p st dst now h

/-- A host or message level triple `(prevLv, lv, sw)` is valid against sender epoch history `hist`
iff either `lv` is empty with `sw = 0`, or `(prevLv, lv, sw)` matches some epoch `hist[j]` and its
predecessor `hist[j - 1]` (or `hist[0]` when `j = 0`). -/
def ValidLevelTriple (hist : List (TightEpoch R)) (maxLat : ℝ)
    (prevLv lv : List (Fin R × ℝ)) (sw : ℕ) : Prop :=
  (lv.isEmpty = true ∧ sw = 0)
    ∨ ∃ (j : ℕ) (hj : j < hist.length),
        lv.isEmpty = false
        ∧ sw = (hist[j]'hj).sw
        ∧ levelListFn maxLat lv = (hist[j]'hj).lv
        ∧ levelListFn maxLat prevLv
            = (if h0 : j = 0 then (hist[j]'hj).lv else (hist[j - 1]'(by omega)).lv)

theorem ValidLevelTriple.append {hist : List (TightEpoch R)} {maxLat : ℝ}
    {prevLv lv : List (Fin R × ℝ)} {sw : ℕ}
    (hv : ValidLevelTriple hist maxLat prevLv lv sw) (e : TightEpoch R) :
    ValidLevelTriple (hist ++ [e]) maxLat prevLv lv sw := by
  rcases hv with h0 | ⟨j, hj, hne, hsw, hlv, hprev⟩
  · exact Or.inl h0
  · refine Or.inr ⟨j, by simp; omega, hne, ?_, ?_, ?_⟩
    · simpa [List.getElem_append_left hj] using hsw
    · simpa [List.getElem_append_left hj] using hlv
    · by_cases hj0 : j = 0
      · subst hj0
        simp only [↓reduceDIte] at hprev ⊢
        rw [List.getElem_append_left hj]; exact hprev
      · simp only [hj0, ↓reduceDIte] at hprev ⊢
        have hj1 : j - 1 < hist.length := by omega
        rw [List.getElem_append_left hj1]; exact hprev

theorem ValidLevelTriple.sw_eq_zero_of_empty {hist : List (TightEpoch R)} {maxLat : ℝ}
    {prevLv lv : List (Fin R × ℝ)} {sw : ℕ}
    (hv : ValidLevelTriple hist maxLat prevLv lv sw) (he : lv.isEmpty = true) :
    sw = 0 := by
  rcases hv with ⟨_, h0⟩ | ⟨_, _, hne, _⟩
  · exact h0
  · rw [he] at hne; cases hne

theorem ValidLevelTriple.applySync_pres {hist : List (TightEpoch R)} {kn : TightKnobs ℝ} {now : ℝ}
    {st : AlgState H R ℝ} {info : AlgSyncInfo R ℝ}
    (hst : ValidLevelTriple hist kn.maxLat st.prevLevels st.levels st.switchFrame)
    (hinfo : ValidLevelTriple hist kn.maxLat info.prevLevels info.levels info.switchFrame) :
    let st' := applySync kn now st info
    ValidLevelTriple hist kn.maxLat st'.prevLevels st'.levels st'.switchFrame
      ∧ st.switchFrame ≤ st'.switchFrame
      ∧ info.switchFrame ≤ st'.switchFrame := by
  unfold applySync; dsimp only
  by_cases hupd : (!info.levels.isEmpty && (st.levels.isEmpty || decide (st.switchFrame < info.switchFrame))) = true
  · simp only [hupd, ↓reduceIte]
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at hupd
    refine ⟨hinfo, ?_, le_rfl⟩
    rcases hupd.2 with hem | hlt
    · rw [hst.sw_eq_zero_of_empty hem]; exact Nat.zero_le _
    · exact Nat.le_of_lt (of_decide_eq_true hlt)
  · simp only [hupd, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hst, le_rfl, ?_⟩
    cases hinfo_e : info.levels.isEmpty with
    | true => rw [hinfo.sw_eq_zero_of_empty hinfo_e]; exact Nat.zero_le _
    | false =>
        cases hst_e : st.levels.isEmpty with
        | true =>
            exfalso; apply hupd
            simp [hinfo_e, hst_e]
        | false =>
            by_contra hlt
            push Not at hlt
            apply hupd
            simp [hinfo_e, hst_e, hlt]

theorem applySync_ready_levels_nonempty {kn : TightKnobs ℝ} {now : ℝ}
    {st : AlgState H R ℝ} {info : AlgSyncInfo R ℝ}
    (hcur : ∀ s, st.sync = some s → s.ready = true → st.levels.isEmpty = false)
    (hnew : info.ready = true → info.levels.isEmpty = false)
    {s : AlgSyncInfo R ℝ} (hs : (applySync kn now st info).sync = some s) (hr : s.ready = true) :
    (applySync kn now st info).levels.isEmpty = false := by
  unfold applySync at hs ⊢; dsimp only at hs ⊢
  split_ifs at hs with hacc
  · injection hs with heq; subst heq
    have hi_ne : info.levels.isEmpty = false := hnew hr
    split_ifs with hupd
    · exact hi_ne
    · cases hst_e : st.levels.isEmpty with
      | false => rfl
      | true => exfalso; apply hupd; simp [hi_ne, hst_e]
  · have hst_ne : st.levels.isEmpty = false := hcur s hs hr
    split_ifs with hupd
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hupd; exact hupd.1
    · exact hst_ne

theorem epochListLookupOpt_append {hist : List (TightEpoch R)} {e : TightEpoch R} {n : ℕ} :
    epochListLookupOpt (hist ++ [e]) n
      = if e.sw ≤ n then some e else epochListLookupOpt hist n := by
  unfold epochListLookupOpt
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem epochListLookupOpt_append_of_lt {hist : List (TightEpoch R)} {e : TightEpoch R} {n : ℕ}
    (hlt : n < e.sw) :
    epochListLookupOpt (hist ++ [e]) n = epochListLookupOpt hist n := by
  rw [epochListLookupOpt_append, ite_eq_right (not_le.mpr hlt)]

theorem epochListLookupOpt_mem {hist : List (TightEpoch R)} {n : ℕ} {e : TightEpoch R}
    (he : epochListLookupOpt hist n = some e) : e ∈ hist := by
  have hgen : ∀ (l : List (TightEpoch R)) (acc : Option (TightEpoch R)),
      l.foldl (fun a x => if x.sw ≤ n then some x else a) acc = some e →
      acc = some e ∨ e ∈ l := by
    intro l
    induction l with
    | nil => intro acc h; exact Or.inl h
    | cons hd tl ih =>
        intro acc h
        dsimp only [List.foldl_cons] at h
        by_cases hle : hd.sw ≤ n
        · rw [ite_eq_left hle] at h
          rcases ih (some hd) h with h1 | h2
          · injection h1 with hEq; subst hEq; exact Or.inr (List.mem_cons_self ..)
          · exact Or.inr (List.mem_cons_of_mem hd h2)
        · rw [ite_eq_right hle] at h
          rcases ih acc h with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (List.mem_cons_of_mem hd h2)
  rcases hgen hist none he with h0 | hmem
  · cases h0
  · exact hmem

theorem epochListLookupOpt_eq_getElem {hist : List (TightEpoch R)} {j n : ℕ}
    (hj : j < hist.length)
    (hmono : ∀ a b (ha : a < hist.length) (hb : b < hist.length), a < b → (hist[a]'ha).sw < (hist[b]'hb).sw)
    (hle : (hist[j]'hj).sw ≤ n)
    (hlt : ∀ (hnext : j + 1 < hist.length), n < (hist[j + 1]'hnext).sw) :
    epochListLookupOpt hist n = some (hist[j]'hj) := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ hist.length),
      (hist.take k).foldl (fun acc e => if e.sw ≤ n then some e else acc) none
        = if hjk : j < k then some (hist[j]'hj)
          else if hk0 : 0 < k ∧ (hist[0]'(by omega)).sw ≤ n then
            some (hist[k - 1]'(by omega))
          else none := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
        intro hk
        rw [List.take_succ_eq_append_getElem (by omega : k < hist.length),
          List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
        by_cases hkj : k = j
        · subst hkj
          have hle' : (hist[k]'(by omega)).sw ≤ n := hle
          simp [hle']
        · by_cases hltj : j < k
          · have hgt : ¬ (hist[k]'(by omega)).sw ≤ n := by
              have h1 : j + 1 ≤ k := by omega
              have hj1 : j + 1 < hist.length := by omega
              rcases eq_or_lt_of_le h1 with rfl | hstrict
              · exact not_le.mpr (hlt hj1)
              · exact not_le.mpr ((hlt hj1).trans (hmono (j + 1) k hj1 (by omega) hstrict))
            have hj_succ : j < k + 1 := by omega
            simp [hgt, hltj, hj_succ]
          · have hk_lt_j : k < j := by omega
            have hle_k : (hist[k]'(by omega)).sw ≤ n :=
              (hmono k j (by omega) hj hk_lt_j).le.trans hle
            have h0_le : (hist[0]'(by omega)).sw ≤ n := by
              rcases Nat.eq_zero_or_pos k with rfl | hkpos
              · exact hle_k
              · exact (hmono 0 k (by omega) (by omega) hkpos).le.trans hle_k
            have hnot : ¬ j < k + 1 := by omega
            simp [hle_k, hnot, h0_le]
  have hfull := hgen hist.length le_rfl
  rw [List.take_length] at hfull
  simpa [epochListLookupOpt, hj] using hfull

theorem hist_strictMono_of_spaced {hist : List (TightEpoch R)} {swCool : ℕ} (hc : 0 < swCool)
    (hsp : ∀ i (hi : i + 1 < hist.length), (hist[i]'(by omega)).sw + swCool ≤ (hist[i + 1]'hi).sw) :
    ∀ a b (ha : a < hist.length) (hb : b < hist.length), a < b → (hist[a]'ha).sw < (hist[b]'hb).sw := by
  intro a b ha hb hab
  induction b with
  | zero => omega
  | succ b ih =>
      have hstep : (hist[b]'(by omega)).sw < (hist[b + 1]'hb).sw := by
        have := hsp b hb; omega
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
      · exact hstep
      · exact (ih (by omega) hlt).trans hstep

/-- **Exact per-host `lvlX` = `epochListLookupOpt` lemma:**
whenever a host holds a non-empty `ValidLevelTriple` against a `swCool`-spaced history `hist`,
`0 ≤ x`, `sw ≤ x + swCool`, and `∀ e ∈ hist, e.sw ≤ ⌊x⌋₊ → e.sw ≤ sw`, its chosen level `lvlX`
equals the canonical epoch level at `⌊x⌋₊`! -/
theorem ValidLevelTriple.lvlX_eq_epochListLookupOpt {hist : List (TightEpoch R)}
    {maxLat x : ℝ} {prevLv lv : List (Fin R × ℝ)} {sw swCool : ℕ}
    (hc : 0 < swCool)
    (h0 : ∀ hne : hist ≠ [], (hist.head hne).sw = 0)
    (hsp : ∀ i (hi : i + 1 < hist.length), (hist[i]'(by omega)).sw + swCool ≤ (hist[i + 1]'hi).sw)
    (hv : ValidLevelTriple hist maxLat prevLv lv sw) (hne : lv.isEmpty = false)
    (hx0 : 0 ≤ x) (hcool : (sw : ℝ) ≤ x + (swCool : ℝ))
    (hheld : ∀ e ∈ hist, e.sw ≤ ⌊x⌋₊ → e.sw ≤ sw) (r : Fin R) :
    ∃ e : TightEpoch R,
      epochListLookupOpt hist ⌊x⌋₊ = some e
      ∧ (if x < (sw : ℝ) then levelListFn maxLat prevLv r else levelListFn maxLat lv r) = e.lv r := by
  rcases hv with ⟨he, _⟩ | ⟨j, hj, _, hsw, hlv, hprev⟩
  · rw [he] at hne; cases hne
  have hmono := hist_strictMono_of_spaced hc hsp
  have hne_hist : hist ≠ [] := List.ne_nil_of_length_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hj)
  have hhead0 : (hist[0]'(Nat.lt_of_le_of_lt (Nat.zero_le _) hj)).sw = 0 := by
    have := h0 hne_hist
    rwa [List.head_eq_getElem_zero] at this
  have hx_lt_iff : x < (sw : ℝ) ↔ ⌊x⌋₊ < sw := by
    constructor
    · intro hlt
      exact_mod_cast (Nat.floor_le hx0).trans_lt hlt
    · intro hlt
      have h1 : (⌊x⌋₊ + 1 : ℕ) ≤ sw := hlt
      have h2 : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ (sw : ℝ) := Nat.cast_le.mpr h1
      have h3 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      push_cast at h2; linarith
  by_cases hlt : x < (sw : ℝ)
  · have hfl_lt : ⌊x⌋₊ < sw := hx_lt_iff.mp hlt
    have hj_pos : 0 < j := by
      by_contra h0j
      have hjeq : j = 0 := by omega
      subst hjeq
      rw [hsw, hhead0] at hfl_lt; omega
    have hj1 : j - 1 < hist.length := by omega
    have hfl_ge : (hist[j - 1]'hj1).sw ≤ ⌊x⌋₊ := by
      have hstep : (hist[j - 1]'hj1).sw + swCool ≤ (hist[j]'hj).sw := by
        have := hsp (j - 1) (by omega : j - 1 + 1 < hist.length)
        have hidx : j - 1 + 1 = j := by omega
        simpa [hidx] using this
      have hfl_add : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      have hnat_le : sw ≤ ⌊x⌋₊ + swCool := by
        have hlt_real : (sw : ℝ) < ((⌊x⌋₊ + swCool + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hlt_nat : sw < ⌊x⌋₊ + swCool + 1 := Nat.cast_lt.mp hlt_real
        omega
      omega
    have hnext_lt : ∀ (hnext : j - 1 + 1 < hist.length), ⌊x⌋₊ < (hist[j - 1 + 1]'hnext).sw := by
      intro hnext
      have hidx : j - 1 + 1 = j := by omega
      have hEq : hist[j - 1 + 1]'hnext = hist[j]'hj := by congr 1
      rw [hEq, ← hsw]; exact hfl_lt
    refine ⟨hist[j - 1]'hj1, epochListLookupOpt_eq_getElem hj1 hmono hfl_ge hnext_lt, ?_⟩
    rw [ite_eq_left hlt, hprev, dite_eq_right (Nat.ne_of_gt hj_pos)]
  · have hfl_ge : (hist[j]'hj).sw ≤ ⌊x⌋₊ := by
      rw [← hsw]; exact not_lt.mp fun h => hlt (hx_lt_iff.mpr h)
    have hnext_lt : ∀ (hnext : j + 1 < hist.length), ⌊x⌋₊ < (hist[j + 1]'hnext).sw := by
      intro hnext
      by_contra hge
      push Not at hge
      have hle_sw := hheld (hist[j + 1]'hnext) (List.getElem_mem hnext) hge
      have hlt_sw := hmono j (j + 1) hj hnext (Nat.lt_succ_self j)
      omega
    refine ⟨hist[j]'hj, epochListLookupOpt_eq_getElem hj hmono hfl_ge hnext_lt, ?_⟩
    rw [ite_eq_right hlt, hlv]

/-- **Zero-exception covering endpoint epoch lemma (`epochListLookupOpt_cover_eq`):**
whenever consecutive epochs are spaced by `swCool ≥ 3` and `(x, y)` covers frame `n`
(`0 ≤ x ≤ n ≤ y < x + 2`), at least ONE of `⌊x⌋₊` or `⌊y⌋₊` lies in the EXACT SAME canonical
epoch as `n`! -/
theorem epochListLookupOpt_cover_eq {hist : List (TightEpoch R)} {swCool n : ℕ} {x y : ℝ}
    (hc : 3 ≤ swCool) (hne : hist ≠ []) (h0 : (hist.head hne).sw = 0)
    (hsp : ∀ i (hi : i + 1 < hist.length), (hist[i]'(by omega)).sw + swCool ≤ (hist[i + 1]'hi).sw)
    (hx0 : 0 ≤ x) (hxn : x ≤ (n : ℝ)) (hny : (n : ℝ) ≤ y) (hxy2 : y < x + 2) :
    ∃ e : TightEpoch R,
      epochListLookupOpt hist n = some e
      ∧ (epochListLookupOpt hist ⌊x⌋₊ = some e ∨ epochListLookupOpt hist ⌊y⌋₊ = some e) := by
  have hmono := hist_strictMono_of_spaced (by omega : 0 < swCool) hsp
  have hlen_pos : 0 < hist.length := List.length_pos_of_ne_nil hne
  have hhead0 : (hist[0]'hlen_pos).sw = 0 := by rwa [List.head_eq_getElem_zero] at h0
  have hex_j : ∃ (j : ℕ) (hj : j < hist.length),
      (hist[j]'hj).sw ≤ n ∧ ∀ (hnext : j + 1 < hist.length), n < (hist[j + 1]'hnext).sw := by
    have hmax : ∀ (k : ℕ) (hk : 0 < k) (hkl : k ≤ hist.length),
        ∃ (j : ℕ) (hj : j < k), (hist[j]'(by omega)).sw ≤ n
          ∧ ∀ (hnext : j + 1 < k), n < (hist[j + 1]'(by omega)).sw := by
      intro k
      induction k with
      | zero => intro h; omega
      | succ k ih =>
          intro _ hkl
          rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · exact ⟨0, Nat.zero_lt_one, by rw [hhead0]; exact Nat.zero_le _, fun h => by omega⟩
          · by_cases hle : (hist[k]'(by omega)).sw ≤ n
            · exact ⟨k, Nat.lt_succ_self k, hle, fun h => by omega⟩
            · obtain ⟨j, hj, h1, h2⟩ := ih hkpos (by omega)
              refine ⟨j, Nat.lt_succ_of_lt hj, h1, fun hnext => ?_⟩
              rcases eq_or_lt_of_le (Nat.le_of_lt_succ hnext) with heq | hlt
              · have hEq : hist[j + 1]'(by omega) = hist[k]'(by omega) := by congr 1
                rw [hEq]; exact not_le.mp hle
              · exact h2 hlt
    exact hmax hist.length hlen_pos le_rfl
  obtain ⟨j, hj, hjn_le, hjn_lt⟩ := hex_j
  have hlookup_n : epochListLookupOpt hist n = some (hist[j]'hj) :=
    epochListLookupOpt_eq_getElem hj hmono hjn_le hjn_lt
  refine ⟨hist[j]'hj, hlookup_n, ?_⟩
  have hflx_le : ⌊x⌋₊ ≤ n := Nat.floor_le_of_le hxn
  have hn_le_fly : n ≤ ⌊y⌋₊ := Nat.le_floor hny
  have hfly_le : ⌊y⌋₊ ≤ ⌊x⌋₊ + 2 := by
    have h1 : y < (⌊x⌋₊ : ℝ) + 3 := by linarith [Nat.lt_floor_add_one x]
    have h2 : (⌊y⌋₊ : ℝ) < ((⌊x⌋₊ + 3 : ℕ) : ℝ) := by
      have := (Nat.floor_le (hx0.trans (hxn.trans hny))).trans_lt h1
      push_cast; linarith
    have h3 : ⌊y⌋₊ < ⌊x⌋₊ + 3 := Nat.cast_lt.mp h2
    omega
  by_cases hx_ge : (hist[j]'hj).sw ≤ ⌊x⌋₊
  · refine Or.inl (epochListLookupOpt_eq_getElem hj hmono hx_ge fun hnext => ?_)
    exact lt_of_le_of_lt hflx_le (hjn_lt hnext)
  · refine Or.inr (epochListLookupOpt_eq_getElem hj hmono (hjn_le.trans hn_le_fly) fun hnext => ?_)
    have hstep := hsp j hnext
    omega

/-- `levelSwitchCooldown cfg knobs` is always at least `3` because `cfg.capBlock ≥ 1`. -/
theorem three_le_levelSwitchCooldown (dep : Deployment H R) (knobs : TightKnobs ℝ) :
    3 ≤ levelSwitchCooldown (AlgConfig.ofDeployment dep) knobs := by
  unfold levelSwitchCooldown
  have hcb : 1 ≤ (AlgConfig.ofDeployment dep).capBlock := by
    rw [capBlock_eq dep]; exact dep.devBlockSize_pos none
  omega

/-- Deterministic initial capture-block threshold guaranteeing `roundDone = true` on the next
sender timer. -/
def tightInitRoundBlocks (dep : Deployment H R) (knobs : TightKnobs ℝ) : ℕ :=
  ⌈knobs.ermRoundDur / (AlgConfig.ofDeployment dep).blockDur⌉₊ + 1

/-- `UnifiedWorld` clocks are surjective and advance at most `exp κ * δ` in true time for a `+δ`
clock-reading increment (`unifiedWorld_clock_timeAt_add`). -/
theorem unifiedWorld_clock_timeAt_add [DecidableEq H] (dep : Deployment H R)
    (p : UnifiedSpace H R) (h : H) (t : Time) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : Time,
      ((unifiedWorld dep p).clock h).timeAt (((unifiedWorld dep p).clock h).read t + δ) = some u
      ∧ t < u ∧ u ≤ t + Real.exp maxClockLogRate * δ := by
  set C := (unifiedWorld dep p).clock h
  set tHi : Time := t + Real.exp maxClockLogRate * δ
  have ht_le : t ≤ tHi := by
    dsimp only [tHi]; linarith [mul_pos (Real.exp_pos maxClockLogRate) hδ]
  have hsub_lo := (unifiedWorld_clock_sub_bounds dep p h ht_le).1
  have hhi_ge : C.read t + δ ≤ C.read tHi := by
    have hprod : Real.exp (-maxClockLogRate) * (tHi - t) = δ := by
      dsimp only [tHi]
      have : t + Real.exp maxClockLogRate * δ - t = Real.exp maxClockLogRate * δ := by ring
      rw [this, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    linarith
  have hmem : C.read t + δ ∈ Set.Icc (C.read t) (C.read tHi) := ⟨by linarith, hhi_ge⟩
  have hcont : ContinuousOn C.read (Set.Icc t tHi) := C.continuous.continuousOn
  obtain ⟨u, ⟨htu, hutHi⟩, hru⟩ := intermediate_value_Icc ht_le hcont hmem
  have hex : ∃ s, C.read s = C.read t + δ := ⟨u, hru⟩
  have hta : C.timeAt (C.read t + δ) = some u := by
    unfold Clock.timeAt
    rw [dite_eq_left hex]
    congr 1
    exact C.strictMono.injective ((Classical.choose_spec hex).trans hru.symm)
  have htu_lt : t < u := by
    by_contra hle; push Not at hle
    have := C.strictMono.monotone hle
    linarith
  exact ⟨u, hta, htu_lt, hutHi⟩

/-- Exact in-flight extraction for `CodedState.handle`: every message in `(st0.handle ...).inFlight`
was either already in `st0.inFlight`, OR came from `act.sends` with exact authorized `CodedSend`! -/
theorem tightHostStateAt_handle_inFlight_exact [DecidableEq H] (dep : Deployment H R)
    (lookahead : ℕ+) (c : Weights) (knobs : TightKnobs ℝ) (w : World H R) (la : ℕ+)
    (n : ℕ) (h : H) (t : Time) (obs : Observation H R (AlgMsg H R ℝ × CodedSend))
    (st0 : CodedState H R (AlgMsg H R ℝ))
    (hv0 : st0.views = ((unifiedTightSolution dep lookahead c knobs).states w la n).views)
    {m : InFlight H (AlgMsg H R ℝ × CodedSend)}
    (hm : m ∈ (st0.handle (unifiedTightSolution dep lookahead c knobs) w la h t obs).inFlight) :
    m ∈ st0.inFlight ∨
      ∃ dst msg sym?,
        (dst, msg, sym?) ∈ (stepHost (AlgConfig.ofDeployment dep)
          (tightParamsOfDeployment dep lookahead c knobs) h
          (tightHostStateAt dep lookahead c knobs w la h n)
          ⟨(w.clock h).read t, toAlgObs obs⟩).2.sends
        ∧ m.origin = h ∧ m.destination = dst ∧ m.contents.1 = msg
        ∧ m.contents.2 = (codedSendOf (DerivedParams.fecKPos
            (tightParamsOfDeployment dep lookahead c knobs))
            (AlgConfig.ofDeployment dep).capBlock sym?).authorize (st0.held h ∪ obs.frames) := by
  set σ := unifiedTightSolution dep lookahead c knobs
  set cfg := AlgConfig.ofDeployment dep
  set tp := tightParamsOfDeployment dep lookahead c knobs
  have hfold : ∀ (sends : List (H × AlgMsg H R ℝ × CodedSend))
      (s : CodedState H R (AlgMsg H R ℝ)),
      m ∈ (s.sendAll w h t (st0.held h ∪ obs.frames) sends).inFlight →
      m ∈ s.inFlight ∨ ∃ dst msg cs, (dst, msg, cs) ∈ sends
        ∧ m.origin = h ∧ m.destination = dst ∧ m.contents.1 = msg
        ∧ m.contents.2 = cs.authorize (st0.held h ∪ obs.frames) := by
    intro sends
    induction sends with
    | nil => intro s hmem; exact Or.inl hmem
    | cons hd tl ih =>
        intro s hmem
        rcases hd with ⟨dst, msg, cs⟩
        rcases ih (s.send w h t dst msg (cs.authorize (st0.held h ∪ obs.frames))) hmem with h1 | h2
        · unfold CodedState.send at h1; dsimp only at h1
          cases hdel : w.network.deliver h dst t (s.sentCount h dst) with
          | none => rw [hdel] at h1; exact Or.inl h1
          | some a =>
              rw [hdel, List.mem_append, List.mem_singleton] at h1
              rcases h1 with hold | rfl
              · exact Or.inl hold
              · exact Or.inr ⟨dst, msg, cs, List.mem_cons_self .., rfl, rfl, rfl, rfl⟩
        · obtain ⟨dst', msg', cs', hmem', hrest⟩ := h2
          exact Or.inr ⟨dst', msg', cs', List.mem_cons_of_mem _ hmem', hrest⟩
  unfold CodedState.handle at hm; dsimp only at hm
  rcases hfold _ (st0.observe w h t obs) hm with hold | ⟨dst, msg, cs, hmem, ho, hd, hm1, hm2⟩
  · exact Or.inl hold
  · have hact : σ h (st0.views h ++ [⟨(w.clock h).read t, obs⟩])
        = AlgAction.toCodedAction (DerivedParams.fecKPos tp) cfg.capBlock
            (stepHost cfg tp h (tightHostStateAt dep lookahead c knobs w la h n)
              ⟨(w.clock h).read t, toAlgObs obs⟩).2 := by
      rw [hv0]; exact unifiedTightSolution_append dep lookahead c knobs h _ _
    rw [hact] at hmem
    simp only [AlgAction.toCodedAction, List.mem_map] at hmem
    obtain ⟨⟨dst', msg', sym?⟩, hsm, heq⟩ := hmem
    injection heq with hd' hrest; injection hrest with hm' hcs'
    subst hd'; subst hm'; subst hcs'
    exact Or.inr ⟨dst', msg', sym?, hsm, ho, hd, hm1, hm2⟩

theorem sendAll_held_eq {Msg : Type} [DecidableEq H] (w : World H R) (h : H) (t : Time)
    (held : Finset ℕ) (sends : List (H × Msg × CodedSend)) (st : CodedState H R Msg) :
    (st.sendAll w h t held sends).held = st.held := by
  induction sends generalizing st with
  | nil => rfl
  | cons m rest ih => exact ih _

theorem sendAll_symbols_eq {Msg : Type} [DecidableEq H] (w : World H R) (h : H) (t : Time)
    (held : Finset ℕ) (sends : List (H × Msg × CodedSend)) (st : CodedState H R Msg) :
    (st.sendAll w h t held sends).symbols = st.symbols := by
  induction sends generalizing st with
  | nil => rfl
  | cons m rest ih => exact ih _

theorem sendAll_timers_eq {Msg : Type} [DecidableEq H] (w : World H R) (h : H) (t : Time)
    (held : Finset ℕ) (sends : List (H × Msg × CodedSend)) (st : CodedState H R Msg) :
    (st.sendAll w h t held sends).timers = st.timers := by
  induction sends generalizing st with
  | nil => rfl
  | cons m rest ih => exact ih _

theorem sendAll_handedNext_eq {Msg : Type} [DecidableEq H] (w : World H R) (h : H) (t : Time)
    (held : Finset ℕ) (sends : List (H × Msg × CodedSend)) (st : CodedState H R Msg) :
    (st.sendAll w h t held sends).handedNext = st.handedNext := by
  induction sends generalizing st with
  | nil => rfl
  | cons m rest ih => exact ih _

theorem list_mem_eraseIdx_or_eq {α : Type} {l : List α} {idx : ℕ} {a b : α}
    (hb : b ∈ l) (hget : l[idx]? = some a) :
    b ∈ l.eraseIdx idx ∨ b = a := by
  induction l generalizing idx with
  | nil => cases hb
  | cons hd tl ih =>
      cases idx with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          subst hget
          rcases List.mem_cons.mp hb with rfl | htl
          · exact Or.inr rfl
          · exact Or.inl htl
      | succ idx' =>
          simp only [List.getElem?_cons_succ] at hget
          simp only [List.eraseIdx_cons_succ, List.mem_cons]
          rcases List.mem_cons.mp hb with rfl | htl
          · exact Or.inl (Or.inl rfl)
          · rcases ih htl hget with h1 | h2
            · exact Or.inl (Or.inr h1)
            · exact Or.inr h2

end EpochHelpers

/-! ## Section 2: Recursive Epoch History & Inductive `TightEpochInv` -/

section TightEpochInvariant

variable [DecidableEq H]

/-- Helper: one sender `updateSenderLevels` transition appended to ghost epoch history `hist`. -/
def stepEpochHist (cfg : AlgConfig H R ℝ) (tp : DerivedParams ℝ) (stS : AlgState H R ℝ)
    (edges : List (H × AlgEdgeEst ℝ)) (tgtLat : ℝ)
    (rounds : List (List (Fin R × AlgSpeakerStats ℝ)))
    (hist : List (TightEpoch R)) : List (TightEpoch R) :=
  let swCool := levelSwitchCooldown cfg tp.knobs
  let nextFrame := stS.capCount * cfg.capBlock
  if stS.levels.isEmpty then
    let lv := computeLevelList cfg tp edges tgtLat rounds stS.levels
    hist ++ [⟨0, levelListFn tp.knobs.maxLat lv, tgtLat⟩]
  else if stS.switchFrame + swCool ≤ nextFrame then
    let lv := computeLevelList cfg tp edges tgtLat rounds stS.levels
    hist ++ [⟨nextFrame, levelListFn tp.knobs.maxLat lv, tgtLat⟩]
  else hist

/-- Prefix-monotone ghost history of all coordinated sender playout-level epochs up to step `n`. -/
def tightEpochHist (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (knobs : TightKnobs ℝ)
    (w : World H R) (la : ℕ+) : ℕ → List (TightEpoch R)
  | 0 => []
  | n + 1 =>
      let σ := unifiedTightSolution dep lookahead c knobs
      let cfg := AlgConfig.ofDeployment dep
      let tp := tightParamsOfDeployment dep lookahead c knobs
      let st := σ.states w la n
      let stS := tightHostStateAt dep lookahead c knobs w la dep.sender n
      let prev := tightEpochHist dep lookahead c knobs w la n
      match earliest (st.toState.key w) st.toState.due with
      | some (.handed b) =>
          let frames := (w.source.brings b).map fun m => (m, w.target m)
          let tgtLat := (frames.head?.map Prod.snd).getD stS.lastTarget
          let tgtStep := gridPoint tp.knobs.latGrid tp.knobs.maxLat 1
          let allRemotesKnown := cfg.remotes.all fun d => (lookupEdge stS.edges d).isSome
          let tgtChanged := (stS.capCount == 0 && cfg.remotes.isEmpty)
            || (allRemotesKnown && AlgScalar.lt tgtStep (AlgScalar.abs (sSub tgtLat stS.lastTarget)))
          if tgtChanged then
            stepEpochHist cfg tp stS stS.edges tgtLat (stS.curRoundStats :: stS.roundHist) prev
          else prev
      | some (.timer idx) =>
          match st.timers[idx]? with
          | some tm =>
              if tm.host = dep.sender then
                let roundBlocks := stS.capCount - stS.epochCap
                let roundDone := decide (0 < roundBlocks)
                  && AlgScalar.le tp.knobs.ermRoundDur
                      (sMul (AlgScalar.ofNat roundBlocks) cfg.blockDur)
                if roundDone then
                  let nextHist := pushBounded (max 1 tp.knobs.ermWindow)
                    stS.curRoundStats stS.roundHist
                  stepEpochHist cfg tp stS stS.edges stS.lastTarget nextHist prev
                else prev
              else prev
          | none => prev
      | some (.arrival idx) =>
          match st.inFlight[idx]? with
          | some m0 =>
              if m0.destination = dep.sender then
                match m0.contents.1 with
                | .pong t1 t2 t3 =>
                    let now := (w.clock dep.sender).read m0.arrival
                    let stamp := (w.clock dep.sender).read m0.reached
                    let ps0 := assocGet stS.peerSync m0.origin PeerSyncState.empty
                    let (_, est?) := updatePeerSync tp.knobs tp.syncSlopeCap now t1 t2 t3 stamp ps0
                    match est? with
                    | some e =>
                        let wasKnown := (lookupEdge stS.edges m0.origin).isSome
                        if !wasKnown then
                          let edges1 := setEdgeEst stS.edges m0.origin e
                          stepEpochHist cfg tp stS edges1 stS.lastTarget
                            (stS.curRoundStats :: stS.roundHist) prev
                        else prev
                    | none => prev
                | .ping _ => prev
                | .sync _ => prev
                | .audio _ _ _ _ _ _ => prev
                | .feedback _ _ _ => prev
              else prev
          | none => prev
      | some (.asked _ _) => prev
      | none => prev

/-- Every epoch `e` in `tightEpochHist` is a genuine `chooseLevelsHyst` output on sender edges
satisfying the deterministic physical RTT floor `tightRttFloor ≤ est.minRtt`. -/
def GoodEpoch (dep : Deployment H R) (lookahead : ℕ+) (c : Weights) (knobs : TightKnobs ℝ)
    (p : UnifiedSpace H R) (e : TightEpoch R) : Prop :=
  ∃ (edges : List (H × AlgEdgeEst ℝ)) (winStats : Fin R → AlgSpeakerStats ℝ)
      (prevLv : List (Fin R × ℝ)),
    (∀ peer est, peer ≠ dep.sender → lookupEdge edges peer = some est →
      tightRttFloor dep p knobs peer ≤ est.minRtt)
    ∧ e.lv = chooseLevelsHyst (AlgConfig.ofDeployment dep)
        (tightParamsOfDeployment dep lookahead c knobs) edges e.tgtLat winStats prevLv

/-- **Full deterministic coordinated-epoch, `capRef`, and sender-readiness invariant
(`TightEpochInv`):** proved inductively for every step `n` and every outcome `p` of `UnifiedWorld`. -/
structure TightEpochInv (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) (n : ℕ) : Prop where
  hist_empty_iff :
    tightEpochHist dep lookahead c knobs (unifiedWorld dep p) la n = []
      ↔ (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la dep.sender n).levels.isEmpty = true
  hist_head_zero :
    ∀ hne : tightEpochHist dep lookahead c knobs (unifiedWorld dep p) la n ≠ [],
      ((tightEpochHist dep lookahead c knobs (unifiedWorld dep p) la n).head hne).sw = 0
  hist_spaced :
    ∀ i (hi : i + 1 < (tightEpochHist dep lookahead c knobs (unifiedWorld dep p) la n).length),
      ((tightEpochHist dep lookahead c knobs (unifiedWorld dep p) la n)[i]'(by omega)).sw
          + levelSwitchCooldown (AlgConfig.ofDeployment dep) knobs
        ≤ ((tightEpochHist dep lookahead c knobs (unifiedWorld dep p) la n)[i + 1]'hi).sw
  hist_sw_le :
    ∀ e ∈ tightEpochHist dep lookahead c knobs (unifiedWorld dep p) la n,
      e.sw ≤ ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).handedNext
        * (AlgConfig.ofDeployment dep).capBlock
  hist_good :
    ∀ e ∈ tightEpochHist dep lookahead c knobs (unifiedWorld dep p) la n,
      GoodEpoch dep lookahead c knobs p e
  sender_at_tip :
    if hne : tightEpochHist dep lookahead c knobs (unifiedWorld dep p) la n ≠ [] then
      (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la dep.sender n).switchFrame
          = ((tightEpochHist dep lookahead c knobs (unifiedWorld dep p) la n).getLast hne).sw
        ∧ levelListFn knobs.maxLat
            (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la dep.sender n).levels
          = ((tightEpochHist dep lookahead c knobs (unifiedWorld dep p) la n).getLast hne).lv
        ∧ levelListFn knobs.maxLat
            (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la dep.sender n).prevLevels
          = if h1 : 1 < (tightEpochHist dep lookahead c knobs (unifiedWorld dep p) la n).length then
              ((tightEpochHist dep lookahead c knobs (unifiedWorld dep p) la n)[
                (tightEpochHist dep lookahead c knobs (unifiedWorld dep p) la n).length - 2]'(by omega)).lv
            else ((tightEpochHist dep lookahead c knobs (unifiedWorld dep p) la n).getLast hne).lv
    else (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la dep.sender n).switchFrame = 0
  edges_nonempty_levels :
    (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la dep.sender n).edges ≠ [] →
      (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la dep.sender n).levels.isEmpty = false
  host_triple :
    ∀ h, ValidLevelTriple (tightEpochHist dep lookahead c knobs (unifiedWorld dep p) la n) knobs.maxLat
      (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la h n).prevLevels
      (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la h n).levels
      (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la h n).switchFrame
  remote_ready_nonempty :
    ∀ h info, h ≠ dep.sender →
      (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la h n).sync = some info →
      info.ready = true →
      (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la h n).levels.isEmpty = false
  inFlight_inv :
    ∀ m ∈ ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).inFlight,
      (∀ info, m.contents.1 = .sync info →
        ValidLevelTriple (tightEpochHist dep lookahead c knobs (unifiedWorld dep p) la n)
          knobs.maxLat info.prevLevels info.levels info.switchFrame
        ∧ (m.destination ≠ dep.sender → info.ready = true → info.levels.isEmpty = false))
      ∧ (∀ seq first capR tgt fr info, m.contents.1 = .audio seq first capR tgt fr info →
        ValidLevelTriple (tightEpochHist dep lookahead c knobs (unifiedWorld dep p) la n)
          knobs.maxLat info.prevLevels info.levels info.switchFrame
        ∧ (m.destination ≠ dep.sender → info.ready = true → info.levels.isEmpty = false)
        ∧ (m.origin = dep.sender →
            seq < ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).handedNext
            ∧ first = seq * (AlgConfig.ofDeployment dep).capBlock
            ∧ capR = capReadExact dep p knobs seq))
      ∧ (∀ ep ms stats, m.contents.1 = .feedback ep ms stats → m.origin ≠ dep.sender)
      ∧ (∀ F, m.contents.2 = .raw F → F = ∅)
      ∧ (∀ g i, m.contents.2 = .fec g i →
          m.origin = dep.sender ∧ m.destination ≠ dep.sender
          ∧ ∃ seq first capR tgt fr info,
              m.contents.1 = .audio seq first capR tgt fr info
              ∧ ∀ q ∈ g.needs i,
                  q < ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).handedNext
                    * (AlgConfig.ofDeployment dep).capBlock
                  ∧ ∀ e ∈ tightEpochHist dep lookahead c knobs (unifiedWorld dep p) la n,
                      e.sw ≤ q → e.sw ≤ info.switchFrame)
  symbols_inv :
    ∀ h g i, i ∈ ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).symbols h g →
      ∀ q ∈ g.needs i,
        q < ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).handedNext
          * (AlgConfig.ofDeployment dep).capBlock
        ∧ ∀ e ∈ tightEpochHist dep lookahead c knobs (unifiedWorld dep p) la n, e.sw ≤ q →
            e.sw ≤ (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la h n).switchFrame
  held_inv :
    ∀ h, ∀ q ∈ ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).held h,
      q < ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).handedNext
        * (AlgConfig.ofDeployment dep).capBlock
      ∧ ∀ e ∈ tightEpochHist dep lookahead c knobs (unifiedWorld dep p) la n, e.sw ≤ q →
          e.sw ≤ (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la h n).switchFrame
  cache_capRead :
    ∀ entry ∈ (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la dep.sender n).cache,
      entry.1 < ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).handedNext
      ∧ entry.2.1 = entry.1 * (AlgConfig.ofDeployment dep).capBlock
      ∧ entry.2.2.1 = capReadExact dep p knobs entry.1
  capRef_exact :
    ∀ h ref refRead tgt,
      (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la h n).capRef = some (ref, refRead, tgt) →
      ∃ b_c < ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).handedNext,
        ref = b_c * (AlgConfig.ofDeployment dep).capBlock
        ∧ refRead = capReadExact dep p knobs b_c
  sender_ready_or_timer :
    (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la dep.sender n).levels.isEmpty = true →
      (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la dep.sender n).epochCap = 0
      ∧ ((tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la dep.sender n).ticking = true →
          ∃ u ∈ ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).timers,
            u.host = dep.sender
            ∧ u.time ≤ (unifiedWorld dep p).source.handed (tightInitRoundBlocks dep knobs)
                + Real.exp maxClockLogRate * (tightParamsOfDeployment dep lookahead c knobs).tick)

/-- Helper: extract `GoodEpoch`, `ValidLevelTriple`, and `sender_at_tip` across a single
`updateSenderLevels` + `stepEpochHist` call. -/
theorem updateSenderLevels_stepEpochHist (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs)
    (p : UnifiedSpace H R) (hR : 0 < R)
    {stS : AlgState H R ℝ} {edges : List (H × AlgEdgeEst ℝ)} {tgtLat : ℝ}
    {rounds : List (List (Fin R × AlgSpeakerStats ℝ))} {hist : List (TightEpoch R)}
    {hc : ℕ}
    (hcap : stS.capCount = hc)
    (hempty : hist = [] ↔ stS.levels.isEmpty = true)
    (hhead : ∀ hne : hist ≠ [], (hist.head hne).sw = 0)
    (hsp : ∀ i (hi : i + 1 < hist.length),
      (hist[i]'(by omega)).sw + levelSwitchCooldown (AlgConfig.ofDeployment dep) knobs
        ≤ (hist[i + 1]'hi).sw)
    (hsw_le : ∀ e ∈ hist, e.sw ≤ hc * (AlgConfig.ofDeployment dep).capBlock)
    (hgood : ∀ e ∈ hist, GoodEpoch dep lookahead c knobs p e)
    (htip : if hne : hist ≠ [] then
        stS.switchFrame = (hist.getLast hne).sw
          ∧ levelListFn knobs.maxLat stS.levels = (hist.getLast hne).lv
          ∧ levelListFn knobs.maxLat stS.prevLevels
              = if h1 : 1 < hist.length then (hist[hist.length - 2]'(by omega)).lv
                else (hist.getLast hne).lv
      else stS.switchFrame = 0)
    (hedges_rtt : ∀ peer est, peer ≠ dep.sender → lookupEdge edges peer = some est →
      tightRttFloor dep p knobs peer ≤ est.minRtt) :
    let cfg := AlgConfig.ofDeployment dep
    let tp := tightParamsOfDeployment dep lookahead c knobs
    let (prevLv', lv', sw') := updateSenderLevels cfg tp stS edges tgtLat rounds
    let hist' := stepEpochHist cfg tp stS edges tgtLat rounds hist
    (hist' = [] ↔ lv'.isEmpty = true)
    ∧ (∀ hne : hist' ≠ [], (hist'.head hne).sw = 0)
    ∧ (∀ i (hi : i + 1 < hist'.length),
        (hist'[i]'(by omega)).sw + levelSwitchCooldown cfg knobs ≤ (hist'[i + 1]'hi).sw)
    ∧ (∀ e ∈ hist', e.sw ≤ hc * cfg.capBlock)
    ∧ (∀ e ∈ hist', GoodEpoch dep lookahead c knobs p e)
    ∧ (if hne : hist' ≠ [] then
          sw' = (hist'.getLast hne).sw
            ∧ levelListFn knobs.maxLat lv' = (hist'.getLast hne).lv
            ∧ levelListFn knobs.maxLat prevLv'
                = if h1 : 1 < hist'.length then (hist'[hist'.length - 2]'(by omega)).lv
                  else (hist'.getLast hne).lv
        else sw' = 0)
    ∧ lv'.isEmpty = false
    ∧ (∀ prevLv0 lv0 sw0, ValidLevelTriple hist knobs.maxLat prevLv0 lv0 sw0 →
        ValidLevelTriple hist' knobs.maxLat prevLv0 lv0 sw0)
    ∧ (∀ q < hc * cfg.capBlock, ∀ sw0, (∀ e ∈ hist, e.sw ≤ q → e.sw ≤ sw0) →
        ∀ e ∈ hist', e.sw ≤ q → e.sw ≤ sw0)
    ∧ (∀ e ∈ hist', e.sw ≤ sw') := by
  intro cfg tp
  have hws : 0 ≤ tp.weights.sync := c.sync.coe_nonneg
  have hlv_ne : ∀ prev0, (computeLevelList cfg tp edges tgtLat rounds prev0).isEmpty = false := by
    intro prev0
    rw [computeLevelList_isEmpty]
    exact beq_false_of_ne (Nat.ne_of_gt hR)
  have hgood_new : ∀ sw0, GoodEpoch dep lookahead c knobs p
      ⟨sw0, levelListFn knobs.maxLat (computeLevelList cfg tp edges tgtLat rounds stS.levels), tgtLat⟩ := by
    intro sw0
    refine ⟨edges, fun r' => sumWindowStats tp.knobs.latGrid
      (rounds.map fun rnd => assocGet rnd r' (AlgSpeakerStats.empty tp.knobs.latGrid)),
      stS.levels, hedges_rtt, ?_⟩
    exact levelListFn_computeLevelList cfg tp edges tgtLat rounds stS.levels hk.maxLat_pos.le hws
  unfold updateSenderLevels stepEpochHist
  dsimp only
  by_cases hst_e : stS.levels.isEmpty = true
  · simp only [hst_e, ↓reduceIte]
    have hhist_nil : hist = [] := hempty.mpr hst_e
    subst hhist_nil
    simp only [List.nil_append]
    refine ⟨by simp [hlv_ne], by intro _; rfl, fun i hi => by simp at hi,
      fun e he => by simp at he; subst he; exact Nat.zero_le _,
      fun e he => by simp at he; subst he; exact hgood_new 0,
      by simp; rfl, hlv_ne _, fun _ _ _ hv => hv.append _,
      fun q _ sw0 _ e he _ => by simp at he; subst he; exact Nat.zero_le _,
      fun e he => by simp at he; subst he; exact le_rfl⟩
  · have hst_ne : stS.levels.isEmpty = false := Bool.eq_false_iff.mpr hst_e
    have hhist_ne : hist ≠ [] := fun h => hst_e (hempty.mp h)
    rw [dite_eq_left hhist_ne] at htip
    obtain ⟨htip_sw, htip_lv, htip_prev⟩ := htip
    simp only [hst_ne, Bool.false_eq_true, ↓reduceIte]
    by_cases hcool : stS.switchFrame + levelSwitchCooldown cfg tp.knobs ≤ stS.capCount * cfg.capBlock
    · simp only [hcool, ↓reduceIte]
      set lv := computeLevelList cfg tp edges tgtLat rounds stS.levels
      set eNew : TightEpoch R := ⟨stS.capCount * cfg.capBlock, levelListFn tp.knobs.maxLat lv, tgtLat⟩
      have hlen_pos : 0 < hist.length := List.length_pos_of_ne_nil hhist_ne
      have hne' : hist ++ [eNew] ≠ [] := by simp
      refine ⟨by simp [hlv_ne], ?_, ?_, ?_, ?_, ?_, hlv_ne _, fun _ _ _ hv => hv.append _, ?_, ?_⟩
      · intro _
        rw [List.head_append_of_ne_nil hhist_ne]; exact hhead hhist_ne
      · intro i hi
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hlast : i + 1 < hist.length
        · rw [List.getElem_append_left (by omega : i < hist.length),
            List.getElem_append_left hlast]
          exact hsp i hlast
        · have hi_eq : i = hist.length - 1 := by omega
          have hi1_eq : i + 1 = hist.length := by omega
          rw [List.getElem_append_left (by omega : i < hist.length)]
          have hget_last : hist[i]'(by omega) = hist.getLast hhist_ne := by
            rw [List.getLast_eq_getElem]; congr 1
          have hget_new : (hist ++ [eNew])[i + 1]'(by simp; omega) = eNew := by
            simp [hi1_eq]
          rw [hget_last, hget_new, ← htip_sw]
          exact hcool
      · intro e he
        rw [List.mem_append, List.mem_singleton] at he
        rcases he with hold | rfl
        · exact hsw_le e hold
        · rw [hcap]
      · intro e he
        rw [List.mem_append, List.mem_singleton] at he
        rcases he with hold | rfl
        · exact hgood e hold
        · exact hgood_new _
      · rw [dite_eq_left hne']
        have hlen_gt1 : 1 < (hist ++ [eNew]).length := by simp; omega
        refine ⟨by simp, by simp; rfl, ?_⟩
        rw [dite_eq_left hlen_gt1]
        have hget : (hist ++ [eNew])[(hist ++ [eNew]).length - 2]'(by omega) = hist.getLast hhist_ne := by
          rw [List.getElem_append_left (by simp; omega), List.getLast_eq_getElem]
          congr 1; simp
        rw [hget]; exact htip_lv
      · intro q hq sw0 hold e he hle
        rw [List.mem_append, List.mem_singleton] at he
        rcases he with h1 | rfl
        · exact hold e h1 hle
        · dsimp only [eNew] at hle; rw [hcap] at hle; omega
      · intro e he
        rw [List.mem_append, List.mem_singleton] at he
        rcases he with hold | rfl
        · have hle_last : e.sw ≤ (hist.getLast hhist_ne).sw := by
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hold
            have hmono := hist_strictMono_of_spaced
              (Nat.lt_of_lt_of_le (by omega) (three_le_levelSwitchCooldown dep knobs)) hsp
            rw [List.getLast_eq_getElem]
            rcases eq_or_lt_of_le (Nat.le_pred_of_lt hi) with heq | hlt
            · simp [heq]
            · exact (hmono i (hist.length - 1) hi (by omega) hlt).le
          rw [← htip_sw] at hle_last
          omega
        · exact le_rfl
    · simp only [hcool, ↓reduceIte]
      refine ⟨hempty, hhead, hsp, hsw_le, hgood, ?_, hst_ne, fun _ _ _ hv => hv,
        fun _ _ _ hold => hold, ?_⟩
      · rw [dite_eq_left hhist_ne]; exact ⟨htip_sw, htip_lv, htip_prev⟩
      · intro e he
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
        have hmono := hist_strictMono_of_spaced
          (Nat.lt_of_lt_of_le (by omega) (three_le_levelSwitchCooldown dep knobs)) hsp
        rw [htip_sw, List.getLast_eq_getElem]
        rcases eq_or_lt_of_le (Nat.le_pred_of_lt hi) with heq | hlt
        · simp [heq]
        · exact (hmono i (hist.length - 1) hi (by omega) hlt).le

/-- Helper: `ValidLevelTriple` for `sender` from `hist_empty_iff` + `sender_at_tip`. -/
theorem sender_validLevelTriple_of_tip {hist : List (TightEpoch R)} {maxLat : ℝ}
    {prevLv lv : List (Fin R × ℝ)} {sw : ℕ}
    (hempty : hist = [] ↔ lv.isEmpty = true)
    (htip : if hne : hist ≠ [] then
        sw = (hist.getLast hne).sw
          ∧ levelListFn maxLat lv = (hist.getLast hne).lv
          ∧ levelListFn maxLat prevLv
              = if h1 : 1 < hist.length then (hist[hist.length - 2]'(by omega)).lv
                else (hist.getLast hne).lv
      else sw = 0) :
    ValidLevelTriple hist maxLat prevLv lv sw := by
  by_cases hne : hist ≠ []
  · rw [dite_eq_left hne] at htip
    obtain ⟨hsw, hlv, hprev⟩ := htip
    have hlen : 0 < hist.length := List.length_pos_of_ne_nil hne
    have hlv_ne : lv.isEmpty = false := Bool.eq_false_iff.mpr fun h => hne (hempty.mpr h)
    refine Or.inr ⟨hist.length - 1, by omega, hlv_ne, ?_, ?_, ?_⟩
    · rwa [← List.getLast_eq_getElem hne]
    · rwa [← List.getLast_eq_getElem hne]
    · rw [hprev]
      by_cases h0 : hist.length - 1 = 0
      · have hnot1 : ¬ 1 < hist.length := by omega
        rw [dite_eq_left h0, dite_eq_right hnot1, List.getLast_eq_getElem hne]
      · have hgt1 : 1 < hist.length := by omega
        rw [dite_eq_right h0, dite_eq_left hgt1]
        congr 2
  · push Not at hne
    rw [dite_eq_right (not_not.mpr hne)] at htip
    exact Or.inl ⟨hempty.mp hne, htip⟩

/-- Helper: every `e ∈ hist` has `e.sw ≤ stS.switchFrame` from `TightEpochInv`. -/
theorem sender_switchFrame_ge_hist (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) {n : ℕ}
    (ih : TightEpochInv dep lookahead c knobs p la n) :
    ∀ e ∈ tightEpochHist dep lookahead c knobs (unifiedWorld dep p) la n,
      e.sw ≤ (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la dep.sender n).switchFrame := by
  intro e he
  by_cases hne : tightEpochHist dep lookahead c knobs (unifiedWorld dep p) la n ≠ []
  · have htip := ih.sender_at_tip; rw [dite_eq_left hne] at htip
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have hmono := hist_strictMono_of_spaced
      (Nat.lt_of_lt_of_le (by omega) (three_le_levelSwitchCooldown dep knobs)) ih.hist_spaced
    rw [htip.1, List.getLast_eq_getElem]
    rcases eq_or_lt_of_le (Nat.le_pred_of_lt hi) with heq | hlt
    · simp [heq]
    · exact (hmono i ((tightEpochHist dep lookahead c knobs (unifiedWorld dep p) la n).length - 1)
        hi (by omega) hlt).le
  · push Not at hne; rw [hne] at he; cases he

/-- Helper: `syncInfoFor` inherits `ValidLevelTriple` and `ready → !levels.isEmpty`. -/
theorem syncInfoFor_validLevelTriple (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (hR : 0 < R) {hist : List (TightEpoch R)} {stS : AlgState H R ℝ}
    (hv : ValidLevelTriple hist knobs.maxLat stS.prevLevels stS.levels stS.switchFrame)
    (hedge : stS.edges ≠ [] → stS.levels.isEmpty = false)
    (dst : H) (now : ℝ) :
    let info := syncInfoFor (tightParamsOfDeployment dep lookahead c knobs) stS dst now
    ValidLevelTriple hist knobs.maxLat info.prevLevels info.levels info.switchFrame
      ∧ (info.ready = true → info.levels.isEmpty = false) := by
  intro info
  have hkn : (tightParamsOfDeployment dep lookahead c knobs).knobs = knobs := rfl
  have hsw : info.switchFrame = stS.switchFrame := syncInfoFor_switchFrame _ stS dst now
  have he : info.levels.isEmpty = stS.levels.isEmpty := syncInfoFor_levels_isEmpty _ stS dst now hR
  refine ⟨?_, ?_⟩
  · rcases hv with ⟨h0, hsw0⟩ | ⟨j, hj, hne, hswj, hlvj, hprevj⟩
    · exact Or.inl ⟨by rw [he]; exact h0, by rw [hsw]; exact hsw0⟩
    · refine Or.inr ⟨j, hj, by rw [he]; exact hne, by rw [hsw]; exact hswj, ?_, ?_⟩
      · rw [← hkn, levelListFn_syncInfoFor_levels _ stS dst now hne, hkn]; exact hlvj
      · rw [← hkn, levelListFn_syncInfoFor_prevLevels_eq _ stS dst now, hkn]; exact hprevj
  · intro hready
    rw [he]
    apply hedge
    intro hnil
    unfold info syncInfoFor at hready
    rw [hnil] at hready
    simp [lookupEdge] at hready

/-- Helper: `stS.ticking = false` implies `st.views dep.sender = []` and `st.handedNext = 0`. -/
theorem sender_ticking_false_handedNext_zero (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) (n : ℕ)
    (htk : (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la dep.sender n).ticking = false) :
    ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).handedNext = 0 := by
  set st := (unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n
  have hview_nil : st.views dep.sender = [] := by
    by_contra hnv
    cases hrev : (st.views dep.sender).reverse with
    | nil => exact hnv (List.reverse_eq_nil_iff.mp hrev)
    | cons last initRev =>
        have hv_eq : st.views dep.sender = initRev.reverse ++ [last] := by
          have := congrArg List.reverse hrev; simpa using this
        have htk_t : (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la dep.sender n).ticking
            = true := by
          unfold tightHostStateAt
          rw [hv_eq, List.map_append, List.map_singleton, runTightHost_concat]; rfl
        rw [htk] at htk_t; cases htk_t
  have hcc := (tightDevRings_exact_run dep lookahead c knobs p la n).1
  have hinit : tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la dep.sender n
      = AlgState.init knobs.latGrid := by
    unfold tightHostStateAt; rw [hview_nil]; rfl
  rw [hinit] at hcc; exact hcc.symm

/-- Helper: whenever `dep.sender` executes an event at time `t_ev ≤ handed B_round` with either
`obs = .timer` or `stS.ticking = false`, `CodedState.handle` schedules a sender timer at time
`≤ handed B_round + exp κ * tp.tick`. -/
theorem sender_handle_schedules_timer (dep : Deployment H R) (lookahead : ℕ+)
    (c : Weights) {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R)
    (la : ℕ+) (n : ℕ) (t_ev : Time) (obs : Observation H R (AlgMsg H R ℝ × CodedSend))
    (st0 : CodedState H R (AlgMsg H R ℝ))
    (hv0 : st0.views = ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).views)
    (hneed : obs = .timer ∨
      (tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la dep.sender n).ticking = false)
    (htev_le : t_ev ≤ (unifiedWorld dep p).source.handed (tightInitRoundBlocks dep knobs)) :
    ∃ u ∈ (st0.handle (unifiedTightSolution dep lookahead c knobs) (unifiedWorld dep p) la
        dep.sender t_ev obs).timers,
      u.host = dep.sender
      ∧ u.time ≤ (unifiedWorld dep p).source.handed (tightInitRoundBlocks dep knobs)
          + Real.exp maxClockLogRate * (tightParamsOfDeployment dep lookahead c knobs).tick := by
  set σ := unifiedTightSolution dep lookahead c knobs
  set w := unifiedWorld dep p
  set cfg := AlgConfig.ofDeployment dep
  set tp := tightParamsOfDeployment dep lookahead c knobs
  have htick_pos : 0 < tp.tick := tightParams_tick_pos dep lookahead c hk.syncUpdatePeriod_pos
  obtain ⟨u, hta, _, hle_u⟩ := unifiedWorld_clock_timeAt_add dep p dep.sender t_ev htick_pos
  refine ⟨⟨u, dep.sender⟩, ?_, rfl, by linarith⟩
  dsimp only [CodedState.handle]
  refine List.mem_append_right _ ?_
  have hact : σ dep.sender (st0.views dep.sender ++ [⟨(w.clock dep.sender).read t_ev, obs⟩])
      = AlgAction.toCodedAction (DerivedParams.fecKPos tp) cfg.capBlock
          (stepHost cfg tp dep.sender (tightHostStateAt dep lookahead c knobs w la dep.sender n)
            ⟨(w.clock dep.sender).read t_ev, toAlgObs obs⟩).2 := by
    rw [hv0]; exact unifiedTightSolution_append dep lookahead c knobs dep.sender _ _
  rw [hact]
  have hkeep : ∀ (o : AlgObs H R ℝ),
      (match o with
        | .handed frames rep => stepHanded cfg tp dep.sender
            (tightHostStateAt dep lookahead c knobs w la dep.sender n)
            ((w.clock dep.sender).read t_ev) frames rep
        | .asked r outs rep => stepAsked cfg tp dep.sender
            (tightHostStateAt dep lookahead c knobs w la dep.sender n)
            ((w.clock dep.sender).read t_ev) r outs rep
        | .received orig cont br stp => stepReceived cfg tp dep.sender
            (tightHostStateAt dep lookahead c knobs w la dep.sender n)
            ((w.clock dep.sender).read t_ev) orig cont br stp
        | .timer => stepTimer cfg tp dep.sender
            (tightHostStateAt dep lookahead c knobs w la dep.sender n)
            ((w.clock dep.sender).read t_ev)).state.ticking
      = (tightHostStateAt dep lookahead c knobs w la dep.sender n).ticking := by
    intro o
    cases o with
    | handed _ _ => rfl
    | asked _ _ _ => rfl
    | timer => unfold stepTimer; dsimp only; split_ifs <;> rfl
    | received _ cont _ _ =>
        unfold stepReceived; dsimp only
        cases cont with
        | ping _ => dsimp only; split_ifs <;> rfl
        | pong _ _ _ =>
            dsimp only
            generalize updatePeerSync tp.knobs tp.syncSlopeCap _ _ _ _ _ _ = up
            rcases up with ⟨_, est?⟩
            have hcfg_s : dep.sender = cfg.sender := rfl
            rw [ite_eq_left hcfg_s]
            cases est? <;> rfl
        | sync _ => dsimp only; split_ifs <;> rfl
        | audio _ _ _ _ _ _ =>
            dsimp only; split_ifs
            · rfl
            · unfold receiveAudio; dsimp only; rfl
        | feedback _ _ _ =>
            dsimp only
            have hcfg_s : dep.sender = cfg.sender := rfl
            rw [ite_eq_left hcfg_s]; unfold receiveFeedback; rfl
  have htm_list : (AlgAction.toCodedAction (DerivedParams.fecKPos tp) cfg.capBlock
      (stepHost cfg tp dep.sender (tightHostStateAt dep lookahead c knobs w la dep.sender n)
        ⟨(w.clock dep.sender).read t_ev, toAlgObs obs⟩).2).timers
      = [(w.clock dep.sender).read t_ev + tp.tick] := by
    unfold AlgAction.toCodedAction stepHost
    dsimp only
    rcases hneed with rfl | htk_f
    · simp only [toAlgObs, Bool.true_or, ↓reduceIte]; rfl
    · cases obs with
      | handed fr rp =>
          have hk' : (stepHanded cfg tp dep.sender
              (tightHostStateAt dep lookahead c knobs w la dep.sender n)
              ((w.clock dep.sender).read t_ev) fr rp).state.ticking = false := htk_f
          simp only [toAlgObs, hk', Bool.not_false, Bool.or_true, ↓reduceIte]; rfl
      | asked r' outs rp =>
          have hk' : (stepAsked cfg tp dep.sender
              (tightHostStateAt dep lookahead c knobs w la dep.sender n)
              ((w.clock dep.sender).read t_ev) r' outs rp).state.ticking = false := htk_f
          simp only [toAlgObs, hk', Bool.not_false, Bool.or_true, ↓reduceIte]; rfl
      | received o' cont br stp =>
          have hk' : (stepReceived cfg tp dep.sender
              (tightHostStateAt dep lookahead c knobs w la dep.sender n)
              ((w.clock dep.sender).read t_ev) o' cont.1 (br.sort (· ≤ ·)) stp).state.ticking = false :=
            (hkeep (.received o' cont.1 (br.sort (· ≤ ·)) stp)).trans htk_f
          simp only [toAlgObs, hk', Bool.not_false, Bool.or_true, ↓reduceIte]; rfl
      | timer => simp only [toAlgObs, Bool.true_or, ↓reduceIte]; rfl
  rw [htm_list, List.filterMap_cons, List.filterMap_nil]
  have hlt_c : (w.clock dep.sender).read t_ev < (w.clock dep.sender).read t_ev + tp.tick := by
    linarith
  rw [ite_eq_left hlt_c, hta]; simp

/-- Helper: `TightEpochInv` preserved when `states (n+1) = states n` and `hist (n+1) = hist n`. -/
theorem tightEpochInv_of_eq (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (p : UnifiedSpace H R) (la : ℕ+) {n : ℕ}
    (hst : (unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la (n + 1)
      = (unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n)
    (hhist : tightEpochHist dep lookahead c knobs (unifiedWorld dep p) la (n + 1)
      = tightEpochHist dep lookahead c knobs (unifiedWorld dep p) la n)
    (ih : TightEpochInv dep lookahead c knobs p la n) :
    TightEpochInv dep lookahead c knobs p la (n + 1) := by
  have hhost : ∀ h, tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la h (n + 1)
      = tightHostStateAt dep lookahead c knobs (unifiedWorld dep p) la h n := fun h => by
    unfold tightHostStateAt; rw [hst]
  exact
    { hist_empty_iff := by rw [hhist, hhost]; exact ih.hist_empty_iff
      hist_head_zero := by rw [hhist]; exact ih.hist_head_zero
      hist_spaced := by simp only [hhist]; exact ih.hist_spaced
      hist_sw_le := by rw [hhist, hst]; exact ih.hist_sw_le
      hist_good := by rw [hhist]; exact ih.hist_good
      sender_at_tip := by simp only [hhist, hhost]; exact ih.sender_at_tip
      edges_nonempty_levels := by simp only [hhost]; exact ih.edges_nonempty_levels
      host_triple := fun h => by simp only [hhist, hhost]; exact ih.host_triple h
      remote_ready_nonempty := fun h info hne => by
        simp only [hhost]; exact ih.remote_ready_nonempty h info hne
      inFlight_inv := by simp only [hhist, hst]; exact ih.inFlight_inv
      symbols_inv := fun h g i => by simp only [hhist, hst, hhost]; exact ih.symbols_inv h g i
      held_inv := fun h => by simp only [hhist, hst, hhost]; exact ih.held_inv h
      cache_capRead := by simp only [hst, hhost]; exact ih.cache_capRead
      capRef_exact := fun h => by simp only [hst, hhost]; exact ih.capRef_exact h
      sender_ready_or_timer := by simp only [hst, hhost]; exact ih.sender_ready_or_timer }

/-- Helper: extract the `earliest` bound `t_ev ≤ w.source.handed st.handedNext`. -/
theorem earliest_time_le_handed (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    (knobs : TightKnobs ℝ) (w : World H R) (la : ℕ+) (n : ℕ) {ev : Due R}
    (he : earliest
      (((unifiedTightSolution dep lookahead c knobs).states w la n).toState.key w)
      ((unifiedTightSolution dep lookahead c knobs).states w la n).toState.due = some ev) :
    (((unifiedTightSolution dep lookahead c knobs).states w la n).toState.key w ev).1
      ≤ w.source.handed ((unifiedTightSolution dep lookahead c knobs).states w la n).handedNext := by
  exact (earliest_spec _ _ _ he).2
    (.handed ((unifiedTightSolution dep lookahead c knobs).states w la n).handedNext)
    (by simp [State.due])

/-- Helper: every `h` in `cfg.remotes` satisfies `h ≠ dep.sender`. -/
theorem mem_remotes_ne_sender (dep : Deployment H R) {dst : H}
    (hd : dst ∈ (AlgConfig.ofDeployment dep).remotes) : dst ≠ dep.sender := by
  unfold AlgConfig.remotes at hd
  rw [List.mem_filter] at hd
  exact of_decide_eq_true hd.2

/-- Helper: `codedSendOf ... none` authorizes to `.raw ∅`. -/
theorem codedSendOf_none_authorize (k : ℕ+) (bs : ℕ) (held : Finset ℕ) :
    (codedSendOf k bs none).authorize held = .raw ∅ := by
  simp [codedSendOf, CodedSend.authorize]

/-- Helper: `stepHanded` preserves `TightEpochInv`. -/
theorem tightEpochInv_step_handed (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R) (la : ℕ+)
    (hR : 0 < R) (n b : ℕ)
    (ih : TightEpochInv dep lookahead c knobs p la n)
    (he : earliest
      (((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.key
        (unifiedWorld dep p))
      ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.due
      = some (.handed b)) :
    TightEpochInv dep lookahead c knobs p la (n + 1) := by
  set σ := unifiedTightSolution dep lookahead c knobs
  set w := unifiedWorld dep p
  set cfg := AlgConfig.ofDeployment dep
  set tp := tightParamsOfDeployment dep lookahead c knobs
  set st := σ.states w la n
  set stS := tightHostStateAt dep lookahead c knobs w la dep.sender n
  set hist := tightEpochHist dep lookahead c knobs w la n
  set frames := (w.source.brings b).map fun m => (m, w.target m)
  set obs : Observation H R (AlgMsg H R ℝ × CodedSend) := .handed frames (w.source.reported b)
  set t_ev := w.source.handed b
  have hbn : st.handedNext = b := by
    have hmem := (earliest_spec _ _ _ he).1
    simp only [State.due, List.mem_append, List.mem_cons, List.mem_map] at hmem
    rcases hmem with ((h1 | ⟨_, _, h2⟩) | ⟨_, _, h3⟩) | ⟨_, _, h4⟩
    · cases h1; rfl
    · cases h2
    · cases h3
    · cases h4
  have hstep : σ.states w la (n + 1)
      = { st.handle σ w la dep.sender t_ev obs with handedNext := b + 1 } := by
    change st.step σ w la = _; unfold CodedState.step; rw [he]; rfl
  have hhc1 : (σ.states w la (n + 1)).handedNext = b + 1 := by rw [hstep]
  have hcap_eq : stS.capCount = b := by
    rw [← hbn]; exact (tightDevRings_exact_run dep lookahead c knobs p la n).1
  have hring_eq := (tightDevRings_exact_run dep lookahead c knobs p la n).2.1
  rw [hbn] at hring_eq
  have hv : ∀ h', tightHostStateAt dep lookahead c knobs w la h' (n + 1)
      = if h' = dep.sender then
          (stepHost cfg tp dep.sender stS ⟨(w.clock dep.sender).read t_ev, toAlgObs obs⟩).1
        else tightHostStateAt dep lookahead c knobs w la h' n := fun h' => by
    unfold tightHostStateAt; rw [hstep]
    exact tightHostStateAt_handle_eq dep lookahead c knobs w la n dep.sender h' t_ev obs st rfl
  have hfirst_eq : (frames.head?.map Prod.fst).getD (b * cfg.capBlock) = b * cfg.capBlock := by
    dsimp only [frames]; unfold CaptureDevice.brings CaptureDevice.block
    by_cases hkp : w.source.kept b = true
    · simp only [hkp, ↓reduceIte]
      have hpos := dep.devBlockSize_pos none
      have hsub : (b + 1) * dep.devBlockSize none - b * dep.devBlockSize none
          = dep.devBlockSize none := by rw [add_mul, one_mul, Nat.add_sub_cancel_left]
      change (((List.range' (b * dep.devBlockSize none)
          ((b + 1) * dep.devBlockSize none - b * dep.devBlockSize none)).map
          fun m => (m, w.target m)).head?.map Prod.fst).getD (b * cfg.capBlock)
        = b * cfg.capBlock
      rw [hsub]
      cases hsz : dep.devBlockSize none with
      | zero => omega
      | succ k =>
          simp only [List.range'_succ, List.map_cons, List.head?_cons, Option.map_some, Option.getD_some]
          rw [capBlock_eq dep, hsz]
    · simp [hkp]
  have hcapRead_eq :
      sMax (sSub ((w.clock dep.sender).read t_ev) (sMul (AlgScalar.ofNat 2) cfg.capBufDur))
        (sMin ((w.clock dep.sender).read t_ev)
          (sAdd (updateDevOrigin tp.devWin cfg.blockDur b
              (sSub (safeDevReport tp.knobs.devClampTol (sNeg cfg.blockDur)
                  ((w.clock dep.sender).read t_ev) (w.source.reported b))
                (sDiv (sSub (AlgScalar.ofNat ((frames.head?.map Prod.fst).getD (b * cfg.capBlock)))
                  (AlgScalar.ofNat (b * cfg.capBlock))) cfg.rate))
              stS.capRing).2
            (sDiv (AlgScalar.ofNat ((frames.head?.map Prod.fst).getD (b * cfg.capBlock))) cfg.rate)))
        = capReadExact dep p knobs b := by
    rw [hfirst_eq, hring_eq]
    unfold updateDevOrigin capReadExact
    dsimp only
    have hres : sSub (sSub (safeDevReport tp.knobs.devClampTol (sNeg cfg.blockDur)
          ((w.clock dep.sender).read t_ev) (w.source.reported b))
        (sDiv (sSub (AlgScalar.ofNat (b * cfg.capBlock)) (AlgScalar.ofNat (b * cfg.capBlock))) cfg.rate))
        (sMul (AlgScalar.ofNat b) cfg.blockDur) = capDevResid dep p knobs b := by
      unfold capDevResid
      change (safeDevReport knobs.devClampTol (-cfg.blockDur) ((w.clock dep.sender).read t_ev)
        (w.source.reported b) - (((b * cfg.capBlock : ℕ) : ℝ) - ((b * cfg.capBlock : ℕ) : ℝ)) / cfg.rate)
        - (b : ℝ) * cfg.blockDur = _
      ring
    rw [hres]
    have hdev_eq : tp.devWin = 2 * knobs.devWinHalf + 1 := rfl
    have hpush : pushBounded (2 * knobs.devWinHalf + 1) (b, capDevResid dep p knobs b)
          ((List.range' (b - min b (2 * knobs.devWinHalf + 1)) (min b (2 * knobs.devWinHalf + 1))).map
            fun b' => (b', capDevResid dep p knobs b'))
        = (List.range' (b + 1 - min (b + 1) (2 * knobs.devWinHalf + 1))
            (min (b + 1) (2 * knobs.devWinHalf + 1))).map fun b' => (b', capDevResid dep p knobs b') := by
      unfold pushBounded; dsimp only
      have hrc : List.range' (b - min b (2 * knobs.devWinHalf + 1)) (min b (2 * knobs.devWinHalf + 1)) ++ [b]
          = List.range' (b - min b (2 * knobs.devWinHalf + 1)) (min b (2 * knobs.devWinHalf + 1) + 1) := by
        have heq : b - min b (2 * knobs.devWinHalf + 1) + 1 * min b (2 * knobs.devWinHalf + 1) = b := by
          rw [one_mul]; exact Nat.sub_add_cancel (Nat.min_le_left b _)
        simpa [heq] using (List.range'_concat (s := b - min b (2 * knobs.devWinHalf + 1))
          (n := min b (2 * knobs.devWinHalf + 1)) (step := 1)).symm
      have h1 : (List.range' (b - min b (2 * knobs.devWinHalf + 1))
            (min b (2 * knobs.devWinHalf + 1))).map (fun b' => (b', capDevResid dep p knobs b'))
            ++ [(b, capDevResid dep p knobs b)]
          = (List.range' (b - min b (2 * knobs.devWinHalf + 1))
            (min b (2 * knobs.devWinHalf + 1) + 1)).map (fun b' => (b', capDevResid dep p knobs b')) := by
        rw [← hrc, List.map_append, List.map_singleton]
      rw [h1, List.length_map, List.length_range', ← List.map_drop, List.drop_range', mul_one]
      have hlen_m : min b (2 * knobs.devWinHalf + 1) + 1
          - (min b (2 * knobs.devWinHalf + 1) + 1 - (2 * knobs.devWinHalf + 1))
          = min (b + 1) (2 * knobs.devWinHalf + 1) := by omega
      have hst_m : b - min b (2 * knobs.devWinHalf + 1)
          + (min b (2 * knobs.devWinHalf + 1) + 1 - (2 * knobs.devWinHalf + 1))
          = b + 1 - min (b + 1) (2 * knobs.devWinHalf + 1) := by omega
      rw [hlen_m, hst_m]
    rw [hdev_eq, hpush, List.map_map]
    change max (((w.clock dep.sender).read t_ev) - ((2 : ℕ) : ℝ) * cfg.capBufDur)
      (min ((w.clock dep.sender).read t_ev)
        (medianK ((List.range' (b + 1 - min (b + 1) (2 * knobs.devWinHalf + 1))
          (min (b + 1) (2 * knobs.devWinHalf + 1))).map (capDevResid dep p knobs))
          + ((b * cfg.capBlock : ℕ) : ℝ) / cfg.rate)) = _
    norm_num; rfl
  set tgtLat := (frames.head?.map Prod.snd).getD stS.lastTarget
  set tgtStep := gridPoint tp.knobs.latGrid tp.knobs.maxLat 1
  set allRemotesKnown := cfg.remotes.all fun d => (lookupEdge stS.edges d).isSome
  set tgtChanged := (stS.capCount == 0 && cfg.remotes.isEmpty)
    || (allRemotesKnown && AlgScalar.lt tgtStep (AlgScalar.abs (sSub tgtLat stS.lastTarget)))
  have hhist_next : tightEpochHist dep lookahead c knobs w la (n + 1)
      = if tgtChanged then
          stepEpochHist cfg tp stS stS.edges tgtLat (stS.curRoundStats :: stS.roundHist) hist
        else hist := by
    unfold tightEpochHist; dsimp only; rw [he]
  have hupd_aux : ∀ (hist1 : List (TightEpoch R)),
      hist1 = (if tgtChanged then
          stepEpochHist cfg tp stS stS.edges tgtLat (stS.curRoundStats :: stS.roundHist) hist
        else hist) →
      (hist1 = []
        ↔ (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).levels.isEmpty = true)
      ∧ (∀ hne : hist1 ≠ [], (hist1.head hne).sw = 0)
      ∧ (∀ i (hi : i + 1 < hist1.length),
          (hist1[i]'(by omega)).sw + levelSwitchCooldown cfg knobs ≤ (hist1[i + 1]'hi).sw)
      ∧ (∀ e ∈ hist1, e.sw ≤ b * cfg.capBlock)
      ∧ (∀ e ∈ hist1, GoodEpoch dep lookahead c knobs p e)
      ∧ (if hne : hist1 ≠ [] then
            (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).switchFrame
              = (hist1.getLast hne).sw
              ∧ levelListFn knobs.maxLat
                  (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).levels
                = (hist1.getLast hne).lv
              ∧ levelListFn knobs.maxLat
                  (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).prevLevels
                = if h1 : 1 < hist1.length then (hist1[hist1.length - 2]'(by omega)).lv
                  else (hist1.getLast hne).lv
          else (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).switchFrame = 0)
      ∧ ((tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).edges ≠ [] →
          (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).levels.isEmpty = false)
      ∧ (∀ prevLv0 lv0 sw0, ValidLevelTriple hist knobs.maxLat prevLv0 lv0 sw0 →
          ValidLevelTriple hist1 knobs.maxLat prevLv0 lv0 sw0)
      ∧ (∀ q < b * cfg.capBlock, ∀ sw0, (∀ e ∈ hist, e.sw ≤ q → e.sw ≤ sw0) →
          ∀ e ∈ hist1, e.sw ≤ q → e.sw ≤ sw0)
      ∧ (∀ e ∈ hist1,
          e.sw ≤ (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).switchFrame)
      ∧ ((tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).levels.isEmpty = true →
          stS.levels.isEmpty = true) := by
    rintro _ rfl
    have hstS1_eq : tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)
        = (stepHost cfg tp dep.sender stS ⟨(w.clock dep.sender).read t_ev, toAlgObs obs⟩).1 := by
      rw [hv dep.sender, ite_eq_left rfl]
    rw [hstS1_eq]
    dsimp only [obs, stepHost, toAlgObs, stepHanded]
    have hcfg_s : dep.sender = cfg.sender := rfl
    by_cases htc : tgtChanged = true
    · have hres := updateSenderLevels_stepEpochHist dep lookahead c hk p hR hcap_eq
        ih.hist_empty_iff ih.hist_head_zero ih.hist_spaced
        (fun e he => hbn ▸ ih.hist_sw_le e he) ih.hist_good ih.sender_at_tip
        (fun peer est hne hlk => unifiedTightSolution_edge_minRtt_ge_baseRtt dep lookahead c knobs p la n hne hlk)
        (tgtLat := tgtLat) (rounds := stS.curRoundStats :: stS.roundHist)
      have htc_u : ((stS.capCount == 0 && cfg.remotes.isEmpty)
          || ((cfg.remotes.all fun d => (lookupEdge stS.edges d).isSome)
              && AlgScalar.lt (gridPoint tp.knobs.latGrid tp.knobs.maxLat 1)
                (AlgScalar.abs (sSub ((frames.head?.map Prod.snd).getD stS.lastTarget) stS.lastTarget))))
          = true := htc
      simp only [htc, htc_u, hcfg_s, decide_true, Bool.true_and, ↓reduceIte]
      obtain ⟨h1, h2, h3, h4, h5, h6, hne_lv, hval, hq, hsw_all⟩ := hres
      exact ⟨h1, h2, h3, h4, h5, h6, fun _ => hne_lv, hval, hq, hsw_all,
        fun h => by have hc := h.symm.trans hne_lv; cases hc⟩
    · have htc_f : tgtChanged = false := Bool.eq_false_iff.mpr htc
      have htc_u : ((stS.capCount == 0 && cfg.remotes.isEmpty)
          || ((cfg.remotes.all fun d => (lookupEdge stS.edges d).isSome)
              && AlgScalar.lt (gridPoint tp.knobs.latGrid tp.knobs.maxLat 1)
                (AlgScalar.abs (sSub ((frames.head?.map Prod.snd).getD stS.lastTarget) stS.lastTarget))))
          = false := htc_f
      simp only [htc_f, htc_u, hcfg_s, decide_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      exact ⟨ih.hist_empty_iff, ih.hist_head_zero, ih.hist_spaced,
        fun e he => hbn ▸ ih.hist_sw_le e he, ih.hist_good, ih.sender_at_tip,
        ih.edges_nonempty_levels, fun _ _ _ hv => hv, fun _ _ _ hold => hold,
        sender_switchFrame_ge_hist dep lookahead c knobs p la ih, id⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, hval_up, hq_up, hsw_all, hlv_mono⟩ :=
    hupd_aux (tightEpochHist dep lookahead c knobs w la (n + 1)) hhist_next
  have hsends_audio : ∀ dst msg sym?,
      (dst, msg, sym?) ∈ (stepHost cfg tp dep.sender stS
        ⟨(w.clock dep.sender).read t_ev, toAlgObs obs⟩).2.sends →
      dst ≠ dep.sender ∧
      let stS1 := tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)
      let info := syncInfoFor tp stS1 dst ((w.clock dep.sender).read t_ev)
      msg = .audio b (b * cfg.capBlock) (capReadExact dep p knobs b) tgtLat true info := by
    intro dst msg sym? hsm
    have hcand := gateOutbound_mem' hsm
    dsimp only [stepHost, toAlgObs] at hcand
    have hcfg_s : dep.sender = cfg.sender := rfl
    rw [ite_eq_left hcfg_s] at hcand
    have hctrl : (stepHanded cfg tp dep.sender stS ((w.clock dep.sender).read t_ev)
        frames (w.source.reported b)).ctrl = [] := rfl
    rw [hctrl, List.map_nil, List.append_nil, List.mem_map] at hcand
    obtain ⟨⟨d', m', s'⟩, hdm, heq⟩ := hcand
    injection heq with hd' hrest; injection hrest with hm' _; subst hd'; subst hm'
    unfold stepHanded at hdm; dsimp only at hdm
    rw [List.mem_flatMap] at hdm
    obtain ⟨d0, hd0_rem, hdm0⟩ := hdm
    have hd0_ne : d0 ≠ dep.sender := mem_remotes_ne_sender dep hd0_rem
    by_cases hlost : frames.isEmpty = true
    · simp [hlost] at hdm0
    · simp only [hlost, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hdm0
      have hsync_eq :
          syncInfoFor tp
            { stS with
              prevLevels := (if (dep.sender = cfg.sender && tgtChanged) = true then
                updateSenderLevels cfg tp stS stS.edges tgtLat (stS.curRoundStats :: stS.roundHist)
                else (stS.prevLevels, stS.levels, stS.switchFrame)).1
              levels := (if (dep.sender = cfg.sender && tgtChanged) = true then
                updateSenderLevels cfg tp stS stS.edges tgtLat (stS.curRoundStats :: stS.roundHist)
                else (stS.prevLevels, stS.levels, stS.switchFrame)).2.1
              switchFrame := (if (dep.sender = cfg.sender && tgtChanged) = true then
                updateSenderLevels cfg tp stS stS.edges tgtLat (stS.curRoundStats :: stS.roundHist)
                else (stS.prevLevels, stS.levels, stS.switchFrame)).2.2
              lastTarget := tgtLat } d0 ((w.clock dep.sender).read t_ev)
          = syncInfoFor tp (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)) d0
              ((w.clock dep.sender).read t_ev) := by
        rw [hv dep.sender, ite_eq_left rfl]; rfl
      rcases hdm0 with hsys | hpar
      · injection hsys with hd0 hrest0; injection hrest0 with hm0 _
        subst hd0; subst hm0
        refine ⟨hd0_ne, ?_⟩
        dsimp only
        rw [hsync_eq, hcap_eq, hcapRead_eq, hfirst_eq]
      · cases hslot : pacedParitySlot tp.fecK
            (min tp.fecParities (assocGet stS.fecPar d0 0)) stS.capCount with
        | none => rw [hslot] at hpar; cases hpar
        | some j =>
            rw [hslot] at hpar; dsimp only at hpar
            by_cases hok : ((List.range tp.fecK).all fun m =>
                stS.cache.any fun e => e.1 == (stS.capCount / tp.fecK - 1) * tp.fecK + m) = true
            · rw [ite_eq_left hok, List.mem_singleton] at hpar
              injection hpar with hd0 hrest0; injection hrest0 with hm0 _
              subst hd0; subst hm0
              refine ⟨hd0_ne, ?_⟩
              dsimp only
              rw [hsync_eq, hcap_eq, hcapRead_eq, hfirst_eq]
            · rw [ite_eq_right hok] at hpar; cases hpar
  have hobs_lt : ∀ q ∈ obs.frames, q < (b + 1) * cfg.capBlock := by
    intro q hq
    dsimp only [obs, Observation.frames] at hq
    rw [List.mem_toFinset, List.mem_map] at hq
    obtain ⟨⟨m, _⟩, hm, rfl⟩ := hq
    rw [List.mem_map] at hm
    obtain ⟨m', hm', hm_eq⟩ := hm
    injection hm_eq with hm'_eq; subst hm'_eq
    unfold CaptureDevice.brings CaptureDevice.block at hm'
    by_cases hkp : w.source.kept b = true
    · simp only [hkp, ↓reduceIte, List.mem_range'] at hm'
      obtain ⟨j, hj, rfl⟩ := hm'
      rw [one_mul, capBlock_eq dep]
      change b * dep.devBlockSize none + j < (b + 1) * dep.devBlockSize none
      have hj' : j < (b + 1) * dep.devBlockSize none - b * dep.devBlockSize none := hj
      have hmul : (b + 1) * dep.devBlockSize none = b * dep.devBlockSize none + dep.devBlockSize none := by
        rw [add_mul, one_mul]
      omega
    · simp [hkp] at hm'
  have hstS_vt : ValidLevelTriple (tightEpochHist dep lookahead c knobs w la (n + 1)) knobs.maxLat
      (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).prevLevels
      (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).levels
      (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).switchFrame :=
    sender_validLevelTriple_of_tip h1 h6
  have hheld_next : ∀ h', (σ.states w la (n + 1)).held h'
      = if h' = dep.sender then st.held dep.sender ∪ obs.frames else st.held h' := fun h' => by
    rw [hstep]; dsimp only [CodedState.handle]
    rw [sendAll_held_eq]; dsimp only [CodedState.observe]
    by_cases hEq : h' = dep.sender
    · subst hEq; simp
    · simp [hEq]
  have hsym_next : ∀ h' g, (σ.states w la (n + 1)).symbols h' g = st.symbols h' g := fun h' g => by
    rw [hstep]; dsimp only [CodedState.handle]
    rw [sendAll_symbols_eq]; dsimp only [CodedState.observe, CodedState.symbolsAfter]
    by_cases hEq : h' = dep.sender
    · subst hEq; simp
    · simp [hEq]
  have hlt_succ : b * cfg.capBlock < (b + 1) * cfg.capBlock := by
    have hcb : 0 < cfg.capBlock := by rw [capBlock_eq dep]; exact dep.devBlockSize_pos none
    rw [add_mul, one_mul]; omega
  refine
    { hist_empty_iff := h1
      hist_head_zero := h2
      hist_spaced := h3
      hist_sw_le := fun e he => by rw [hhc1]; exact (h4 e he).trans hlt_succ.le
      hist_good := h5
      sender_at_tip := h6
      edges_nonempty_levels := h7
      host_triple := fun h' => by
        by_cases hEq : h' = dep.sender
        · subst hEq; exact hstS_vt
        · rw [hv h', ite_eq_right hEq]; exact hval_up _ _ _ (ih.host_triple h')
      remote_ready_nonempty := fun h' info hne hsy hr => by
        rw [hv h', ite_eq_right hne] at hsy ⊢
        exact ih.remote_ready_nonempty h' info hne hsy hr
      inFlight_inv := fun m hm => by
        rw [hstep] at hm
        rcases tightHostStateAt_handle_inFlight_exact dep lookahead c knobs w la n dep.sender t_ev
            obs st rfl hm with hold | ⟨dst, msg, sym?, hsm, ho, hd, hm1, hm2⟩
        · obtain ⟨hsy, haud, hfb, hraw, hfec⟩ := ih.inFlight_inv m hold
          refine ⟨fun info hi => ⟨hval_up _ _ _ (hsy info hi).1, (hsy info hi).2⟩,
            fun seq first capR tgt fr info ha =>
              ⟨hval_up _ _ _ (haud seq first capR tgt fr info ha).1,
                (haud seq first capR tgt fr info ha).2.1,
                fun hor => by
                  obtain ⟨hs, hf, hc⟩ := (haud seq first capR tgt fr info ha).2.2 hor
                  rw [hhc1]; rw [hbn] at hs; exact ⟨Nat.lt_succ_of_lt hs, hf, hc⟩⟩,
            hfb, hraw, fun g i hgi => ?_⟩
          obtain ⟨hor, hdst, seq, first, capR, tgt, fr, info, ha, hqall⟩ := hfec g i hgi
          refine ⟨hor, hdst, seq, first, capR, tgt, fr, info, ha, fun q hq => ?_⟩
          obtain ⟨hqlt, hswq⟩ := hqall q hq
          rw [hbn] at hqlt
          exact ⟨by rw [hhc1]; exact hqlt.trans hlt_succ, hq_up q hqlt info.switchFrame hswq⟩
        · obtain ⟨hdst_ne, hmsg_eq⟩ := hsends_audio dst msg sym? hsm
          set info := syncInfoFor tp
            (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1))
            dst ((w.clock dep.sender).read t_ev)
          have hinfo_vt := syncInfoFor_validLevelTriple dep lookahead c knobs hR hstS_vt h7 dst
            ((w.clock dep.sender).read t_ev)
          have hmsg' : m.contents.1 = .audio b (b * cfg.capBlock) (capReadExact dep p knobs b)
              tgtLat true info := hm1.trans hmsg_eq
          refine ⟨fun _ hi => (by rw [hmsg'] at hi; cases hi),
            fun seq first capR tgt fr info' ha => ?_,
            fun _ _ _ hfb => (by rw [hmsg'] at hfb; cases hfb),
            fun F hF => ?_, fun g i hgi => ?_⟩
          · rw [hmsg'] at ha
            injection ha with h1' h2' h3' _ _ h6'
            subst h1'; subst h2'; subst h3'; subst h6'
            exact ⟨hinfo_vt.1, fun _ => hinfo_vt.2, fun _ => ⟨by rw [hhc1]; omega, rfl, rfl⟩⟩
          · rw [hm2] at hF
            cases sym? with
            | none => simp [codedSendOf, CodedSend.authorize] at hF; exact hF.symm
            | some gi =>
                simp only [codedSendOf, CodedSend.authorize] at hF
                by_cases hsub : (fecGroup (DerivedParams.fecKPos tp) cfg.capBlock gi.1).needs gi.2
                    ⊆ st.held dep.sender ∪ obs.frames
                · rw [ite_eq_left hsub] at hF; cases hF
                · rw [ite_eq_right hsub] at hF; injection hF with heq; exact heq.symm
          · have hsub : g.needs i ⊆ st.held dep.sender ∪ obs.frames := by
              have h1' : m.contents.2.needs = g.needs i := by rw [hgi]; rfl
              rw [← h1', hm2]; exact CodedSend.needs_authorize _ _
            refine ⟨ho, hd ▸ hdst_ne, b, b * cfg.capBlock, capReadExact dep p knobs b, tgtLat,
              true, info, hmsg', fun q hq => ?_⟩
            have hq_lt : q < (b + 1) * cfg.capBlock := by
              rcases Finset.mem_union.mp (hsub hq) with h1' | h2'
              · have := (ih.held_inv dep.sender q h1').1; rw [hbn] at this; exact this.trans hlt_succ
              · exact hobs_lt q h2'
            refine ⟨by rw [hhc1]; exact hq_lt, fun e he _ => ?_⟩
            rw [syncInfoFor_switchFrame]; exact hsw_all e he
      symbols_inv := fun h' g i hi q hq => by
        rw [hsym_next] at hi
        obtain ⟨hqlt, hswq⟩ := ih.symbols_inv h' g i hi q hq
        rw [hbn] at hqlt
        refine ⟨by rw [hhc1]; exact hqlt.trans hlt_succ, ?_⟩
        by_cases hEq : h' = dep.sender
        · subst hEq; exact fun e he _ => hsw_all e he
        · rw [hv h', ite_eq_right hEq]; exact hq_up q hqlt _ hswq
      held_inv := fun h' q hq => by
        rw [hheld_next] at hq
        by_cases hEq : h' = dep.sender
        · subst hEq
          rw [ite_eq_left rfl, Finset.mem_union] at hq
          refine ⟨?_, fun e he _ => hsw_all e he⟩
          rw [hhc1]
          rcases hq with h1' | h2'
          · have := (ih.held_inv dep.sender q h1').1; rw [hbn] at this; exact this.trans hlt_succ
          · exact hobs_lt q h2'
        · rw [ite_eq_right hEq] at hq
          rw [hv h', ite_eq_right hEq]
          obtain ⟨hqlt, hswq⟩ := ih.held_inv h' q hq
          rw [hbn] at hqlt
          exact ⟨by rw [hhc1]; exact hqlt.trans hlt_succ, hq_up q hqlt _ hswq⟩
      cache_capRead := fun entry hent => by
        rw [hv dep.sender, ite_eq_left rfl] at hent
        dsimp only [obs, stepHost, toAlgObs, stepHanded] at hent
        split_ifs at hent
        · obtain ⟨h1', h2', h3'⟩ := ih.cache_capRead entry hent
          rw [hhc1]; rw [hbn] at h1'; exact ⟨Nat.lt_succ_of_lt h1', h2', h3'⟩
        · unfold pushBounded at hent
          have hmem := List.mem_of_mem_drop hent
          rw [List.mem_append, List.mem_singleton] at hmem
          rcases hmem with hold | rfl
          · obtain ⟨h1', h2', h3'⟩ := ih.cache_capRead entry hold
            rw [hhc1]; rw [hbn] at h1'; exact ⟨Nat.lt_succ_of_lt h1', h2', h3'⟩
          · rw [hhc1, hcap_eq, hcapRead_eq, hfirst_eq]
            exact ⟨Nat.lt_succ_self b, rfl, rfl⟩
      capRef_exact := fun h' ref refRead tgt hcr => by
        rw [hv h'] at hcr
        by_cases hEq : h' = dep.sender
        · subst hEq; rw [ite_eq_left rfl] at hcr
          dsimp only [obs, stepHost, toAlgObs, stepHanded] at hcr
          split_ifs at hcr
          · obtain ⟨bc, hlt, h1', h2'⟩ := ih.capRef_exact dep.sender ref refRead tgt hcr
            rw [hhc1]; rw [hbn] at hlt; exact ⟨bc, Nat.lt_succ_of_lt hlt, h1', h2'⟩
          · injection hcr with h1'; injection h1' with href' h2'; injection h2' with hread' _
            refine ⟨b, by rw [hhc1]; exact Nat.lt_succ_self b, ?_, ?_⟩
            · rw [← href', hcap_eq, hfirst_eq]
            · rw [← hread', hcap_eq, hcapRead_eq]
        · rw [ite_eq_right hEq] at hcr
          obtain ⟨bc, hlt, h1', h2'⟩ := ih.capRef_exact h' ref refRead tgt hcr
          rw [hhc1]; rw [hbn] at hlt; exact ⟨bc, Nat.lt_succ_of_lt hlt, h1', h2'⟩
      sender_ready_or_timer := fun he_lv => by
        have hstS_e : stS.levels.isEmpty = true := hlv_mono he_lv
        obtain ⟨hep0, htm_ih⟩ := ih.sender_ready_or_timer hstS_e
        have hep0' : (tightHostStateAt dep lookahead c knobs w la dep.sender (n + 1)).epochCap = 0 := by
          rw [hv dep.sender, ite_eq_left rfl]; exact hep0
        refine ⟨hep0', fun _ => ?_⟩
        by_cases htk : stS.ticking = true
        · obtain ⟨u, hu_mem, hu_h, hu_t⟩ := htm_ih htk
          refine ⟨u, ?_, hu_h, hu_t⟩
          rw [hstep]; dsimp only [CodedState.handle]
          rw [sendAll_timers_eq]; exact List.mem_append_left _ hu_mem
        · have htk_f : stS.ticking = false := Bool.eq_false_iff.mpr htk
          have hb0 : b = 0 := hbn.symm.trans (sender_ticking_false_handedNext_zero dep lookahead c knobs p la n htk_f)
          have htev_le : t_ev ≤ w.source.handed (tightInitRoundBlocks dep knobs) := by
            dsimp only [t_ev]; rw [hb0]; exact w.source.handed_mono (Nat.zero_le _)
          obtain ⟨u, hu_m, hu_h, hu_t⟩ := sender_handle_schedules_timer dep lookahead c hk p la n
            t_ev obs st rfl (Or.inr htk_f) htev_le
          exact ⟨u, by rw [hstep]; exact hu_m, hu_h, hu_t⟩ }

/-- Helper: `stepAsked` preserves `TightEpochInv`. -/
theorem tightEpochInv_step_asked (dep : Deployment H R) (lookahead : ℕ+) (c : Weights)
    {knobs : TightKnobs ℝ} (hk : TightKnobsValid knobs) (p : UnifiedSpace H R) (la : ℕ+)
    (n : ℕ) (r : Fin R) (b : ℕ)
    (ih : TightEpochInv dep lookahead c knobs p la n)
    (he : earliest
      (((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.key
        (unifiedWorld dep p))
      ((unifiedTightSolution dep lookahead c knobs).states (unifiedWorld dep p) la n).toState.due
      = some (.asked r b)) :
    TightEpochInv dep lookahead c knobs p la (n + 1) := by
  set σ := unifiedTightSolution dep lookahead c knobs
  set w := unifiedWorld dep p
  set cfg := AlgConfig.ofDeployment dep
  set tp := tightParamsOfDeployment dep lookahead c knobs
  set st := σ.states w la n
  set h := dep.host r
  set t_ev := (w.speaker r).asked b
  set obs : Observation H R (AlgMsg H R ℝ × CodedSend) :=
    .asked r ((w.speaker r).block b) ((w.speaker r).reported b)
  have hstep : σ.states w la (n + 1)
      = { st.handle σ w la h t_ev obs with askedNext := Function.update st.askedNext r (b + 1) } := by
    change st.step σ w la = _; unfold CodedState.step; rw [he]; rfl
  have hhist : tightEpochHist dep lookahead c knobs w la (n + 1)
      = tightEpochHist dep lookahead c knobs w la n := by
    have he' : earliest (((unifiedTightSolution dep lookahead c knobs).states w la n).toState.key w)
        ((unifiedTightSolution dep lookahead c knobs).states w la n).toState.due
        = some (.asked r b) := he
    simp only [tightEpochHist, he']
  have hv : ∀ h', tightHostStateAt dep lookahead c knobs w la h' (n + 1)
      = if h' = h then
          (stepHost cfg tp h (tightHostStateAt dep lookahead c knobs w la h n)
            ⟨(w.clock h).read t_ev, toAlgObs obs⟩).1
        else tightHostStateAt dep lookahead c knobs w la h' n := fun h' => by
    unfold tightHostStateAt; rw [hstep]
    exact tightHostStateAt_handle_eq dep lookahead c knobs w la n h h' t_ev obs st rfl
  have hhc : (σ.states w la (n + 1)).handedNext = st.handedNext := by
    rw [hstep]; dsimp only [CodedState.handle]; rw [sendAll_handedNext_eq]; rfl
  have hheld : ∀ h', (σ.states w la (n + 1)).held h' = st.held h' := fun h' => by
    rw [hstep]; dsimp only [CodedState.handle]
    rw [sendAll_held_eq]; dsimp only [CodedState.observe, obs, Observation.frames]
    by_cases hEq : h' = h
    · subst hEq; simp
    · simp [hEq]
  have hsym : ∀ h' g, (σ.states w la (n + 1)).symbols h' g = st.symbols h' g := fun h' g => by
    rw [hstep]; dsimp only [CodedState.handle]
    rw [sendAll_symbols_eq]; dsimp only [CodedState.observe, CodedState.symbolsAfter, obs]
    by_cases hEq : h' = h
    · subst hEq; simp
    · simp [hEq]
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
    rw [hstep] at hm
    rcases tightHostStateAt_handle_inFlight_exact dep lookahead c knobs w la n h t_ev obs st
        rfl hm with hold | ⟨_, _, _, hsm, _⟩
    · exact hold
    · rw [hsends_nil] at hsm; cases hsm
  have hpres : ∀ h',
      (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).prevLevels
        = (tightHostStateAt dep lookahead c knobs w la h' n).prevLevels
      ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).levels
          = (tightHostStateAt dep lookahead c knobs w la h' n).levels
      ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).switchFrame
          = (tightHostStateAt dep lookahead c knobs w la h' n).switchFrame
      ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).edges
          = (tightHostStateAt dep lookahead c knobs w la h' n).edges
      ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).sync
          = (tightHostStateAt dep lookahead c knobs w la h' n).sync
      ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).cache
          = (tightHostStateAt dep lookahead c knobs w la h' n).cache
      ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).capRef
          = (tightHostStateAt dep lookahead c knobs w la h' n).capRef
      ∧ (tightHostStateAt dep lookahead c knobs w la h' (n + 1)).epochCap
          = (tightHostStateAt dep lookahead c knobs w la h' n).epochCap := fun h' => by
    rw [hv h']
    by_cases hEq : h' = h
    · subst hEq; rw [ite_eq_left rfl]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [ite_eq_right hEq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only [w, σ, st] at hhist hhc hpres
  refine
    { hist_empty_iff := by rw [hhist, (hpres dep.sender).2.1]; exact ih.hist_empty_iff
      hist_head_zero := by rw [hhist]; exact ih.hist_head_zero
      hist_spaced := by simp only [hhist]; exact ih.hist_spaced
      hist_sw_le := by rw [hhist, hhc]; exact ih.hist_sw_le
      hist_good := by rw [hhist]; exact ih.hist_good
      sender_at_tip := by
        simp only [hhist, (hpres dep.sender).1, (hpres dep.sender).2.1, (hpres dep.sender).2.2.1]
        exact ih.sender_at_tip
      edges_nonempty_levels := by
        simp only [(hpres dep.sender).2.1, (hpres dep.sender).2.2.2.1]
        exact ih.edges_nonempty_levels
      host_triple := fun h' => by
        simp only [hhist, (hpres h').1, (hpres h').2.1, (hpres h').2.2.1]; exact ih.host_triple h'
      remote_ready_nonempty := fun h' info hne => by
        simp only [(hpres h').2.1, (hpres h').2.2.2.2.1]
        exact ih.remote_ready_nonempty h' info hne
      inFlight_inv := fun m hm => by
        simp only [hhist, hhc]; exact ih.inFlight_inv m (hinf m hm)
      symbols_inv := fun h' g i hi q hq => by
        rw [hsym] at hi
        simp only [hhist, hhc, (hpres h').2.2.1]; exact ih.symbols_inv h' g i hi q hq
      held_inv := fun h' q hq => by
        rw [hheld] at hq
        simp only [hhist, hhc, (hpres h').2.2.1]; exact ih.held_inv h' q hq
      cache_capRead := by
        simp only [hhc, (hpres dep.sender).2.2.2.2.2.1]; exact ih.cache_capRead
      capRef_exact := fun h' => by
        simp only [hhc, (hpres h').2.2.2.2.2.2.1]; exact ih.capRef_exact h'
      sender_ready_or_timer := fun he_lv => by
        rw [(hpres dep.sender).2.1] at he_lv
        obtain ⟨hep0, htm_ih⟩ := ih.sender_ready_or_timer he_lv
        refine ⟨by rw [(hpres dep.sender).2.2.2.2.2.2.2]; exact hep0, fun htk' => ?_⟩
        by_cases htk : (tightHostStateAt dep lookahead c knobs w la dep.sender n).ticking = true
        · obtain ⟨u, hu_mem, hu_h, hu_t⟩ := htm_ih htk
          refine ⟨u, ?_, hu_h, hu_t⟩
          rw [hstep]; dsimp only [CodedState.handle]
          rw [sendAll_timers_eq]; exact List.mem_append_left _ hu_mem
        · have htk_f : (tightHostStateAt dep lookahead c knobs w la dep.sender n).ticking = false :=
            Bool.eq_false_iff.mpr htk
          have hEq : dep.sender = h := by
            by_contra hne
            rw [hv dep.sender, ite_eq_right hne] at htk'; exact htk htk'
          have hhc0 := sender_ticking_false_handedNext_zero dep lookahead c knobs p la n htk_f
          have htev_le : t_ev ≤ w.source.handed (tightInitRoundBlocks dep knobs) := by
            have h1 := earliest_time_le_handed dep lookahead c knobs w la n he
            rw [hhc0] at h1
            exact h1.trans (w.source.handed_mono (Nat.zero_le _))
          obtain ⟨u, hu_m, hu_h, hu_t⟩ := sender_handle_schedules_timer dep lookahead c hk p la n
            t_ev obs st rfl (Or.inr htk_f) htev_le
          exact ⟨u, by rw [hstep, ← hEq]; exact hu_m, hu_h, hu_t⟩ }


end TightEpochInvariant

end Unisono.Solutions.Tight
