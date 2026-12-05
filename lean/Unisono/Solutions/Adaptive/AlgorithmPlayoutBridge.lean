/-
This Source Code Form is subject to the terms of the Mozilla Public
License, v. 2.0. If a copy of the MPL was not distributed with this
file, You can obtain one at https://mozilla.org/MPL/2.0/.
-/
module
public import Unisono.Solutions.Adaptive.Algorithm
public import Unisono.Solutions.Adaptive.AlgorithmInvariants
public import Unisono.Solutions.Adaptive.PlayoutOutputRates

/-!
# Bridge from the adaptive coded algorithm to playout output rates and LQR tracking

Connects the actual run of `adaptiveCodedSolution` / `adaptiveCodedSolutionOfTold` (`Algorithm`,
`AlgorithmInvariants`) directly to `PlayoutOutputRates` (`lqrSegment_roughness_le`,
`outputAccrued_le_of_muted_and_unclamped`, `alignedOutputAccrued_le_of_muted_and_unclamped`),
`LqrPlayout` (`lqrRun`, `lqrRun_unclamped_warmup_contraction`), and `CostDecompV2`
(`EpochLatencyWithin`), with zero dependence on legacy behavior/assembly modules:

* **Preliminaries — Held-interval invariants and universal causality:**
  - `candPlayable_eq_true_iff`: exact equivalence of `candPlayable` with lookahead coverage in
    `inRanges`.
  - `hostStateAt_held_subset`, `hostStateAt_held_wf_and_aligned`, `mem_coded_held_implies_inRanges`:
    soundness and block-aligned non-eviction completeness of `HostState.held` against
    `CodedState.held` (covering direct, MDS-FEC, and ARQ recovery).
  - `codedSolution_plays_causal`: every played sample of every coded solution satisfies
    `0 ≤ x` and `w.captured x < (w.speaker r).out k`.
* **Section 1 — Mute-Condition & Block-Availability Bridge:**
  - `stepAsked_plays_of_held`, `stepAsked_plays_of_coded_held`: sufficient conditions under which
    a sample is played (not muted).
  - `muted_implies_not_ready_or_missing`, `muted_implies_not_ready_or_block_missing`: exact
    contrapositive decomposition of any muted sample into late callback, `!clockReady`,
    `¬ ageBounded`, or a missing lookahead frame / capture block.
  - `card_muted_Ico_le_of_bad_and_missing_blocks`, `card_badSamples_le_outBlock_mul_badBlocks`:
    quantitative bound on muted samples in `[a, b)` in terms of bad playback blocks plus missing
    capture blocks.
* **Section 2 — Exact `LqrPlayout` Recursion & `EpochLatencyWithin` Bridge:**
  - `adaptiveCodedSolutionOfTold_lqr_step`, `adaptiveCodedSolutionOfTold_matches_lqrRun`: exact
    match between consecutive played samples of `adaptiveCodedSolutionOfTold` and
    `LqrPlayout.lqrRun` (both within and across playback blocks, using `deriveLqrGains_real_eq`).
  - `askedTarget_sub_trueTarget_le`: explicit clock/device estimation-error decomposition of
    `stepAsked`'s target position.
  - `adaptiveCodedSolutionOfTold_lqrSegment_roughness_le`,
    `adaptiveCodedSolutionOfTold_lqrSegment_roughness_of_box_le`,
    `adaptiveCodedSolutionOfTold_lqrSegment_warmup_le`: unclamped invariant-band and post-warmup
    roughness and tracking bounds.
  - `abs_latency_sub_sampleLatency_le`, `adaptiveCodedSolution_sampleLatency_age_le`,
    `adaptiveCodedSolutionOfTold_epochLatencyWithin`: tight latency tracking on good post-warmup
    frames plus deterministic `ageBounded` cap on bad/warmup frames, yielding
    `CostDecompV2.EpochLatencyWithin`.
* **Section 3 — Combined Pathwise Playout Package:**
  - `adaptiveCodedSolutionOfTold_outputAccrued_le` and `adaptiveCodedSolution_epoch_playout_bounds`:
    ready-to-use pathwise bounds combining Sections 1 & 2 with `PlayoutOutputRates`.
-/

@[expose] public noncomputable section

namespace Unisono.Solutions.Adaptive

open Unisono.Spec Unisono.Spec.CodedTransport Unisono.Spec.StreamingWorld
open Unisono.Solutions.Optimal.V2 hiding meanFin varFin shiftCost
open scoped ENNReal NNReal

variable {H : Type} {R : ℕ}

/-! ## Preliminaries: host state, held-interval invariants, and universal causality -/

section HeldAndCausality

variable [DecidableEq H]

/-- The algorithm's internal state at host `h` after `n` global events of the coded run. -/
def hostStateAt (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R) (la : ℕ+)
    (h : H) (n : ℕ) : HostState H R ℝ :=
  runHost Nat.floor Int.floor cfg p h
    ((((adaptiveCodedSolution cfg p).states w la n).views h).map toHostEvent)

/-- The LQR regulator state `(pos, pace)` of speaker `r` after `n` global events. -/
def lqrAt (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R) (la : ℕ+)
    (r : Fin R) (n : ℕ) : ℝ × ℝ :=
  (hostStateAt cfg p w la (w.host r) n).lqr r

/-- Membership of frame `j` in a list of closed frame intervals `ranges`. -/
def inRanges (ranges : List (ℕ × ℕ)) (j : ℕ) : Prop :=
  ∃ iv ∈ ranges, iv.1 ≤ j ∧ j ≤ iv.2

/-- Well-formedness of an interval list: nonempty intervals, strictly sorted with gaps `≥ 2`. -/
def WfRanges (ranges : List (ℕ × ℕ)) : Prop :=
  (∀ iv ∈ ranges, iv.1 ≤ iv.2) ∧ ranges.Pairwise (fun a b => a.2 + 1 < b.1)

/-- Every interval `(lo, hi)` in `ranges` starts and ends on capture-block boundaries of size
`bs`. -/
def BlockAligned (bs : ℕ) (ranges : List (ℕ × ℕ)) : Prop :=
  ∀ iv ∈ ranges, bs ∣ iv.1 ∧ bs ∣ (iv.2 + 1)

private theorem heldAll_eq_true_iff (ranges : List (ℕ × ℕ)) (lo hi : ℕ) :
    heldAll ranges lo hi = true ↔ ∀ j, lo ≤ j → j ≤ hi → inRanges ranges j := by
  unfold heldAll inRanges
  simp only [List.all_eq_true, List.mem_range, List.any_eq_true, decide_eq_true_eq]
  constructor
  · intro h j hlo hhi
    have := h (j - lo) (by omega)
    simpa [Nat.add_sub_of_le hlo] using this
  · intro h d hd
    exact h (lo + d) (Nat.le_add_right lo d) (by omega)

/-- **Exact characterization of `candPlayable`:** `candPlayable Nat.floor la ranges x = true` iff
`0 ≤ x` and every frame `j` within strict distance `la` of `x` lies in `ranges`. -/
theorem candPlayable_eq_true_iff (la : ℕ+) (ranges : List (ℕ × ℕ)) (x : ℝ) :
    candPlayable Nat.floor la ranges x = true
      ↔ 0 ≤ x ∧ ∀ j : ℕ, |(j : ℝ) - x| < (la : ℕ) → inRanges ranges j := by
  unfold candPlayable
  by_cases hneg : x < 0
  · simp only [hneg, ↓reduceIte, Bool.false_eq_true, false_iff, not_and]
    intro h0; exact absurd h0 (not_le.mpr hneg)
  · have hx0 : 0 ≤ x := not_lt.mp hneg
    simp only [hneg, ↓reduceIte, heldAll_eq_true_iff, hx0, true_and]
    set fl := ⌊x⌋₊
    set cl := if (fl : ℝ) = x then fl else fl + 1
    have hfl_le : (fl : ℝ) ≤ x := Nat.floor_le hx0
    have hfl_lt : x < (fl : ℝ) + 1 := Nat.lt_floor_add_one x
    have hla : 1 ≤ (la : ℕ) := la.pos
    have hiff : ∀ j : ℕ, (fl + 1 - (la : ℕ) ≤ j ∧ j ≤ cl + (la : ℕ) - 1)
        ↔ |(j : ℝ) - x| < (la : ℕ) := fun j => by
      rw [abs_lt]
      by_cases heq : (fl : ℝ) = x
      · have hcl : cl = fl := by simp only [cl, heq, ↓reduceIte]
        rw [hcl, ← heq]
        constructor
        · rintro ⟨h1, h2⟩
          have h1' : (fl : ℝ) < (j : ℝ) + ((la : ℕ) : ℝ) := by
            exact_mod_cast (by omega : fl < j + (la : ℕ))
          have h2' : (j : ℝ) < (fl : ℝ) + ((la : ℕ) : ℝ) := by
            exact_mod_cast (by omega : j < fl + (la : ℕ))
          exact ⟨by linarith, by linarith⟩
        · rintro ⟨h1, h2⟩
          have h1' : fl < j + (la : ℕ) := by
            have : (fl : ℝ) < (j + (la : ℕ) : ℕ) := by push_cast; linarith
            exact_mod_cast this
          have h2' : j < fl + (la : ℕ) := by
            have : (j : ℝ) < (fl + (la : ℕ) : ℕ) := by push_cast; linarith
            exact_mod_cast this
          omega
      · have hlt : (fl : ℝ) < x := lt_of_le_of_ne hfl_le heq
        have hcl : cl = fl + 1 := by simp only [cl, heq, ↓reduceIte]
        rw [hcl]
        constructor
        · rintro ⟨h1, h2⟩
          have h1' : (fl : ℝ) + 1 ≤ (j : ℝ) + ((la : ℕ) : ℝ) := by
            exact_mod_cast (by omega : fl + 1 ≤ j + (la : ℕ))
          have h2' : (j : ℝ) ≤ (fl : ℝ) + ((la : ℕ) : ℝ) := by
            exact_mod_cast (by omega : j ≤ fl + (la : ℕ))
          exact ⟨by linarith, by linarith⟩
        · rintro ⟨h1, h2⟩
          have h1' : fl < j + (la : ℕ) := by
            have : (fl : ℝ) < (j + (la : ℕ) : ℕ) := by push_cast; linarith
            exact_mod_cast this
          have h2' : j < fl + 1 + (la : ℕ) := by
            have : (j : ℝ) < (fl + 1 + (la : ℕ) : ℕ) := by push_cast; linarith
            exact_mod_cast this
          omega
    constructor
    · intro h j hj; exact h j ((hiff j).2 hj).1 ((hiff j).2 hj).2
    · intro h j h1 h2; exact h j ((hiff j).1 ⟨h1, h2⟩)

private theorem insertHeld_mem_gt {ranges : List (ℕ × ℕ)} {n b : ℕ}
    (hr : ∀ iv ∈ ranges, b < iv.1) (hn : b < n) :
    ∀ iv ∈ insertHeld ranges n, b < iv.1 := by
  induction ranges with
  | nil => intro iv hiv; simp [insertHeld] at hiv; rw [hiv]; exact hn
  | cons a rest ih =>
    rcases a with ⟨lo, hi⟩
    have hlo : b < lo := hr (lo, hi) List.mem_cons_self
    have hrest : ∀ iv ∈ rest, b < iv.1 := fun iv hiv => hr iv (List.mem_cons_of_mem _ hiv)
    unfold insertHeld
    split_ifs with h1 h2 h3 h4
    · intro iv hiv; rcases List.mem_cons.1 hiv with rfl | hiv
      · exact hn
      · exact hr iv hiv
    · intro iv hiv; rcases List.mem_cons.1 hiv with rfl | hiv
      · exact hn
      · exact hrest iv hiv
    · exact hr
    · cases rest with
      | nil => intro iv hiv; simp at hiv; rw [hiv]; exact hlo
      | cons a2 rest2 =>
        rcases a2 with ⟨lo2, hi2⟩
        dsimp only; split_ifs
        · intro iv hiv; rcases List.mem_cons.1 hiv with rfl | hiv
          · exact hlo
          · exact hrest iv (List.mem_cons_of_mem _ hiv)
        · intro iv hiv; rcases List.mem_cons.1 hiv with rfl | hiv
          · exact hlo
          · exact hrest iv hiv
    · intro iv hiv; rcases List.mem_cons.1 hiv with rfl | hiv
      · exact hlo
      · exact ih hrest iv hiv

private theorem insertHeld_wf {ranges : List (ℕ × ℕ)} (hwf : WfRanges ranges) (n : ℕ) :
    WfRanges (insertHeld ranges n) := by
  induction ranges with
  | nil => exact ⟨fun iv h => by simp [insertHeld] at h; rw [h], List.pairwise_singleton _ _⟩
  | cons a rest ih =>
    rcases a with ⟨lo, hi⟩
    obtain ⟨hle, hpw⟩ := hwf
    have hlo_hi : lo ≤ hi := hle (lo, hi) List.mem_cons_self
    have hrest_le : ∀ iv ∈ rest, iv.1 ≤ iv.2 := fun iv h => hle iv (List.mem_cons_of_mem _ h)
    obtain ⟨hhead_pw, hrest_pw⟩ := List.pairwise_cons.1 hpw
    have hwf_rest : WfRanges rest := ⟨hrest_le, hrest_pw⟩
    unfold insertHeld
    split_ifs with h1 h2 h3 h4
    · refine ⟨fun iv hiv => ?_, List.pairwise_cons.2 ⟨fun iv hiv => ?_, hpw⟩⟩
      · rcases List.mem_cons.1 hiv with rfl | hiv
        · exact le_rfl
        · exact hle iv hiv
      · rcases List.mem_cons.1 hiv with rfl | hiv
        · exact h1
        · have := hhead_pw iv hiv; omega
    · refine ⟨fun iv hiv => ?_, List.pairwise_cons.2 ⟨hhead_pw, hrest_pw⟩⟩
      rcases List.mem_cons.1 hiv with rfl | hiv
      · omega
      · exact hrest_le iv hiv
    · exact ⟨hle, hpw⟩
    · cases rest with
      | nil =>
        exact ⟨fun iv hiv => by simp at hiv; rw [hiv]; omega, List.pairwise_singleton _ _⟩
      | cons a2 rest2 =>
        rcases a2 with ⟨lo2, hi2⟩
        have hlo2_hi2 : lo2 ≤ hi2 := hrest_le (lo2, hi2) List.mem_cons_self
        have hgap : hi + 1 < lo2 := hhead_pw (lo2, hi2) List.mem_cons_self
        obtain ⟨h2_pw, hrest2_pw⟩ := List.pairwise_cons.1 hrest_pw
        dsimp only; split_ifs with h5
        · refine ⟨fun iv hiv => ?_, List.pairwise_cons.2 ⟨h2_pw, hrest2_pw⟩⟩
          rcases List.mem_cons.1 hiv with rfl | hiv
          · omega
          · exact hrest_le iv (List.mem_cons_of_mem _ hiv)
        · refine ⟨fun iv hiv => ?_, List.pairwise_cons.2 ⟨fun iv hiv => ?_, hrest_pw⟩⟩
          · rcases List.mem_cons.1 hiv with rfl | hiv
            · omega
            · exact hrest_le iv hiv
          · rcases List.mem_cons.1 hiv with rfl | hiv
            · dsimp only; omega
            · have := h2_pw iv hiv; dsimp only; omega
    · obtain ⟨ih_le, ih_pw⟩ := ih hwf_rest
      refine ⟨fun iv hiv => ?_, List.pairwise_cons.2 ⟨?_, ih_pw⟩⟩
      · rcases List.mem_cons.1 hiv with rfl | hiv
        · exact hlo_hi
        · exact ih_le iv hiv
      · exact insertHeld_mem_gt hhead_pw (by omega)

private theorem inRanges_insertHeld {ranges : List (ℕ × ℕ)} (hwf : WfRanges ranges) (n j : ℕ) :
    inRanges (insertHeld ranges n) j ↔ j = n ∨ inRanges ranges j := by
  induction ranges with
  | nil =>
    unfold insertHeld inRanges
    simp only [List.mem_singleton, exists_eq_left, List.not_mem_nil, false_and, exists_false,
      or_false]
    omega
  | cons a rest ih =>
    rcases a with ⟨lo, hi⟩
    obtain ⟨hle, hpw⟩ := hwf
    have hlo_hi : lo ≤ hi := hle (lo, hi) List.mem_cons_self
    obtain ⟨_, hrest_pw⟩ := List.pairwise_cons.1 hpw
    have hwf_rest : WfRanges rest := ⟨fun iv h => hle iv (List.mem_cons_of_mem _ h), hrest_pw⟩
    have hcons : ∀ (p : ℕ × ℕ) (l : List (ℕ × ℕ)),
        inRanges (p :: l) j ↔ (p.1 ≤ j ∧ j ≤ p.2) ∨ inRanges l j := fun p l => by
      unfold inRanges; simp only [List.mem_cons, exists_eq_or_imp]
    unfold insertHeld
    split_ifs with h1 h2 h3 h4
    · rw [hcons, hcons]; constructor
      · rintro (h | h)
        · exact Or.inl (by omega)
        · exact Or.inr h
      · rintro (rfl | h | h)
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
    · rw [hcons, hcons]; constructor
      · rintro (h | h)
        · by_cases hjn : j = n
          · exact Or.inl hjn
          · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr h)
      · rintro (rfl | h | h)
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
        · exact Or.inr h
    · rw [hcons]; constructor
      · intro h; exact Or.inr h
      · rintro (rfl | h)
        · exact Or.inl (by omega)
        · exact h
    · cases rest with
      | nil =>
        unfold inRanges; simp only [List.mem_singleton, exists_eq_left]; omega
      | cons a2 rest2 =>
        rcases a2 with ⟨lo2, hi2⟩
        have hlo2_hi2 : lo2 ≤ hi2 := hle (lo2, hi2) (List.mem_cons_of_mem _ List.mem_cons_self)
        dsimp only; split_ifs with h5
        · rw [hcons, hcons, hcons]
          constructor
          · rintro (h | h)
            · by_cases hjn : j = n
              · exact Or.inl hjn
              · by_cases hjh : j ≤ hi
                · exact Or.inr (Or.inl (by omega))
                · exact Or.inr (Or.inr (Or.inl (by omega)))
            · exact Or.inr (Or.inr (Or.inr h))
          · rintro (rfl | h | h | h)
            · exact Or.inl (by omega)
            · exact Or.inl (by omega)
            · exact Or.inl (by omega)
            · exact Or.inr h
        · rw [hcons, hcons, hcons, hcons]
          constructor
          · rintro (h | h | h)
            · by_cases hjn : j = n
              · exact Or.inl hjn
              · exact Or.inr (Or.inl (by omega))
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr h))
          · rintro (rfl | h | h | h)
            · exact Or.inl (by omega)
            · exact Or.inl (by omega)
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
    · rw [hcons, hcons, ih hwf_rest]
      constructor
      · rintro (h | rfl | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
      · rintro (rfl | h | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)

private theorem foldl_insertHeld_spec (ranges : List (ℕ × ℕ)) (hwf : WfRanges ranges)
    (frames : List ℕ) :
    WfRanges (frames.foldl insertHeld ranges)
      ∧ ∀ j, inRanges (frames.foldl insertHeld ranges) j ↔ inRanges ranges j ∨ j ∈ frames := by
  induction frames generalizing ranges with
  | nil => exact ⟨hwf, fun j => by simp⟩
  | cons a fs ih =>
    obtain ⟨hwf', hmem⟩ := ih (insertHeld ranges a) (insertHeld_wf hwf a)
    refine ⟨hwf', fun j => ?_⟩
    rw [List.foldl_cons, hmem j, inRanges_insertHeld hwf a j, List.mem_cons]
    tauto

private theorem inRanges_drop_imp {ranges : List (ℕ × ℕ)} {k j : ℕ}
    (h : inRanges (ranges.drop k) j) : inRanges ranges j :=
  let ⟨iv, hiv, h1, h2⟩ := h; ⟨iv, List.mem_of_mem_drop hiv, h1, h2⟩

private theorem inRanges_addHeld_imp {cap : ℕ} {ranges : List (ℕ × ℕ)} (hwf : WfRanges ranges)
    {frames : List ℕ} {j : ℕ} (h : inRanges (addHeld cap ranges frames) j) :
    inRanges ranges j ∨ j ∈ frames :=
  ((foldl_insertHeld_spec ranges hwf frames).2 j).1 (inRanges_drop_imp h)

private theorem blockAligned_of_inRanges_const {bs : ℕ} (hbs : 0 < bs) {ranges : List (ℕ × ℕ)}
    (hwf : WfRanges ranges)
    (hconst : ∀ j j', j / bs = j' / bs → (inRanges ranges j ↔ inRanges ranges j')) :
    BlockAligned bs ranges := by
  obtain ⟨hle, hpw⟩ := hwf
  have hdisj : ∀ iv₁ ∈ ranges, ∀ iv₂ ∈ ranges, iv₁ ≠ iv₂ →
      iv₁.2 + 1 < iv₂.1 ∨ iv₂.2 + 1 < iv₁.1 := by
    intro iv₁ h1 iv₂ h2 hne
    rcases List.getElem_of_mem h1 with ⟨i₁, hi₁, rfl⟩
    rcases List.getElem_of_mem h2 with ⟨i₂, hi₂, rfl⟩
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact Or.inl (List.pairwise_iff_getElem.1 hpw i₁ i₂ hi₁ hi₂ hlt)
    · exact absurd rfl hne
    · exact Or.inr (List.pairwise_iff_getElem.1 hpw i₂ i₁ hi₂ hi₁ hgt)
  intro iv hiv
  have hlo_hi := hle iv hiv
  constructor
  · by_contra hndiv
    have hpos : 0 < iv.1 % bs := Nat.pos_of_ne_zero fun h0 => hndiv (Nat.dvd_of_mod_eq_zero h0)
    have hne0 : iv.1 ≠ 0 := fun h0 => by simp [h0] at hpos
    have hdiv_eq : (iv.1 - 1) / bs = iv.1 / bs := by
      have h1 : bs * (iv.1 / bs) + iv.1 % bs = iv.1 := Nat.div_add_mod iv.1 bs
      have h2 : iv.1 - 1 = bs * (iv.1 / bs) + (iv.1 % bs - 1) := by omega
      have h3 : iv.1 % bs - 1 < bs := lt_of_le_of_lt (Nat.sub_le _ 1) (Nat.mod_lt iv.1 hbs)
      rw [h2, Nat.mul_add_div hbs, Nat.div_eq_of_lt h3, add_zero]
    obtain ⟨iv', hiv', h1, h2⟩ := (hconst (iv.1 - 1) iv.1 hdiv_eq).2 ⟨iv, hiv, le_rfl, hlo_hi⟩
    by_cases heq : iv' = iv
    · subst heq; omega
    · rcases hdisj iv' hiv' iv hiv heq with h | h <;> omega
  · by_contra hndiv
    have hpos : 0 < (iv.2 + 1) % bs :=
      Nat.pos_of_ne_zero fun h0 => hndiv (Nat.dvd_of_mod_eq_zero h0)
    have hdiv_eq : iv.2 / bs = (iv.2 + 1) / bs := by
      have h1 : bs * ((iv.2 + 1) / bs) + (iv.2 + 1) % bs = iv.2 + 1 := Nat.div_add_mod (iv.2 + 1) bs
      have h2 : iv.2 = bs * ((iv.2 + 1) / bs) + ((iv.2 + 1) % bs - 1) := by omega
      have h3 : (iv.2 + 1) % bs - 1 < bs :=
        lt_of_le_of_lt (Nat.sub_le _ 1) (Nat.mod_lt (iv.2 + 1) hbs)
      conv_lhs => rw [h2]
      rw [Nat.mul_add_div hbs, Nat.div_eq_of_lt h3, add_zero]
    obtain ⟨iv', hiv', h1, h2⟩ := (hconst iv.2 (iv.2 + 1) hdiv_eq).1 ⟨iv, hiv, hlo_hi, le_rfl⟩
    by_cases heq : iv' = iv
    · subst heq; omega
    · rcases hdisj iv' hiv' iv hiv heq with h | h <;> omega

private theorem inRanges_const_of_blockAligned {bs : ℕ} (hbs : 0 < bs) {ranges : List (ℕ × ℕ)}
    (hal : BlockAligned bs ranges) {j j' : ℕ} (hdiv : j / bs = j' / bs) :
    inRanges ranges j ↔ inRanges ranges j' := by
  have h1 : ∀ a b, a / bs = b / bs → inRanges ranges a → inRanges ranges b :=
    fun a b hd ⟨iv, hiv, hlo, hhi⟩ => by
      obtain ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩ := hal iv hiv
      refine ⟨iv, hiv, ?_, ?_⟩
      · have hq1_le : q1 ≤ a / bs := (Nat.le_div_iff_mul_le hbs).2 (by nlinarith)
        have hdm := Nat.div_mul_le_self b bs
        nlinarith
      · have hq2_gt : a / bs < q2 := by
          by_contra hge
          have hdm := Nat.div_mul_le_self a bs
          nlinarith
        have hdm := Nat.div_add_mod' b bs; have hml := Nat.mod_lt b hbs
        have : (b / bs + 1) * bs ≤ q2 * bs := Nat.mul_le_mul_right bs (by omega)
        nlinarith
  exact ⟨h1 j j' hdiv, h1 j' j hdiv.symm⟩

private theorem wf_and_aligned_drop {bs k : ℕ} {ranges : List (ℕ × ℕ)} (hwf : WfRanges ranges)
    (hal : BlockAligned bs ranges) :
    WfRanges (ranges.drop k) ∧ BlockAligned bs (ranges.drop k) :=
  ⟨⟨fun iv hiv => hwf.1 iv (List.mem_of_mem_drop hiv), hwf.2.drop⟩,
   fun iv hiv => hal iv (List.mem_of_mem_drop hiv)⟩

private theorem inRanges_drop_of_bound {bs cap : ℕ} {ranges : List (ℕ × ℕ)}
    (hwf : WfRanges ranges) (hal : BlockAligned bs ranges) {j : ℕ} (hj : inRanges ranges j)
    (hbd : ∀ m, inRanges ranges m → m < j + 2 * cap * bs) :
    inRanges (ranges.drop (ranges.length - cap)) j := by
  obtain ⟨iv, hiv, hlo, hhi⟩ := hj
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hiv
  by_cases hkeep : ranges.length - cap ≤ i
  · refine ⟨ranges[i], ?_, hlo, hhi⟩
    have hidx : i - (ranges.length - cap) < (ranges.drop (ranges.length - cap)).length := by
      simp; omega
    have heq : (ranges.drop (ranges.length - cap))[i - (ranges.length - cap)] = ranges[i] := by
      simp [List.getElem_drop, Nat.add_sub_of_le hkeep]
    rw [← heq]; exact List.getElem_mem hidx
  · exfalso
    have hstep : ∀ t (ht : t + 1 < ranges.length), ranges[t].2 + 2 * bs ≤ ranges[t + 1].2 := by
      intro t ht
      have hgap : ranges[t].2 + 1 < ranges[t + 1].1 :=
        List.pairwise_iff_getElem.1 hwf.2 t (t + 1) (by omega) ht (Nat.lt_succ_self t)
      have hle1 : ranges[t + 1].1 ≤ ranges[t + 1].2 := hwf.1 _ (List.getElem_mem ht)
      obtain ⟨_, ⟨q1, hq1⟩⟩ := hal _ (List.getElem_mem (by omega : t < ranges.length))
      obtain ⟨⟨q2, hq2⟩, ⟨q3, hq3⟩⟩ := hal _ (List.getElem_mem ht)
      have hq12 : q1 + 1 ≤ q2 := by nlinarith
      have hq23 : q2 + 1 ≤ q3 := by nlinarith
      nlinarith
    have hind : ∀ d (hd : i + d < ranges.length), ranges[i].2 + 2 * d * bs ≤ ranges[i + d].2 := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have h1 := ih (by omega)
        have h2 : ranges[i + d].2 + 2 * bs ≤ ranges[i + (d + 1)].2 := by
          simpa only [Nat.add_assoc] using hstep (i + d) (by omega)
        have h3 : 2 * (d + 1) * bs = 2 * d * bs + 2 * bs := by ring
        omega
    have hcap_lt : i + cap < ranges.length := by omega
    have hfar := hind cap hcap_lt
    have hmem : inRanges ranges ranges[i + cap].2 :=
      ⟨ranges[i + cap], List.getElem_mem hcap_lt, hwf.1 _ (List.getElem_mem hcap_lt), le_rfl⟩
    have hlt := hbd ranges[i + cap].2 hmem
    omega

private theorem stepReceived_held_lqr (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (now : ℝ) (origin : H) (contents : Msg H R ℝ)
    (brought : List ℕ) (stamp : ℝ) :
    (stepReceived Nat.floor cfg p h st now origin contents brought stamp).state.held
        = addHeld p.cacheCap st.held brought
      ∧ (stepReceived Nat.floor cfg p h st now origin contents brought stamp).state.lqr
          = st.lqr := by
  unfold stepReceived
  cases contents with
  | ping _ => dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩
  | pong _ _ _ =>
    dsimp only
    by_cases hh : h = cfg.sender
    · simp only [receivePong, hh, ↓reduceIte]
      cases peerEdge p now _ <;> exact ⟨rfl, rfl⟩
    · simp only [receivePong, hh, ↓reduceIte, and_self]
  | edgeReport _ _ => dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩
  | sync info =>
    dsimp only; split_ifs
    · exact ⟨rfl, rfl⟩
    · unfold applySync; dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩
  | audio seq first capRead tgtLat fresh info =>
    dsimp only; split_ifs
    · exact ⟨rfl, rfl⟩
    · unfold receiveAudio applySync; dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩
  | feedback fbEpoch missing stats =>
    dsimp only; split_ifs
    · unfold receiveFeedback; exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩

private theorem stepHost_held_eq (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (e : HostEvent H R ℝ) :
    (stepHost Nat.floor Int.floor cfg p h st e).1.held =
      match e.obs with
      | .handed frames _ => addHeld p.cacheCap st.held (frames.map Prod.fst)
      | .asked _ _ _ => st.held
      | .received _ _ brought _ => addHeld p.cacheCap st.held brought
      | .timer => st.held := by
  rcases e with ⟨now, obs⟩
  have hinit : (if st.ticking then st else { st with epochStart := now }).held = st.held := by
    split_ifs <;> rfl
  unfold stepHost; dsimp only
  cases obs with
  | handed frames rep => simp only [stepHanded, hinit]
  | asked r outs rep => simp only [stepAsked, hinit]
  | received origin contents brought stamp =>
    rw [(stepReceived_held_lqr cfg p h _ now origin contents brought stamp).1, hinit]
  | timer => simp only [stepTimer, hinit]; split_ifs <;> rfl

/-- **Soundness of internal held intervals (`hostStateAt_held_subset`):** every frame recorded in
`HostState.held` at step `n` genuinely belongs to the run's authoritative `CodedState.held h`. -/
theorem hostStateAt_held_subset (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R)
    (la : ℕ+) (n : ℕ) :
    ∀ h, WfRanges (hostStateAt cfg p w la h n).held
      ∧ ∀ j, inRanges (hostStateAt cfg p w la h n).held j
          → j ∈ ((adaptiveCodedSolution cfg p).states w la n).held h := by
  induction n with
  | zero =>
    intro h
    refine ⟨⟨fun _ hc => by simp [hostStateAt, runHost, runHostStep, HostState.init,
      CodedSolution.states, CodedState.start, State.start] at hc,
      by simp [hostStateAt, runHost, runHostStep, HostState.init,
        CodedSolution.states, CodedState.start, State.start]⟩, fun j hj => ?_⟩
    simp [hostStateAt, runHost, runHostStep, HostState.init, inRanges,
      CodedSolution.states, CodedState.start, State.start] at hj
  | succ n ih =>
    set σ := adaptiveCodedSolution cfg p
    obtain ⟨h₀, obs, hcase⟩ := step_eq_cases σ w la n
    have hstep : ∀ (st₀ : CodedState H R (Msg H R ℝ)),
        st₀.views = (σ.states w la n).views → st₀.held = (σ.states w la n).held →
        (σ.states w la (n + 1)).views = (st₀.handle σ w la h₀ (σ.eventTime w la n) obs).views →
        (σ.states w la (n + 1)).held = (st₀.handle σ w la h₀ (σ.eventTime w la n) obs).held → ∀ h,
          WfRanges (hostStateAt cfg p w la h (n + 1)).held
            ∧ ∀ j, inRanges (hostStateAt cfg p w la h (n + 1)).held j
                → j ∈ (σ.states w la (n + 1)).held h := by
      intro st₀ hv0 hh0 hv1 hh1 h
      unfold hostStateAt
      rw [hv1, handle_views_eq, hv0, hh1, CodedState.handle_held, hh0]
      by_cases hEq : h = h₀
      · subst hEq
        simp only [Function.update_self, List.map_append, List.map_singleton, runHost_concat,
          stepHost_held_eq, ↓reduceIte]
        obtain ⟨hwf_n, hsub_n⟩ := ih h
        cases obs with
        | handed frames rep =>
          simp only [toHostEvent, toObs, Observation.frames, Finset.mem_union, List.mem_toFinset]
          have hspec := foldl_insertHeld_spec _ hwf_n (frames.map Prod.fst)
          refine ⟨⟨fun iv hiv => hspec.1.1 iv (List.mem_of_mem_drop hiv), hspec.1.2.drop⟩,
            fun j hj => ?_⟩
          rcases inRanges_addHeld_imp hwf_n hj with h1 | h2
          · exact Or.inl (hsub_n j h1)
          · exact Or.inr h2
        | asked r outs rep =>
          simp only [toHostEvent, toObs, Observation.frames, Finset.union_empty]
          exact ⟨hwf_n, hsub_n⟩
        | received origin contents brought stamp =>
          simp only [toHostEvent, toObs, Observation.frames, Finset.mem_union]
          have hspec := foldl_insertHeld_spec _ hwf_n (brought.sort (· ≤ ·))
          refine ⟨⟨fun iv hiv => hspec.1.1 iv (List.mem_of_mem_drop hiv), hspec.1.2.drop⟩,
            fun j hj => ?_⟩
          rcases inRanges_addHeld_imp hwf_n hj with h1 | h2
          · exact Or.inl (hsub_n j h1)
          · exact Or.inr ((Finset.mem_sort (· ≤ ·)).1 h2)
        | timer =>
          simp only [toHostEvent, toObs, Observation.frames, Finset.union_empty]
          exact ⟨hwf_n, hsub_n⟩
      · simp only [Function.update_of_ne hEq, hEq, ↓reduceIte]; exact ih h
    intro h
    rcases hcase with ⟨-, -, -, hs⟩ | ⟨r, -, -, -, -, -, hs⟩ | ⟨q, -, -, -, hs⟩
      | ⟨q, u, -, -, -, -, hs⟩
    · exact hstep _ rfl rfl (by rw [hs]) (by rw [hs]) h
    · exact hstep _ rfl rfl (by rw [hs]) (by rw [hs]) h
    · exact hstep { (σ.states w la n) with inFlight := (σ.states w la n).inFlight.eraseIdx q }
        rfl rfl (by rw [hs]) (by rw [hs]) h
    · exact hstep { (σ.states w la n) with timers := (σ.states w la n).timers.eraseIdx q }
        rfl rfl (by rw [hs]) (by rw [hs]) h

private theorem mem_sendAll_shape {Msg : Type} (w : World H R) (h : H) (t : Time)
    (held : Finset ℕ) (P : CodedSend → Prop) :
    ∀ (sends : List (H × Msg × CodedSend)) (st : CodedState H R Msg),
      (∀ m ∈ st.inFlight, P m.contents.2) →
      (∀ s ∈ sends, P (s.2.2.authorize held)) →
      ∀ m ∈ (st.sendAll w h t held sends).inFlight, P m.contents.2
  | [], _, hst, _, m, hm => hst m hm
  | s :: l, st, hst, hs, m, hm => by
    refine mem_sendAll_shape w h t held P l _ (fun m' hm' => ?_)
      (fun x hx => hs x (List.mem_cons_of_mem _ hx)) m hm
    dsimp only [CodedState.send] at hm'
    cases hdel : w.network.deliver h s.1 t (st.sentCount h s.1) with
    | none => rw [hdel] at hm'; exact hst m' hm'
    | some a =>
      rw [hdel] at hm'
      rcases List.mem_append.1 hm' with h1 | h2
      · exact hst m' h1
      · simp only [List.mem_singleton] at h2; subst h2; exact hs s List.mem_cons_self

private theorem inFlight_codedSend_shape (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (w : World H R) (la : ℕ+) (n : ℕ) :
    ∀ msg ∈ ((adaptiveCodedSolution cfg p).states w la n).inFlight,
      msg.contents.2 = .raw ∅
        ∨ ∃ g i, msg.contents.2 = .fec (fecGroup p.fecK cfg.capBlock g) i := by
  let P : CodedSend → Prop := fun s =>
    s = .raw ∅ ∨ ∃ g i, s = .fec (fecGroup p.fecK cfg.capBlock g) i
  change ∀ msg ∈ ((adaptiveCodedSolution cfg p).states w la n).inFlight, P msg.contents.2
  induction n with
  | zero => intro msg hm; simp [CodedSolution.states, CodedState.start, State.start] at hm
  | succ n ih =>
    set σ := adaptiveCodedSolution cfg p
    have hhandle : ∀ (st₀ : CodedState H R (Msg H R ℝ)),
        (∀ msg ∈ st₀.inFlight, P msg.contents.2) → ∀ h t obs msg,
          msg ∈ (st₀.handle σ w la h t obs).inFlight → P msg.contents.2 := by
      intro st₀ h0 h t obs msg hm
      unfold CodedState.handle at hm; dsimp only at hm
      refine mem_sendAll_shape w h t _ P _ (st₀.observe w h t obs) h0 (fun s hs => ?_) msg hm
      simp only [σ, adaptiveCodedSolution, HostAction.toCodedAction, List.mem_map] at hs
      obtain ⟨x, -, rfl⟩ := hs
      cases hopt : x.2.2 with
      | none => left; simp [codedSendOf, CodedSend.authorize]
      | some gi =>
        simp only [codedSendOf, CodedSend.authorize]
        split_ifs
        · exact Or.inr ⟨gi.1, gi.2, rfl⟩
        · exact Or.inl rfl
    obtain ⟨h₀, obs, hcase⟩ := step_eq_cases σ w la n
    rcases hcase with ⟨-, -, -, hs⟩ | ⟨r, -, -, -, -, -, hs⟩ | ⟨q, -, -, -, hs⟩
      | ⟨q, u, -, -, -, -, hs⟩ <;> rw [hs]
    · exact fun msg hm => hhandle _ ih _ _ _ msg hm
    · exact fun msg hm => hhandle _ ih _ _ _ msg hm
    · exact fun msg hm =>
        hhandle { (σ.states w la n) with inFlight := (σ.states w la n).inFlight.eraseIdx q }
          (fun m' hm' => ih m' (List.mem_of_mem_eraseIdx hm')) _ _ _ msg hm
    · exact fun msg hm =>
        hhandle { (σ.states w la n) with timers := (σ.states w la n).timers.eraseIdx q }
          ih _ _ _ msg hm

private theorem fecGroup_recovered_blockAligned (k : ℕ+) {bs : ℕ} (hbs : 0 < bs) (g : ℕ)
    (S : Finset ℕ) {j j' : ℕ} (hdiv : j / bs = j' / bs) :
    j ∈ (fecGroup k bs g).recovered S ↔ j' ∈ (fecGroup k bs g).recovered S := by
  have hblk : ∀ (i : Fin k), j ∈ (fecGroup k bs g).blockFrames i
      ↔ j' ∈ (fecGroup k bs g).blockFrames i := fun i => by
    simp only [fecGroup, Finset.mem_Ico]
    have h1 : ∀ a, ((g * (k : ℕ) + i.val) * bs ≤ a ∧ a < (g * (k : ℕ) + i.val + 1) * bs)
        ↔ a / bs = g * (k : ℕ) + i.val := fun a => by
      have hm := Nat.div_add_mod' a bs; have hlt := Nat.mod_lt a hbs
      constructor
      · intro ⟨hlo, hhi⟩
        have := (Nat.le_div_iff_mul_le hbs).2 hlo
        have := (Nat.div_lt_iff_lt_mul hbs).2 hhi; omega
      · intro heq; rw [← hm, heq]
        exact ⟨Nat.le_add_right _ _, by rw [Nat.add_mul (g * (k : ℕ) + i.val) 1 bs, one_mul]; omega⟩
    rw [h1 j, h1 j', hdiv]
  have hfr : j ∈ (fecGroup k bs g).frames ↔ j' ∈ (fecGroup k bs g).frames := by
    simp only [FecGroup.frames, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact exists_congr hblk
  have hneeds : ∀ idx, j ∈ (fecGroup k bs g).needs idx ↔ j' ∈ (fecGroup k bs g).needs idx := by
    intro idx; unfold FecGroup.needs; split_ifs with hlt
    · exact hblk ⟨idx, hlt⟩
    · exact hfr
  unfold FecGroup.recovered; split_ifs
  · exact hfr
  · simp only [Finset.mem_biUnion]
    exact exists_congr fun idx => and_congr_right fun _ => hneeds idx

omit [DecidableEq H] in
private theorem devices_capBlock_eq {m : Told H R} :
    (ToldConfig.ofTold m).capBlock = m.devBlockSize none := by
  unfold ToldConfig.capBlock ToldConfig.ofTold
  exact max_eq_right (m.devBlockSize_pos none)

omit [DecidableEq H] in
private theorem source_block_mem_iff_div {m : Told H R} {f : Member m} {d : Draw H R}
    {w : World H R} (hw : Devices m f d w) (b j : ℕ) :
    j ∈ w.source.block b ↔ j / (ToldConfig.ofTold m).capBlock = b := by
  have hbs : 0 < (ToldConfig.ofTold m).capBlock := by
    rw [devices_capBlock_eq]; exact m.devBlockSize_pos none
  unfold CaptureDevice.block
  rw [List.mem_range'_1, hw.capture_first b, hw.capture_first (b + 1), ← devices_capBlock_eq]
  have hsub : b * (ToldConfig.ofTold m).capBlock
      + ((b + 1) * (ToldConfig.ofTold m).capBlock - b * (ToldConfig.ofTold m).capBlock)
      = (b + 1) * (ToldConfig.ofTold m).capBlock := by
    have : b * (ToldConfig.ofTold m).capBlock ≤ (b + 1) * (ToldConfig.ofTold m).capBlock :=
      Nat.mul_le_mul_right _ (Nat.le_succ b)
    omega
  rw [hsub]
  have hm := Nat.div_add_mod' j (ToldConfig.ofTold m).capBlock
  have hlt := Nat.mod_lt j hbs
  constructor
  · intro ⟨hlo, hhi⟩
    have := (Nat.le_div_iff_mul_le hbs).2 hlo
    have := (Nat.div_lt_iff_lt_mul hbs).2 hhi; omega
  · intro heq; rw [← hm, heq]
    exact ⟨Nat.le_add_right _ _, by rw [Nat.add_mul, one_mul]; omega⟩

private theorem step_cases_blockAligned {m : Told H R} {f : Member m} {d : Draw H R}
    {w : World H R} (hw : Devices m f d w) (p : ProtocolParams ℝ) (la : ℕ+) (n : ℕ) :
    let cfg := ToldConfig.ofTold m
    let σ := adaptiveCodedSolution cfg p
    σ.states w la (n + 1) = σ.states w la n
      ∨ ∃ (st₀ : CodedState H R (Msg H R ℝ)) (h₀ : H) (t : Time)
          (obs : Observation H R (Msg H R ℝ × CodedSend)),
          st₀.views = (σ.states w la n).views
          ∧ st₀.held = (σ.states w la n).held
          ∧ (σ.states w la (n + 1)).views = (st₀.handle σ w la h₀ t obs).views
          ∧ (σ.states w la (n + 1)).held = (st₀.handle σ w la h₀ t obs).held
          ∧ ∀ a b, a / cfg.capBlock = b / cfg.capBlock → (a ∈ obs.frames ↔ b ∈ obs.frames) := by
  intro cfg σ
  have hbs : 0 < cfg.capBlock := by rw [devices_capBlock_eq]; exact m.devBlockSize_pos none
  set st := σ.states w la n
  have hstep_eq : σ.states w la (n + 1) = st.step σ w la := rfl
  unfold CodedState.step at hstep_eq
  cases he : earliest (st.toState.key w) st.toState.due with
  | none => rw [he] at hstep_eq; exact Or.inl hstep_eq
  | some e =>
    rw [he] at hstep_eq
    cases e with
    | handed b =>
      dsimp only at hstep_eq
      right; refine ⟨st, _, _, _, rfl, rfl, by rw [hstep_eq], by rw [hstep_eq], fun a b' hd => ?_⟩
      simp only [Observation.frames, List.map_map, Function.comp_def, List.map_id',
        List.mem_toFinset, CaptureDevice.mem_brings, source_block_mem_iff_div hw b]; rw [hd]
    | asked r b =>
      dsimp only at hstep_eq
      right; refine ⟨st, _, _, _, rfl, rfl, by rw [hstep_eq], by rw [hstep_eq], fun _ _ _ => ?_⟩
      simp [Observation.frames]
    | arrival q =>
      dsimp only at hstep_eq
      cases hq : st.inFlight[q]? with
      | none => rw [hq] at hstep_eq; exact Or.inl hstep_eq
      | some msg =>
        rw [hq] at hstep_eq; dsimp only at hstep_eq
        right
        refine ⟨{ st with inFlight := st.inFlight.eraseIdx q }, _, _, _,
          rfl, rfl, by rw [hstep_eq], by rw [hstep_eq], fun a b' hd => ?_⟩
        simp only [Observation.frames, CodedState.brought]
        rcases inFlight_codedSend_shape cfg p w la n msg (List.mem_of_getElem? hq) with
          hraw | ⟨g, i, hfec⟩
        · rw [hraw]; simp
        · rw [hfec]; exact fecGroup_recovered_blockAligned p.fecK hbs g _ hd
    | timer q =>
      dsimp only at hstep_eq
      cases hq : st.timers[q]? with
      | none => rw [hq] at hstep_eq; exact Or.inl hstep_eq
      | some u =>
        rw [hq] at hstep_eq; dsimp only at hstep_eq
        right
        refine ⟨{ st with timers := st.timers.eraseIdx q }, _, _, _,
          rfl, rfl, by rw [hstep_eq], by rw [hstep_eq], fun _ _ _ => ?_⟩
        simp [Observation.frames]

/-- **A host holds the frames of a capture block all at once** (`coded_held_block_const`): on a
regular world, two frames of one capture block are held by a host after the same steps. -/
theorem coded_held_block_const {m : Told H R} {f : Member m} {d : Draw H R} {w : World H R}
    (hw : Devices m f d w) (p : ProtocolParams ℝ) (la : ℕ+) (n : ℕ) (h : H) {a b : ℕ}
    (hab : a / (ToldConfig.ofTold m).capBlock = b / (ToldConfig.ofTold m).capBlock) :
    a ∈ ((adaptiveCodedSolution (ToldConfig.ofTold m) p).states w la n).held h
      ↔ b ∈ ((adaptiveCodedSolution (ToldConfig.ofTold m) p).states w la n).held h := by
  induction n with
  | zero => simp [CodedSolution.states, CodedState.start, State.start]
  | succ n ih =>
    rcases step_cases_blockAligned hw p la n with hsame | ⟨st₀, h₀, t, obs, -, hh0, -, hh1, hal⟩
    · rw [hsame]
      exact ih
    · rw [hh1, CodedState.handle_held, hh0]
      split_ifs with hEq
      · subst hEq
        rw [Finset.mem_union, Finset.mem_union, ih, hal a b hab]
      · exact ih

/-- **Block-aligned held intervals on regular worlds (`hostStateAt_held_wf_and_aligned`):**
every interval in `HostState.held` is well-formed and aligned to `cfg.capBlock`. -/
theorem hostStateAt_held_wf_and_aligned {m : Told H R} {f : Member m} {d : Draw H R}
    {w : World H R} (hw : Devices m f d w) (la : ℕ+) (c : Weights) (u adaptTime : ℝ) (n : ℕ) :
    let cfg := ToldConfig.ofTold m
    let p := paramsOfTold m la c u adaptTime
    ∀ h, WfRanges (hostStateAt cfg p w la h n).held
      ∧ BlockAligned cfg.capBlock (hostStateAt cfg p w la h n).held := by
  intro cfg p
  have hbs : 0 < cfg.capBlock := by rw [devices_capBlock_eq]; exact m.devBlockSize_pos none
  induction n with
  | zero =>
    intro h
    refine ⟨(hostStateAt_held_subset cfg p w la 0 h).1, fun iv hiv => ?_⟩
    simp [hostStateAt, runHost, runHostStep, HostState.init,
      CodedSolution.states, CodedState.start, State.start] at hiv
  | succ n ih =>
    intro h
    rcases step_cases_blockAligned hw p la n with hsame | ⟨st₀, h₀, t, obs, hv0, -, hv1, -, hobs_al⟩
    · unfold hostStateAt; rw [hsame]; exact ih h
    · unfold hostStateAt; rw [hv1, handle_views_eq, hv0]
      by_cases hEq : h = h₀
      · subst hEq
        rw [Function.update_self, List.map_append, List.map_singleton, runHost_concat,
          stepHost_held_eq]
        obtain ⟨hwf_n, hal_n⟩ := ih h
        cases obs with
        | handed frames rep =>
          simp only [toHostEvent, toObs]
          have hspec := foldl_insertHeld_spec _ hwf_n (frames.map Prod.fst)
          have hconst : ∀ j j', j / cfg.capBlock = j' / cfg.capBlock →
              (inRanges ((frames.map Prod.fst).foldl insertHeld
                  (hostStateAt cfg p w la h n).held) j
                ↔ inRanges ((frames.map Prod.fst).foldl insertHeld
                  (hostStateAt cfg p w la h n).held) j') := fun j j' hd => by
            rw [hspec.2 j, hspec.2 j', inRanges_const_of_blockAligned hbs hal_n hd]
            have hmem := hobs_al j j' hd
            simp only [Observation.frames, List.mem_toFinset] at hmem; rw [hmem]
          exact wf_and_aligned_drop hspec.1 (blockAligned_of_inRanges_const hbs hspec.1 hconst)
        | asked r outs rep => exact ⟨hwf_n, hal_n⟩
        | received origin contents brought stamp =>
          simp only [toHostEvent, toObs]
          have hspec := foldl_insertHeld_spec _ hwf_n (brought.sort (· ≤ ·))
          have hconst : ∀ j j', j / cfg.capBlock = j' / cfg.capBlock →
              (inRanges ((brought.sort (· ≤ ·)).foldl insertHeld
                  (hostStateAt cfg p w la h n).held) j
                ↔ inRanges ((brought.sort (· ≤ ·)).foldl insertHeld
                  (hostStateAt cfg p w la h n).held) j') := fun j j' hd => by
            rw [hspec.2 j, hspec.2 j', inRanges_const_of_blockAligned hbs hal_n hd,
              Finset.mem_sort, Finset.mem_sort]
            exact or_congr_right (hobs_al j j' hd)
          exact wf_and_aligned_drop hspec.1 (blockAligned_of_inRanges_const hbs hspec.1 hconst)
        | timer => exact ⟨hwf_n, hal_n⟩
      · rw [Function.update_of_ne hEq]; exact ih h

private theorem coded_held_mono (σ : CodedSolution H R (Msg H R ℝ)) (w : World H R) (la : ℕ+)
    (h : H) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    (σ.states w la n₁).held h ⊆ (σ.states w la n₂).held h := by
  induction n₂, hn using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ n _ ih =>
    refine ih.trans ?_
    obtain ⟨h₀, obs, hcase⟩ := step_eq_cases σ w la n
    have h1 : ∀ (st₀ : CodedState H R (Msg H R ℝ)), st₀.held = (σ.states w la n).held →
        (σ.states w la n).held h ⊆ (st₀.handle σ w la h₀ (σ.eventTime w la n) obs).held h := by
      intro st₀ hh; rw [CodedState.handle_held, hh]
      split_ifs with hEq
      · subst hEq; intro x hx; exact Finset.mem_union_left _ hx
      · exact Finset.Subset.refl _
    rcases hcase with ⟨-, -, -, hs⟩ | ⟨r, -, -, -, -, -, hs⟩ | ⟨q, -, -, -, hs⟩
      | ⟨q, u, -, -, -, -, hs⟩ <;> rw [hs]
    · exact h1 _ rfl
    · exact h1 _ rfl
    · exact h1 _ rfl
    · exact h1 _ rfl

/-- **Non-eviction completeness of internal held intervals (`mem_coded_held_implies_inRanges`):**
on a regular world, any frame `j` held in `CodedState.held h` (whether delivered directly,
recovered by MDS-FEC, or recovered via ARQ) remains in `HostState.held` as long as every held
frame at host `h` lies below `j + 2 * p.cacheCap * cfg.capBlock`. -/
theorem mem_coded_held_implies_inRanges {m : Told H R} {f : Member m} {d : Draw H R}
    {w : World H R} (hw : Devices m f d w) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
    {n : ℕ} {h : H} {j : ℕ}
    (hj : j ∈ ((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la n).held h)
    (hbd : ∀ m' ∈ ((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la n).held h,
      m' < j + 2 * (paramsOfTold m la c u adaptTime).cacheCap * (ToldConfig.ofTold m).capBlock) :
    inRanges
      (hostStateAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la h n).held j := by
  set cfg := ToldConfig.ofTold m
  set p := paramsOfTold m la c u adaptTime
  set σ := adaptiveCodedSolution cfg p
  have hbs : 0 < cfg.capBlock := by rw [devices_capBlock_eq]; exact m.devBlockSize_pos none
  change j ∈ (σ.states w la n).held h at hj
  change ∀ m' ∈ (σ.states w la n).held h, m' < j + 2 * p.cacheCap * cfg.capBlock at hbd
  induction n with
  | zero => simp [CodedSolution.states, CodedState.start, State.start] at hj
  | succ n ih =>
    have hsub_n : (σ.states w la n).held h ⊆ (σ.states w la (n + 1)).held h :=
      coded_held_mono σ w la h (Nat.le_succ n)
    have hbd_n : ∀ m' ∈ (σ.states w la n).held h, m' < j + 2 * p.cacheCap * cfg.capBlock :=
      fun m' hm' => hbd m' (hsub_n hm')
    obtain ⟨hwf_n, hal_n⟩ := hostStateAt_held_wf_and_aligned hw la c u adaptTime n h
    have hsub_in : ∀ m', inRanges (hostStateAt cfg p w la h n).held m' →
        m' ∈ (σ.states w la n).held h := (hostStateAt_held_subset cfg p w la n h).2
    have hstep_drop : ∀ (frames : List ℕ),
        (∀ x, x ∈ frames → x ∈ (σ.states w la (n + 1)).held h) →
        (∀ a b, a / cfg.capBlock = b / cfg.capBlock → (a ∈ frames ↔ b ∈ frames)) →
        (inRanges (hostStateAt cfg p w la h n).held j ∨ j ∈ frames) →
        inRanges (addHeld p.cacheCap (hostStateAt cfg p w la h n).held frames) j := by
      intro frames hfr_sub hfr_al hmem
      have hspec := foldl_insertHeld_spec _ hwf_n frames
      have hconst : ∀ a b, a / cfg.capBlock = b / cfg.capBlock →
          (inRanges (frames.foldl insertHeld (hostStateAt cfg p w la h n).held) a
            ↔ inRanges (frames.foldl insertHeld (hostStateAt cfg p w la h n).held) b) :=
        fun a b hd => by
          rw [hspec.2 a, hspec.2 b, inRanges_const_of_blockAligned hbs hal_n hd, hfr_al a b hd]
      have hal_m := blockAligned_of_inRanges_const hbs hspec.1 hconst
      refine inRanges_drop_of_bound hspec.1 hal_m ((hspec.2 j).2 hmem) fun m' hm' => ?_
      rcases (hspec.2 m').1 hm' with h1 | h2
      · exact hbd_n m' (hsub_in m' h1)
      · exact hbd m' (hfr_sub m' h2)
    rcases step_cases_blockAligned hw p la n with
      hsame | ⟨st₀, h₀, t, obs, hv0, hh0, hv1, hh1, hobs_al⟩
    · unfold hostStateAt; rw [hsame]; rw [hsame] at hj; exact ih hj hbd_n
    · unfold hostStateAt
      rw [hv1, handle_views_eq, hv0]
      rw [hh1, CodedState.handle_held, hh0] at hj
      by_cases hEq : h = h₀
      · subst hEq
        simp only [↓reduceIte, Finset.mem_union] at hj
        rw [Function.update_self, List.map_append, List.map_singleton, runHost_concat,
          stepHost_held_eq]
        have hobs_sub : ∀ x ∈ obs.frames, x ∈ (σ.states w la (n + 1)).held h := fun x hx => by
          rw [hh1, CodedState.handle_held]; simp only [↓reduceIte]
          exact Finset.mem_union_right _ hx
        cases obs with
        | handed frames rep =>
          simp only [toHostEvent, toObs]
          refine hstep_drop (frames.map Prod.fst)
            (fun x hx => hobs_sub x (by simp [Observation.frames, hx]))
            (fun a b hd => by
              have := hobs_al a b hd; simp only [Observation.frames, List.mem_toFinset] at this
              exact this) ?_
          rcases hj with h1 | h2
          · exact Or.inl (ih h1 hbd_n)
          · simp only [Observation.frames, List.mem_toFinset] at h2; exact Or.inr h2
        | asked r outs rep =>
          simp only [Observation.frames, Finset.notMem_empty, or_false] at hj
          exact ih hj hbd_n
        | received origin contents brought stamp =>
          simp only [toHostEvent, toObs]
          refine hstep_drop (brought.sort (· ≤ ·))
            (fun x hx => hobs_sub x ((Finset.mem_sort (· ≤ ·)).1 hx))
            (fun a b hd => by rw [Finset.mem_sort, Finset.mem_sort]; exact hobs_al a b hd) ?_
          rcases hj with h1 | h2
          · exact Or.inl (ih h1 hbd_n)
          · exact Or.inr ((Finset.mem_sort (· ≤ ·)).2 h2)
        | timer =>
          simp only [Observation.frames, Finset.notMem_empty, or_false] at hj
          exact ih hj hbd_n
      · simp only [hEq, ↓reduceIte] at hj
        rw [Function.update_of_ne hEq]
        exact ih hj hbd_n

omit [DecidableEq H] in
private theorem captured_natCast (w : World H R) (n : ℕ) :
    w.captured (n : ℝ) = w.source.capture n := by
  unfold World.captured
  rw [Nat.floor_natCast, sub_self, zero_mul, add_zero]

/-- What the run plays at a sample of block `b`, from the action of the host at the step that
handles the request of the block. -/
theorem plays_eq_at_asked_step {Msg : Type} (σ : CodedSolution H R Msg) (w : World H R)
    (la : ℕ+) {r : Fin R} {b n k : ℕ} (hk : k ∈ (w.speaker r).block b)
    (hb : (σ.states w la n).askedNext r = b)
    (he : earliest ((σ.states w la n).toState.key w) ((σ.states w la n).toState.due)
      = some (.asked r b)) :
    σ.plays w la r k =
      if (w.speaker r).asked b < (w.speaker r).out k then
        playable la ((σ.states w la n).held (w.host r))
          ((σ (w.host r) ((σ.states w la n).views (w.host r)
            ++ [⟨(w.clock (w.host r)).read ((w.speaker r).asked b),
              .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩])).plays k)
      else none := by
  have hlt_next : k < (w.speaker r).first ((σ.states w la (n + 1)).askedNext r) := by
    rw [askedNext_succ_of_asked σ w la he]; exact (mem_block_iff _ b k).1 hk |>.2
  have hex : ∃ m, k < (w.speaker r).first ((σ.states w la m).askedNext r) := ⟨n + 1, hlt_next⟩
  have hfind : Nat.find hex = n + 1 := by
    apply le_antisymm
    · exact Nat.find_min' hex hlt_next
    · by_contra hlt
      have hle : Nat.find hex ≤ n := by omega
      have hmon : (σ.states w la (Nat.find hex)).askedNext r ≤ (σ.states w la n).askedNext r :=
        askedNext_monotone σ w la r hle
      rw [hb] at hmon
      have hf := (w.speaker r).first_strictMono.monotone hmon
      have hspec := Nat.find_spec hex
      have hge := (mem_block_iff _ b k).1 hk |>.1
      omega
  unfold CodedSolution.plays
  simp only [hex, ↓reduceDIte, hfind]
  change ((σ.states w la n).step σ w la).plays r k = _
  unfold CodedState.step
  rw [he]
  unfold CodedState.handle
  simp only [Observation.frames, Finset.union_empty, true_and, hk, ↓reduceIte]

/-- **Universal causality of every coded solution (`codedSolution_plays_causal`):** whenever a
coded solution plays position `x` at output sample `k`, we have `0 ≤ x` and
`w.captured x < (w.speaker r).out k`. -/
theorem codedSolution_plays_causal {Msg : Type} (σ : CodedSolution H R Msg) (w : World H R)
    (la : ℕ+) {r : Fin R} {k : ℕ} {x : ℝ} (hx : σ.plays w la r k = some x) :
    0 ≤ x ∧ w.captured x < (w.speaker r).out k := by
  obtain ⟨b, n, hk, hb, he, -⟩ := exists_asked_step_of_plays σ w la hx
  rw [plays_eq_at_asked_step σ w la hk hb he] at hx
  split_ifs at hx with hlt
  unfold playable at hx
  cases hp : (σ (w.host r) ((σ.states w la n).views (w.host r)
      ++ [⟨(w.clock (w.host r)).read ((w.speaker r).asked b),
        .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩])).plays k with
  | none => simp [hp] at hx
  | some y =>
    simp only [hp] at hx
    split_ifs at hx with hpl
    injection hx with hy; subst hy
    obtain ⟨hy0, hheld⟩ := hpl
    have hev_eq : σ.eventTime w la n = (w.speaker r).asked b := by
      unfold CodedSolution.eventTime; rw [he]; rfl
    have hcap_le : ∀ j ∈ (σ.states w la n).held (w.host r),
        w.source.capture j ≤ (w.speaker r).asked b := fun j hj => by
      obtain ⟨bj, hbj, m, hmn, hc⟩ := coded_held_implies_causal_arrival σ w la hj
      have hj_le : j ≤ w.source.first (bj + 1) - 1 := by
        unfold CaptureDevice.block at hbj; rw [List.mem_range'_1] at hbj
        have := w.source.first_strictMono (Nat.lt_succ_self bj); omega
      calc w.source.capture j
          ≤ w.source.capture (w.source.first (bj + 1) - 1) :=
            w.source.capture_strictMono.monotone hj_le
        _ ≤ w.source.handed bj := w.source.handed_after bj
        _ ≤ σ.eventTime w la m := hc.le
        _ ≤ σ.eventTime w la n := σ.eventTime_mono w la hmn.le
        _ = (w.speaker r).asked b := hev_eq
    refine ⟨hy0, ?_⟩
    by_cases heq : (⌊y⌋₊ : ℝ) = y
    · have hmem : ⌊y⌋₊ ∈ (σ.states w la n).held (w.host r) :=
        hheld ⌊y⌋₊ (by rw [heq, sub_self, abs_zero]; exact Nat.cast_pos.mpr la.pos)
      rw [← heq, captured_natCast]
      exact (hcap_le ⌊y⌋₊ hmem).trans_lt hlt
    · have hfl_lt : (⌊y⌋₊ : ℝ) < y := lt_of_le_of_ne (Nat.floor_le hy0) heq
      have hfl_top : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
      have hmem : ⌊y⌋₊ + 1 ∈ (σ.states w la n).held (w.host r) := by
        refine hheld (⌊y⌋₊ + 1) ?_
        have h1 : (1 : ℝ) ≤ (la : ℕ) := by exact_mod_cast la.pos
        push_cast; rw [abs_lt]; constructor <;> linarith
      have hcap_x : w.captured y ≤ w.source.capture (⌊y⌋₊ + 1) := by
        unfold World.captured
        have hmono : 0 ≤ w.source.capture (⌊y⌋₊ + 1) - w.source.capture ⌊y⌋₊ :=
          sub_nonneg.mpr (w.source.capture_strictMono (Nat.lt_succ_self _)).le
        nlinarith
      exact (hcap_x.trans (hcap_le (⌊y⌋₊ + 1) hmem)).trans_lt hlt

end HeldAndCausality

/-! ## Section 1 — Mute-condition and block-availability bridge -/

section MuteBridge

variable [DecidableEq H]

/-- Exact per-sample playout guard used inside `Algorithm.stepAsked`. -/
def askedGuard (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) : ℝ → Bool :=
  fun x => (decide (h = cfg.sender) || st.ready) && candPlayable Nat.floor p.lookahead st.held x
    && ageBounded cfg.rate cfg.capBlock p.lookahead p.maxLat st.capRef x

/-- Exact target position function used inside `Algorithm.stepAsked`. -/
def askedTarget {K : Type} [Field K] [LinearOrder K] (cfg : ToldConfig H R K) (p : ProtocolParams K)
    (h : H) (st : HostState H R K) (now : K) (r : Fin R) (outputs : List ℕ) (reported : K) :
    ℕ → K :=
  let b := st.outCount r
  let first := outputs.head?.getD 0
  let ring := pushBounded (2 * p.devWin)
    (b, now, reported - ((first : K) - ((b * cfg.outBlock r : ℕ) : K)) / cfg.rate) (st.outRing r)
  let spkOrig? := deviceOrigin? p.devWin (gateTol cfg.rateBound p.devWin (cfg.outBlockDur r))
    (cfg.outBlockDur r) ring
  let origin := (spkOrig?.or (st.lastSpkOrigin r)).getD 0
  fun j =>
    match st.capRef with
    | none => 0
    | some (ref, refRead, _) =>
        let outRead := origin + (j : K) / cfg.rate
        (ref : K) + (outRead - offsetFromSender cfg h st outRead - refRead - st.levels r) * cfg.rate

/-- Exact `(pos, pace)` candidate computed by `playSample` from pre-sample accumulator `acc`. -/
def playSampleCand {K : Type} [Field K] [LinearOrder K] (p : ProtocolParams K) (target : K) (k : ℕ)
    (acc : Option (ℕ × K) × (K × K) × List (ℕ × K)) : K × K :=
  match acc.1 with
  | some (k', x) =>
      if k = k' + 1 then playStep p.gainE p.gain p.speedBound target (x, acc.2.1.2)
      else (max (x + 1 + p.speedBound) (max 0 target), 0)
  | none => (max 0 target, 0)

/-- The `playBlock` accumulator immediately before sample `k` in a block starting at `s`. -/
def playBlockPreState (p : ProtocolParams ℝ) (guard : ℝ → Bool) (target : ℕ → ℝ)
    (last : Option (ℕ × ℝ)) (lqr : ℝ × ℝ) (s k : ℕ) :
    Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ) :=
  (List.range' s (k - s)).foldl (fun acc j => playSample p guard (target j) j acc) (last, lqr, [])

/-- The `playBlock` accumulator immediately after sample `k` in a block starting at `s`. -/
def playBlockPostState (p : ProtocolParams ℝ) (guard : ℝ → Bool) (target : ℕ → ℝ)
    (last : Option (ℕ × ℝ)) (lqr : ℝ × ℝ) (s k : ℕ) :
    Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ) :=
  playSample p guard (target k) k (playBlockPreState p guard target last lqr s k)

/-- Exact `(pos, pace)` candidate computed by `stepAsked` at sample `k` of block `b` handled at
step `n`. -/
def stepAskedCand (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R) (la : ℕ+)
    (r : Fin R) (n b k : ℕ) : ℝ × ℝ :=
  let st := hostStateAt cfg p w la (w.host r) n
  let now := (w.clock (w.host r)).read ((w.speaker r).asked b)
  let outs := (w.speaker r).block b
  let rep := (w.speaker r).reported b
  let tg := askedTarget cfg p (w.host r) st now r outs rep
  playSampleCand p (tg k) k
    (playBlockPreState p (askedGuard cfg p (w.host r) st) tg (st.lastPlayed r) (st.lqr r)
      ((w.speaker r).first b) k)

/-- Exact target position computed by `stepAsked` at sample `k` of block `b` handled at step `n`. -/
def stepAskedTargetAt (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R) (la : ℕ+)
    (r : Fin R) (n b k : ℕ) : ℝ :=
  let st := hostStateAt cfg p w la (w.host r) n
  let now := (w.clock (w.host r)).read ((w.speaker r).asked b)
  askedTarget cfg p (w.host r) st now r ((w.speaker r).block b) ((w.speaker r).reported b) k

/-- Exact LQR `(pos, pace)` state immediately after `stepAsked` processes sample `k` of block `b`
at step `n`. -/
def stepAskedPostLqr (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R) (la : ℕ+)
    (r : Fin R) (n b k : ℕ) : ℝ × ℝ :=
  let st := hostStateAt cfg p w la (w.host r) n
  let now := (w.clock (w.host r)).read ((w.speaker r).asked b)
  let outs := (w.speaker r).block b
  let rep := (w.speaker r).reported b
  (playBlockPostState p (askedGuard cfg p (w.host r) st)
    (askedTarget cfg p (w.host r) st now r outs rep)
    (st.lastPlayed r) (st.lqr r) ((w.speaker r).first b) k).2.1

/-- A request is handled by one `playBlock` over the samples of the block, with the guard
`askedGuard` and the targets `askedTarget`. -/
theorem stepHost_asked_exact (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (now : ℝ) (r : Fin R) (outs : List ℕ) (rep : ℝ) :
    let pb := playBlock p (askedGuard cfg p h st) (askedTarget cfg p h st now r outs rep)
      (st.lastPlayed r) (st.lqr r) outs
    (stepHost Nat.floor Int.floor cfg p h st ⟨now, .asked r outs rep⟩).2.plays = pb.2.2
      ∧ (stepHost Nat.floor Int.floor cfg p h st ⟨now, .asked r outs rep⟩).1.lastPlayed r = pb.1
      ∧ (stepHost Nat.floor Int.floor cfg p h st ⟨now, .asked r outs rep⟩).1.lqr r = pb.2.1 := by
  unfold stepHost stepAsked askedGuard askedTarget offsetFromSender
  cases st.ticking <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;>
    exact ⟨rfl, by rw [Function.update_self]; rfl, by rw [Function.update_self]; rfl⟩

omit [DecidableEq H] in
/-- A sample is played at its candidate position when the guard accepts it. -/
theorem playSample_eq_ite {K : Type} [Field K] [LinearOrder K] (p : ProtocolParams K)
    (guard : K → Bool) (target : K) (k : ℕ) (acc : Option (ℕ × K) × (K × K) × List (ℕ × K)) :
    playSample p guard target k acc =
      if guard (playSampleCand p target k acc).1 then
        (some (k, (playSampleCand p target k acc).1), playSampleCand p target k acc,
          acc.2.2 ++ [(k, (playSampleCand p target k acc).1)])
      else acc := by
  rcases acc with ⟨_ | ⟨k', x⟩, lqr, plays⟩
  · unfold playSample playSampleCand; rfl
  · simp [playSample, playSampleCand]

private theorem playAt_append_of_not_mem {l₁ l₂ : List (ℕ × ℝ)} {k : ℕ}
    (h1 : ∀ e ∈ l₁, e.1 ≠ k) : playAt (l₁ ++ l₂) k = playAt l₂ k := by
  unfold playAt
  rw [List.find?_append]
  have hnone : l₁.find? (fun e => decide (e.1 = k)) = none :=
    List.find?_eq_none.2 fun e he => by simp [h1 e he]
  rw [hnone]; rfl

private theorem playAt_eq_none_of_not_mem {l : List (ℕ × ℝ)} {k : ℕ}
    (h : ∀ e ∈ l, e.1 ≠ k) : playAt l k = none := by
  unfold playAt
  rw [List.find?_eq_none.2 fun e he => by simp [h e he]]
  rfl

/-- **Exact `playAt` characterization for `playBlock` (`playBlock_playAt_eq_of_guard`):** over any
contiguous block `List.range' s m` containing `k`, `playAt` emits `some cand.1` if `guard cand.1`
passes and `none` otherwise. -/
theorem playBlock_playAt_eq_of_guard (p : ProtocolParams ℝ) (guard : ℝ → Bool) (target : ℕ → ℝ)
    (last : Option (ℕ × ℝ)) (lqr : ℝ × ℝ) {s m k : ℕ} (h1 : s ≤ k) (h2 : k < s + m) :
    let cand := playSampleCand p (target k) k (playBlockPreState p guard target last lqr s k)
    playAt (playBlock p guard target last lqr (List.range' s m)).2.2 k
      = if guard cand.1 then some cand.1 else none := by
  dsimp only
  unfold playBlock
  rw [range'_split h1 h2, List.foldl_append, List.foldl_cons]
  set pre := playBlockPreState p guard target last lqr s k
  set cand := playSampleCand p (target k) k pre
  have hpre_ne : ∀ e ∈ pre.2.2, e.1 ≠ k := fun e he => by
    rcases fold_plays_mem p guard target (List.range' s (k - s)) (last, lqr, []) e he with h | h
    · cases h
    · rw [List.mem_range'_1] at h; omega
  have hfold_tail : ∀ (xs : List ℕ) (acc : Option (ℕ × ℝ) × (ℝ × ℝ) × List (ℕ × ℝ)),
      (∀ e ∈ xs, e ≠ k) →
      ∃ suf, (xs.foldl (fun a j => playSample p guard (target j) j a) acc).2.2 = acc.2.2 ++ suf
        ∧ ∀ e ∈ suf, e.1 ≠ k := by
    intro xs
    induction xs with
    | nil => intro acc _; exact ⟨[], by simp, fun _ h => by cases h⟩
    | cons a xs ih =>
      intro acc hne
      obtain ⟨suf, hsuf, hne_suf⟩ := ih (playSample p guard (target a) a acc)
        (fun e he => hne e (List.mem_cons_of_mem _ he))
      rcases playSample_cases p guard (target a) a acc with hstay | ⟨y, -, happ⟩
      · exact ⟨suf, by rw [List.foldl_cons, hsuf, hstay], hne_suf⟩
      · refine ⟨(a, y) :: suf, by rw [List.foldl_cons, hsuf, happ, List.append_assoc]; rfl, ?_⟩
        intro e he
        rcases List.mem_cons.1 he with rfl | he
        · exact hne a List.mem_cons_self
        · exact hne_suf e he
  obtain ⟨suf, hsuf, hne_suf⟩ := hfold_tail (List.range' (k + 1) (s + m - (k + 1)))
    (playSample p guard (target k) k pre) (fun e he => by rw [List.mem_range'_1] at he; omega)
  change playAt ((List.range' (k + 1) (s + m - (k + 1))).foldl
    (fun a j => playSample p guard (target j) j a) (playSample p guard (target k) k pre)).2.2 k = _
  rw [hsuf]
  have hstep_eq : playSample p guard (target k) k pre
      = if guard cand.1 then (some (k, cand.1), cand, pre.2.2 ++ [(k, cand.1)]) else pre :=
    playSample_eq_ite p guard (target k) k pre
  rw [hstep_eq]
  split_ifs with hg
  · dsimp only
    rw [List.append_assoc, playAt_append_of_not_mem hpre_ne]
    simp [playAt]
  · rw [playAt_append_of_not_mem hpre_ne]
    exact playAt_eq_none_of_not_mem hne_suf

/-- **Finding the unique step handling `asked r b`** from any step `m` with `b < askedNext r`. -/
theorem exists_asked_step_of_askedNext_gt {Msg : Type} (σ : CodedSolution H R Msg) (w : World H R)
    (la : ℕ+) {r : Fin R} {b m : ℕ} (hm : b < (σ.states w la m).askedNext r) :
    ∃ n < m, (σ.states w la n).askedNext r = b
      ∧ earliest ((σ.states w la n).toState.key w) ((σ.states w la n).toState.due)
        = some (.asked r b) := by
  classical
  have hex : ∃ m', b < (σ.states w la m').askedNext r := ⟨m, hm⟩
  set m₀ := Nat.find hex
  have hm₀_gt : b < (σ.states w la m₀).askedNext r := Nat.find_spec hex
  have hm₀_le : m₀ ≤ m := Nat.find_min' hex hm
  have hm₀_pos : 0 < m₀ := by
    by_contra h0
    have heq : m₀ = 0 := by omega
    rw [heq] at hm₀_gt
    simp [CodedSolution.states, CodedState.start, State.start] at hm₀_gt
  set n := m₀ - 1
  have hmn : m₀ = n + 1 := by omega
  have hprev : (σ.states w la n).askedNext r ≤ b := not_lt.1 (Nat.find_min hex (by omega))
  rcases askedNext_succ σ w la n r with heq | ⟨he, hinc⟩
  · rw [hmn, heq] at hm₀_gt; omega
  · have hbn : (σ.states w la n).askedNext r = b := by rw [hmn, hinc] at hm₀_gt; omega
    exact ⟨n, by omega, hbn, by rwa [hbn] at he⟩

/-- **Every block request is handled in a non-Zeno run (`exists_asked_step_of_nonZeno`):**
connects `adaptiveCodedSolutionOfTold_nonZeno` directly to the unique step `n` handling
`asked r b`. -/
theorem exists_asked_step_of_nonZeno {Msg : Type} (σ : CodedSolution H R Msg) (w : World H R)
    (la : ℕ+) (hnonZeno : ∀ T : Time, ∃ m, T ≤ σ.eventTime w la m) (r : Fin R) (b : ℕ) :
    ∃ n, (σ.states w la n).askedNext r = b
      ∧ earliest ((σ.states w la n).toState.key w) ((σ.states w la n).toState.due)
        = some (.asked r b) := by
  obtain ⟨m, hm⟩ := hnonZeno ((w.speaker r).asked b + 1)
  have hdue : σ.eventTime w la m ≤ (w.speaker r).asked ((σ.states w la m).askedNext r) :=
    (σ.eventTime_dueFrom w la m).2.1 r
  have hask_gt : (w.speaker r).asked b < (w.speaker r).asked ((σ.states w la m).askedNext r) := by
    linarith
  have hlt : b < (σ.states w la m).askedNext r := by
    by_contra hge
    have := (w.speaker r).asked_mono (not_lt.1 hge)
    linarith
  obtain ⟨n, -, hb, he⟩ := exists_asked_step_of_askedNext_gt σ w la hlt
  exact ⟨n, hb, he⟩

/-- **Forward playback sufficiency (`stepAsked_plays_of_held`):** at step `n` handling `asked r b`
with `k ∈ block b`, if the callback is timely (`asked b < out k`), `clockReady` holds, `cand.1 ≥ 0`,
`ageBounded` holds, and every lookahead frame around `cand.1` lies in `HostState.held`, then
`adaptiveCodedSolution` plays `some cand.1` at output sample `k` (NOT muted). -/
theorem stepAsked_plays_of_held (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R)
    {r : Fin R} {b n k : ℕ} (hk : k ∈ (w.speaker r).block b)
    (hb : ((adaptiveCodedSolution cfg p).states w p.lookahead n).askedNext r = b)
    (he : earliest (((adaptiveCodedSolution cfg p).states w p.lookahead n).toState.key w)
      (((adaptiveCodedSolution cfg p).states w p.lookahead n).toState.due) = some (.asked r b))
    (htimely : (w.speaker r).asked b < (w.speaker r).out k)
    (hready : w.host r = cfg.sender ∨ (hostStateAt cfg p w p.lookahead (w.host r) n).ready = true)
    (hnn : 0 ≤ (stepAskedCand cfg p w p.lookahead r n b k).1)
    (hage : ageBounded cfg.rate cfg.capBlock p.lookahead p.maxLat
      (hostStateAt cfg p w p.lookahead (w.host r) n).capRef
      (stepAskedCand cfg p w p.lookahead r n b k).1 = true)
    (hheld : ∀ j : ℕ, |(j : ℝ) - (stepAskedCand cfg p w p.lookahead r n b k).1|
      < (p.lookahead : ℕ) → inRanges (hostStateAt cfg p w p.lookahead (w.host r) n).held j) :
    (adaptiveCodedSolution cfg p).plays w p.lookahead r k
      = some (stepAskedCand cfg p w p.lookahead r n b k).1 := by
  set σ := adaptiveCodedSolution cfg p
  set st := hostStateAt cfg p w p.lookahead (w.host r) n
  set cand := stepAskedCand cfg p w p.lookahead r n b k
  rw [plays_eq_at_asked_step σ w p.lookahead hk hb he]
  simp only [htimely, ↓reduceIte]
  have hcp : candPlayable Nat.floor p.lookahead st.held cand.1 = true :=
    (candPlayable_eq_true_iff p.lookahead st.held cand.1).2 ⟨hnn, hheld⟩
  have hguard : askedGuard cfg p (w.host r) st cand.1 = true := by
    unfold askedGuard
    have hr : (decide (w.host r = cfg.sender) || st.ready) = true := by
      rcases hready with h1 | h2
      · simp [h1]
      · simp [h2]
    simp only [hr, hcp, hage, Bool.and_self]
  have hact : (σ (w.host r) ((σ.states w p.lookahead n).views (w.host r)
      ++ [⟨(w.clock (w.host r)).read ((w.speaker r).asked b),
        .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩])).plays k = some cand.1 := by
    dsimp only [σ]
    rw [adaptiveCodedSolution_append]
    dsimp only [toHostEvent, toObs, HostAction.toCodedAction]
    change playAt (stepHost Nat.floor Int.floor cfg p (w.host r) st
      ⟨(w.clock (w.host r)).read ((w.speaker r).asked b),
        .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩).2.plays k = some cand.1
    rw [(stepHost_asked_exact cfg p (w.host r) st _ r _ _).1]
    have hmem := (mem_block_iff (w.speaker r) b k).1 hk
    have hlt := (w.speaker r).first_strictMono (Nat.lt_succ_self b)
    have hpa := playBlock_playAt_eq_of_guard p (askedGuard cfg p (w.host r) st)
      (askedTarget cfg p (w.host r) st ((w.clock (w.host r)).read ((w.speaker r).asked b)) r
        ((w.speaker r).block b) ((w.speaker r).reported b))
      (st.lastPlayed r) (st.lqr r) (s := (w.speaker r).first b)
      (m := (w.speaker r).first (b + 1) - (w.speaker r).first b) hmem.1 (by omega)
    change playAt (playBlock p (askedGuard cfg p (w.host r) st)
      (askedTarget cfg p (w.host r) st ((w.clock (w.host r)).read ((w.speaker r).asked b)) r
        ((w.speaker r).block b) ((w.speaker r).reported b))
      (st.lastPlayed r) (st.lqr r)
      (List.range' ((w.speaker r).first b)
        ((w.speaker r).first (b + 1) - (w.speaker r).first b))).2.2 k = some cand.1
    rw [hpa]
    change (if askedGuard cfg p (w.host r) st cand.1 then some cand.1 else none) = some cand.1
    rw [hguard]; rfl
  rw [hact]
  unfold playable; dsimp only
  have hsub := (hostStateAt_held_subset cfg p w p.lookahead n (w.host r)).2
  have hpl : 0 ≤ cand.1
      ∧ ∀ j : ℕ, |(j : ℝ) - cand.1| < (p.lookahead : ℕ) →
          j ∈ (σ.states w p.lookahead n).held (w.host r) :=
    ⟨hnn, fun j hj => hsub j (hheld j hj)⟩
  split_ifs
  rfl

/-- **Forward playback sufficiency from `CodedState.held` (`stepAsked_plays_of_coded_held`):**
on a regular world, if every lookahead frame `j` around `cand.1` was delivered or decoded
(directly, via MDS-FEC, or via ARQ) into `CodedState.held (w.host r)` by `asked r b` and lies
within `2 * cacheCap` capture blocks of the newest held frame, then `adaptiveCodedSolutionOfTold`
plays `some cand.1` at sample `k`. -/
theorem stepAsked_plays_of_coded_held {m : Told H R} {f : Member m} {d : Draw H R}
    {w : World H R} (hw : Devices m f d w) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
    {r : Fin R} {b n k : ℕ} (hk : k ∈ (w.speaker r).block b)
    (hb : ((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la n).askedNext r = b)
    (he : earliest (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la n).toState.key w)
      (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la n).toState.due)
      = some (.asked r b))
    (htimely : (w.speaker r).asked b < (w.speaker r).out k)
    (hready : w.host r = m.sender
      ∨ (hostStateAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
          (w.host r) n).ready = true)
    (hnn : 0 ≤ (stepAskedCand (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime)
      w la r n b k).1)
    (hage : ageBounded (ToldConfig.ofTold m).rate (ToldConfig.ofTold m).capBlock la
      (paramsOfTold m la c u adaptTime).maxLat
      (hostStateAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la (w.host r) n).capRef
      (stepAskedCand (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r n b k).1 = true)
    (hheld : ∀ j : ℕ,
      |(j : ℝ) - (stepAskedCand (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime)
          w la r n b k).1| < (la : ℕ) →
      j ∈ ((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la n).held (w.host r)
        ∧ ∀ m' ∈ ((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la n).held (w.host r),
            m' < j + 2 * (paramsOfTold m la c u adaptTime).cacheCap
              * (ToldConfig.ofTold m).capBlock) :
    (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k
      = some (stepAskedCand (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime)
          w la r n b k).1 :=
  stepAsked_plays_of_held (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w hk hb he
    htimely hready hnn hage fun j hj =>
      mem_coded_held_implies_inRanges hw la c u adaptTime (hheld j hj).1 (hheld j hj).2

/-- **Contrapositive mute decomposition (`muted_implies_not_ready_or_missing`):** if output sample
`k ∈ block b` is muted (`plays r k = none`) at the step `n` handling `asked r b`, then at least one
of four explicit causes occurred: (1) late callback, (2) `!clockReady`, (3) `cand.1 < 0` or
`¬ ageBounded`, or (4) a missing lookahead frame in `HostState.held`. -/
theorem muted_implies_not_ready_or_missing (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ)
    (w : World H R) {r : Fin R} {b n k : ℕ} (hk : k ∈ (w.speaker r).block b)
    (hb : ((adaptiveCodedSolution cfg p).states w p.lookahead n).askedNext r = b)
    (he : earliest (((adaptiveCodedSolution cfg p).states w p.lookahead n).toState.key w)
      (((adaptiveCodedSolution cfg p).states w p.lookahead n).toState.due) = some (.asked r b))
    (hmute : (adaptiveCodedSolution cfg p).plays w p.lookahead r k = none) :
    (w.speaker r).out k ≤ (w.speaker r).asked b
      ∨ (w.host r ≠ cfg.sender ∧ (hostStateAt cfg p w p.lookahead (w.host r) n).ready = false)
      ∨ (stepAskedCand cfg p w p.lookahead r n b k).1 < 0
      ∨ ageBounded cfg.rate cfg.capBlock p.lookahead p.maxLat
          (hostStateAt cfg p w p.lookahead (w.host r) n).capRef
          (stepAskedCand cfg p w p.lookahead r n b k).1 = false
      ∨ ∃ j : ℕ, |(j : ℝ) - (stepAskedCand cfg p w p.lookahead r n b k).1| < (p.lookahead : ℕ)
          ∧ ¬ inRanges (hostStateAt cfg p w p.lookahead (w.host r) n).held j := by
  by_contra hnone
  push Not at hnone
  obtain ⟨htimely, hready, hnn, hage, hheld⟩ := hnone
  have hready' : w.host r = cfg.sender
      ∨ (hostStateAt cfg p w p.lookahead (w.host r) n).ready = true := by
    by_cases hh : w.host r = cfg.sender
    · exact Or.inl hh
    · right; cases hr : (hostStateAt cfg p w p.lookahead (w.host r) n).ready
      · exact absurd hr (hready hh)
      · rfl
  have hage' : ageBounded cfg.rate cfg.capBlock p.lookahead p.maxLat
      (hostStateAt cfg p w p.lookahead (w.host r) n).capRef
      (stepAskedCand cfg p w p.lookahead r n b k).1 = true := by
    cases ha : ageBounded cfg.rate cfg.capBlock p.lookahead p.maxLat
        (hostStateAt cfg p w p.lookahead (w.host r) n).capRef
        (stepAskedCand cfg p w p.lookahead r n b k).1
    · exact absurd ha hage
    · rfl
  have hplay := stepAsked_plays_of_held cfg p w hk hb he htimely hready' hnn hage' hheld
  rw [hmute] at hplay; cases hplay

/-- **Transport-level mute decomposition (`muted_implies_not_ready_or_block_missing`):**
on a regular world, a muted sample `k` of `adaptiveCodedSolutionOfTold` must suffer either a late
callback, `!clockReady`, `¬ ageBounded`, cache overflow beyond `2 * cacheCap` capture blocks, or a
missing frame `j ∉ CodedState.held (w.host r)` (meaning its capture block `j / capBlock` had NOT
been delivered or decoded by `asked r b`). -/
theorem muted_implies_not_ready_or_block_missing {m : Told H R} {f : Member m} {d : Draw H R}
    {w : World H R} (hw : Devices m f d w) (la : ℕ+) (c : Weights) (u adaptTime : ℝ)
    {r : Fin R} {b n k : ℕ} (hk : k ∈ (w.speaker r).block b)
    (hb : ((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la n).askedNext r = b)
    (he : earliest (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la n).toState.key w)
      (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la n).toState.due)
      = some (.asked r b))
    (hmute : (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = none) :
    (w.speaker r).out k ≤ (w.speaker r).asked b
      ∨ (w.host r ≠ m.sender
          ∧ (hostStateAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
              (w.host r) n).ready = false)
      ∨ (stepAskedCand (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r n b k).1 < 0
      ∨ ageBounded (ToldConfig.ofTold m).rate (ToldConfig.ofTold m).capBlock la
          (paramsOfTold m la c u adaptTime).maxLat
          (hostStateAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
            (w.host r) n).capRef
          (stepAskedCand (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r n b k).1
          = false
      ∨ ∃ j : ℕ,
          |(j : ℝ) - (stepAskedCand (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime)
            w la r n b k).1| < (la : ℕ)
          ∧ (j ∉ ((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la n).held (w.host r)
            ∨ ∃ m' ∈ ((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la n).held
                (w.host r),
              j + 2 * (paramsOfTold m la c u adaptTime).cacheCap
                * (ToldConfig.ofTold m).capBlock ≤ m') := by
  rcases muted_implies_not_ready_or_missing (ToldConfig.ofTold m)
    (paramsOfTold m la c u adaptTime) w hk hb he hmute with h1 | h2 | h3 | h4 | ⟨j, hj, hnin⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  · right; right; right; right
    refine ⟨j, hj, ?_⟩
    by_contra hnot
    push Not at hnot
    exact hnin (mem_coded_held_implies_inRanges hw la c u adaptTime hnot.1 hnot.2)

/-- **Quantitative muted-sample count bound from bad samples and missing capture blocks
(`card_muted_Ico_le_of_bad_and_missing_blocks`):** on any finite output window `I`, if every muted
sample outside `BadSample` has a missing frame `j` in some capture block `c ∈ MissCap` within
`la + ρ` of a reference trajectory `x_ref` growing at rate `≥ α > 0`, then at most
`⌊((bs - 1) + 2 la + 2 ρ) / α⌋₊ + 1` samples can be muted per missing capture block. -/
theorem card_muted_Ico_le_of_bad_and_missing_blocks (plays : ℕ → Option ℝ) (I : Finset ℕ)
    (BadSample : ℕ → Prop) [DecidablePred BadSample] (MissCap : Finset ℕ)
    {bs : ℕ} (hbs : 0 < bs) (la : ℕ+) {x_ref : ℕ → ℝ} {α ρ : ℝ} (hα : 0 < α)
    (hslope : ∀ k₁ k₂, k₁ ≤ k₂ → α * ((k₂ - k₁ : ℕ) : ℝ) ≤ x_ref k₂ - x_ref k₁)
    (hgood_miss : ∀ k ∈ I, plays k = none → ¬ BadSample k →
      ∃ c ∈ MissCap, ∃ j : ℕ, j / bs = c ∧ |(j : ℝ) - x_ref k| < (la : ℕ) + ρ) :
    (I.filter fun k => plays k = none).card
      ≤ (I.filter BadSample).card
        + (Nat.floor ((((bs - 1 : ℕ) : ℝ) + 2 * (la : ℕ) + 2 * ρ) / α) + 1) * MissCap.card := by
  classical
  set F := Nat.floor ((((bs - 1 : ℕ) : ℝ) + 2 * (la : ℕ) + 2 * ρ) / α) + 1
  let fiber : ℕ → Finset ℕ := fun c =>
    I.filter fun k => plays k = none ∧ ¬ BadSample k
      ∧ ∃ j : ℕ, j / bs = c ∧ |(j : ℝ) - x_ref k| < (la : ℕ) + ρ
  have hcover : (I.filter fun k => plays k = none)
      ⊆ (I.filter BadSample) ∪ MissCap.biUnion fiber := by
    intro k hk
    obtain ⟨hkI, hnone⟩ := Finset.mem_filter.1 hk
    by_cases hbad : BadSample k
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hkI, hbad⟩)
    · obtain ⟨c, hc, j, hdiv, hdist⟩ := hgood_miss k hkI hnone hbad
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_filter.2 ⟨hkI, hnone, hbad, j, hdiv, hdist⟩⟩)
  have hfiber_le : ∀ c ∈ MissCap, (fiber c).card ≤ F := fun c _ => by
    by_cases hne : (fiber c).Nonempty
    · set k₁ := (fiber c).min' hne
      set k₂ := (fiber c).max' hne
      have hk₁_mem : k₁ ∈ fiber c := Finset.min'_mem _ hne
      have hk₂_mem : k₂ ∈ fiber c := Finset.max'_mem _ hne
      have h12 : k₁ ≤ k₂ := Finset.min'_le _ k₂ hk₂_mem
      have hsub : fiber c ⊆ Finset.Icc k₁ k₂ := fun k hk =>
        Finset.mem_Icc.2 ⟨Finset.min'_le _ k hk, Finset.le_max' _ k hk⟩
      have hcard_le : (fiber c).card ≤ k₂ + 1 - k₁ := by
        simpa [Nat.card_Icc] using Finset.card_le_card hsub
      obtain ⟨j₁, hj₁_div, hj₁_dist⟩ := (Finset.mem_filter.1 hk₁_mem).2.2.2
      obtain ⟨j₂, hj₂_div, hj₂_dist⟩ := (Finset.mem_filter.1 hk₂_mem).2.2.2
      have hj_diff : (j₂ : ℝ) - (j₁ : ℝ) ≤ ((bs - 1 : ℕ) : ℝ) := by
        have hm1 := Nat.div_add_mod' j₁ bs; have hm2 := Nat.div_add_mod' j₂ bs
        have hl2 := Nat.mod_lt j₂ hbs
        have hnat : j₂ ≤ j₁ + (bs - 1) := by rw [hj₁_div] at hm1; rw [hj₂_div] at hm2; omega
        have hcast : (j₂ : ℝ) ≤ (j₁ : ℝ) + ((bs - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hx_diff : x_ref k₂ - x_ref k₁ < ((bs - 1 : ℕ) : ℝ) + 2 * (la : ℕ) + 2 * ρ := by
        linarith [(abs_lt.1 hj₁_dist).2, (abs_lt.1 hj₂_dist).1]
      have hmul := (hslope k₁ k₂ h12).trans_lt hx_diff
      have hdiv_lt : ((k₂ - k₁ : ℕ) : ℝ) < (((bs - 1 : ℕ) : ℝ) + 2 * (la : ℕ) + 2 * ρ) / α :=
        (lt_div_iff₀' hα).2 hmul
      have hfl_le : k₂ - k₁ ≤ Nat.floor ((((bs - 1 : ℕ) : ℝ) + 2 * (la : ℕ) + 2 * ρ) / α) :=
        Nat.le_floor hdiv_lt.le
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]; exact Nat.zero_le _
  calc (I.filter fun k => plays k = none).card
      ≤ ((I.filter BadSample) ∪ MissCap.biUnion fiber).card := Finset.card_le_card hcover
    _ ≤ (I.filter BadSample).card + (MissCap.biUnion fiber).card := Finset.card_union_le _ _
    _ ≤ (I.filter BadSample).card + ∑ c ∈ MissCap, (fiber c).card :=
        Nat.add_le_add_left Finset.card_biUnion_le _
    _ ≤ (I.filter BadSample).card + MissCap.card * F :=
        Nat.add_le_add_left (Finset.sum_le_card_nsmul MissCap _ F hfiber_le) _
    _ = (I.filter BadSample).card + F * MissCap.card := by rw [Nat.mul_comm]

/-- **Per-block to per-sample conversion (`card_badSamples_le_outBlock_mul_badBlocks`):** any set
of samples whose playback block `k / bs` belongs to `BadBlocks` has cardinality at most
`bs * BadBlocks.card`. -/
theorem card_badSamples_le_outBlock_mul_badBlocks (I : Finset ℕ) (BadSample : ℕ → Prop)
    [DecidablePred BadSample] (BadBlocks : Finset ℕ) {bs : ℕ} (hbs : 0 < bs)
    (hmem : ∀ k ∈ I, BadSample k → k / bs ∈ BadBlocks) :
    (I.filter BadSample).card ≤ bs * BadBlocks.card := by
  let blkSet : ℕ → Finset ℕ := fun b => Finset.Ico (b * bs) ((b + 1) * bs)
  have hsub : I.filter BadSample ⊆ BadBlocks.biUnion blkSet := by
    intro k hk
    obtain ⟨hkI, hbad⟩ := Finset.mem_filter.1 hk
    refine Finset.mem_biUnion.2 ⟨k / bs, hmem k hkI hbad, Finset.mem_Ico.2 ?_⟩
    have hm := Nat.div_add_mod' k bs; have hl := Nat.mod_lt k hbs
    exact ⟨Nat.div_mul_le_self k bs, by rw [Nat.add_mul, one_mul]; omega⟩
  have hcard : ∀ b ∈ BadBlocks, (blkSet b).card ≤ bs := fun b _ => by
    simp only [blkSet, Nat.card_Ico]; rw [Nat.add_mul, one_mul]; omega
  calc (I.filter BadSample).card
      ≤ (BadBlocks.biUnion blkSet).card := Finset.card_le_card hsub
    _ ≤ ∑ b ∈ BadBlocks, (blkSet b).card := Finset.card_biUnion_le
    _ ≤ BadBlocks.card * bs := Finset.sum_le_card_nsmul BadBlocks _ bs hcard
    _ = bs * BadBlocks.card := Nat.mul_comm _ _

end MuteBridge

/-! ## Section 2 — Exact `LqrPlayout` recursion and `EpochLatencyWithin` bridge -/

section LqrAndLatencyBridge

variable [DecidableEq H]

private theorem stepHost_lqr_of_ne (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (h : H)
    (st : HostState H R ℝ) (e : HostEvent H R ℝ) (r : Fin R)
    (he : ∀ outs rep, e.obs ≠ .asked r outs rep) :
    (stepHost Nat.floor Int.floor cfg p h st e).1.lqr r = st.lqr r := by
  rcases e with ⟨now, obs⟩
  have hinit : (if st.ticking then st else { st with epochStart := now }).lqr = st.lqr := by
    split_ifs <;> rfl
  unfold stepHost; dsimp only
  cases obs with
  | handed frames rep => simp only [stepHanded, hinit]
  | asked r' outs rep =>
    have hne : r' ≠ r := fun hr => he outs rep (by rw [hr])
    simp only [stepAsked]
    show Function.update _ r' _ r = _
    rw [Function.update_of_ne (Ne.symm hne), hinit]
  | received origin contents brought stamp =>
    rw [congrFun (stepReceived_held_lqr cfg p h _ now origin contents brought stamp).2 r, hinit]
  | timer => simp only [stepTimer, hinit]; split_ifs <;> rfl

/-- **Only a request of speaker `r` changes its LQR state (`lqrAt_succ_of_ne`).** -/
theorem lqrAt_succ_of_ne (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R)
    (la : ℕ+) (r : Fin R) (n : ℕ)
    (hn : earliest (((adaptiveCodedSolution cfg p).states w la n).toState.key w)
      ((adaptiveCodedSolution cfg p).states w la n).toState.due
      ≠ some (.asked r (((adaptiveCodedSolution cfg p).states w la n).askedNext r))) :
    lqrAt cfg p w la r (n + 1) = lqrAt cfg p w la r n := by
  unfold lqrAt hostStateAt
  obtain ⟨h, obs, hv, -, hask⟩ := states_succ_cases (adaptiveCodedSolution cfg p) w la n
  rw [hv]
  by_cases hh : w.host r = h
  · subst hh
    rw [Function.update_self, List.map_append, List.map_singleton, runHost_concat]
    refine stepHost_lqr_of_ne cfg p _ _ _ r fun outs rep hobs => ?_
    cases obs with
    | asked r' outs' rep' =>
      have hr : r' = r := by simp only [toHostEvent, toObs, Obs.asked.injEq] at hobs; exact hobs.1
      subst hr; exact hn (hask r' outs' rep' rfl).2
    | handed _ _ => simp [toHostEvent, toObs] at hobs
    | received _ _ _ _ => simp [toHostEvent, toObs] at hobs
    | timer => simp [toHostEvent, toObs] at hobs
  · rw [Function.update_of_ne hh]

/-- Steps that handle no request of `r` keep the state of its regulator. -/
theorem lqrAt_eq_of_no_asked (cfg : ToldConfig H R ℝ) (p : ProtocolParams ℝ) (w : World H R)
    (la : ℕ+) (r : Fin R) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂)
    (hno : ∀ n, n₁ ≤ n → n < n₂ →
      earliest (((adaptiveCodedSolution cfg p).states w la n).toState.key w)
        ((adaptiveCodedSolution cfg p).states w la n).toState.due
        ≠ some (.asked r (((adaptiveCodedSolution cfg p).states w la n).askedNext r))) :
    lqrAt cfg p w la r n₂ = lqrAt cfg p w la r n₁ := by
  induction n₂, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [lqrAt_succ_of_ne cfg p w la r n (hno n hn (Nat.lt_succ_self n)),
      ih fun j hj hjn => hno j hj (by omega)]

/-- The state before a sample of a block is the state after the sample before it. -/
theorem playBlockPreState_succ (p : ProtocolParams ℝ) (guard : ℝ → Bool) (target : ℕ → ℝ)
    (last : Option (ℕ × ℝ)) (lqr : ℝ × ℝ) {s k : ℕ} (hsk : s ≤ k) :
    playBlockPreState p guard target last lqr s (k + 1)
      = playBlockPostState p guard target last lqr s k := by
  unfold playBlockPreState playBlockPostState
  rw [show k + 1 - s = (k - s) + 1 by omega, List.range'_1_concat, show s + (k - s) = k by omega,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

/-- The state after the last sample of a block is that of the whole block. -/
theorem playBlockPostState_last (p : ProtocolParams ℝ) (guard : ℝ → Bool) (target : ℕ → ℝ)
    (last : Option (ℕ × ℝ)) (lqr : ℝ × ℝ) {s m : ℕ} (hm : 0 < m) :
    playBlockPostState p guard target last lqr s (s + m - 1)
      = playBlock p guard target last lqr (List.range' s m) := by
  unfold playBlockPostState playBlockPreState playBlock
  have h1 : m = (s + m - 1 - s) + 1 := by omega
  conv_rhs => rw [h1, List.range'_1_concat, show s + (s + m - 1 - s) = s + m - 1 by omega,
    List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem playBlockPostState_of_playAt (p : ProtocolParams ℝ) (guard : ℝ → Bool)
    (target : ℕ → ℝ) (last : Option (ℕ × ℝ)) (lqr : ℝ × ℝ) {s m k : ℕ} (h1 : s ≤ k)
    (h2 : k < s + m) {x : ℝ}
    (hx : playAt (playBlock p guard target last lqr (List.range' s m)).2.2 k = some x) :
    (playBlockPostState p guard target last lqr s k).1 = some (k, x)
      ∧ (playBlockPostState p guard target last lqr s k).2.1
          = playSampleCand p (target k) k (playBlockPreState p guard target last lqr s k)
      ∧ (playBlockPostState p guard target last lqr s k).2.1.1 = x := by
  rw [playBlock_playAt_eq_of_guard p guard target last lqr h1 h2] at hx
  split_ifs at hx with hg
  injection hx with hxeq
  unfold playBlockPostState
  set pre := playBlockPreState p guard target last lqr s k
  set cand := playSampleCand p (target k) k pre
  have hps : playSample p guard (target k) k pre
      = (some (k, cand.1), cand, pre.2.2 ++ [(k, cand.1)]) := by
    rw [playSample_eq_ite]; dsimp only [cand] at hg ⊢; simp only [hg, ↓reduceIte]
  rw [hps]; exact ⟨by simp [hxeq], rfl, hxeq⟩

omit [DecidableEq H] in
/-- The gains and the speed bound of the regulator of the algorithm. -/
theorem paramsOfTold_gains (m : Told H R) (la : ℕ+) (c : Weights) (u adaptTime : ℝ) :
    (paramsOfTold m la c u adaptTime).gain = optGain c m.rate
      ∧ (paramsOfTold m la c u adaptTime).gainE = optGainE c m.rate
      ∧ (paramsOfTold m la c u adaptTime).speedBound = u := by
  have h := deriveLqrGains_real_eq c m.rate
  unfold paramsOfTold deriveProtocolParams ToldConfig.ofTold
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h, rfl⟩

/-- **Exact one-step `LqrPlayout.lqrPlayStep` match (`adaptiveCodedSolutionOfTold_lqr_step`):**
whenever two consecutive output samples `k` and `k + 1` of speaker `r` are both played by
`adaptiveCodedSolutionOfTold`, the post-sample LQR state `(pos, pace)` transitions by the exact
`lqrPlayStep c m.rate u` recursion (whether `k` and `k + 1` lie in the same playback block or
straddle a block boundary!). -/
theorem adaptiveCodedSolutionOfTold_lqr_step (m : Told H R) (la : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (w : World H R) {r : Fin R} {k b₁ n₁ b₂ n₂ : ℕ} {x y : ℝ}
    (hk₁ : k ∈ (w.speaker r).block b₁)
    (hb₁ : ((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la n₁).askedNext r = b₁)
    (he₁ : earliest
      (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la n₁).toState.key w)
      (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la n₁).toState.due)
        = some (.asked r b₁))
    (hx : (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some x)
    (hk₂ : k + 1 ∈ (w.speaker r).block b₂)
    (hb₂ : ((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la n₂).askedNext r = b₂)
    (he₂ : earliest
      (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la n₂).toState.key w)
      (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la n₂).toState.due)
        = some (.asked r b₂))
    (hy : (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r (k + 1) = some y) :
    let cfg := ToldConfig.ofTold m
    let p := paramsOfTold m la c u adaptTime
    (stepAskedPostLqr cfg p w la r n₁ b₁ k).1 = x
      ∧ (stepAskedPostLqr cfg p w la r n₂ b₂ (k + 1)).1 = y
      ∧ stepAskedPostLqr cfg p w la r n₂ b₂ (k + 1)
          = lqrPlayStep c m.rate u (stepAskedTargetAt cfg p w la r n₂ b₂ (k + 1))
              (stepAskedPostLqr cfg p w la r n₁ b₁ k) := by
  intro cfg p
  set σ := adaptiveCodedSolution cfg p
  change (σ.states w la n₁).askedNext r = b₁ at hb₁
  change earliest ((σ.states w la n₁).toState.key w) ((σ.states w la n₁).toState.due)
    = some (.asked r b₁) at he₁
  change σ.plays w la r k = some x at hx
  change (σ.states w la n₂).askedNext r = b₂ at hb₂
  change earliest ((σ.states w la n₂).toState.key w) ((σ.states w la n₂).toState.due)
    = some (.asked r b₂) at he₂
  change σ.plays w la r (k + 1) = some y at hy
  have hact_of_play : ∀ {b n j : ℕ} {z : ℝ}, j ∈ (w.speaker r).block b →
      (σ.states w la n).askedNext r = b →
      earliest ((σ.states w la n).toState.key w) ((σ.states w la n).toState.due)
        = some (.asked r b) →
      σ.plays w la r j = some z →
      playAt (playBlock p (askedGuard cfg p (w.host r) (hostStateAt cfg p w la (w.host r) n))
        (askedTarget cfg p (w.host r) (hostStateAt cfg p w la (w.host r) n)
          ((w.clock (w.host r)).read ((w.speaker r).asked b)) r
          ((w.speaker r).block b) ((w.speaker r).reported b))
        ((hostStateAt cfg p w la (w.host r) n).lastPlayed r)
        ((hostStateAt cfg p w la (w.host r) n).lqr r) ((w.speaker r).block b)).2.2 j = some z := by
    intro b n j z hj hbn hen hz
    rw [plays_eq_at_asked_step σ w la hj hbn hen] at hz
    split_ifs at hz with hlt
    unfold playable at hz
    cases hp : (σ (w.host r) ((σ.states w la n).views (w.host r)
        ++ [⟨(w.clock (w.host r)).read ((w.speaker r).asked b),
          .asked r ((w.speaker r).block b) ((w.speaker r).reported b)⟩])).plays j with
    | none => simp [hp] at hz
    | some z' =>
      simp only [hp] at hz; split_ifs at hz; injection hz with hz'; subst hz'
      dsimp only [σ] at hp
      rw [adaptiveCodedSolution_append] at hp
      dsimp only [toHostEvent, toObs, HostAction.toCodedAction] at hp
      rw [(stepHost_asked_exact cfg p (w.host r) _ _ r _ _).1] at hp
      exact hp
  have hpa₁ := hact_of_play hk₁ hb₁ he₁ hx
  have hpa₂ := hact_of_play hk₂ hb₂ he₂ hy
  have hmem₁ := (mem_block_iff (w.speaker r) b₁ k).1 hk₁
  have hmem₂ := (mem_block_iff (w.speaker r) b₂ (k + 1)).1 hk₂
  have hlt₁ := (w.speaker r).first_strictMono (Nat.lt_succ_self b₁)
  have hlt₂ := (w.speaker r).first_strictMono (Nat.lt_succ_self b₂)
  obtain ⟨hpost1_last, _, hpost1_fst⟩ := playBlockPostState_of_playAt p _ _ _ _
    hmem₁.1 (by omega) hpa₁
  obtain ⟨_, hpost2_eq, hpost2_fst⟩ := playBlockPostState_of_playAt p _ _ _ _
    hmem₂.1 (by omega) hpa₂
  obtain ⟨hg, hgE, hu⟩ := paramsOfTold_gains m la c u adaptTime
  have hpre2_match :
      (playBlockPreState p (askedGuard cfg p (w.host r) (hostStateAt cfg p w la (w.host r) n₂))
        (askedTarget cfg p (w.host r) (hostStateAt cfg p w la (w.host r) n₂)
          ((w.clock (w.host r)).read ((w.speaker r).asked b₂)) r
          ((w.speaker r).block b₂) ((w.speaker r).reported b₂))
        ((hostStateAt cfg p w la (w.host r) n₂).lastPlayed r)
        ((hostStateAt cfg p w la (w.host r) n₂).lqr r)
        ((w.speaker r).first b₂) (k + 1)).1 = some (k, x)
      ∧ (playBlockPreState p (askedGuard cfg p (w.host r) (hostStateAt cfg p w la (w.host r) n₂))
          (askedTarget cfg p (w.host r) (hostStateAt cfg p w la (w.host r) n₂)
            ((w.clock (w.host r)).read ((w.speaker r).asked b₂)) r
            ((w.speaker r).block b₂) ((w.speaker r).reported b₂))
          ((hostStateAt cfg p w la (w.host r) n₂).lastPlayed r)
          ((hostStateAt cfg p w la (w.host r) n₂).lqr r)
          ((w.speaker r).first b₂) (k + 1)).2.1
          = stepAskedPostLqr cfg p w la r n₁ b₁ k := by
    rcases block_succ hk₁ hk₂ with rfl | ⟨rfl, hfirst⟩
    · obtain rfl := asked_step_eq σ w la hb₁ he₁ hb₂ he₂
      rw [playBlockPreState_succ p _ _ _ _ hmem₁.1]
      exact ⟨hpost1_last, rfl⟩
    · have hk_last : k = (w.speaker r).first b₁
          + ((w.speaker r).first (b₁ + 1) - (w.speaker r).first b₁) - 1 := by omega
      have hpost_full := playBlockPostState_last p
        (askedGuard cfg p (w.host r) (hostStateAt cfg p w la (w.host r) n₁))
        (askedTarget cfg p (w.host r) (hostStateAt cfg p w la (w.host r) n₁)
          ((w.clock (w.host r)).read ((w.speaker r).asked b₁)) r
          ((w.speaker r).block b₁) ((w.speaker r).reported b₁))
        ((hostStateAt cfg p w la (w.host r) n₁).lastPlayed r)
        ((hostStateAt cfg p w la (w.host r) n₁).lqr r)
        (s := (w.speaker r).first b₁)
        (m := (w.speaker r).first (b₁ + 1) - (w.speaker r).first b₁) (by omega)
      rw [← hk_last] at hpost_full
      have hupd1 : lastAt cfg p w la r (n₁ + 1) = some (k, x)
          ∧ lqrAt cfg p w la r (n₁ + 1) = stepAskedPostLqr cfg p w la r n₁ b₁ k := by
        have hst1 := stepHost_asked_exact cfg p (w.host r) (hostStateAt cfg p w la (w.host r) n₁)
          ((w.clock (w.host r)).read ((w.speaker r).asked b₁)) r ((w.speaker r).block b₁)
          ((w.speaker r).reported b₁)
        have hv1 : hostStateAt cfg p w la (w.host r) (n₁ + 1)
            = (stepHost Nat.floor Int.floor cfg p (w.host r)
                (hostStateAt cfg p w la (w.host r) n₁)
                ⟨(w.clock (w.host r)).read ((w.speaker r).asked b₁),
                  .asked r ((w.speaker r).block b₁) ((w.speaker r).reported b₁)⟩).1 := by
          unfold hostStateAt
          rw [asked_step_views σ w la he₁, Function.update_self, List.map_append,
            List.map_singleton, runHost_concat]; rfl
        have hlast_eq : lastAt cfg p w la r (n₁ + 1)
            = (hostStateAt cfg p w la (w.host r) (n₁ + 1)).lastPlayed r := rfl
        rw [hlast_eq, lqrAt, hv1, hst1.2.1, hst1.2.2]
        set st₁ := hostStateAt cfg p w la (w.host r) n₁
        have hblk_eq : (playBlock p (askedGuard cfg p (w.host r) st₁)
            (askedTarget cfg p (w.host r) st₁
              ((w.clock (w.host r)).read ((w.speaker r).asked b₁)) r
              ((w.speaker r).block b₁) ((w.speaker r).reported b₁))
            (st₁.lastPlayed r) (st₁.lqr r) ((w.speaker r).block b₁))
          = playBlockPostState p (askedGuard cfg p (w.host r) st₁)
            (askedTarget cfg p (w.host r) st₁
              ((w.clock (w.host r)).read ((w.speaker r).asked b₁)) r
              ((w.speaker r).block b₁) ((w.speaker r).reported b₁))
            (st₁.lastPlayed r) (st₁.lqr r) ((w.speaker r).first b₁) k := hpost_full.symm
        rw [hblk_eq]
        exact ⟨hpost1_last, rfl⟩
      have hn12 : n₁ + 1 ≤ n₂ := asked_step_lt σ w la hb₁ hb₂ (Nat.lt_succ_self b₁)
      have hno : ∀ n, n₁ + 1 ≤ n → n < n₂ →
          earliest ((σ.states w la n).toState.key w) ((σ.states w la n).toState.due)
            ≠ some (.asked r ((σ.states w la n).askedNext r)) := fun n h1 h2 he => by
        have ha1 : (σ.states w la (n₁ + 1)).askedNext r ≤ (σ.states w la n).askedNext r :=
          askedNext_monotone σ w la r h1
        have ha2 : (σ.states w la n).askedNext r ≤ (σ.states w la n₂).askedNext r :=
          askedNext_monotone σ w la r h2.le
        rw [askedNext_succ_of_asked σ w la he₁] at ha1
        rw [hb₂] at ha2
        have hbn : (σ.states w la n).askedNext r = b₁ + 1 := by omega
        rw [hbn] at he
        exact absurd (asked_step_eq σ w la hbn he hb₂ he₂) (by omega)
      have hsame_last := lastAt_eq_of_no_asked cfg p w la r hn12 hno
      have hsame_lqr := lqrAt_eq_of_no_asked cfg p w la r hn12 hno
      unfold playBlockPreState
      rw [hfirst, Nat.sub_self, List.range'_zero, List.foldl_nil]
      exact ⟨hsame_last.trans hupd1.1, hsame_lqr.trans hupd1.2⟩
  refine ⟨hpost1_fst, hpost2_fst, ?_⟩
  change (playBlockPostState _ _ _ _ _ _ _).2.1 = _
  rw [hpost2_eq]
  unfold playSampleCand lqrPlayStep
  rw [hpre2_match.1, hpre2_match.2]
  simp only [↓reduceIte]
  have hp_g : p.gain = optGain c m.rate := hg
  have hp_gE : p.gainE = optGainE c m.rate := hgE
  have hp_u : p.speedBound = u := hu
  rw [hp_gE, hp_g, hp_u, ← hpost1_fst]
  rfl

/-- **Exact multi-step `LqrPlayout.lqrRun` match (`adaptiveCodedSolutionOfTold_matches_lqrRun`):**
over any contiguous played segment `k₀, k₀ + 1, ..., k₀ + M` of speaker `r`, the played positions
and paces match `lqrRun c m.rate u x ξ s₀` identically whenever `stepAsked`'s target at sample
`k₀ + i + 1` equals `x i + ξ i`. -/
theorem adaptiveCodedSolutionOfTold_matches_lqrRun (m : Told H R) (la : ℕ+) (c : Weights)
    (u adaptTime : ℝ) (w : World H R) (r : Fin R) (k₀ M : ℕ)
    (b_of n_of : ℕ → ℕ) (x ξ : ℕ → ℝ) (s₀ : ℝ × ℝ)
    (hstep_of : ∀ i ≤ M, k₀ + i ∈ (w.speaker r).block (b_of i)
      ∧ ((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la (n_of i)).askedNext r
          = b_of i
      ∧ earliest
          (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la (n_of i)).toState.key w)
          (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la (n_of i)).toState.due)
          = some (.asked r (b_of i)))
    (hplayed : ∀ i ≤ M,
      ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r (k₀ + i)).isSome)
    (hs₀ : stepAskedPostLqr (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
      (n_of 0) (b_of 0) k₀ = s₀)
    (htgt : ∀ i < M,
      stepAskedTargetAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
        (n_of (i + 1)) (b_of (i + 1)) (k₀ + i + 1) = x i + ξ i) :
    ∀ i ≤ M,
      stepAskedPostLqr (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
          (n_of i) (b_of i) (k₀ + i) = lqrRun c m.rate u x ξ s₀ i
        ∧ (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r (k₀ + i)
            = some (lqrRun c m.rate u x ξ s₀ i).1 := by
  intro i hi
  induction i with
  | zero =>
    rcases Option.isSome_iff_exists.1 (hplayed 0 (Nat.zero_le M)) with ⟨x₀, hx₀⟩
    obtain ⟨hk0, hb0, he0⟩ := hstep_of 0 (Nat.zero_le M)
    set st₀ := hostStateAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
      (w.host r) (n_of 0)
    have hfst : s₀.1 = x₀ := by
      have hpa : playAt (playBlock (paramsOfTold m la c u adaptTime)
          (askedGuard (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) (w.host r) st₀)
          (askedTarget (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) (w.host r) st₀
            ((w.clock (w.host r)).read ((w.speaker r).asked (b_of 0))) r
            ((w.speaker r).block (b_of 0)) ((w.speaker r).reported (b_of 0)))
          (st₀.lastPlayed r) (st₀.lqr r) ((w.speaker r).block (b_of 0))).2.2 k₀ = some x₀ := by
        rw [Nat.add_zero] at hx₀ hk0
        rw [plays_eq_at_asked_step _ w la hk0 hb0 he0] at hx₀
        split_ifs at hx₀
        unfold playable at hx₀
        cases hp : (adaptiveCodedSolutionOfTold m la c u adaptTime (w.host r)
            (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la (n_of 0)).views
                (w.host r)
              ++ [⟨(w.clock (w.host r)).read ((w.speaker r).asked (b_of 0)),
                .asked r ((w.speaker r).block (b_of 0))
                  ((w.speaker r).reported (b_of 0))⟩])).plays k₀ with
        | none => simp [hp] at hx₀
        | some z =>
          simp only [hp] at hx₀; split_ifs at hx₀; injection hx₀ with hz; subst hz
          unfold adaptiveCodedSolutionOfTold at hp
          rw [adaptiveCodedSolution_append] at hp
          dsimp only [toHostEvent, toObs, HostAction.toCodedAction] at hp
          rw [(stepHost_asked_exact _ _ _ _ _ r _ _).1] at hp
          exact hp
      have hmem0 := (mem_block_iff (w.speaker r) (b_of 0) k₀).1 (by simpa using hk0)
      have hlt0 := (w.speaker r).first_strictMono (Nat.lt_succ_self (b_of 0))
      rw [← hs₀]
      exact (playBlockPostState_of_playAt _ _ _ _ _ hmem0.1 (by omega) hpa).2.2
    simp only [Nat.add_zero, lqrRun, playRun] at hx₀ ⊢
    exact ⟨hs₀, by rw [hx₀, hfst]⟩
  | succ i ih =>
    obtain ⟨hi_lqr, hi_play⟩ := ih (Nat.le_of_succ_le hi)
    rcases Option.isSome_iff_exists.1 (hplayed (i + 1) hi) with ⟨y, hy⟩
    obtain ⟨hk1, hb1, he1⟩ := hstep_of i (Nat.le_of_succ_le hi)
    obtain ⟨hk2, hb2, he2⟩ := hstep_of (i + 1) hi
    have hstep := adaptiveCodedSolutionOfTold_lqr_step m la c u adaptTime w hk1 hb1 he1 hi_play
      (by simpa [Nat.add_assoc] using hk2) hb2 he2 (by simpa [Nat.add_assoc] using hy)
    have hlqr_next : stepAskedPostLqr (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
        (n_of (i + 1)) (b_of (i + 1)) (k₀ + (i + 1)) = lqrRun c m.rate u x ξ s₀ (i + 1) := by
      have heq := hstep.2.2
      rw [hi_lqr, htgt i (by omega)] at heq
      simpa [Nat.add_assoc, lqrRun, playRun, lqrPlayStep] using heq
    have hplay_next : (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r (k₀ + (i + 1))
        = some (lqrRun c m.rate u x ξ s₀ (i + 1)).1 := by
      rw [hy, ← hlqr_next]; congr 1
      simpa [Nat.add_assoc] using hstep.2.1.symm
    exact ⟨hlqr_next, hplay_next⟩

omit [DecidableEq H] in
private theorem abs_clock_read_sub_approx {m : Told H R} {f : Member m} {d : Draw H R}
    {w : World H R} (hw : Devices m f d w) (hd : d.Regular f) (h : H) (t₁ t₂ : Time) :
    |(w.clock h).read t₂ - (w.clock h).read t₁ - (t₂ - t₁)|
      ≤ (Real.exp m.clockTolerance - 1) * |t₂ - t₁| := by
  have haux : ∀ a b : Time, a ≤ b →
      |(w.clock h).read b - (w.clock h).read a - (b - a)|
        ≤ (Real.exp m.clockTolerance - 1) * (b - a) := fun a b hab => by
    rw [hw.clock h b, hw.clock h a, Draw.reading_eq, Draw.reading_eq]
    have hsub : d.offset h + clockAdvance (d.logRateAt f h) b
          - (d.offset h + clockAdvance (d.logRateAt f h) a)
        = clockAdvance (d.logRateAt f h) b - clockAdvance (d.logRateAt f h) a := by ring
    rw [hsub]
    obtain ⟨h1, h2⟩ := clockAdvance_sub_bounds (hd.clock_continuous h) (hd.abs_logRateAt_le h) hab
    have he1 := Real.add_one_le_exp m.clockTolerance
    have he2 := Real.add_one_le_exp (-m.clockTolerance)
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  rcases le_total t₁ t₂ with h12 | h21
  · rw [abs_of_nonneg (sub_nonneg.mpr h12)]; exact haux t₁ t₂ h12
  · rw [abs_sub_comm t₂ t₁, abs_of_nonneg (sub_nonneg.mpr h21)]
    have := haux t₂ t₁ h21
    have heq : (w.clock h).read t₂ - (w.clock h).read t₁ - (t₂ - t₁)
        = -((w.clock h).read t₁ - (w.clock h).read t₂ - (t₁ - t₂)) := by ring
    rwa [heq, abs_neg]

omit [DecidableEq H] in
private theorem abs_captured_sub_approx {m : Told H R} {f : Member m} {d : Draw H R}
    {w : World H R} (hw : Devices m f d w) (hd : d.Regular f) (x y : ℝ) :
    |m.rate * (w.captured y - w.captured x) - (y - x)|
      ≤ (Real.exp m.clockTolerance - 1) * |y - x| := by
  have haux : ∀ a b : ℝ, a ≤ b →
      |m.rate * (w.captured b - w.captured a) - (b - a)|
        ≤ (Real.exp m.clockTolerance - 1) * (b - a) := fun a b hab => by
    obtain ⟨h1, h2⟩ := devices_captured_sub_bounds hw hd hab
    have hm1 := mul_le_mul_of_nonneg_left h1 m.rate_pos.le
    have hm2 := mul_le_mul_of_nonneg_left h2 m.rate_pos.le
    have hr1 : m.rate * ((b - a) * (Real.exp (-m.clockTolerance) / m.rate))
        = Real.exp (-m.clockTolerance) * (b - a) := by field_simp [m.rate_pos.ne']
    have hr2 : m.rate * ((b - a) * (Real.exp m.clockTolerance / m.rate))
        = Real.exp m.clockTolerance * (b - a) := by field_simp [m.rate_pos.ne']
    rw [hr1] at hm1; rw [hr2] at hm2
    have he1 := Real.add_one_le_exp m.clockTolerance
    have he2 := Real.add_one_le_exp (-m.clockTolerance)
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]; exact haux x y hxy
  · rw [abs_sub_comm y x, abs_of_nonneg (sub_nonneg.mpr hyx)]
    have := haux y x hyx
    have heq : m.rate * (w.captured y - w.captured x) - (y - x)
        = -(m.rate * (w.captured x - w.captured y) - (x - y)) := by ring
    rwa [heq, abs_neg]

/-- **Explicit estimation-error decomposition of `askedTarget` (`askedTarget_sub_trueTarget_le`):**
relates `stepAsked`'s computed target position at sample `k` to the true target position `x_true`
satisfying `w.captured x_true = (w.speaker r).out k - (L_e + δ_r)`, cleanly separating speaker
clock/device error `e_out`, capture-device error `e_cap`, and the clock-tolerance rate offset. -/
theorem askedTarget_sub_trueTarget_le {m : Told H R} {f : Member m} {d : Draw H R}
    {w : World H R} (hw : Devices m f d w) (hd : d.Regular f)
    (p : ProtocolParams ℝ) (st : HostState H R ℝ) (now : ℝ) (r : Fin R)
    (outputs : List ℕ) (reported : ℝ) (k : ℕ) {ref : ℕ} {refRead tgt L_e δ_r x_true : ℝ}
    (hcapRef : st.capRef = some (ref, refRead, tgt))
    (hlev : st.levels r = L_e)
    (hx_true : w.captured x_true = (w.speaker r).out k - (L_e + δ_r)) :
    let cfg := ToldConfig.ofTold m
    let b := st.outCount r
    let first := outputs.head?.getD 0
    let ring := pushBounded (2 * p.devWin)
      (b, now, reported - ((first : ℝ) - ((b * cfg.outBlock r : ℕ) : ℝ)) / cfg.rate) (st.outRing r)
    let origin := ((deviceOrigin? p.devWin (gateTol cfg.rateBound p.devWin (cfg.outBlockDur r))
      (cfg.outBlockDur r) ring).or (st.lastSpkOrigin r)).getD 0
    let outRead := origin + (k : ℝ) / cfg.rate
    let senderOutEst := outRead - offsetFromSender cfg (w.host r) st outRead
    let e_out := senderOutEst - ((w.clock w.sender).read ((w.speaker r).out k) - δ_r)
    let e_cap := refRead - (w.clock w.sender).read (w.source.capture ref)
    |askedTarget cfg p (w.host r) st now r outputs reported k - x_true|
      ≤ m.rate * (|e_out| + |e_cap|)
        + m.rate * (Real.exp m.clockTolerance - 1) * |(w.speaker r).out k - w.source.capture ref|
        + (Real.exp m.clockTolerance - 1) * |x_true - (ref : ℝ)| := by
  intro cfg b first ring origin outRead senderOutEst e_out e_cap
  have htgt_eq : askedTarget cfg p (w.host r) st now r outputs reported k
      = (ref : ℝ) + (senderOutEst - refRead - L_e) * m.rate := by
    unfold askedTarget; simp only [hcapRef, hlev]; rfl
  rw [htgt_eq]
  set t₁ : ℝ := m.rate * (e_out - e_cap)
  set t₂ : ℝ := m.rate * ((w.clock w.sender).read ((w.speaker r).out k)
      - (w.clock w.sender).read (w.source.capture ref)
      - ((w.speaker r).out k - w.source.capture ref))
  set t₃ : ℝ := m.rate * (w.captured x_true - w.captured (ref : ℝ)) - (x_true - (ref : ℝ))
  have hdiff : (ref : ℝ) + (senderOutEst - refRead - L_e) * m.rate - x_true = t₁ + t₂ + t₃ := by
    dsimp only [t₁, t₂, t₃, e_out, e_cap]
    rw [hx_true, captured_natCast]; ring
  rw [hdiff]
  have hclk := abs_clock_read_sub_approx hw hd w.sender (w.source.capture ref) ((w.speaker r).out k)
  have hcap := abs_captured_sub_approx hw hd (ref : ℝ) x_true
  have h1 : |t₁| ≤ m.rate * (|e_out| + |e_cap|) := by
    dsimp only [t₁]; rw [abs_mul, abs_of_pos m.rate_pos]
    exact mul_le_mul_of_nonneg_left (abs_sub e_out e_cap) m.rate_pos.le
  have h2 : |t₂| ≤ m.rate * (Real.exp m.clockTolerance - 1)
      * |(w.speaker r).out k - w.source.capture ref| := by
    dsimp only [t₂]; rw [abs_mul, abs_of_pos m.rate_pos, mul_assoc]
    exact mul_le_mul_of_nonneg_left hclk m.rate_pos.le
  have htri : |t₁ + t₂ + t₃| ≤ |t₁| + |t₂| + |t₃| := by
    linarith [abs_add_le (t₁ + t₂) t₃, abs_add_le t₁ t₂]
  linarith

/-- **Tight unclamped LQR segment roughness and tracking on the actual run of
`adaptiveCodedSolutionOfTold` (`adaptiveCodedSolutionOfTold_lqrSegment_roughness_le`):**
connects `adaptiveCodedSolutionOfTold_matches_lqrRun` directly to
`PlayoutOutputRates.lqrSegment_roughness_le`. -/
theorem adaptiveCodedSolutionOfTold_lqrSegment_roughness_le {m : Told H R} {f : Member m}
    {d : Draw H R} {w : World H R} (hw : Devices m f d w) (hd : d.Regular f)
    (la : ℕ+) (c : Weights) {u δ η : ℝ} (hu1 : u < 1)
    (hu : tightPaceBand (optGain c m.rate) δ η ≤ u) (adaptTime : ℝ)
    (r : Fin R) (k₀ N : ℕ) (b_of n_of : ℕ → ℕ) {x ξ : ℕ → ℝ} {s₀ : ℝ × ℝ}
    (hx : ∀ i, |x (i + 1) - x i - 1| ≤ δ) (hξ : ∀ i, |ξ i| ≤ η)
    (hs₀_lyap : Real.sqrt (Unisono.Model.Regulation.value (optGain c m.rate) (x 0 - s₀.1, s₀.2))
      ≤ tightLyapRadius (optGain c m.rate) δ η)
    (hstep_of : ∀ i ≤ N + 1, k₀ + i ∈ (w.speaker r).block (b_of i)
      ∧ ((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la (n_of i)).askedNext r
          = b_of i
      ∧ earliest
          (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la (n_of i)).toState.key w)
          (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la (n_of i)).toState.due)
          = some (.asked r (b_of i)))
    (hplayed : ∀ i ≤ N + 1,
      ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r (k₀ + i)).isSome)
    (hs₀ : stepAskedPostLqr (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
      (n_of 0) (b_of 0) k₀ = s₀)
    (htgt : ∀ i < N + 1,
      stepAskedTargetAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
        (n_of (i + 1)) (b_of (i + 1)) (k₀ + i + 1) = x i + ξ i) :
    let plays := (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la
    (∀ i ≤ N + 1, |x i - (lqrRun c m.rate u x ξ s₀ i).1|
        ≤ tightErrBand (optGain c m.rate) δ η)
      ∧ (∀ k ∈ Finset.Ico k₀ (k₀ + N),
          w.roughnessCost plays r k ≤ ENNReal.ofReal (tightSampleRoughness m c u δ η))
      ∧ ∑ k ∈ Finset.Ico k₀ (k₀ + N), w.roughnessCost plays r k
          ≤ ENNReal.ofReal ((N : ℝ) * tightSampleRoughness m c u δ η)
      ∧ ∑ k ∈ Finset.Ico k₀ (k₀ + N), w.roughnessCost plays r k
          ≤ ENNReal.ofReal (m.rate * Real.exp m.clockTolerance * tightSampleRoughness m c u δ η
              * ((w.speaker r).out (k₀ + N) - (w.speaker r).out k₀)) := by
  have hmatch := adaptiveCodedSolutionOfTold_matches_lqrRun m la c u adaptTime w r k₀ (N + 1)
    b_of n_of x ξ s₀ hstep_of hplayed hs₀ htgt
  exact lqrSegment_roughness_le hw hd _ r c hu1 hu hx hξ hs₀_lyap k₀ N fun i hi => (hmatch i hi).2

/-- **Coordinate-box entry into unclamped LQR roughness on `adaptiveCodedSolutionOfTold`**
(`adaptiveCodedSolutionOfTold_lqrSegment_roughness_of_box_le`). -/
theorem adaptiveCodedSolutionOfTold_lqrSegment_roughness_of_box_le {m : Told H R} {f : Member m}
    {d : Draw H R} {w : World H R} (hw : Devices m f d w) (hd : d.Regular f)
    (la : ℕ+) (c : Weights) {u δ η B_e0 B_v0 : ℝ} (hu1 : u < 1)
    (hu : tightPaceBand (optGain c m.rate) δ η ≤ u) (adaptTime : ℝ)
    (r : Fin R) (k₀ N : ℕ) (b_of n_of : ℕ → ℕ) {x ξ : ℕ → ℝ} {s₀ : ℝ × ℝ}
    (hx : ∀ i, |x (i + 1) - x i - 1| ≤ δ) (hξ : ∀ i, |ξ i| ≤ η)
    (hE0 : |x 0 - s₀.1| ≤ B_e0) (hv0 : |s₀.2| ≤ B_v0)
    (hbox : 2 * (optGain c m.rate ^ 3
          / ((2 - optGain c m.rate) * (1 - optGain c m.rate)) * B_e0 ^ 2
        + optGain c m.rate * B_v0 ^ 2)
      ≤ tightLyapRadius (optGain c m.rate) δ η ^ 2)
    (hstep_of : ∀ i ≤ N + 1, k₀ + i ∈ (w.speaker r).block (b_of i)
      ∧ ((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la (n_of i)).askedNext r
          = b_of i
      ∧ earliest
          (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la (n_of i)).toState.key w)
          (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la (n_of i)).toState.due)
          = some (.asked r (b_of i)))
    (hplayed : ∀ i ≤ N + 1,
      ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r (k₀ + i)).isSome)
    (hs₀ : stepAskedPostLqr (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
      (n_of 0) (b_of 0) k₀ = s₀)
    (htgt : ∀ i < N + 1,
      stepAskedTargetAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
        (n_of (i + 1)) (b_of (i + 1)) (k₀ + i + 1) = x i + ξ i) :
    let plays := (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la
    (∀ i ≤ N + 1, |x i - (lqrRun c m.rate u x ξ s₀ i).1|
        ≤ tightErrBand (optGain c m.rate) δ η)
      ∧ (∀ k ∈ Finset.Ico k₀ (k₀ + N),
          w.roughnessCost plays r k ≤ ENNReal.ofReal (tightSampleRoughness m c u δ η))
      ∧ ∑ k ∈ Finset.Ico k₀ (k₀ + N), w.roughnessCost plays r k
          ≤ ENNReal.ofReal ((N : ℝ) * tightSampleRoughness m c u δ η)
      ∧ ∑ k ∈ Finset.Ico k₀ (k₀ + N), w.roughnessCost plays r k
          ≤ ENNReal.ofReal (m.rate * Real.exp m.clockTolerance * tightSampleRoughness m c u δ η
              * ((w.speaker r).out (k₀ + N) - (w.speaker r).out k₀)) := by
  have hmatch := adaptiveCodedSolutionOfTold_matches_lqrRun m la c u adaptTime w r k₀ (N + 1)
    b_of n_of x ξ s₀ hstep_of hplayed hs₀ htgt
  exact lqrSegment_roughness_of_box_le hw hd _ r c hu1 hu hx hξ hE0 hv0 hbox k₀ N
    fun i hi => (hmatch i hi).2

/-- **Geometric warm-up contraction to unclamped roughness on `adaptiveCodedSolutionOfTold`**
(`adaptiveCodedSolutionOfTold_lqrSegment_warmup_le`): connects
`LqrPlayout.lqrRun_unclamped_warmup_contraction` directly to `World.roughnessCost` and tracking
error after `K_warm` warmup samples. -/
theorem adaptiveCodedSolutionOfTold_lqrSegment_warmup_le {m : Told H R} {f : Member m}
    {d : Draw H R} {w : World H R} (hw : Devices m f d w) (hd : d.Regular f)
    (la : ℕ+) (c : Weights) {u δ η R₀ ε_warm : ℝ} (hu1 : u < 1) (adaptTime : ℝ)
    (r : Fin R) (k₀ K_warm N : ℕ) (b_of n_of : ℕ → ℕ) {x ξ : ℕ → ℝ} {s₀ : ℝ × ℝ}
    (hx : ∀ i, |x (i + 1) - x i - 1| ≤ δ) (hξ : ∀ i, |ξ i| ≤ η)
    (hs₀_lyap : Real.sqrt (Unisono.Model.Regulation.value (optGain c m.rate) (x 0 - s₀.1, s₀.2))
      ≤ R₀)
    (hRu : Real.sqrt (2 / optGain c m.rate)
        * max R₀ (tightLyapRadius (optGain c m.rate) δ η) ≤ u)
    (hwarm : (1 - optGain c m.rate / 2) ^ K_warm
        * max 0 (R₀ - tightLyapRadius (optGain c m.rate) δ η) ≤ ε_warm)
    (hstep_of : ∀ i ≤ N + 1, k₀ + i ∈ (w.speaker r).block (b_of i)
      ∧ ((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la (n_of i)).askedNext r
          = b_of i
      ∧ earliest
          (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la (n_of i)).toState.key w)
          (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la (n_of i)).toState.due)
          = some (.asked r (b_of i)))
    (hplayed : ∀ i ≤ N + 1,
      ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r (k₀ + i)).isSome)
    (hs₀ : stepAskedPostLqr (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
      (n_of 0) (b_of 0) k₀ = s₀)
    (htgt : ∀ i < N + 1,
      stepAskedTargetAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
        (n_of (i + 1)) (b_of (i + 1)) (k₀ + i + 1) = x i + ξ i) :
    let g := optGain c m.rate
    let plays := (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la
    (∀ i, K_warm ≤ i → i ≤ N + 1 →
        |x i - (lqrRun c m.rate u x ξ s₀ i).1|
          ≤ Real.sqrt (g / Unisono.Model.Regulation.weight g)
              * (tightLyapRadius g δ η + ε_warm))
      ∧ (∀ k ∈ Finset.Ico (k₀ + K_warm) (k₀ + N),
          w.roughnessCost plays r k
            ≤ ENNReal.ofReal (sampleRoughnessOfPaceChange m u
                (tightRoughBound g δ η + Real.sqrt g * ε_warm))) := by
  intro g plays
  have hg0 : 0 < g := optGain_pos c m.rate
  have hg1 : g < 1 := optGain_lt_one c m.rate
  have hbase_le : 0 ≤ 1 - g / 2 := by linarith
  have hbase_le1 : 1 - g / 2 ≤ 1 := by linarith
  have hpow_anti : ∀ i, K_warm ≤ i →
      (1 - g / 2) ^ i * max 0 (R₀ - tightLyapRadius g δ η) ≤ ε_warm := fun i hi => by
    have hpow := pow_le_pow_of_le_one hbase_le hbase_le1 hi
    exact (mul_le_mul_of_nonneg_right hpow (le_max_left 0 _)).trans hwarm
  obtain ⟨hlyap, hpace, hrough⟩ :=
    lqrRun_unclamped_warmup_contraction c m.rate hx hξ hs₀_lyap hRu
  have hmatch := adaptiveCodedSolutionOfTold_matches_lqrRun m la c u adaptTime w r k₀ (N + 1)
    b_of n_of x ξ s₀ hstep_of hplayed hs₀ htgt
  set s := lqrRun c m.rate u x ξ s₀
  have hstep_eq : ∀ i, (s (i + 1)).1 - (s i).1 = 1 + (s (i + 1)).2 := fun i => by
    simp only [s, lqrRun, playRun, playStep]; ring
  constructor
  · intro i hiK hiN
    have hd := Unisono.Model.Regulation.distance_le_value hg0 hg1 (x i - (s i).1, (s i).2)
    have hw_pos := Unisono.Model.Regulation.weight_pos hg0 hg1
    have hsq : (x i - (s i).1) ^ 2
        ≤ g / Unisono.Model.Regulation.weight g
          * Unisono.Model.Regulation.value g (x i - (s i).1, (s i).2) := by
      have hwg : 0 < Unisono.Model.Regulation.weight g / g := div_pos hw_pos hg0
      have h1 := (le_div_iff₀' hwg).mpr hd
      calc (x i - (s i).1) ^ 2
          ≤ Unisono.Model.Regulation.value g (x i - (s i).1, (s i).2)
              / (Unisono.Model.Regulation.weight g / g) := h1
        _ = g / Unisono.Model.Regulation.weight g
              * Unisono.Model.Regulation.value g (x i - (s i).1, (s i).2) := by field_simp
    have habs : |x i - (s i).1|
        ≤ Real.sqrt (g / Unisono.Model.Regulation.weight g)
          * Real.sqrt (Unisono.Model.Regulation.value g (x i - (s i).1, (s i).2)) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.abs_le_sqrt hsq
    refine habs.trans (mul_le_mul_of_nonneg_left ((hlyap i).trans ?_) (Real.sqrt_nonneg _))
    linarith [hpow_anti i hiK]
  · intro k hk
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hk
    obtain ⟨i, rfl⟩ : ∃ i, k = k₀ + i := ⟨k - k₀, by omega⟩
    have hm0 := (hmatch i (by omega)).2
    have hm1 := (hmatch (i + 1) (by omega)).2
    have hm2 := (hmatch (i + 2) (by omega)).2
    rw [show k₀ + (i + 1) = (k₀ + i) + 1 by omega] at hm1
    rw [show k₀ + (i + 2) = (k₀ + i) + 2 by omega] at hm2
    have hst1 : |(s (i + 1)).1 - (s i).1 - 1| ≤ u := by
      rw [hstep_eq i, add_sub_cancel_left]; exact hpace (i + 1)
    have hst2 : |(s (i + 2)).1 - (s (i + 1)).1 - 1| ≤ u := by
      rw [hstep_eq (i + 1), add_sub_cancel_left]; exact hpace (i + 2)
    have hΔ : |((s (i + 2)).1 - (s (i + 1)).1) - ((s (i + 1)).1 - (s i).1)|
        ≤ tightRoughBound g δ η + Real.sqrt g * ε_warm := by
      rw [hstep_eq (i + 1), hstep_eq i]
      have hr := hrough (i + 1)
      have hpow := hpow_anti (i + 1) (by omega)
      have hmul := mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg g)
      have hsimp : (1 + (s (i + 2)).2) - (1 + (s (i + 1)).2) = (s (i + 2)).2 - (s (i + 1)).2 := by
        ring
      rw [hsimp]
      linarith
    exact roughnessCost_le_of_pace_change hw hd plays r (k₀ + i) hu1 hm0 hm1 hm2 hst1 hst2 hΔ

omit [DecidableEq H] in
/-- **Frame latency vs covering sample latency (`abs_latency_sub_sampleLatency_le`):** on a regular
world under `WithinStep u` (`0 ≤ u`), whenever `w.latency plays r n = some l`, there is a covering
sample `k` (`plays r k = some x`, `plays r (k + 1) = some y`, `x ≤ n ≤ y`) whose sample latency
differs from `l` by at most `(1 + u) * (exp κ / rate)`. -/
theorem abs_latency_sub_sampleLatency_le {m : Told H R} {f : Member m} {d : Draw H R}
    {w : World H R} (hw : Devices m f d w) (hd : d.Regular f)
    (plays : Fin R → ℕ → Option ℝ) {u : ℝ} (hu0 : 0 ≤ u)
    (hstep : ∀ r k x y, plays r k = some x → plays r (k + 1) = some y →
      x < y → y < x + 2 → |y - x - 1| ≤ u)
    {r : Fin R} {n : ℕ} {l : ℝ} (hl : w.latency plays r n = some l) :
    ∃ k x y, plays r k = some x ∧ plays r (k + 1) = some y
      ∧ x < y ∧ y < x + 2 ∧ x ≤ (n : ℝ) ∧ (n : ℝ) ≤ y
      ∧ |l - ((w.speaker r).out k - w.captured x)|
          ≤ (1 + u) * (Real.exp m.clockTolerance / m.rate) := by
  classical
  unfold World.latency World.playTime Spec.playTime at hl
  rw [Option.map_eq_some_iff] at hl
  obtain ⟨t_play, ht, rfl⟩ := hl
  split_ifs at ht with hex
  set k := Nat.find hex with hk_def
  obtain ⟨x, y, hx, hy, hxy, hxy2, hxn, hny⟩ := Nat.find_spec hex
  rw [← hk_def] at hx hy
  simp only [hx, hy, Option.some.injEq] at ht
  refine ⟨k, x, y, hx, hy, hxy, hxy2, hxn, hny, ?_⟩
  have hθ0 : 0 ≤ ((n : ℝ) - x) / (y - x) := div_nonneg (sub_nonneg.mpr hxn) (sub_pos.mpr hxy).le
  have hθ1 : ((n : ℝ) - x) / (y - x) ≤ 1 :=
    (div_le_one (sub_pos.mpr hxy)).2 (by linarith)
  have ho := devices_out_succ_bounds hw hd r k
  have ho_nn : 0 ≤ (w.speaker r).out (k + 1) - (w.speaker r).out k :=
    (div_pos (Real.exp_pos _) m.rate_pos).le.trans ho.1
  have hA0 : 0 ≤ t_play - (w.speaker r).out k := by
    rw [← ht]; linarith [mul_nonneg hθ0 ho_nn]
  have hA1 : t_play - (w.speaker r).out k ≤ Real.exp m.clockTolerance / m.rate := by
    rw [← ht]
    have hm := mul_le_mul_of_nonneg_right hθ1 ho_nn
    linarith [ho.2]
  have hB0 : 0 ≤ w.source.capture n - w.captured x := by
    rw [← captured_natCast w n]
    have hcap := (devices_captured_sub_bounds hw hd hxn).1
    have hnn : 0 ≤ ((n : ℝ) - x) * (Real.exp (-m.clockTolerance) / m.rate) :=
      mul_nonneg (sub_nonneg.mpr hxn) (div_nonneg (Real.exp_pos _).le m.rate_pos.le)
    linarith
  have hB1 : w.source.capture n - w.captured x
      ≤ (1 + u) * (Real.exp m.clockTolerance / m.rate) := by
    rw [← captured_natCast w n]
    have hcap1 := (devices_captured_sub_bounds hw hd hny).1
    have hcap2 := (devices_captured_sub_bounds hw hd hxy.le).2
    have hnn : 0 ≤ (y - (n : ℝ)) * (Real.exp (-m.clockTolerance) / m.rate) :=
      mul_nonneg (sub_nonneg.mpr hny) (div_nonneg (Real.exp_pos _).le m.rate_pos.le)
    have hst := hstep r k x y hx hy hxy hxy2
    have hm := mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 hst).2] : y - x ≤ 1 + u)
      (div_nonneg (Real.exp_pos m.clockTolerance).le m.rate_pos.le)
    linarith
  have hexp_le : Real.exp m.clockTolerance / m.rate
      ≤ (1 + u) * (Real.exp m.clockTolerance / m.rate) := by
    have : 0 ≤ Real.exp m.clockTolerance / m.rate := div_nonneg (Real.exp_pos _).le m.rate_pos.le
    nlinarith
  have hsplit : t_play - w.source.capture n - ((w.speaker r).out k - w.captured x)
      = (t_play - (w.speaker r).out k) - (w.source.capture n - w.captured x) := by ring
  rw [hsplit]
  exact abs_le.2 ⟨by linarith, by linarith⟩

omit [DecidableEq H] in
/-- **Sample latency error from position error (`sampleLatency_sub_target_le_of_pos_err`):**
if `w.captured x_true = (w.speaker r).out k - L_tgt` and `|pos - x_true| ≤ B_pos`, then sample
latency differs from `L_tgt` by at most `(exp κ / rate) * B_pos`. -/
theorem sampleLatency_sub_target_le_of_pos_err {m : Told H R} {f : Member m} {d : Draw H R}
    {w : World H R} (hw : Devices m f d w) (hd : d.Regular f)
    {r : Fin R} {k : ℕ} {pos x_true L_tgt B_pos : ℝ}
    (hx_true : w.captured x_true = (w.speaker r).out k - L_tgt) (herr : |pos - x_true| ≤ B_pos) :
    |((w.speaker r).out k - w.captured pos) - L_tgt|
      ≤ (Real.exp m.clockTolerance / m.rate) * B_pos := by
  have heq : ((w.speaker r).out k - w.captured pos) - L_tgt
      = w.captured x_true - w.captured pos := by linarith
  rw [heq]
  have hlip : |w.captured x_true - w.captured pos|
      ≤ |pos - x_true| * (Real.exp m.clockTolerance / m.rate) := by
    rcases le_total pos x_true with hle | hle
    · have hbd := devices_captured_sub_bounds hw hd hle
      have hnn : 0 ≤ (x_true - pos) * (Real.exp (-m.clockTolerance) / m.rate) :=
        mul_nonneg (sub_nonneg.mpr hle) (div_nonneg (Real.exp_pos _).le m.rate_pos.le)
      rw [abs_of_nonneg (by linarith [hbd.1]), abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hbd.2
    · have hbd := devices_captured_sub_bounds hw hd hle
      have hnn : 0 ≤ (pos - x_true) * (Real.exp (-m.clockTolerance) / m.rate) :=
        mul_nonneg (sub_nonneg.mpr hle) (div_nonneg (Real.exp_pos _).le m.rate_pos.le)
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hbd.1]), abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hbd.2
  refine hlip.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left herr (div_nonneg (Real.exp_pos _).le m.rate_pos.le)

/-- **Deterministic `ageBounded` sample-latency cap on ANY played sample**
(`adaptiveCodedSolution_sampleLatency_age_le`): holds unconditionally on every played sample of
`adaptiveCodedSolutionOfTold` (even outside the unclamped LQR box!). -/
theorem adaptiveCodedSolution_sampleLatency_age_le {m : Told H R} {f : Member m} {d : Draw H R}
    {w : World H R} (hw : Devices m f d w) (hd : d.Regular f)
    (la : ℕ+) (c : Weights) (u adaptTime : ℝ) {r : Fin R} {k : ℕ} {x : ℝ}
    (hx : (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some x) :
    let cfg := ToldConfig.ofTold m
    let p := paramsOfTold m la c u adaptTime
    0 ≤ (w.speaker r).out k - w.captured x
      ∧ ∃ b n ref refRead tgt, k ∈ (w.speaker r).block b
          ∧ ((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la n).askedNext r = b
          ∧ earliest
              (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la n).toState.key w)
              (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la n).toState.due)
              = some (.asked r b)
          ∧ (hostStateAt cfg p w la (w.host r) n).capRef = some (ref, refRead, tgt)
          ∧ (w.speaker r).out k - w.captured x
              ≤ ((w.speaker r).out k - w.source.capture ref)
                + (p.maxLat + 1) * Real.exp m.clockTolerance := by
  intro cfg p
  have hcaus := codedSolution_plays_causal _ w la hx
  obtain ⟨b, n, hk, hb, he, ref, refRead, tgt, hcapRef, hlo, -⟩ :=
    adaptiveCodedSolution_played_frame_age_bounded cfg p w la hx
  have hrate : cfg.rate = m.rate := rfl
  rw [hrate] at hlo
  refine ⟨sub_nonneg.mpr hcaus.2.le, b, n, ref, refRead, tgt, hk, hb, he, hcapRef, ?_⟩
  have hmax_pos : 0 ≤ p.maxLat + 1 := by
    have : 10 ≤ p.maxLat := deriveProtocolParams_maxLat_ge _ _ _ _ _ _ _; linarith
  have hdiff : w.source.capture ref - w.captured x
      ≤ (p.maxLat + 1) * Real.exp m.clockTolerance := by
    rcases le_total x (ref : ℝ) with hxr | hrx
    · rw [← captured_natCast w ref]
      have hcap := (devices_captured_sub_bounds hw hd hxr).2
      have hsub : (ref : ℝ) - x ≤ (p.maxLat + 1) * m.rate := by linarith
      have hmul := mul_le_mul_of_nonneg_right hsub
        (div_nonneg (Real.exp_pos m.clockTolerance).le m.rate_pos.le)
      have hrew : (p.maxLat + 1) * m.rate * (Real.exp m.clockTolerance / m.rate)
          = (p.maxLat + 1) * Real.exp m.clockTolerance := by field_simp [m.rate_pos.ne']
      linarith
    · rw [← captured_natCast w ref]
      have hcap := (devices_captured_sub_bounds hw hd hrx).1
      have hnn : 0 ≤ (x - (ref : ℝ)) * (Real.exp (-m.clockTolerance) / m.rate) :=
        mul_nonneg (sub_nonneg.mpr hrx) (div_nonneg (Real.exp_pos _).le m.rate_pos.le)
      have hnn2 : 0 ≤ (p.maxLat + 1) * Real.exp m.clockTolerance :=
        mul_nonneg hmax_pos (Real.exp_pos _).le
      linarith
  linarith

/-- **`CostDecompV2.EpochLatencyWithin` bridge (`adaptiveCodedSolutionOfTold_epochLatencyWithin`):**
combines tight tracking (`η_good`) on good post-warmup frames with the deterministic `ageBounded`
cap (`η_bad`) on rare bad-estimation / warmup frames. -/
theorem adaptiveCodedSolutionOfTold_epochLatencyWithin {m : Told H R} {f : Member m}
    {d : Draw H R} {w : World H R} (hw : Devices m f d w) (hd : d.Regular f)
    (la : ℕ+) (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (adaptTime : ℝ)
    (t₀ W : ℝ) (L_ep : ℕ → Fin R → ℝ) (GoodFrame : Fin R → ℕ → Prop)
    [∀ r, DecidablePred (GoodFrame r)] {η_good Δ_ref L_max : ℝ}
    (hL_range : ∀ e r, 0 ≤ L_ep e r ∧ L_ep e r ≤ L_max)
    (hgood : ∀ (e n : ℕ) (r : Fin R) (k : ℕ) (x y : ℝ),
      t₀ + (e : ℝ) * W ≤ w.source.capture n →
      w.source.capture n < t₀ + ((e + 1 : ℕ) : ℝ) * W →
      GoodFrame r n →
      (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some x →
      (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r (k + 1) = some y →
      x ≤ (n : ℝ) → (n : ℝ) ≤ y →
      |((w.speaker r).out k - w.captured x) - L_ep e r|
        + (1 + u) * (Real.exp m.clockTolerance / m.rate) ≤ η_good)
    (href_age : ∀ r k x b n_step ref refRead tgt,
      (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some x →
      k ∈ (w.speaker r).block b →
      ((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la n_step).askedNext r = b →
      earliest (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la n_step).toState.key w)
        (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la n_step).toState.due)
        = some (.asked r b) →
      (hostStateAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
        (w.host r) n_step).capRef = some (ref, refRead, tgt) →
      (w.speaker r).out k - w.source.capture ref ≤ Δ_ref) :
    let p := paramsOfTold m la c u adaptTime
    let η_bad := max (L_max + (1 + u) * (Real.exp m.clockTolerance / m.rate))
      (Δ_ref + (p.maxLat + 1) * Real.exp m.clockTolerance
        + (1 + u) * (Real.exp m.clockTolerance / m.rate))
    EpochLatencyWithin w ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) t₀ W L_ep
      (fun r n => if GoodFrame r n then η_good else η_bad) := by
  intro p η_bad e n r l hlo hhi hlat
  have hstep := adaptiveCodedSolutionOfTold_withinStep m la c hu0 adaptTime w la
  obtain ⟨k, x, y, hx, hy, _, _, hxn, hny, hfl_diff⟩ :=
    abs_latency_sub_sampleLatency_le hw hd _ hu0 hstep hlat
  dsimp only
  by_cases hg : GoodFrame r n
  · simp only [hg, ↓reduceIte]
    have h1 := hgood e n r k x y hlo hhi hg hx hy hxn hny
    have htri : |l - L_ep e r|
        ≤ |l - ((w.speaker r).out k - w.captured x)|
          + |((w.speaker r).out k - w.captured x) - L_ep e r| := by
      have : l - L_ep e r = (l - ((w.speaker r).out k - w.captured x))
          + (((w.speaker r).out k - w.captured x) - L_ep e r) := by ring
      rw [this]; exact abs_add_le _ _
    linarith
  · simp only [hg, ↓reduceIte]
    obtain ⟨hs0, b, n_step, ref, refRead, tgt, hk, hb, he, hcapRef, hs_le⟩ :=
      adaptiveCodedSolution_sampleLatency_age_le hw hd la c u adaptTime hx
    have hage := href_age r k x b n_step ref refRead tgt hx hk hb he hcapRef
    have hl_lo : -((1 + u) * (Real.exp m.clockTolerance / m.rate)) ≤ l := by
      linarith [(abs_le.1 hfl_diff).1]
    have hl_hi : l ≤ Δ_ref + (p.maxLat + 1) * Real.exp m.clockTolerance
        + (1 + u) * (Real.exp m.clockTolerance / m.rate) := by
      linarith [(abs_le.1 hfl_diff).2]
    obtain ⟨hL0, hL_le⟩ := hL_range e r
    have hmax1 : L_max + (1 + u) * (Real.exp m.clockTolerance / m.rate) ≤ η_bad :=
      le_max_left _ _
    have hmax2 : Δ_ref + (p.maxLat + 1) * Real.exp m.clockTolerance
        + (1 + u) * (Real.exp m.clockTolerance / m.rate) ≤ η_bad :=
      le_max_right _ _
    exact abs_le.2 ⟨by linarith, by linarith⟩

end LqrAndLatencyBridge

/-! ## Section 3 — Combined pathwise playout package -/

section CombinedPackage

variable [DecidableEq H]

private theorem adaptiveCodedSolutionOfTold_step_sub_one_le (m : Told H R) (la : ℕ+)
    (c : Weights) {u : ℝ} (hu0 : 0 ≤ u) (adaptTime : ℝ) (w : World H R)
    (r : Fin R) (k : ℕ) {x y : ℝ}
    (hx : (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some x)
    (hy : (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r (k + 1) = some y) :
    |y - x - 1| ≤ u := by
  obtain ⟨b₁, n₁, hk₁, hb₁, he₁, -⟩ := exists_asked_step_of_plays _ w la hx
  obtain ⟨b₂, n₂, hk₂, hb₂, he₂, -⟩ := exists_asked_step_of_plays _ w la hy
  have hst := adaptiveCodedSolutionOfTold_lqr_step m la c u adaptTime w hk₁ hb₁ he₁ hx
    hk₂ hb₂ he₂ hy
  set s₁ := stepAskedPostLqr (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r n₁ b₁ k
  have hs₁_eq : s₁ = (x, s₁.2) := Prod.ext hst.1 rfl
  have hy_eq : y = (playStep (optGainE c m.rate) (optGain c m.rate) u
      (stepAskedTargetAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la r
        n₂ b₂ (k + 1)) (x, s₁.2)).1 := by
    rw [← hst.2.1, hst.2.2, lqrPlayStep]
    exact congrArg (fun p => (playStep (optGainE c m.rate) (optGain c m.rate) u _ p).1) hs₁_eq
  rw [hy_eq]
  exact abs_step_sub_one_le hu0 (x, s₁.2)

/-- **Full-horizon `[0, T)` pathwise output-accrued bound on `adaptiveCodedSolutionOfTold`**
(`adaptiveCodedSolutionOfTold_outputAccrued_le`): automatically discharges monotonicity and
`WithinStep u`, combining Section 1's muted-sample block-miss bound with Section 2's tight
unclamped LQR roughness via `PlayoutOutputRates.outputAccrued_le_of_muted_and_unclamped`. -/
theorem adaptiveCodedSolutionOfTold_outputAccrued_le (hR : 0 < R) {m : Told H R} {f : Member m}
    {d : Draw H R} {w : World H R} (hw : Devices m f d w) (hd : d.Regular f)
    (la : ℕ+) (c : Weights) (adaptTime : ℝ)
    (Good : Fin R → ℕ → Prop) [∀ r, DecidablePred (Good r)]
    (BadSample : Fin R → ℕ → Prop) [∀ r, DecidablePred (BadSample r)]
    (MissCap : Fin R → Finset ℕ)
    {u Δ_good ΔL α ρ : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (hΔL : 0 ≤ ΔL) (hα : 0 < α)
    (x_ref : Fin R → ℕ → ℝ)
    (hslope : ∀ r k₁ k₂, k₁ ≤ k₂ → α * ((k₂ - k₁ : ℕ) : ℝ) ≤ x_ref r k₂ - x_ref r k₁)
    (hdrop : ∀ r j k x y, j + 1 < k →
      (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r j = some x →
      (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some y →
      (∀ i, j < i → i < k →
        (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r i = none) →
      ((w.speaker r).out j - w.captured x) - ((w.speaker r).out k - w.captured y) ≤ ΔL)
    (hgood : ∀ r k, Good r k →
      w.roughnessCost ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) r k
        ≤ ENNReal.ofReal (sampleRoughnessOfPaceChange m u Δ_good))
    (T : Time)
    (hgood_miss : ∀ r, ∀ k ∈ Finset.range (outIndexBefore hw hd r T),
      (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = none →
      ¬ BadSample r k →
      ∃ cb ∈ MissCap r, ∃ j : ℕ, j / (ToldConfig.ofTold m).capBlock = cb
        ∧ |(j : ℝ) - x_ref r k| < (la : ℕ) + ρ)
    {B_bad B_cnt G_cnt : Fin R → ℕ}
    (hBad : ∀ r, ((Finset.range (outIndexBefore hw hd r T)).filter (BadSample r)).card ≤ B_bad r)
    (hB : ∀ r, ((Finset.range (outIndexBefore hw hd r T)).filter fun k =>
        ¬ Good r k
          ∧ ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k).isSome).card
        ≤ B_cnt r)
    (hG : ∀ r, ((Finset.range (outIndexBefore hw hd r T)).filter (Good r)).card ≤ G_cnt r) :
    let bs := (ToldConfig.ofTold m).capBlock
    let missMult := Nat.floor ((((bs - 1 : ℕ) : ℝ) + 2 * (la : ℕ) + 2 * ρ) / α) + 1
    outputAccrued w ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) c T
      ≤ ENNReal.ofReal ((R : ℝ)⁻¹ * ∑ r : Fin R,
          (((c.missed : ℝ) * (2 * Real.exp (2 * m.clockTolerance)
                + m.rate * Real.exp m.clockTolerance * ΔL)
              + (c.discontinuities : ℝ))
              * ((B_bad r + missMult * (MissCap r).card : ℕ) : ℝ)
            + (c.roughness : ℝ) * badSampleRoughness m u * (B_cnt r : ℝ)
            + (c.roughness : ℝ) * sampleRoughnessOfPaceChange m u Δ_good * (G_cnt r : ℝ)
            + (c.discontinuities : ℝ))) := by
  intro bs missMult
  have hbs : 0 < bs := by dsimp only [bs]; rw [devices_capBlock_eq]; exact m.devBlockSize_pos none
  have hmono := adaptiveCodedSolutionOfTold_plays_mono m la c hu0 hu1.le adaptTime w la
  have hstep : ∀ r k x y,
      (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some x →
      (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r (k + 1) = some y →
      |y - x - 1| ≤ u := fun r k _ _ hx hy =>
    adaptiveCodedSolutionOfTold_step_sub_one_le m la c hu0 adaptTime w r k hx hy
  have hM : ∀ r, ((Finset.range (outIndexBefore hw hd r T)).filter
      fun k => (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = none).card
        ≤ B_bad r + missMult * (MissCap r).card := fun r =>
    (card_muted_Ico_le_of_bad_and_missing_blocks _ (Finset.range (outIndexBefore hw hd r T))
      (BadSample r) (MissCap r) hbs la hα (hslope r) (hgood_miss r)).trans
      (Nat.add_le_add_right (hBad r) _)
  exact outputAccrued_le_of_muted_and_unclamped hR hw hd _ c Good hu0 hu1 hΔL
    hmono hstep hdrop hgood T hM hB hG

/-- **Aligned-window pathwise playout package (`adaptiveCodedSolution_epoch_playout_bounds`):**
simultaneously bounds `alignedOutputAccrued` over `[t₀, t₀ + t)` (using Section 1's muted-sample
block-miss bound and Section 2's tight unclamped LQR roughness) AND establishes
`CostDecompV2.EpochLatencyWithin` with tight error `η_good` on good post-warmup frames and
deterministic `ageBounded` cap `η_bad` on rare bad/warmup frames. Ready for `OptimalWithin.lean`. -/
theorem adaptiveCodedSolution_epoch_playout_bounds (hR : 0 < R) {m : Told H R} {f : Member m}
    {d : Draw H R} {w : World H R} (hw : Devices m f d w) (hd : d.Regular f)
    (la : ℕ+) (c : Weights) (adaptTime : ℝ)
    (Good : Fin R → ℕ → Prop) [∀ r, DecidablePred (Good r)]
    (BadSample : Fin R → ℕ → Prop) [∀ r, DecidablePred (BadSample r)]
    (GoodFrame : Fin R → ℕ → Prop) [∀ r, DecidablePred (GoodFrame r)]
    (MissCap : Fin R → Finset ℕ)
    {u Δ_good ΔL α ρ η_good Δ_ref L_max : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hΔL : 0 ≤ ΔL) (hα : 0 < α)
    (x_ref : Fin R → ℕ → ℝ)
    (hslope : ∀ r k₁ k₂, k₁ ≤ k₂ → α * ((k₂ - k₁ : ℕ) : ℝ) ≤ x_ref r k₂ - x_ref r k₁)
    (hdrop : ∀ r j k x y, j + 1 < k →
      (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r j = some x →
      (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some y →
      (∀ i, j < i → i < k →
        (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r i = none) →
      ((w.speaker r).out j - w.captured x) - ((w.speaker r).out k - w.captured y) ≤ ΔL)
    (hgood : ∀ r k, Good r k →
      w.roughnessCost ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) r k
        ≤ ENNReal.ofReal (sampleRoughnessOfPaceChange m u Δ_good))
    (t₀ t W : Time) (L_ep : ℕ → Fin R → ℝ)
    (hL_range : ∀ e r, 0 ≤ L_ep e r ∧ L_ep e r ≤ L_max)
    (hgood_frame : ∀ (e n : ℕ) (r : Fin R) (k : ℕ) (x y : ℝ),
      t₀ + (e : ℝ) * W ≤ w.source.capture n →
      w.source.capture n < t₀ + ((e + 1 : ℕ) : ℝ) * W →
      GoodFrame r n →
      (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some x →
      (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r (k + 1) = some y →
      x ≤ (n : ℝ) → (n : ℝ) ≤ y →
      |((w.speaker r).out k - w.captured x) - L_ep e r|
        + (1 + u) * (Real.exp m.clockTolerance / m.rate) ≤ η_good)
    (href_age : ∀ r k x b n_step ref refRead tgt,
      (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some x →
      k ∈ (w.speaker r).block b →
      ((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la n_step).askedNext r = b →
      earliest (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la n_step).toState.key w)
        (((adaptiveCodedSolutionOfTold m la c u adaptTime).states w la n_step).toState.due)
        = some (.asked r b) →
      (hostStateAt (ToldConfig.ofTold m) (paramsOfTold m la c u adaptTime) w la
        (w.host r) n_step).capRef = some (ref, refRead, tgt) →
      (w.speaker r).out k - w.source.capture ref ≤ Δ_ref)
    (hgood_miss : ∀ r, ∀ k ∈ Finset.Ico (outIndexBefore hw hd r t₀)
        (outIndexBefore hw hd r (t₀ + t)),
      (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = none →
      ¬ BadSample r k →
      ∃ cb ∈ MissCap r, ∃ j : ℕ, j / (ToldConfig.ofTold m).capBlock = cb
        ∧ |(j : ℝ) - x_ref r k| < (la : ℕ) + ρ)
    {B_bad B_cnt G_cnt W_cnt : Fin R → ℕ}
    (hBad : ∀ r, ((Finset.Ico (outIndexBefore hw hd r t₀)
      (outIndexBefore hw hd r (t₀ + t))).filter (BadSample r)).card ≤ B_bad r)
    (hB : ∀ r, ((Finset.Ico (outIndexBefore hw hd r t₀)
      (outIndexBefore hw hd r (t₀ + t))).filter fun k =>
        ¬ Good r k
          ∧ ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k).isSome).card
        ≤ B_cnt r)
    (hG : ∀ r, ((Finset.Ico (outIndexBefore hw hd r t₀)
      (outIndexBefore hw hd r (t₀ + t))).filter (Good r)).card ≤ G_cnt r)
    (hW : ∀ r, windowFirstMiss ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r)
      (outIndexBefore hw hd r t₀) (outIndexBefore hw hd r (t₀ + t)) ≤ W_cnt r) :
    let bs := (ToldConfig.ofTold m).capBlock
    let p := paramsOfTold m la c u adaptTime
    let missMult := Nat.floor ((((bs - 1 : ℕ) : ℝ) + 2 * (la : ℕ) + 2 * ρ) / α) + 1
    let η_bad := max (L_max + (1 + u) * (Real.exp m.clockTolerance / m.rate))
      (Δ_ref + (p.maxLat + 1) * Real.exp m.clockTolerance
        + (1 + u) * (Real.exp m.clockTolerance / m.rate))
    alignedOutputAccrued w ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la) c t₀ t
        ≤ ENNReal.ofReal ((R : ℝ)⁻¹ * ∑ r : Fin R,
            (((c.missed : ℝ) * (2 * Real.exp (2 * m.clockTolerance)
                  + m.rate * Real.exp m.clockTolerance * ΔL)
                + (c.discontinuities : ℝ))
                * ((B_bad r + missMult * (MissCap r).card : ℕ) : ℝ)
              + (c.roughness : ℝ) * badSampleRoughness m u * (B_cnt r : ℝ)
              + (c.roughness : ℝ) * sampleRoughnessOfPaceChange m u Δ_good * (G_cnt r : ℝ)
              + (c.missed : ℝ) * (W_cnt r : ℝ)
              + (c.discontinuities : ℝ)))
      ∧ EpochLatencyWithin w ((adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la)
          t₀ W L_ep (fun r n => if GoodFrame r n then η_good else η_bad) := by
  intro bs p missMult η_bad
  have hbs : 0 < bs := by dsimp only [bs]; rw [devices_capBlock_eq]; exact m.devBlockSize_pos none
  have hmono := adaptiveCodedSolutionOfTold_plays_mono m la c hu0 hu1.le adaptTime w la
  have hstep : ∀ r k x y,
      (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = some x →
      (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r (k + 1) = some y →
      |y - x - 1| ≤ u := fun r k _ _ hx hy =>
    adaptiveCodedSolutionOfTold_step_sub_one_le m la c hu0 adaptTime w r k hx hy
  have hM : ∀ r, ((Finset.Ico (outIndexBefore hw hd r t₀)
      (outIndexBefore hw hd r (t₀ + t))).filter
      fun k => (adaptiveCodedSolutionOfTold m la c u adaptTime).plays w la r k = none).card
        ≤ B_bad r + missMult * (MissCap r).card := fun r =>
    (card_muted_Ico_le_of_bad_and_missing_blocks _
      (Finset.Ico (outIndexBefore hw hd r t₀) (outIndexBefore hw hd r (t₀ + t)))
      (BadSample r) (MissCap r) hbs la hα (hslope r) (hgood_miss r)).trans
      (Nat.add_le_add_right (hBad r) _)
  exact ⟨alignedOutputAccrued_le_of_muted_and_unclamped hR hw hd _ c Good hu0 hu1 hΔL
      hmono hstep hdrop hgood t₀ t hM hB hG hW,
    adaptiveCodedSolutionOfTold_epochLatencyWithin hw hd la c hu0 adaptTime t₀ W L_ep GoodFrame
      hL_range hgood_frame href_age⟩

end CombinedPackage

end Unisono.Solutions.Adaptive
